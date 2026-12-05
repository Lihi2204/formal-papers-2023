module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Mordant, "A note on the
   semistability of singular projective hypersurfaces", arXiv:2312.09774,
   https://arxiv.org/abs/2312.09774, DOI: https://doi.org/10.1007/s00209-024-03472-1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09774.Variants

import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# Singular Projective Hypersurface Witnesses

This module constructs explicit singular projective curves over algebraically closed fields $k$
demonstrating joint intended-domain non-vacuity of the main GIT stability and semistability
theorems of Thomas Mordant, *A note on the semistability of singular projective hypersurfaces*
(`arXiv:2312.09774`):

1. `singularSexticPoly` ($F_6(X_0, X_1, X_2) = X_0^2 X_2^4 + X_0^6 + X_1^6 \in k[X_0, X_1, X_2]_6$):
   for $\mathrm{char}(k) \notin \{2, 3\}$, $V(F_6) \subset \mathbb{P}^2_k$ has an isolated double
   point at $[0:0:1]$ ($\delta = 2$, $s = 0$), sits on the sharp boundary
   $d = 6 = \delta \min(N + 1, s + 3)$ of Theorem 1.1(1) and Section 1.2.2, and is GIT semistable
   (`singularSexticPoly_isGITSemistable`).
2. `singularQuarticPoly` ($F_4(X_0, X_1, X_2) = X_0 X_1 X_2^2 + X_0^4 + X_1^4$):
   for $\mathrm{char}(k) \ne 2$, $V(F_4) \subset \mathbb{P}^2_k$ has a unique ordinary node at
   $[0:0:1]$ ($\delta = 2$, $s = 0$) whose projective tangent cone $x_0 x_1 = 0$ in
   $\mathbb{P}^1_k$ consists of two distinct points $[1:0]$ and $[0:1]$ (so it is not a cone over
   a hyperplane hypersurface), satisfies $d = 4 > (\delta - 1)\min(N + 1, s + 3) = 3$, and is GIT
   stable (`singularQuarticPoly_isGITStable`).

## Main declarations

* `Papers.arxiv_2312_09774.singularSexticPoly`,
  `Papers.arxiv_2312_09774.singularSexticPoly_isHomogeneous_and_ne_zero`,
  `Papers.arxiv_2312_09774.singularSexticPoly_isGITSemistable`.
* `Papers.arxiv_2312_09774.singularQuarticPoly`,
  `Papers.arxiv_2312_09774.singularQuarticPoly_isHomogeneous_and_ne_zero`,
  `Papers.arxiv_2312_09774.singularQuarticPoly_isGITStable`.

## Source correspondence

* Intended-domain non-vacuity witnesses for Theorem 1.1, Section 1.2.2,
  Section 1.2.3, and Theorem 4.2 of
  `main.tex` (`arXiv:2312.09774`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_09774

open MvPolynomial Polynomial
open scoped BigOperators Matrix

section SingularExamples

/-- The singular sextic plane curve
$F_6(X_0, X_1, X_2) = X_0^2 X_2^4 + X_0^6 + X_1^6 \in k[X_0, X_1, X_2]_6$, which has an isolated
double point at $[0:0:1]$ ($\delta = 2$, $s = 0$) and sits on the boundary
$d = 6 = \delta \min(N + 1, s + 3)$ of Theorem 1.1(1) and Section 1.2.2. -/
noncomputable def singularSexticPoly (k : Type*) [CommRing k] : MvPolynomial (Fin 3) k :=
  MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 ^ 4 + MvPolynomial.X 0 ^ 6 + MvPolynomial.X 1 ^ 6

/-- `singularSexticPoly k` is homogeneous of degree `6` and nonzero over any field. -/
theorem singularSexticPoly_isHomogeneous_and_ne_zero (k : Type*) [Field k] :
    (singularSexticPoly k).IsHomogeneous 6 ∧ singularSexticPoly k ≠ 0 := by
  refine ⟨?_, ?_⟩
  · refine (MvPolynomial.IsHomogeneous.add ?_ ?_).add ?_
    · simpa using ((MvPolynomial.isHomogeneous_X k (0 : Fin 3)).pow 2).mul
        ((MvPolynomial.isHomogeneous_X k (2 : Fin 3)).pow 4)
    · simpa using (MvPolynomial.isHomogeneous_X k (0 : Fin 3)).pow 6
    · simpa using (MvPolynomial.isHomogeneous_X k (1 : Fin 3)).pow 6
  · intro h0
    have hc := congrArg (fun P : MvPolynomial (Fin 3) k ↦ P.coeff (Finsupp.single 1 6)) h0
    simp [singularSexticPoly, MvPolynomial.X, MvPolynomial.monomial_pow,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial,
      AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero,
      Finsupp.add_apply, Finsupp.zero_apply, Finsupp.ext_iff, Fin.forall_fin_succ] at hc

private lemma finset_sum_poly_coeff {k : Type*} [Semiring k]
    (s : Finset (Fin 3 →₀ ℕ)) (f : (Fin 3 →₀ ℕ) → Polynomial k) (n : ℕ) :
    (∑ m ∈ s, f m).coeff n = ∑ m ∈ s, (f m).coeff n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

private lemma ker_evalLast_fin3_eq_span {k : Type*} [Field k] :
    RingHom.ker (MvPolynomial.eval₂Hom Polynomial.C
      fun i : Fin 3 ↦ if i = (2 : Fin 3) then Polynomial.X else (0 : Polynomial k)) =
      Ideal.span {MvPolynomial.X (0 : Fin 3), MvPolynomial.X (1 : Fin 3)} := by
  let eval2 : MvPolynomial (Fin 3) k →+* Polynomial k :=
    MvPolynomial.eval₂Hom Polynomial.C
      fun i : Fin 3 ↦ if i = (2 : Fin 3) then Polynomial.X else (0 : Polynomial k)
  refine le_antisymm ?_ ?_
  · intro Q hQ
    rw [RingHom.mem_ker] at hQ
    rw [Q.as_sum]
    refine Ideal.sum_mem _ fun m hm ↦ ?_
    have h01 : m 0 ≠ 0 ∨ m 1 ≠ 0 := by
      by_contra hboth; push Not at hboth
      have hm_eq : m = Finsupp.single 2 (m 2) := by
        ext i; fin_cases i <;> simp [hboth.1, hboth.2]
      have hcoeff : (eval2 Q).coeff (m 2) = Q.coeff (Finsupp.single 2 (m 2)) := by
        rw [Q.as_sum, map_sum, finset_sum_poly_coeff]
        rw [Finset.sum_eq_single (Finsupp.single 2 (m 2))]
        · dsimp only [eval2]
          rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_single_index (by simp)]
          simp [Polynomial.coeff_C_mul]
        · intro n _ hne
          by_cases hn01 : n 0 = 0 ∧ n 1 = 0
          · have hneq : n = Finsupp.single 2 (n 2) := by
              ext i; fin_cases i <;> simp [hn01.1, hn01.2]
            have hn2 : n 2 ≠ m 2 := fun h2 ↦ hne (hneq.trans (by rw [h2]))
            dsimp only [eval2]
            rw [hneq, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_single_index (by simp)]
            simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hn2]
          · push Not at hn01
            by_cases hn0 : n 0 = 0
            · have hn1 : n 1 ≠ 0 := hn01 hn0
              dsimp only [eval2]
              rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ by simp),
                Fin.prod_univ_three]
              simp [zero_pow hn1]
            · dsimp only [eval2]
              rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ by simp),
                Fin.prod_univ_three]
              simp [zero_pow hn0]
        · intro hnot; exact absurd (hm_eq ▸ hm) hnot
      rw [hQ, Polynomial.coeff_zero] at hcoeff
      exact MvPolynomial.mem_support_iff.mp hm (hm_eq ▸ hcoeff.symm)
    rcases h01 with hm0 | hm1
    · have hmon_eq : MvPolynomial.monomial m (Q.coeff m) =
          MvPolynomial.X (0 : Fin 3) *
            MvPolynomial.monomial (m - Finsupp.single 0 1) (Q.coeff m) := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
          add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hm0))]
      rw [hmon_eq]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
    · have hmon_eq : MvPolynomial.monomial m (Q.coeff m) =
          MvPolynomial.X (1 : Fin 3) *
            MvPolynomial.monomial (m - Finsupp.single 1 1) (Q.coeff m) := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
          add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hm1))]
      rw [hmon_eq]
      exact Ideal.mul_mem_right _ _
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  · rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · rw [SetLike.mem_coe, RingHom.mem_ker]; rw [MvPolynomial.eval₂Hom_X']; simp
    · rw [SetLike.mem_coe, RingHom.mem_ker]; rw [MvPolynomial.eval₂Hom_X']; simp

private lemma projDim_eq_zero_of_primes_eq_X0_X1 {k : Type*} [Field k]
    {F : MvPolynomial (Fin 3) k}
    (hprime_imp : ∀ p : Ideal (MvPolynomial (Fin 3) k), p.IsPrime → singularIdeal F ≤ p →
      ¬ irrelevantIdeal ≤ p → MvPolynomial.X (0 : Fin 3) ∈ p ∧ MvPolynomial.X (1 : Fin 3) ∈ p)
    (hsub : singularIdeal F ≤
      Ideal.span {MvPolynomial.X (0 : Fin 3), MvPolynomial.X (1 : Fin 3)}) :
    projDim (singularIdeal F) = 0 := by
  let S := MvPolynomial (Fin 3) k
  let eval2 : S →+* Polynomial k :=
    MvPolynomial.eval₂Hom Polynomial.C
      fun i : Fin 3 ↦ if i = (2 : Fin 3) then Polynomial.X else (0 : Polynomial k)
  let p₀ : Ideal S := RingHom.ker eval2
  have hp₀_prime : p₀.IsPrime := RingHom.ker_isPrime eval2
  have hp₀_eq : p₀ = Ideal.span {MvPolynomial.X (0 : Fin 3), MvPolynomial.X (1 : Fin 3)} :=
    ker_evalLast_fin3_eq_span
  have hnot_irr : ¬ irrelevantIdeal (N := 2) (k := k) ≤ p₀ := by
    intro hle
    have hmem : MvPolynomial.X (2 : Fin 3) ∈ p₀ := hle (Ideal.subset_span ⟨2, rfl⟩)
    rw [RingHom.mem_ker] at hmem
    dsimp only [eval2] at hmem
    rw [MvPolynomial.eval₂Hom_X'] at hmem
    simp only [↓reduceIte] at hmem
    exact Polynomial.X_ne_zero hmem
  have hsurj : Function.Surjective eval2 := by
    intro q
    refine Polynomial.induction_on' q
      (fun p₁ p₂ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ ↦ ⟨a₁ + a₂, by simp [ha₁, ha₂]⟩)
      (fun n c ↦ ⟨MvPolynomial.C c * MvPolynomial.X (2 : Fin 3) ^ n, by
        dsimp only [eval2]
        rw [map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
        simp only [↓reduceIte, Polynomial.C_mul_X_pow_eq_monomial]⟩)
  have hpolyEquiv : MvPolynomial (Fin 1) k ≃+* Polynomial k :=
    { toFun := MvPolynomial.eval₂Hom Polynomial.C fun _ ↦ Polynomial.X
      invFun := Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
      left_inv := fun P ↦ by
        induction P using MvPolynomial.induction_on with
        | C c => simp
        | add P₁ P₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
        | mul_X P i ih =>
          fin_cases i
          simp only [Polynomial.coe_eval₂RingHom] at ih
          rw [map_mul, map_mul, MvPolynomial.eval₂Hom_X', Polynomial.coe_eval₂RingHom,
            Polynomial.eval₂_X, ih]
          rfl
      right_inv := fun p ↦ by
        refine Polynomial.induction_on' p
          (fun p₁ p₂ ih₁ ih₂ ↦ by rw [map_add, map_add, ih₁, ih₂])
          (fun n c ↦ by simp [Polynomial.C_mul_X_pow_eq_monomial])
      map_mul' := map_mul _
      map_add' := map_add _ }
  have hdim_p₀ : ringKrullDim (S ⧸ p₀) = 1 := by
    rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hsurj),
      ← ringKrullDim_eq_of_ringEquiv hpolyEquiv,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin, Nat.cast_one]
  rw [projDim_def]
  dsimp only
  have hmem : (0 : ℤ) ∈ {n : ℤ | 0 ≤ n ∧ ∃ p : Ideal S, p.IsPrime ∧ singularIdeal F ≤ p ∧
      ¬ irrelevantIdeal ≤ p ∧ ringKrullDim (S ⧸ p) = ((n + 1).toNat : WithBot ℕ∞)} :=
    ⟨le_rfl, p₀, hp₀_prime, hp₀_eq ▸ hsub, hnot_irr, by simpa using hdim_p₀⟩
  split_ifs with hne
  · refine le_antisymm (csSup_le hne ?_) (le_csSup ⟨2, ?_⟩ hmem)
    · rintro n ⟨hn0, p, hp_prime, hFp, hnot_irr_p, hdim⟩
      obtain ⟨hX0_p, hX1_p⟩ := hprime_imp p hp_prime hFp hnot_irr_p
      have hp₀_le_p : p₀ ≤ p := by
        rw [hp₀_eq, Ideal.span_le]
        rintro _ (rfl | rfl) <;> assumption
      have hp_eq : p = p₀ := by
        refine le_antisymm (fun Q hQp ↦ ?_) hp₀_le_p
        by_contra hnot_p₀
        let q_bar : Ideal (Polynomial k) := Ideal.map eval2 p
        have hker_le : RingHom.ker eval2 ≤ p := hp₀_le_p
        have hq_bar_prime : q_bar.IsPrime :=
          Ideal.map_isPrime_of_surjective hsurj hker_le
        have hq_bar_ne_bot : q_bar ≠ ⊥ := by
          intro hbot
          have hmem_q : eval2 Q ∈ q_bar := Ideal.mem_map_of_mem _ hQp
          rw [hbot, Submodule.mem_bot] at hmem_q
          exact hnot_p₀ hmem_q
        have hq_bar_max : q_bar.IsMaximal := hq_bar_prime.isMaximal hq_bar_ne_bot
        let φ : S →+* Polynomial k ⧸ q_bar := (Ideal.Quotient.mk q_bar).comp eval2
        have hφ_surj : Function.Surjective φ :=
          Ideal.Quotient.mk_surjective.comp hsurj
        have hφ_ker : RingHom.ker φ = p := by
          ext x
          simp only [φ, RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
            q_bar, Ideal.mem_map_iff_of_surjective eval2 hsurj]
          refine ⟨fun ⟨y, hyp, hyx⟩ ↦ ?_, fun hxp ↦ ⟨x, hxp, rfl⟩⟩
          have hsub_ker : x - y ∈ p₀ := by
            rw [RingHom.mem_ker, map_sub, hyx, sub_self]
          simpa using p.add_mem (hp₀_le_p hsub_ker) hyp
        have hquot_equiv : S ⧸ p ≃+* Polynomial k ⧸ q_bar :=
          (Ideal.quotEquivOfEq hφ_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hφ_surj)
        have hdim_zero : ringKrullDim (S ⧸ p) = 0 := by
          rw [ringKrullDim_eq_of_ringEquiv hquot_equiv]
          exact ringKrullDim_eq_zero_of_isField
            ((Ideal.Quotient.maximal_ideal_iff_isField_quotient q_bar).mp hq_bar_max)
        rw [hdim] at hdim_zero
        have hnat0 : (n + 1).toNat = 0 := by exact_mod_cast hdim_zero
        omega
      rw [hp_eq, hdim_p₀] at hdim
      have hnat : (n + 1).toNat = 1 := by exact_mod_cast hdim.symm
      omega
    · rintro n ⟨hn0, p, _, _, _, hdim⟩
      have hle : ringKrullDim (S ⧸ p) ≤ ringKrullDim S := ringKrullDim_quotient_le p
      rw [hdim, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
        ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin] at hle
      have hnat : (n + 1).toNat ≤ 3 := by exact_mod_cast hle
      omega
  · exact absurd ⟨0, hmem⟩ hne

private lemma maxMultiplicity_eq_two_of_isolated_double_point {d : ℕ} {k : Type*} [Field k]
    (hd : 2 ≤ d) {F : MvPolynomial (Fin 3) k} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (hprime_imp : ∀ p : Ideal (MvPolynomial (Fin 3) k), p.IsPrime → singularIdeal F ≤ p →
      ¬ irrelevantIdeal ≤ p → MvPolynomial.X (0 : Fin 3) ∈ p ∧ MvPolynomial.X (1 : Fin 3) ∈ p)
    (hord_id : polyOrderAtZero (chartPolyAt (1 : GL (Fin 3) k) F) = 2) :
    maxMultiplicity F = 2 := by
  have hmult1 : multiplicityAt F (pointOfLastCoord (1 : GL (Fin 3) k)) = 2 := by
    rw [multiplicityAt_eq_polyOrderAtZero_chartPolyAt hF rfl, hord_id]
  have hP1_mem : pointOfLastCoord (1 : GL (Fin 3) k) ∈ F.projectiveZeroSet k := by
    have hlt0 : (0 : Fin 2 →₀ ℕ).degree < polyOrderAtZero (chartPolyAt (1 : GL (Fin 3) k) F) := by
      simp [hord_id]
    have hc0_chart := coeff_eq_zero_of_degree_lt_polyOrderAtZero hlt0
    have hF1 : (MvPolynomial.linearSubst (1 : GL (Fin 3) k).val F).IsHomogeneous d :=
      hF.linearSubst _
    have hcoeff_d : F.coeff (Finsupp.single 2 d) = 0 := by
      have hdeh0 := TauCeti.coeff_dehomogenize_of_isHomogeneous hF1 (Fin.last 2)
        (s := Finsupp.single (Fin.last 2) d) (by simp)
      have hcomp0 :
          Finsupp.equivFunOnFinite.symm
            ((Finsupp.single (Fin.last 2) d) ∘ (Fin.last 2).succAbove) =
            (0 : Fin 2 →₀ ℕ) := by
        ext j; simp [Fin.last]
      rw [hcomp0, ← chartPolyAt_def, hc0_chart, Matrix.GeneralLinearGroup.coe_one,
        MvPolynomial.linearSubst_one, AlgHom.id_apply] at hdeh0
      exact hdeh0.symm
    rw [pointOfLastCoord_def, hF.mem_projectiveZeroSet_mk_iff]
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm_ne : m ≠ Finsupp.single 2 d := fun h ↦
      MvPolynomial.mem_support_iff.mp hm (h ▸ hcoeff_d)
    have hm_deg : m.degree = d := by
      rw [Finsupp.degree_eq_weight_one]; exact hF (MvPolynomial.mem_support_iff.mp hm)
    have h01 : m 0 ≠ 0 ∨ m 1 ≠ 0 := by
      by_contra hboth; push Not at hboth
      apply hm_ne; ext i; fin_cases i
      · simp [hboth.1]
      · simp [hboth.2]
      · have hsum := hm_deg
        rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hsum
        simp [hboth.1, hboth.2] at hsum
        simp [hsum]
    rcases h01 with hm0 | hm1
    · simp [Fin.prod_univ_three, zero_pow hm0]
    · simp [Fin.prod_univ_three, zero_pow hm1]
  refine le_antisymm ?_ ?_
  · refine csSup_le' ?_
    rintro _ ⟨⟨P, hP⟩, rfl⟩
    by_cases hPeq : P = pointOfLastCoord (1 : GL (Fin 3) k)
    · subst hPeq; exact le_of_eq hmult1
    · by_contra hgt
      push Not at hgt
      dsimp only at hgt
      obtain ⟨g, hg⟩ := exists_gl_pointOfLastCoord_eq P
      subst hg
      have hg_det : g.val.det ≠ 0 := by
        have hmul : g.val * g⁻¹.val = 1 := by
          rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
            Matrix.GeneralLinearGroup.coe_one]
        have hdet := congrArg Matrix.det hmul
        rw [Matrix.det_mul, Matrix.det_one] at hdet
        exact left_ne_zero_of_mul_eq_one hdet
      have hmult_g : 2 ≤ multiplicityAt F (pointOfLastCoord g) := by omega
      rw [multiplicityAt_eq_polyOrderAtZero_chartPolyAt hF rfl] at hmult_g
      obtain ⟨hc0, hc1⟩ :=
        coeff_single_last_eq_zero_of_two_le_polyOrderAtZero (by omega) hF g hmult_g
      let v : Fin 3 → k := fun i ↦ g.val i 2
      have hv_ne : v ≠ 0 := fun hv0 ↦ hg_det
        (Matrix.det_eq_zero_of_column_eq_zero 2 fun i ↦ congrFun hv0 i)
      have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra hboth; push Not at hboth
        apply hPeq
        rw [pointOfLastCoord_def, pointOfLastCoord_def,
          Projectivization.mk_eq_mk_iff k _ _ _ (Function.ne_iff.mpr ⟨2, by simp⟩)]
        have hv2 : v 2 ≠ 0 := fun h2 ↦
          hv_ne (funext fun i ↦ by fin_cases i <;> simp [hboth.1, hboth.2, h2])
        refine ⟨Units.mk0 (v 2) hv2, funext fun i ↦ ?_⟩
        fin_cases i <;> simp [v, hboth.1, hboth.2, Units.smul_def]
      have hF_v : MvPolynomial.eval v F = 0 := by
        have h1 : pointOfLastCoord g = Projectivization.mk k v hv_ne := by
          rw [pointOfLastCoord_def]; congr 1
        have hmk := (hF.mem_projectiveZeroSet_mk_iff hv_ne).mp (h1 ▸ hP)
        simpa [MvPolynomial.aeval_eq_eval] using hmk
      have hpd_v : ∀ i : Fin 3, MvPolynomial.eval v (MvPolynomial.pderiv i F) = 0 := by
        intro i
        have hpd_g : ∀ j : Fin 3,
            MvPolynomial.eval (Pi.single (2 : Fin 3) (1 : k))
              (MvPolynomial.pderiv j (MvPolynomial.linearSubst g.val F)) = 0 := by
          intro j
          have hhom_j := (hF.linearSubst g.val).pderiv (i := j)
          rw [MvPolynomial.eval_eq']
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          by_cases hm2 : m = Finsupp.single 2 (d - 1)
          · rw [hm2, MvPolynomial.coeff_pderiv]
            fin_cases j
            · dsimp only; have h0 := hc1 0; simp at h0; simp [h0]
            · dsimp only; have h1 := hc1 1; simp at h1; simp [h1]
            · have hadd : Finsupp.single (2 : Fin 3) (d - 1) + Finsupp.single 2 1 =
                  Finsupp.single 2 d := by rw [← Finsupp.single_add]; congr 1; omega
              have hc0' : (MvPolynomial.linearSubst g.val F).coeff (Finsupp.single 2 d) = 0 := hc0
              simp only [Fin.reduceFinMk]
              rw [hadd, hc0']; simp
          · have hm_deg : m.degree = d - 1 := by
              rw [Finsupp.degree_eq_weight_one]
              exact hhom_j (MvPolynomial.mem_support_iff.mp hm)
            have hex01 : m 0 ≠ 0 ∨ m 1 ≠ 0 := by
              by_contra hboth; push Not at hboth
              apply hm2; ext l; fin_cases l
              · simp [hboth.1]
              · simp [hboth.2]
              · have hsum := hm_deg
                rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hsum
                simp [hboth.1, hboth.2] at hsum
                simp [hsum]
            rcases hex01 with hm0 | hm1
            · simp [Fin.prod_univ_three, zero_pow hm0]
            · simp [Fin.prod_univ_three, zero_pow hm1]
        have hchain : MvPolynomial.eval v (MvPolynomial.pderiv i F) =
            ∑ j : Fin 3, (g⁻¹.val) j i *
              MvPolynomial.eval (Pi.single (2 : Fin 3) (1 : k))
                (MvPolynomial.pderiv j (MvPolynomial.linearSubst g.val F)) := by
          have hinvF : F = MvPolynomial.linearSubst g⁻¹.val (MvPolynomial.linearSubst g.val F) := by
            rw [← AlgHom.comp_apply, ← MvPolynomial.linearSubst_mul]
            have hmul : g.val * g⁻¹.val = 1 := by
              rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
                Matrix.GeneralLinearGroup.coe_one]
            rw [hmul, MvPolynomial.linearSubst_one, AlgHom.id_apply]
          nth_rw 1 [hinvF]
          rw [MvPolynomial.pderiv_linearSubst, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_linearSubst]
          refine congrArg
            (fun w ↦ (g⁻¹.val) j i *
              MvPolynomial.eval w (MvPolynomial.pderiv j (MvPolynomial.linearSubst g.val F)))
            (funext fun l ↦ ?_)
          simp [v, Matrix.mulVec, dotProduct, ← Matrix.mul_apply,
            Matrix.one_apply, Pi.single_apply]
        rw [hchain]
        exact Finset.sum_eq_zero fun j _ ↦ by rw [hpd_g j, mul_zero]
      have hker_le : singularIdeal F ≤ RingHom.ker (MvPolynomial.eval v) := by
        rw [singularIdeal_def, Ideal.span_le]
        rintro _ (rfl | ⟨i, rfl⟩)
        · exact hF_v
        · exact hpd_v i
      have hnot_irr_ker :
          ¬ irrelevantIdeal (N := 2) (k := k) ≤ RingHom.ker (MvPolynomial.eval v) := by
        intro hle; apply hv_ne; ext l
        have hmem := hle (Ideal.subset_span ⟨l, rfl⟩)
        rw [RingHom.mem_ker, MvPolynomial.eval_X] at hmem
        exact hmem
      obtain ⟨hv0, hv1⟩ := hprime_imp _ (RingHom.ker_isPrime _) hker_le hnot_irr_ker
      rw [RingHom.mem_ker, MvPolynomial.eval_X] at hv0 hv1
      rcases hv01 with h0 | h1
      · exact h0 hv0
      · exact h1 hv1
  · calc 2 = multiplicityAt F (pointOfLastCoord (1 : GL (Fin 3) k)) := hmult1.symm
      _ ≤ maxMultiplicity F := multiplicityAt_le_maxMultiplicity hF hF0 hP1_mem

private lemma polyOrderAtZero_chartPolyAt_one_eq_two {d : ℕ} {k : Type*} [Field k]
    (hd : 2 ≤ d) {F : MvPolynomial (Fin 3) k} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (hc0 : F.coeff (Finsupp.single 2 d) = 0)
    (hc1 : ∀ j : Fin 2, F.coeff (Finsupp.single 2 (d - 1) + Finsupp.single j.castSucc 1) = 0)
    (h2_ex : ∃ s : Fin 2 →₀ ℕ, s.degree = 2 ∧
      F.coeff (s.mapDomain (Fin.last 2).succAbove + Finsupp.single 2 (d - 2)) ≠ 0) :
    polyOrderAtZero (chartPolyAt (1 : GL (Fin 3) k) F) = 2 := by
  have hf_ne : chartPolyAt (1 : GL (Fin 3) k) F ≠ 0 := by
    intro h0; apply linearSubst_ne_zero (1 : GL (Fin 3) k) hF0
    exact TauCeti.dehomogenize_injOn (Fin.last 2) d (hF.linearSubst _)
      (MvPolynomial.isHomogeneous_zero _ k d) (h0.trans (map_zero _).symm)
  have hF1 : (MvPolynomial.linearSubst (1 : GL (Fin 3) k).val F).IsHomogeneous d :=
    hF.linearSubst _
  have hcoeff_chart : ∀ s : Fin 2 →₀ ℕ, s.degree ≤ d →
      (chartPolyAt (1 : GL (Fin 3) k) F).coeff s =
        F.coeff (s.mapDomain (Fin.last 2).succAbove + Finsupp.single 2 (d - s.degree)) := by
    intro s hs_deg
    let m : Fin 3 →₀ ℕ :=
      s.mapDomain (Fin.last 2).succAbove + Finsupp.single (Fin.last 2) (d - s.degree)
    have hdeg_sum : m.degree = d := by
      rw [Finsupp.degree_eq_sum]
      simp only [m, Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [← Finsupp.degree_eq_sum, Finsupp.degree_mapDomain]
      omega
    have hcomp : Finsupp.equivFunOnFinite.symm (m ∘ (Fin.last 2).succAbove) = s := by
      ext j
      simp [m, Finsupp.mapDomain_apply, Finsupp.single_apply, eq_comm]
    have hdeh := TauCeti.coeff_dehomogenize_of_isHomogeneous hF1 (Fin.last 2) hdeg_sum
    rw [hcomp, ← chartPolyAt_def, Matrix.GeneralLinearGroup.coe_one,
      MvPolynomial.linearSubst_one, AlgHom.id_apply] at hdeh
    exact hdeh
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs_deg, hs_ne⟩ := h2_ex
    have hs_chart : (chartPolyAt (1 : GL (Fin 3) k) F).coeff s ≠ 0 := by
      rwa [hcoeff_chart s (by omega), hs_deg]
    exact (polyOrderAtZero_le_degree_of_coeff_ne_zero hs_chart).trans (le_of_eq hs_deg)
  · by_contra hlt
    obtain ⟨s, hs_ne, hs_deg⟩ := exists_coeff_ne_zero_degree_eq_polyOrderAtZero hf_ne
    have hs_deg_le : s.degree ≤ d := by omega
    have hs_lt : s.degree < 2 := by omega
    rw [hcoeff_chart s hs_deg_le] at hs_ne
    interval_cases hdeg_val : s.degree
    · have hdeg0 : s.degree = 0 := hdeg_val
      have hs0 : s = 0 := Finsupp.ext fun i ↦ by
        have hle_i : s i ≤ s.degree := Finsupp.le_degree (f := s) i
        rw [hdeg0] at hle_i
        exact Nat.eq_zero_of_le_zero hle_i
      rw [hs0] at hs_ne; simp [hc0] at hs_ne
    · have hex : ∃ j : Fin 2, s = Finsupp.single j 1 := by
        have hsum : s 0 + s 1 = 1 := by
          simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using hdeg_val
        by_cases hs0 : s 0 = 1
        · refine ⟨0, Finsupp.ext fun i ↦ ?_⟩; fin_cases i <;> simp [hs0]; omega
        · refine ⟨1, Finsupp.ext fun i ↦ ?_⟩; fin_cases i <;> simp <;> omega
      obtain ⟨j, rfl⟩ := hex
      have hsucc : (Fin.last 2).succAbove j = j.castSucc := by fin_cases j <;> rfl
      have hmap : (Finsupp.single j 1).mapDomain (Fin.last 2).succAbove +
          Finsupp.single 2 (d - 1) =
          Finsupp.single 2 (d - 1) + Finsupp.single j.castSucc 1 := by
        rw [Finsupp.mapDomain_single, hsucc]
        exact add_comm _ _
      rw [hmap] at hs_ne
      exact absurd (hc1 j) hs_ne

/-- **Intended-domain non-vacuity for Theorem 1.1(1) and Section 1.2.2**: when
$\mathrm{char}(k) \notin \{2, 3\}$, the singular sextic plane curve
$F_6(X_0, X_1, X_2) = X_0^2 X_2^4 + X_0^6 + X_1^6 \in k[X_0, X_1, X_2]_6$ has an isolated double
point at $[0:0:1]$ ($\delta = 2$, $s = 0$) and is GIT semistable by `mainThm_part1_semistable`. -/
theorem singularSexticPoly_isGITSemistable {k : Type*} [Field k] [IsAlgClosed k]
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) :
    IsGITSemistable 6 (singularSexticPoly k) := by
  obtain ⟨hF, hF0⟩ := singularSexticPoly_isHomogeneous_and_ne_zero k
  have hprime_imp : ∀ p : Ideal (MvPolynomial (Fin 3) k), p.IsPrime →
      singularIdeal (singularSexticPoly k) ≤ p →
      ¬ irrelevantIdeal ≤ p → MvPolynomial.X (0 : Fin 3) ∈ p ∧ MvPolynomial.X (1 : Fin 3) ∈ p := by
    intro p hp hFp hnot_irr
    have hpd0 : MvPolynomial.pderiv (0 : Fin 3) (singularSexticPoly k) =
        MvPolynomial.C (2 : k) * MvPolynomial.X 0 * MvPolynomial.X 2 ^ 4 +
          MvPolynomial.C (6 : k) * MvPolynomial.X 0 ^ 5 := by
      simp only [singularSexticPoly, map_add, Derivation.leibniz, MvPolynomial.pderiv_X,
        Derivation.leibniz_pow, Pi.single_apply, Fin.reduceEq, reduceIte, map_ofNat]
      ring
    have hpd1 : MvPolynomial.pderiv (1 : Fin 3) (singularSexticPoly k) =
        MvPolynomial.C (6 : k) * MvPolynomial.X 1 ^ 5 := by
      simp only [singularSexticPoly, map_add, Derivation.leibniz, MvPolynomial.pderiv_X,
        Derivation.leibniz_pow, Pi.single_apply, Fin.reduceEq, reduceIte, map_ofNat]
      ring
    have hpd2 : MvPolynomial.pderiv (2 : Fin 3) (singularSexticPoly k) =
        MvPolynomial.C (4 : k) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 ^ 3 := by
      simp only [singularSexticPoly, map_add, Derivation.leibniz, MvPolynomial.pderiv_X,
        Derivation.leibniz_pow, Pi.single_apply, Fin.reduceEq, reduceIte, map_ofNat]
      ring
    have h6 : (6 : k) ≠ 0 := by
      have : (6 : k) = 2 * 3 := by norm_num
      rw [this]; exact mul_ne_zero h2 h3
    have h4 : (4 : k) ≠ 0 := by
      have : (4 : k) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2
    have hX1_mem : MvPolynomial.X (1 : Fin 3) ∈ p := by
      have hm1 : MvPolynomial.pderiv (1 : Fin 3) (singularSexticPoly k) ∈ p :=
        hFp (Ideal.subset_span (Or.inr ⟨1, rfl⟩))
      rw [hpd1] at hm1
      rcases hp.mem_or_mem hm1 with hc | hpow
      · exact absurd ((Ideal.eq_top_of_isUnit_mem _ hc (IsUnit.map _ (Ne.isUnit h6))) ▸
          (le_top : irrelevantIdeal ≤ ⊤)) hnot_irr
      · exact hp.mem_of_pow_mem 5 hpow
    have hX0_or_X2 : MvPolynomial.X (0 : Fin 3) ∈ p ∨ MvPolynomial.X (2 : Fin 3) ∈ p := by
      have hm2 : MvPolynomial.pderiv (2 : Fin 3) (singularSexticPoly k) ∈ p :=
        hFp (Ideal.subset_span (Or.inr ⟨2, rfl⟩))
      rw [hpd2] at hm2
      rcases hp.mem_or_mem hm2 with hleft | hpow2
      · rcases hp.mem_or_mem hleft with hc | hpow0
        · exact absurd ((Ideal.eq_top_of_isUnit_mem _ hc (IsUnit.map _ (Ne.isUnit h4))) ▸
            (le_top : irrelevantIdeal ≤ ⊤)) hnot_irr
        · exact Or.inl (hp.mem_of_pow_mem 2 hpow0)
      · exact Or.inr (hp.mem_of_pow_mem 3 hpow2)
    have hX0_mem : MvPolynomial.X (0 : Fin 3) ∈ p := by
      rcases hX0_or_X2 with h0 | h2p
      · exact h0
      · have hm0 : MvPolynomial.pderiv (0 : Fin 3) (singularSexticPoly k) ∈ p :=
          hFp (Ideal.subset_span (Or.inr ⟨0, rfl⟩))
        rw [hpd0] at hm0
        have hterm1 : MvPolynomial.C (2 : k) * MvPolynomial.X 0 * MvPolynomial.X 2 ^ 4 ∈ p :=
          Ideal.mul_mem_left _ (MvPolynomial.C (2 : k) * MvPolynomial.X 0)
            (Ideal.pow_mem_of_mem _ h2p 4 (by omega))
        have hterm2 : MvPolynomial.C (6 : k) * MvPolynomial.X 0 ^ 5 ∈ p := by
          have hsub := Ideal.sub_mem _ hm0 hterm1
          convert hsub using 1; ring
        rcases hp.mem_or_mem hterm2 with hc | hpow0
        · exact absurd ((Ideal.eq_top_of_isUnit_mem _ hc (IsUnit.map _ (Ne.isUnit h6))) ▸
            (le_top : irrelevantIdeal ≤ ⊤)) hnot_irr
        · exact hp.mem_of_pow_mem 5 hpow0
    exact ⟨hX0_mem, hX1_mem⟩
  have hsub : singularIdeal (singularSexticPoly k) ≤
      Ideal.span {MvPolynomial.X (0 : Fin 3), MvPolynomial.X (1 : Fin 3)} := by
    rw [singularIdeal_def, Ideal.span_le]
    rintro _ (rfl | ⟨i, rfl⟩)
    · refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
      · exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _
          (Ideal.subset_span (Set.mem_insert _ _)) 2 (by omega))
      · exact Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_insert _ _)) 6 (by omega)
      · exact Ideal.pow_mem_of_mem _
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))) 6 (by omega)
    · dsimp only
      fin_cases i
      · have hpd0 : MvPolynomial.pderiv (0 : Fin 3) (singularSexticPoly k) =
            MvPolynomial.C (2 : k) * MvPolynomial.X 0 * MvPolynomial.X 2 ^ 4 +
              MvPolynomial.C (6 : k) * MvPolynomial.X 0 ^ 5 := by
          simp only [singularSexticPoly, map_add, Derivation.leibniz, MvPolynomial.pderiv_X,
            Derivation.leibniz_pow, Pi.single_apply, Fin.reduceEq, reduceIte, map_ofNat]
          ring
        erw [hpd0]
        exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
          (Ideal.subset_span (Set.mem_insert _ _))))
          (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _
            (Ideal.subset_span (Set.mem_insert _ _)) 5 (by omega)))
      · have hpd1 : MvPolynomial.pderiv (1 : Fin 3) (singularSexticPoly k) =
            MvPolynomial.C (6 : k) * MvPolynomial.X 1 ^ 5 := by
          simp only [singularSexticPoly, map_add, Derivation.leibniz, MvPolynomial.pderiv_X,
            Derivation.leibniz_pow, Pi.single_apply, Fin.reduceEq, reduceIte, map_ofNat]
          ring
        erw [hpd1]
        exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))) 5 (by omega))
      · have hpd2 : MvPolynomial.pderiv (2 : Fin 3) (singularSexticPoly k) =
            MvPolynomial.C (4 : k) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 ^ 3 := by
          simp only [singularSexticPoly, map_add, Derivation.leibniz, MvPolynomial.pderiv_X,
            Derivation.leibniz_pow, Pi.single_apply, Fin.reduceEq, reduceIte, map_ofNat]
          ring
        erw [hpd2]
        exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _
          (Ideal.subset_span (Set.mem_insert _ _)) 2 (by omega)))
  have hs_eq : projDim (singularIdeal (singularSexticPoly k)) = 0 :=
    projDim_eq_zero_of_primes_eq_X0_X1 hprime_imp hsub
  have hord_id : polyOrderAtZero (chartPolyAt (1 : GL (Fin 3) k) (singularSexticPoly k)) = 2 := by
    refine polyOrderAtZero_chartPolyAt_one_eq_two (by omega) hF hF0 ?_ ?_ ?_
    · simp [singularSexticPoly, MvPolynomial.X, MvPolynomial.monomial_pow,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial, Finsupp.ext_iff,
        Fin.forall_fin_succ]
    · intro j; fin_cases j <;>
        simp [singularSexticPoly, MvPolynomial.X, MvPolynomial.monomial_pow,
          MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial, Finsupp.ext_iff,
          Fin.forall_fin_succ]
    · refine ⟨Finsupp.single 0 2, by simp, ?_⟩
      have hs0 : (Fin.last 2).succAbove (0 : Fin 2) = 0 := rfl
      simp only [Finsupp.mapDomain_single]
      rw [hs0]
      simp [singularSexticPoly, MvPolynomial.X, MvPolynomial.monomial_pow,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial, Finsupp.ext_iff,
        Fin.forall_fin_succ]
  have hmult_eq : maxMultiplicity (singularSexticPoly k) = 2 :=
    maxMultiplicity_eq_two_of_isolated_double_point (by omega) hF hF0 hprime_imp hord_id
  refine mainThm_part1_semistable (N := 2) (d := 6) (by omega) (by omega) hF hF0 ?_
  rw [hmult_eq, hs_eq]
  omega

/-- The nodal quartic plane curve
$F_4(X_0, X_1, X_2) = X_0 X_1 X_2^2 + X_0^4 + X_1^4 \in k[X_0, X_1, X_2]_4$, which has a unique
ordinary node at $[0:0:1]$ ($\delta = 2$, $s = 0$) whose tangent cone $x_0 x_1 = 0$ consists of two
distinct points $[1:0]$ and $[0:1]$ in $\mathbb{P}^1_k$, so it satisfies every hypothesis of
Theorem 1.1(2), Section 1.2.3, and Theorem 4.2. -/
noncomputable def singularQuarticPoly (k : Type*) [CommRing k] : MvPolynomial (Fin 3) k :=
  MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 +
    MvPolynomial.X 0 ^ 4 + MvPolynomial.X 1 ^ 4

/-- `singularQuarticPoly k` is homogeneous of degree `4` and nonzero over any field. -/
theorem singularQuarticPoly_isHomogeneous_and_ne_zero (k : Type*) [Field k] :
    (singularQuarticPoly k).IsHomogeneous 4 ∧ singularQuarticPoly k ≠ 0 := by
  refine ⟨?_, ?_⟩
  · refine (MvPolynomial.IsHomogeneous.add ?_ ?_).add ?_
    · simpa using ((MvPolynomial.isHomogeneous_X k (0 : Fin 3)).mul
        (MvPolynomial.isHomogeneous_X k (1 : Fin 3))).mul
        ((MvPolynomial.isHomogeneous_X k (2 : Fin 3)).pow 2)
    · simpa using (MvPolynomial.isHomogeneous_X k (0 : Fin 3)).pow 4
    · simpa using (MvPolynomial.isHomogeneous_X k (1 : Fin 3)).pow 4
  · intro h0
    have hc := congrArg (fun P : MvPolynomial (Fin 3) k ↦ P.coeff (Finsupp.single 0 4)) h0
    simp [singularQuarticPoly, MvPolynomial.X, MvPolynomial.monomial_pow,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial,
      AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero,
      Finsupp.add_apply, Finsupp.zero_apply, Finsupp.ext_iff, Fin.forall_fin_succ] at hc

/-- **Intended-domain non-vacuity for Theorem 1.1(2), Section 1.2.3, and Theorem 4.2**: when
$\mathrm{char}(k) \ne 2$, the nodal quartic plane curve
$F_4(X_0, X_1, X_2) = X_0 X_1 X_2^2 + X_0^4 + X_1^4 \in k[X_0, X_1, X_2]_4$ satisfies all
geometric and numerical hypotheses of Theorem 1.1(2) and Theorem 4.2, and is GIT stable. -/
theorem singularQuarticPoly_isGITStable {k : Type*} [Field k] [IsAlgClosed k]
    (h2 : (2 : k) ≠ 0) :
    IsGITStable 4 (singularQuarticPoly k) := by
  obtain ⟨hF, hF0⟩ := singularQuarticPoly_isHomogeneous_and_ne_zero k
  have h4 : (4 : k) ≠ 0 := by
    have : (4 : k) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have hpd0 : MvPolynomial.pderiv (0 : Fin 3) (singularQuarticPoly k) =
      MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 +
        MvPolynomial.C (4 : k) * MvPolynomial.X 0 ^ 3 := by
    simp only [singularQuarticPoly, map_add, Derivation.leibniz, MvPolynomial.pderiv_X,
      Derivation.leibniz_pow, Pi.single_apply, Fin.reduceEq, reduceIte, map_ofNat]
    ring
  have hpd1 : MvPolynomial.pderiv (1 : Fin 3) (singularQuarticPoly k) =
      MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2 +
        MvPolynomial.C (4 : k) * MvPolynomial.X 1 ^ 3 := by
    simp only [singularQuarticPoly, map_add, Derivation.leibniz, MvPolynomial.pderiv_X,
      Derivation.leibniz_pow, Pi.single_apply, Fin.reduceEq, reduceIte, map_ofNat]
    ring
  have hpd2 : MvPolynomial.pderiv (2 : Fin 3) (singularQuarticPoly k) =
      (MvPolynomial.C (2 : k) * MvPolynomial.X 0) * MvPolynomial.X 1 * MvPolynomial.X 2 := by
    simp only [singularQuarticPoly, map_add, Derivation.leibniz, MvPolynomial.pderiv_X,
      Derivation.leibniz_pow, Pi.single_apply, Fin.reduceEq, reduceIte, map_ofNat]
    ring
  have hprime_imp : ∀ p : Ideal (MvPolynomial (Fin 3) k), p.IsPrime →
      singularIdeal (singularQuarticPoly k) ≤ p →
      ¬ irrelevantIdeal ≤ p → MvPolynomial.X (0 : Fin 3) ∈ p ∧ MvPolynomial.X (1 : Fin 3) ∈ p := by
    intro p hp hFp hnot_irr
    have h012 : MvPolynomial.X (0 : Fin 3) ∈ p ∨ MvPolynomial.X (1 : Fin 3) ∈ p ∨
        MvPolynomial.X (2 : Fin 3) ∈ p := by
      have hm2 : MvPolynomial.pderiv (2 : Fin 3) (singularQuarticPoly k) ∈ p :=
        hFp (Ideal.subset_span (Or.inr ⟨2, rfl⟩))
      rw [hpd2] at hm2
      rcases hp.mem_or_mem hm2 with h01 | h2p
      · rcases hp.mem_or_mem h01 with hc0 | h1p
        · rcases hp.mem_or_mem hc0 with hc | h0p
          · exact absurd ((Ideal.eq_top_of_isUnit_mem _ hc (IsUnit.map _ (Ne.isUnit h2))) ▸
              (le_top : irrelevantIdeal ≤ ⊤)) hnot_irr
          · exact Or.inl h0p
        · exact Or.inr (Or.inl h1p)
      · exact Or.inr (Or.inr h2p)
    have hX2_not : MvPolynomial.X (2 : Fin 3) ∉ p := by
      intro h2p
      have hm0 : MvPolynomial.pderiv (0 : Fin 3) (singularQuarticPoly k) ∈ p :=
        hFp (Ideal.subset_span (Or.inr ⟨0, rfl⟩))
      rw [hpd0] at hm0
      have hm1 : MvPolynomial.pderiv (1 : Fin 3) (singularQuarticPoly k) ∈ p :=
        hFp (Ideal.subset_span (Or.inr ⟨1, rfl⟩))
      rw [hpd1] at hm1
      have h0p : MvPolynomial.X (0 : Fin 3) ∈ p := by
        have ht : MvPolynomial.C (4 : k) * MvPolynomial.X 0 ^ 3 ∈ p := by
          have hsub := Ideal.sub_mem _ hm0
            (Ideal.mul_mem_left _ (MvPolynomial.X 1) (Ideal.pow_mem_of_mem _ h2p 2 (by omega)))
          convert hsub using 1; ring
        rcases hp.mem_or_mem ht with hc | hpow
        · exact absurd ((Ideal.eq_top_of_isUnit_mem _ hc (IsUnit.map _ (Ne.isUnit h4))) ▸
            (le_top : irrelevantIdeal ≤ ⊤)) hnot_irr
        · exact hp.mem_of_pow_mem 3 hpow
      have h1p : MvPolynomial.X (1 : Fin 3) ∈ p := by
        have ht : MvPolynomial.C (4 : k) * MvPolynomial.X 1 ^ 3 ∈ p := by
          have hsub := Ideal.sub_mem _ hm1
            (Ideal.mul_mem_left _ (MvPolynomial.X 0) (Ideal.pow_mem_of_mem _ h2p 2 (by omega)))
          convert hsub using 1; ring
        rcases hp.mem_or_mem ht with hc | hpow
        · exact absurd ((Ideal.eq_top_of_isUnit_mem _ hc (IsUnit.map _ (Ne.isUnit h4))) ▸
            (le_top : irrelevantIdeal ≤ ⊤)) hnot_irr
        · exact hp.mem_of_pow_mem 3 hpow
      apply hnot_irr; rw [irrelevantIdeal_def, Ideal.span_le]
      rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption
    rcases h012 with h0p | h1p | h2p
    · refine ⟨h0p, ?_⟩
      have hm0 : MvPolynomial.pderiv (0 : Fin 3) (singularQuarticPoly k) ∈ p :=
        hFp (Ideal.subset_span (Or.inr ⟨0, rfl⟩))
      rw [hpd0] at hm0
      have h12 : MvPolynomial.X (1 : Fin 3) * MvPolynomial.X 2 ^ 2 ∈ p := by
        have hsub := Ideal.sub_mem _ hm0
          (Ideal.mul_mem_left _ (MvPolynomial.C (4 : k)) (Ideal.pow_mem_of_mem _ h0p 3 (by omega)))
        convert hsub using 1; ring
      rcases hp.mem_or_mem h12 with h1p | hpow2
      · exact h1p
      · exact absurd (hp.mem_of_pow_mem 2 hpow2) hX2_not
    · refine ⟨?_, h1p⟩
      have hm1 : MvPolynomial.pderiv (1 : Fin 3) (singularQuarticPoly k) ∈ p :=
        hFp (Ideal.subset_span (Or.inr ⟨1, rfl⟩))
      rw [hpd1] at hm1
      have h02 : MvPolynomial.X (0 : Fin 3) * MvPolynomial.X 2 ^ 2 ∈ p := by
        have hsub := Ideal.sub_mem _ hm1
          (Ideal.mul_mem_left _ (MvPolynomial.C (4 : k)) (Ideal.pow_mem_of_mem _ h1p 3 (by omega)))
        convert hsub using 1; ring
      rcases hp.mem_or_mem h02 with h0p | hpow2
      · exact h0p
      · exact absurd (hp.mem_of_pow_mem 2 hpow2) hX2_not
    · exact absurd h2p hX2_not
  have hsub : singularIdeal (singularQuarticPoly k) ≤
      Ideal.span {MvPolynomial.X (0 : Fin 3), MvPolynomial.X (1 : Fin 3)} := by
    rw [singularIdeal_def, Ideal.span_le]
    rintro _ (rfl | ⟨i, rfl⟩)
    · refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
      · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
          (Ideal.subset_span (Set.mem_insert _ _)))
      · exact Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_insert _ _)) 4 (by omega)
      · exact Ideal.pow_mem_of_mem _
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))) 4 (by omega)
    · dsimp only
      fin_cases i
      · erw [hpd0]
        exact Ideal.add_mem _ (Ideal.mul_mem_right _ _
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
          (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _
            (Ideal.subset_span (Set.mem_insert _ _)) 3 (by omega)))
      · erw [hpd1]
        exact Ideal.add_mem _ (Ideal.mul_mem_right _ _
          (Ideal.subset_span (Set.mem_insert _ _)))
          (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _
            (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))) 3 (by omega)))
      · erw [hpd2]
        exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
          (Ideal.subset_span (Set.mem_insert _ _))))
  have hs_eq : projDim (singularIdeal (singularQuarticPoly k)) = 0 :=
    projDim_eq_zero_of_primes_eq_X0_X1 hprime_imp hsub
  have hord_id : polyOrderAtZero (chartPolyAt (1 : GL (Fin 3) k) (singularQuarticPoly k)) = 2 := by
    refine polyOrderAtZero_chartPolyAt_one_eq_two (by omega) hF hF0 ?_ ?_ ?_
    · simp [singularQuarticPoly, MvPolynomial.X, MvPolynomial.monomial_pow,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.ext_iff, Fin.forall_fin_succ]
    · intro j; fin_cases j <;>
      simp [singularQuarticPoly, MvPolynomial.X, MvPolynomial.monomial_pow,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.ext_iff, Fin.forall_fin_succ]
    · refine ⟨Finsupp.single 0 1 + Finsupp.single 1 1, by simp [Finsupp.degree_eq_sum], ?_⟩
      have hs0 : (Fin.last 2).succAbove (0 : Fin 2) = 0 := rfl
      have hs1 : (Fin.last 2).succAbove (1 : Fin 2) = 1 := rfl
      simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
      rw [hs0, hs1]
      simp [singularQuarticPoly, MvPolynomial.X, MvPolynomial.monomial_pow,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.ext_iff,
        Fin.forall_fin_succ]
  have hmult_eq : maxMultiplicity (singularQuarticPoly k) = 2 :=
    maxMultiplicity_eq_two_of_isolated_double_point (by omega) hF hF0 hprime_imp hord_id
  -- Any point `P` of multiplicity `2` must be `[0:0:1]`, where `¬ IsConeOverHyperplaneHypersurface`
  -- holds because the tangent cone consists of two distinct points in `ℙ¹_k`.
  have hcone_all : ∀ g : GL (Fin 3) k,
      pointOfLastCoord g ∈ (singularQuarticPoly k).projectiveZeroSet k →
      multiplicityAt (singularQuarticPoly k) (pointOfLastCoord g) =
        maxMultiplicity (singularQuarticPoly k) →
      ¬ IsConeOverHyperplaneHypersurface
        (MvPolynomial.rename (finCongr (by omega : 2 = (2 - 1) + 1))
          (initialFormAt g (singularQuarticPoly k))) := by
    intro g hP hmult_g
    have hg_det : g.val.det ≠ 0 := by
      have hmul : g.val * g⁻¹.val = 1 := by
        rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
          Matrix.GeneralLinearGroup.coe_one]
      have hdet := congrArg Matrix.det hmul
      rw [Matrix.det_mul, Matrix.det_one] at hdet
      exact left_ne_zero_of_mul_eq_one hdet
    rw [hmult_eq] at hmult_g
    have hP_eq : pointOfLastCoord g = pointOfLastCoord (1 : GL (Fin 3) k) := by
      by_contra hne
      have hmult_le1 : multiplicityAt (singularQuarticPoly k) (pointOfLastCoord g) ≤ 1 := by
        by_contra hgt; push Not at hgt
        have hmult_g' := hgt
        rw [multiplicityAt_eq_polyOrderAtZero_chartPolyAt hF rfl] at hmult_g'
        obtain ⟨hc0, hc1⟩ :=
          coeff_single_last_eq_zero_of_two_le_polyOrderAtZero (by omega) hF g hmult_g'
        let v : Fin 3 → k := fun i ↦ g.val i 2
        have hv_ne : v ≠ 0 := fun hv0 ↦ hg_det
          (Matrix.det_eq_zero_of_column_eq_zero 2 fun i ↦ congrFun hv0 i)
        have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
          by_contra hboth; push Not at hboth; apply hne
          rw [pointOfLastCoord_def, pointOfLastCoord_def,
            Projectivization.mk_eq_mk_iff k _ _ _ (Function.ne_iff.mpr ⟨2, by simp⟩)]
          have hv2 : v 2 ≠ 0 := fun h2 ↦
            hv_ne (funext fun i ↦ by fin_cases i <;> simp [hboth.1, hboth.2, h2])
          refine ⟨Units.mk0 (v 2) hv2, funext fun i ↦ ?_⟩
          fin_cases i <;> simp [v, hboth.1, hboth.2, Units.smul_def]
        have hF_v : MvPolynomial.eval v (singularQuarticPoly k) = 0 := by
          have h1 : pointOfLastCoord g = Projectivization.mk k v hv_ne := by
            rw [pointOfLastCoord_def]; congr 1
          have hmk := (hF.mem_projectiveZeroSet_mk_iff hv_ne).mp (h1 ▸ hP)
          simpa [MvPolynomial.aeval_eq_eval] using hmk
        have hpd_v : ∀ i : Fin 3,
            MvPolynomial.eval v (MvPolynomial.pderiv i (singularQuarticPoly k)) = 0 := by
          intro i
          have hpd_g : ∀ j : Fin 3,
              MvPolynomial.eval (Pi.single (2 : Fin 3) (1 : k))
                (MvPolynomial.pderiv j (MvPolynomial.linearSubst g.val (singularQuarticPoly k))) =
                0 := by
            intro j
            have hhom_j := (hF.linearSubst g.val).pderiv (i := j)
            rw [MvPolynomial.eval_eq']
            refine Finset.sum_eq_zero fun m hm ↦ ?_
            by_cases hm2 : m = Finsupp.single 2 3
            · rw [hm2, MvPolynomial.coeff_pderiv]; fin_cases j
              · have h0 := hc1 0; simp at h0; simp [h0]
              · have h1 := hc1 1; simp at h1; simp [h1]
              · have hc0' : (MvPolynomial.linearSubst g.val (singularQuarticPoly k)).coeff
                    (Finsupp.single 2 4) = 0 := hc0
                simp [← Finsupp.single_add, hc0']
            · have hm_deg : m.degree = 3 := by
                rw [Finsupp.degree_eq_weight_one]
                exact hhom_j (MvPolynomial.mem_support_iff.mp hm)
              have hex01 : m 0 ≠ 0 ∨ m 1 ≠ 0 := by
                by_contra hboth; push Not at hboth; apply hm2; ext l; fin_cases l
                · simp [hboth.1]
                · simp [hboth.2]
                · have hsum := hm_deg
                  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hsum
                  simp [hboth.1, hboth.2] at hsum
                  simp [hsum]
              rcases hex01 with hm0 | hm1
              · simp [Fin.prod_univ_three, zero_pow hm0]
              · simp [Fin.prod_univ_three, zero_pow hm1]
          have hchain : MvPolynomial.eval v (MvPolynomial.pderiv i (singularQuarticPoly k)) =
              ∑ j : Fin 3, (g⁻¹.val) j i *
                MvPolynomial.eval (Pi.single (2 : Fin 3) (1 : k))
                  (MvPolynomial.pderiv j
                    (MvPolynomial.linearSubst g.val (singularQuarticPoly k))) := by
            have hinvF : singularQuarticPoly k =
                MvPolynomial.linearSubst g⁻¹.val
                  (MvPolynomial.linearSubst g.val (singularQuarticPoly k)) := by
              rw [← AlgHom.comp_apply, ← MvPolynomial.linearSubst_mul]
              have hmul : g.val * g⁻¹.val = 1 := by
                rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
                  Matrix.GeneralLinearGroup.coe_one]
              rw [hmul, MvPolynomial.linearSubst_one, AlgHom.id_apply]
            nth_rw 1 [hinvF]
            rw [MvPolynomial.pderiv_linearSubst, map_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_linearSubst]
            refine congrArg
              (fun w ↦ (g⁻¹.val) j i * MvPolynomial.eval w
                (MvPolynomial.pderiv j (MvPolynomial.linearSubst g.val (singularQuarticPoly k))))
              (funext fun l ↦ ?_)
            simp [v, Matrix.mulVec, dotProduct, ← Matrix.mul_apply,
              Matrix.one_apply, Pi.single_apply]
          rw [hchain]; exact Finset.sum_eq_zero fun j _ ↦ by rw [hpd_g j, mul_zero]
        have hker_le : singularIdeal (singularQuarticPoly k) ≤
            RingHom.ker (MvPolynomial.eval v) := by
          rw [singularIdeal_def, Ideal.span_le]; rintro _ (rfl | ⟨i, rfl⟩)
          · exact hF_v
          · exact hpd_v i
        have hnot_irr_ker : ¬ irrelevantIdeal (N := 2) (k := k) ≤
            RingHom.ker (MvPolynomial.eval v) := by
          intro hle; apply hv_ne; ext l
          have hmem := hle (Ideal.subset_span ⟨l, rfl⟩)
          rw [RingHom.mem_ker, MvPolynomial.eval_X] at hmem; exact hmem
        obtain ⟨hv0, hv1⟩ := hprime_imp _ (RingHom.ker_isPrime _) hker_le hnot_irr_ker
        rw [RingHom.mem_ker, MvPolynomial.eval_X] at hv0 hv1
        rcases hv01 with h0 | h1
        · exact h0 hv0
        · exact h1 hv1
      omega
    -- Since `pointOfLastCoord g = [0:0:1]`, `g.val 0 2 = 0`, `g.val 1 2 = 0`, and
    -- `c := g.val 2 2 ≠ 0`, so `initialFormAt g F_4 = C (c ^ 2) * L_0 * L_1`, whose projective zero
    -- set in `ℙ¹_k` contains two distinct points.
    rw [pointOfLastCoord_def, pointOfLastCoord_def,
      Projectivization.mk_eq_mk_iff k _ _ _ (Function.ne_iff.mpr ⟨2, by simp⟩)] at hP_eq
    obtain ⟨c, hc⟩ := hP_eq
    have hg02 : g.val 0 2 = 0 := by
      have := congrFun hc 0
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this.symm
    have hg12 : g.val 1 2 = 0 := by
      have := congrFun hc 1
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this.symm
    have hg22 : g.val 2 2 = c.val := by
      have := congrFun hc 2
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Units.smul_def] using this.symm
    let L₀ : MvPolynomial (Fin 2) k :=
      MvPolynomial.C (g.val 0 0) * MvPolynomial.X 0 +
        MvPolynomial.C (g.val 0 1) * MvPolynomial.X 1
    let L₁ : MvPolynomial (Fin 2) k :=
      MvPolynomial.C (g.val 1 0) * MvPolynomial.X 0 +
        MvPolynomial.C (g.val 1 1) * MvPolynomial.X 1
    let L₂ : MvPolynomial (Fin 2) k :=
      MvPolynomial.C (g.val 2 0) * MvPolynomial.X 0 +
        MvPolynomial.C (g.val 2 1) * MvPolynomial.X 1
    have hL₀_hom : L₀.IsHomogeneous 1 :=
      (MvPolynomial.isHomogeneous_C_mul_X _ _).add (MvPolynomial.isHomogeneous_C_mul_X _ _)
    have hL₁_hom : L₁.IsHomogeneous 1 :=
      (MvPolynomial.isHomogeneous_C_mul_X _ _).add (MvPolynomial.isHomogeneous_C_mul_X _ _)
    have hL₂_hom : L₂.IsHomogeneous 1 :=
      (MvPolynomial.isHomogeneous_C_mul_X _ _).add (MvPolynomial.isHomogeneous_C_mul_X _ _)
    have hL₀_ne : L₀ ≠ 0 := by
      intro h0
      have hc00 : g.val 0 0 = 0 := by
        have := congrArg (fun P : MvPolynomial (Fin 2) k ↦ P.coeff (Finsupp.single 0 1)) h0
        simpa [L₀, MvPolynomial.X, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial,
          Finsupp.ext_iff] using this
      have hc01 : g.val 0 1 = 0 := by
        have := congrArg (fun P : MvPolynomial (Fin 2) k ↦ P.coeff (Finsupp.single 1 1)) h0
        simpa [L₀, MvPolynomial.X, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial,
          Finsupp.ext_iff] using this
      have hdet0 : g.val.det = 0 := Matrix.det_eq_zero_of_row_eq_zero 0 fun j ↦ by
        fin_cases j <;> assumption
      exact hg_det hdet0
    have hL₁_ne : L₁ ≠ 0 := by
      intro h0
      have hc10 : g.val 1 0 = 0 := by
        have := congrArg (fun P : MvPolynomial (Fin 2) k ↦ P.coeff (Finsupp.single 0 1)) h0
        simpa [L₁, MvPolynomial.X, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial,
          Finsupp.ext_iff] using this
      have hc11 : g.val 1 1 = 0 := by
        have := congrArg (fun P : MvPolynomial (Fin 2) k ↦ P.coeff (Finsupp.single 1 1)) h0
        simpa [L₁, MvPolynomial.X, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial,
          Finsupp.ext_iff] using this
      have hdet0 : g.val.det = 0 := Matrix.det_eq_zero_of_row_eq_zero 1 fun j ↦ by
        fin_cases j <;> assumption
      exact hg_det hdet0
    have hs0 : (Fin.last 2).succAbove (0 : Fin 2) = 0 := rfl
    have hs1 : (Fin.last 2).succAbove (1 : Fin 2) = 1 := rfl
    have hdeh0 : TauCeti.dehomogenize (Fin.last 2)
        (MvPolynomial.linearSubst g.val (MvPolynomial.X (0 : Fin 3))) = L₀ := by
      rw [MvPolynomial.linearSubst_X, Fin.sum_univ_three]
      simp only [map_add, map_mul, MvPolynomial.algHom_C, TauCeti.dehomogenize_X,
        hg02, MvPolynomial.algebraMap_eq]
      have h0 : (0 : Fin 3) = (Fin.last 2).succAbove 0 := rfl
      have h1 : (1 : Fin 3) = (Fin.last 2).succAbove 1 := rfl
      have h2'' : (2 : Fin 3) = Fin.last 2 := rfl
      rw [h0, h1, h2'', Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove,
        Fin.insertNth_apply_same, hs0, hs1]
      simp [L₀]
    have hdeh1 : TauCeti.dehomogenize (Fin.last 2)
        (MvPolynomial.linearSubst g.val (MvPolynomial.X (1 : Fin 3))) = L₁ := by
      rw [MvPolynomial.linearSubst_X, Fin.sum_univ_three]
      simp only [map_add, map_mul, MvPolynomial.algHom_C, TauCeti.dehomogenize_X,
        hg12, MvPolynomial.algebraMap_eq]
      have h0 : (0 : Fin 3) = (Fin.last 2).succAbove 0 := rfl
      have h1 : (1 : Fin 3) = (Fin.last 2).succAbove 1 := rfl
      have h2'' : (2 : Fin 3) = Fin.last 2 := rfl
      rw [h0, h1, h2'', Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove,
        Fin.insertNth_apply_same, hs0, hs1]
      simp [L₁]
    have hdeh2 : TauCeti.dehomogenize (Fin.last 2)
        (MvPolynomial.linearSubst g.val (MvPolynomial.X (2 : Fin 3))) =
        L₂ + MvPolynomial.C c.val := by
      rw [MvPolynomial.linearSubst_X, Fin.sum_univ_three]
      simp only [map_add, map_mul, MvPolynomial.algHom_C, TauCeti.dehomogenize_X,
        hg22, MvPolynomial.algebraMap_eq]
      have h0 : (0 : Fin 3) = (Fin.last 2).succAbove 0 := rfl
      have h1 : (1 : Fin 3) = (Fin.last 2).succAbove 1 := rfl
      have h2'' : (2 : Fin 3) = Fin.last 2 := rfl
      rw [h0, h1, h2'', Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove,
        Fin.insertNth_apply_same, hs0, hs1]
      simp [L₂]
    have hchart_eq : chartPolyAt g (singularQuarticPoly k) =
        MvPolynomial.C (c.val ^ 2) * L₀ * L₁ +
          (L₀ * L₁ * (MvPolynomial.C (2 * c.val) * L₂ + L₂ ^ 2) + L₀ ^ 4 + L₁ ^ 4) := by
      simp only [chartPolyAt_def, singularQuarticPoly, map_add, map_mul, map_pow,
        hdeh0, hdeh1, hdeh2, map_ofNat]
      ring
    have hQ_hom : (MvPolynomial.C (c.val ^ 2) * L₀ * L₁).IsHomogeneous 2 := by
      rw [mul_assoc]
      exact (hL₀_hom.mul hL₁_hom).C_mul (c.val ^ 2)
    have hinit_g : initialFormAt g (singularQuarticPoly k) =
        MvPolynomial.C (c.val ^ 2) * L₀ * L₁ := by
      have hhom3 : (L₀ * L₁ * (MvPolynomial.C (2 * c.val) * L₂)).IsHomogeneous 3 := by
        have h12 : (L₀ * L₁).IsHomogeneous 2 := by simpa using hL₀_hom.mul hL₁_hom
        simpa using h12.mul (hL₂_hom.C_mul (2 * c.val))
      have hhom4a : (L₀ * L₁ * L₂ ^ 2).IsHomogeneous 4 := by
        have h12 : (L₀ * L₁).IsHomogeneous 2 := by simpa using hL₀_hom.mul hL₁_hom
        have h22 : (L₂ ^ 2).IsHomogeneous 2 := by simpa using hL₂_hom.pow 2
        simpa using h12.mul h22
      have hhom4b : (L₀ ^ 4).IsHomogeneous 4 := by simpa using hL₀_hom.pow 4
      have hhom4c : (L₁ ^ 4).IsHomogeneous 4 := by simpa using hL₁_hom.pow 4
      have hweight_eq_deg : ∀ s : Fin 2 →₀ ℕ,
          (Finsupp.weight (1 : Fin 2 → ℕ)) s = s.degree := fun s ↦ by
        simp [Finsupp.weight_apply, Finsupp.degree_eq_sum, Finsupp.sum_fintype, Fin.sum_univ_two]
      ext m
      rw [initialFormAt_def, ← multiplicityAt_eq_polyOrderAtZero_chartPolyAt hF rfl, hmult_g,
        hchart_eq, MvPolynomial.coeff_homogeneousComponent]
      split_ifs with hm_deg
      · have h30 : (L₀ * L₁ * (MvPolynomial.C (2 * c.val) * L₂)).coeff m = 0 := by
          by_contra hne; have := hhom3 hne; rw [hweight_eq_deg] at this; omega
        have h4a0 : (L₀ * L₁ * L₂ ^ 2).coeff m = 0 := by
          by_contra hne; have := hhom4a hne; rw [hweight_eq_deg] at this; omega
        have h4b0 : (L₀ ^ 4).coeff m = 0 := by
          by_contra hne; have := hhom4b hne; rw [hweight_eq_deg] at this; omega
        have h4c0 : (L₁ ^ 4).coeff m = 0 := by
          by_contra hne; have := hhom4c hne; rw [hweight_eq_deg] at this; omega
        have hdist : L₀ * L₁ * (MvPolynomial.C (2 * c.val) * L₂ + L₂ ^ 2) =
            L₀ * L₁ * (MvPolynomial.C (2 * c.val) * L₂) + L₀ * L₁ * L₂ ^ 2 := by ring
        rw [hdist]
        simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h30, h4a0, h4b0, h4c0, add_zero]
      · by_contra hne
        have := hQ_hom (Ne.symm hne)
        rw [hweight_eq_deg] at this; omega
    have hren : MvPolynomial.rename (finCongr (by omega : 2 = (2 - 1) + 1))
        (initialFormAt g (singularQuarticPoly k)) =
        MvPolynomial.C (c.val ^ 2) * L₀ * L₁ := by
      rw [hinit_g]
      ext m
      have heq : (finCongr (by omega : 2 = (2 - 1) + 1)) = Equiv.refl (Fin 2) :=
        Equiv.ext fun i ↦ Fin.ext rfl
      rw [heq, Equiv.coe_refl, MvPolynomial.rename_id, AlgHom.id_apply]
    have hQ_ne : MvPolynomial.C (c.val ^ 2) * L₀ * L₁ ≠ 0 := by
      have hc2 : MvPolynomial.C (c.val ^ 2) ≠ (0 : MvPolynomial (Fin 2) k) :=
        MvPolynomial.C_ne_zero.mpr (pow_ne_zero 2 c.ne_zero)
      exact mul_ne_zero (mul_ne_zero hc2 hL₀_ne) hL₁_ne
    rw [hren, isConeOverHyperplaneHypersurface_fin_two_iff_subsingleton hQ_hom hQ_ne (by omega)]
    intro hsub_zero
    have hv₀_ne : (![g.val 0 1, -g.val 0 0] : Fin 2 → k) ≠ 0 := by
      intro hv0; apply hL₀_ne
      have h0 : g.val 0 1 = 0 := congrFun hv0 0
      have h1 : g.val 0 0 = 0 := neg_eq_zero.mp (congrFun hv0 1)
      simp [L₀, h0, h1]
    have hv₁_ne : (![g.val 1 1, -g.val 1 0] : Fin 2 → k) ≠ 0 := by
      intro hv1; apply hL₁_ne
      have h0 : g.val 1 1 = 0 := congrFun hv1 0
      have h1 : g.val 1 0 = 0 := neg_eq_zero.mp (congrFun hv1 1)
      simp [L₁, h0, h1]
    let q₀ : Projectivization k (Fin 2 → k) := Projectivization.mk k ![g.val 0 1, -g.val 0 0] hv₀_ne
    let q₁ : Projectivization k (Fin 2 → k) := Projectivization.mk k ![g.val 1 1, -g.val 1 0] hv₁_ne
    have hq₀_mem : q₀ ∈ (MvPolynomial.C (c.val ^ 2) * L₀ * L₁).projectiveZeroSet k := by
      rw [hQ_hom.mem_projectiveZeroSet_mk_iff]
      simp only [map_mul, map_add, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        L₀, L₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Algebra.algebraMap_self, RingHom.id_apply]
      ring
    have hq₁_mem : q₁ ∈ (MvPolynomial.C (c.val ^ 2) * L₀ * L₁).projectiveZeroSet k := by
      rw [hQ_hom.mem_projectiveZeroSet_mk_iff]
      simp only [map_mul, map_add, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        L₀, L₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Algebra.algebraMap_self, RingHom.id_apply]
      ring
    have heq_q := hsub_zero hq₀_mem hq₁_mem
    rw [Projectivization.mk_eq_mk_iff] at heq_q
    obtain ⟨u, hu⟩ := heq_q
    have hu0 : u.val * g.val 1 1 = g.val 0 1 := by
      have := congrFun hu 0
      simpa [q₀, q₁, Units.smul_def] using this
    have hu1 : u.val * g.val 1 0 = g.val 0 0 := by
      have := congrFun hu 1
      simp only [Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Units.smul_def, smul_eq_mul, mul_neg, neg_inj] at this
      exact this
    have hdet0 : g.val.det = 0 := by
      rw [Matrix.det_fin_three]
      simp only [hg02, hg12]
      rw [← hu0, ← hu1]
      ring
    exact hg_det hdet0
  refine mainThm_part2_stable (N := 2) (d := 4) (by omega) (by omega) hF hF0 hcone_all ?_
  rw [hmult_eq, hs_eq]
  omega

end SingularExamples

end Papers.arxiv_2312_09774
