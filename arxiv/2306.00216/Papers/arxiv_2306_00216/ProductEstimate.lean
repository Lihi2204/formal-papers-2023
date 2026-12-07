module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Jordan Kenne, "A new estimate of
   the transfinite diameter of Bernstein sets", arXiv:2306.00216,
   https://arxiv.org/abs/2306.00216v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00216.TransfiniteDiameter
public import Papers.arxiv_2306_00216.MarkovProductBound

import Mathlib.Tactic

/-!
# Product-Set Transfinite Diameter Estimate (Theorem 2)

This module formalizes Theorem 2 of Dimitri Jordan Kenne,
*A new estimate of the transfinite diameter of Bernstein sets* (`arXiv:2306.00216`), following
`main.tex` lines 302–304 ("The proof is the same as that of Theorem 1 but here we use Lemma 3.2 to
replace Lemma 3.1"):

- **`IsBernsteinSet.nthTransfiniteDiameter_pi_ge`**: for every Bernstein set
  $K = K_0 \times \dots \times K_{n-1} \subset \mathbb{C}^n$ ($n \ge 1$) of parameter $M > 0$ and
  every $d \ge 1$, applying Lemma 3.2 (`IsMarkovSet.supNormOn_multiPDeriv_pi_le`) to a Leja
  sequence yields $\delta_d(K) \ge \frac{1}{M}$.
- **Theorem 2 (`IsBernsteinSet.transfiniteDiameter_pi_ge`, `\eqref{equ7}`)**:
  $\delta(K) \ge \frac{1}{M}$.

## Main declarations

- `Papers.arxiv_2306_00216.IsBernsteinSet.nthTransfiniteDiameter_pi_ge`.
- `Papers.arxiv_2306_00216.IsBernsteinSet.transfiniteDiameter_pi_ge` (**Theorem 2**).

## Source correspondence

- `main.tex` (`\label{sec1}`, lines 124–130 and
  302–304).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_00216

open PaperLib MvPolynomial

section Theorem2

private lemma sSup_image_div_const {α : Type*} (S : Set α) (f : α → ℝ) {c : ℝ}
    (hc : 0 < c) (hne : S.Nonempty) (hbdd : BddAbove (f '' S)) :
    sSup ((fun x ↦ f x / c) '' S) = sSup (f '' S) / c := by
  apply le_antisymm
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact div_le_div_of_nonneg_right (le_csSup hbdd ⟨x, hx, rfl⟩) (le_of_lt hc)
  · rw [div_le_iff₀ hc]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hbdd_div : BddAbove ((fun x ↦ f x / c) '' S) := by
      rcases hbdd with ⟨B, hB⟩
      refine ⟨B / c, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact div_le_div_of_nonneg_right (hB ⟨y, hy, rfl⟩) (le_of_lt hc)
    exact (div_le_iff₀ hc).1 (le_csSup hbdd_div ⟨x, hx, rfl⟩)

/-- Lower bound on the $d$-th order transfinite diameter of a product Bernstein set
$K = K_0 \times \dots \times K_{n-1} \subset \mathbb{C}^n$ ($n \ge 1$) of parameter $M > 0$:
$\delta_d(K) \ge \frac{1}{M}$ for every $d \ge 1$ (Proof of Theorem 2 in `arXiv:2306.00216`). -/
theorem IsBernsteinSet.nthTransfiniteDiameter_pi_ge {n : ℕ} (hn : 1 ≤ n)
    {K : Fin n → Set ℂ} {M : ℝ} (hK : IsBernsteinSet (Set.univ.pi K) M)
    {d : ℕ} (hd : 1 ≤ d) :
    1 / M ≤ nthTransfiniteDiameter hn (Set.univ.pi K) d := by
  have hK_orig := hK
  rcases hK with ⟨hK_comp, hK_ne, hM, _, hmarkov⟩
  have hK_markov : IsMarkovSet (Set.univ.pi K) M 1 := ⟨hK_comp, hK_ne, hM, zero_lt_one, hmarkov⟩
  obtain ⟨ξ, _, hξ⟩ := exists_lejaSequence hn hK_comp hK_ne hK_ne.some_mem
  have hvdm_prefix :
      ∀ N : ℕ, 1 ≤ N →
        ∏ i ∈ Finset.Ico 1 N, (1 / M ^ Fin.multiDegree (gradedLexIndex hn i)) ≤
          ‖vdmDet hn (fun j : Fin N ↦ ξ j)‖ := by
    intro N hN
    induction N with
    | zero => omega
    | succ N ih =>
      by_cases hN0 : N = 0
      · subst hN0; simp
      · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
        let η : Fin N → Fin n → ℂ := fun j ↦ ξ j
        have hdet_ne := hK_orig.lejaSequence_vdmDet_ne_zero hn hξ N
        have hP : IsLeadingMonomialPoly hn N (vdmColPoly hn η) :=
          isLeadingMonomialPoly_vdmColPoly hn hdet_ne
        have hlem3 := hK_markov.supNormOn_multiPDeriv_pi_le hn N hP
        rw [multiPDeriv_eq_multiFactorial_of_isLeadingMonomialPoly hP,
          supNormOn_C hK_comp hK_ne, Complex.norm_natCast, Real.rpow_one] at hlem3
        have hleja_N := hξ.2 N hN1
        have hnorm_pos : 0 < ‖vdmDet hn η‖ := norm_pos_iff.2 hdet_ne
        have hsup_eq :
            supNormOn (Set.univ.pi K) (vdmColPoly hn η) =
              ‖vdmDet hn (fun j : Fin (N + 1) ↦ ξ j)‖ / ‖vdmDet hn η‖ := by
          rw [supNormOn_def]
          have hfn :
              ((fun z : Fin n → ℂ ↦ ‖eval z (vdmColPoly hn η)‖) '' Set.univ.pi K) =
                ((fun z : Fin n → ℂ ↦ ‖vdmDet hn (Fin.snoc η z)‖ / ‖vdmDet hn η‖) ''
                  Set.univ.pi K) := by
            ext y
            simp only [Set.mem_image, eval_vdmColPoly, norm_div]
          rw [hfn, sSup_image_div_const (Set.univ.pi K) _ hnorm_pos hK_ne
            (hK_comp.image (continuous_norm_vdmDet_snoc hn η)).bddAbove, ← hleja_N]
        have hmfac_pos : (0 : ℝ) < (Fin.multiFactorial (gradedLexIndex hn N) : ℝ) :=
          Nat.cast_pos.2 (Fin.multiFactorial_pos _)
        have hstep_bound :
            1 / M ^ Fin.multiDegree (gradedLexIndex hn N) ≤
              supNormOn (Set.univ.pi K) (vdmColPoly hn η) := by
          rw [div_le_iff₀ (pow_pos hM _)]
          refine le_of_mul_le_mul_left ?_ hmfac_pos
          calc
            (Fin.multiFactorial (gradedLexIndex hn N) : ℝ) * 1 =
                (Fin.multiFactorial (gradedLexIndex hn N) : ℝ) := mul_one _
            _ ≤ M ^ Fin.multiDegree (gradedLexIndex hn N) *
                  (Fin.multiFactorial (gradedLexIndex hn N) : ℝ) *
                  supNormOn (Set.univ.pi K) (vdmColPoly hn η) := hlem3
            _ = (Fin.multiFactorial (gradedLexIndex hn N) : ℝ) *
                  (supNormOn (Set.univ.pi K) (vdmColPoly hn η) *
                    M ^ Fin.multiDegree (gradedLexIndex hn N)) := by ring
        have hdet_eq :
            ‖vdmDet hn (fun j : Fin (N + 1) ↦ ξ j)‖ =
              supNormOn (Set.univ.pi K) (vdmColPoly hn η) * ‖vdmDet hn η‖ := by
          rw [hsup_eq, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hdet_ne)]
        rw [Finset.prod_Ico_succ_top hN1, mul_comm, hdet_eq]
        exact mul_le_mul hstep_bound (ih hN1)
          (Finset.prod_nonneg fun _ _ ↦ by positivity)
          (supNormOn_nonneg hK_comp hK_ne _)
  have hhd_pos : 1 ≤ polySpaceDim n d :=
    Nat.succ_le_of_lt (Nat.choose_pos (Nat.le_add_right n d))
  have hld_pos : 0 < vandermondeTotalDeg n d := vandermondeTotalDeg_pos hn hd
  have hld_rpos : (0 : ℝ) < (vandermondeTotalDeg n d : ℝ) := Nat.cast_pos.2 hld_pos
  have hprod_eq :
      ∏ i ∈ Finset.Ico 1 (polySpaceDim n d),
          (1 / M ^ Fin.multiDegree (gradedLexIndex hn i)) =
        (1 / M) ^ vandermondeTotalDeg n d := by
    simp only [one_div, ← inv_pow, Finset.prod_pow_eq_pow_sum]
    congr 1
    have hsum0 :
        ∑ i ∈ Finset.range (polySpaceDim n d), Fin.multiDegree (gradedLexIndex hn i) =
          Fin.multiDegree (gradedLexIndex hn 0) +
            ∑ i ∈ Finset.Ico 1 (polySpaceDim n d), Fin.multiDegree (gradedLexIndex hn i) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hhd_pos]
    rw [sum_multiDegree_gradedLexIndex_eq hn d, gradedLexIndex_zero,
      Fin.multiDegree_zero, zero_add] at hsum0
    exact hsum0.symm
  have hV_ge :
      (1 / M) ^ vandermondeTotalDeg n d ≤
        vandermondeSup hn (Set.univ.pi K) (polySpaceDim n d) := by
    rw [← hprod_eq]
    exact le_trans (hvdm_prefix (polySpaceDim n d) hhd_pos)
      (norm_vdmDet_le_vandermondeSup hn hK_comp fun j ↦ hξ.1 j)
  rw [nthTransfiniteDiameter_def]
  calc
    1 / M =
        ((1 / M) ^ vandermondeTotalDeg n d) ^
          ((1 : ℝ) / (vandermondeTotalDeg n d : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          mul_one_div_cancel (ne_of_gt hld_rpos), Real.rpow_one]
    _ ≤ (vandermondeSup hn (Set.univ.pi K) (polySpaceDim n d)) ^
          ((1 : ℝ) / (vandermondeTotalDeg n d : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hV_ge (one_div_nonneg.2 (le_of_lt hld_rpos))

/-- **Theorem 2 (`\label{thm2}`, `\eqref{equ7}`)** of `arXiv:2306.00216`: if
$K = K_0 \times \dots \times K_{n-1} \subset \mathbb{C}^n$ ($n \ge 1$) is a Bernstein set of
parameter $M > 0$, then its transfinite diameter satisfies
$$\delta(K) \ge \frac{1}{M}.$$ -/
theorem IsBernsteinSet.transfiniteDiameter_pi_ge {n : ℕ} (hn : 1 ≤ n)
    {K : Fin n → Set ℂ} {M : ℝ} (hK : IsBernsteinSet (Set.univ.pi K) M) :
    1 / M ≤ transfiniteDiameter hn (Set.univ.pi K) := by
  rw [transfiniteDiameter_def]
  refine Filter.le_limsup_of_frequently_le ?_
    (isBoundedUnder_nthTransfiniteDiameter hn hK.1 hK.2.1)
  exact (Filter.eventually_atTop.2 ⟨1, fun _ hd ↦ hK.nthTransfiniteDiameter_pi_ge hn hd⟩).frequently

end Theorem2

end Papers.arxiv_2306_00216
