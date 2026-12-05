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

public import Papers.arxiv_2306_02085.HilbertAsymptotics
public import Papers.arxiv_2306_02085.InitialIdeal
public import TauCeti.RingTheory.MvPolynomial.Groebner.Basic

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Gröbner Basis and Hilbert Dimension/Degree of the Resultant Ideal

This module completes the main theorem (`Theorem 4`, `\label{thm:minors}`) and the Hilbert
dimension and degree computation (`Corollary 2`, `\label{cor:degdimdn}`) of Conner, Michałek,
Schindler, and Szendrői (`arXiv:2306.02085`).

## Main declarations

- `Papers.«arxiv-2306.02085».hasHilbertDimDeg_resultantIdeal`: asymptotic projective Hilbert
  dimension $nd$ and degree $nd$ of `resultantIdeal K n d` (`Corollary 2`, `\label{cor:degdimdn}`).
- `Papers.«arxiv-2306.02085».isGroebnerBasis_reducedMinorSet`: the reduced minor walk determinants
  form a Gröbner basis of `resultantIdeal K n d` under `cascadingMonomialOrder n d`
  (`Theorem 4`, `\label{thm:minors}`).
- `Papers.«arxiv-2306.02085».isGroebnerBasis_maximalMinorSet`: all maximal minors of $M_k$
  ($1 \le k \le d$) form a Gröbner basis of `resultantIdeal K n d`.
- `Papers.«arxiv-2306.02085».span_maximalMinorSet_eq_resultantIdeal`: the maximal minors of
  $M_k$ ($1 \le k \le d$) generate `resultantIdeal K n d`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.02085`, Section 2,
line 132, and Section 3, lines 170–172 and 367–371):
- Dimension and degree of $X_{d,n}$ (`Corollary 2`, `\label{cor:degdimdn}`, line 132):
  `hasHilbertDimDeg_resultantIdeal`.
- Main theorem (`Theorem 4`, `\label{thm:minors}`, lines 170–172 and 367–371):
  `isGroebnerBasis_reducedMinorSet`, `isGroebnerBasis_maximalMinorSet`,
  `span_maximalMinorSet_eq_resultantIdeal`.

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_02085

open MvPolynomial Filter Topology
open scoped MonomialOrder

section MainResults

private lemma tendsto_choose_sub_add_mul_factorial_div_pow
    {k : ℕ} (_hk : 1 ≤ k) (c : ℕ) :
    Tendsto (fun m : ℕ ↦
        (Nat.choose (m - c + k) k : ℝ) * (k.factorial : ℝ) / (m : ℝ) ^ k)
      atTop (𝓝 1) := by
  have hprod_eq : ∀ᶠ m : ℕ in atTop,
      (Nat.choose (m - c + k) k : ℝ) * (k.factorial : ℝ) / (m : ℝ) ^ k =
        ∏ i ∈ Finset.range k, ((m - c + k - i : ℝ) / (m : ℝ)) := by
    filter_upwards [eventually_ge_atTop (c + 1)] with m hm
    have hm_pos : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hdesc : Nat.choose (m - c + k) k * k.factorial = (m - c + k).descFactorial k := by
      rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    have hcast : ((Nat.choose (m - c + k) k * k.factorial : ℕ) : ℝ) =
        ∏ i ∈ Finset.range k, ((m - c + k - i : ℕ) : ℝ) := by
      rw [hdesc, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    have hpow : (m : ℝ) ^ k = ∏ _i ∈ Finset.range k, (m : ℝ) := by
      simp [Finset.prod_const, Finset.card_range]
    rw [← Nat.cast_mul, hcast, hpow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi_lt : i < k := Finset.mem_range.1 hi
    have hsub : i ≤ m - c + k := by omega
    rw [Nat.cast_sub hsub, Nat.cast_add, Nat.cast_sub (by omega : c ≤ m)]
  rw [tendsto_congr' hprod_eq]
  have hfin_tendsto : ∀ (S : Finset ℕ),
      Tendsto (fun m : ℕ ↦ ∏ i ∈ S, ((m - c + k - i : ℝ) / (m : ℝ)))
        atTop (𝓝 (∏ _i ∈ S, (1 : ℝ))) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact tendsto_const_nhds
    | @insert a S ha ih =>
      simp only [Finset.prod_insert ha]
      have hterm : Tendsto (fun m : ℕ ↦ ((m - c + k - a : ℝ) / (m : ℝ))) atTop (𝓝 1) := by
        have hlim : Tendsto (fun m : ℕ ↦ 1 + ((k : ℝ) - (c : ℝ) - (a : ℝ)) * ((m : ℝ))⁻¹)
            atTop (𝓝 (1 + ((k : ℝ) - (c : ℝ) - (a : ℝ)) * 0)) :=
          tendsto_const_nhds.add
            (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
        rw [mul_zero, add_zero] at hlim
        refine hlim.congr' ?_
        filter_upwards [eventually_ge_atTop (c + 1)] with m hm
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        field_simp [hm0]
        ring
      exact hterm.mul ih
  have h1 : (∏ _i ∈ Finset.range k, (1 : ℝ)) = 1 := by simp
  rw [← h1]
  exact hfin_tendsto (Finset.range k)

/-- **Dimension and degree of $X_{d,n}$ (`Corollary 2`, `\label{cor:degdimdn}`)**: for any field `K`
and integers `2 ≤ n` and `1 ≤ d`, the projective variety $X_{d,n} = V(I_{d,n})$ has projective
Hilbert dimension $n d$ and degree $n d$. -/
theorem hasHilbertDimDeg_resultantIdeal
    (K : Type*) [Field K] {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    MvPolynomial.HasHilbertDimDeg (resultantIdeal K n d) (n * d) (n * d) := by
  classical
  have hnd : 1 ≤ n * d := Nat.mul_pos (by omega) hd
  rw [MvPolynomial.hasHilbertDimDeg_def]
  refine ⟨by omega, ?_⟩
  obtain ⟨e_shift, hlow⟩ := hilbertFunction_resultantIdeal_ge_amplified K hn hd
  let L : ℕ → ℝ := fun m ↦
    ((d : ℝ) * (n : ℝ)) *
      ((Nat.choose (m - (e_shift + 1) + n * d) (n * d) : ℝ) * ((n * d).factorial : ℝ) /
        (m : ℝ) ^ (n * d))
  let U : ℕ → ℝ := fun m ↦
    ((n : ℝ) * (d : ℝ)) *
      ((Nat.choose (m - 0 + n * d) (n * d) : ℝ) * ((n * d).factorial : ℝ) /
        (m : ℝ) ^ (n * d))
  have hL_tendsto : Tendsto L atTop (𝓝 ((n * d : ℕ) : ℝ)) := by
    have h1 := (tendsto_choose_sub_add_mul_factorial_div_pow hnd (e_shift + 1)).const_mul
      ((d : ℝ) * (n : ℝ))
    simpa [L, Nat.cast_mul, mul_comm] using h1
  have hU_tendsto : Tendsto U atTop (𝓝 ((n * d : ℕ) : ℝ)) := by
    have h1 := (tendsto_choose_sub_add_mul_factorial_div_pow hnd 0).const_mul
      ((n : ℝ) * (d : ℝ))
    simpa [U, Nat.cast_mul] using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL_tendsto hU_tendsto ?_ ?_
  · filter_upwards [eventually_ge_atTop (e_shift + 1)] with m hm
    have hnat := hlow m hm
    have hcast : (d : ℝ) * (Nat.choose (m - (e_shift + 1) + n * d) (n * d) : ℝ) * (n : ℝ) ≤
        (MvPolynomial.hilbertFunction (resultantIdeal K n d) m : ℝ) := by
      have hnat' : d * (n * Nat.choose (m - (e_shift + 1) + n * d) (n * d)) ≤
          MvPolynomial.hilbertFunction (resultantIdeal K n d) m := by
        have hsub : m - e_shift - 1 = m - (e_shift + 1) := by omega
        rw [← hsub]
        exact le_trans (Nat.mul_le_mul_left d (Nat.le_add_left _ _)) hnat
      have hreal : ((d * (n * Nat.choose (m - (e_shift + 1) + n * d) (n * d)) : ℕ) : ℝ) ≤
          (MvPolynomial.hilbertFunction (resultantIdeal K n d) m : ℝ) := Nat.cast_le.2 hnat'
      push_cast at hreal
      linarith
    have hfac_nonneg : 0 ≤ (((n * d).factorial : ℝ) / (m : ℝ) ^ (n * d)) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hcast hfac_nonneg
    simp only [← mul_div_assoc] at hmul
    have hL_eq : L m =
        (d : ℝ) * (Nat.choose (m - (e_shift + 1) + n * d) (n * d) : ℝ) * (n : ℝ) *
          ((n * d).factorial : ℝ) / (m : ℝ) ^ (n * d) := by
      dsimp only [L]
      ring
    linarith
  · filter_upwards [eventually_ge_atTop 1] with m _hm
    have hup_nat : MvPolynomial.hilbertFunction (resultantIdeal K n d) m ≤
        (n * d) * Nat.choose (m - 0 + n * d) (n * d) := by
      have h1 := finrank_gradedQuotient_le_standard_monomials K (resultantIdeal K n d)
        (isHomogeneous_resultantIdeal K n d) (resultantIdeal K n d : Set (CoeffRing K n d))
        Set.Subset.rfl (fun f hf hf0 ↦ ⟨f, hf, hf0, le_rfl⟩) m
      have hsub : ((Finset.univ : Finset (CoeffVar n d)).finsuppAntidiag m).filter
            (fun e ↦ ∀ g ∈ (resultantIdeal K n d : Set (CoeffRing K n d)), g ≠ 0 →
              ¬ (cascadingMonomialOrder n d).degree g ≤ e) ⊆
          ((Finset.univ : Finset (CoeffVar n d)).finsuppAntidiag m).filter
            (fun e ↦ ∀ g ∈ reducedMinorSet K n d, g ≠ 0 →
              ¬ (cascadingMonomialOrder n d).degree g ≤ e) := by
        intro e he
        rw [Finset.mem_filter] at he ⊢
        refine ⟨he.1, fun g hgG hg0 ↦ he.2 g ?_ hg0⟩
        rcases hgG with ⟨k, hk1, _, w, hw, rfl⟩
        exact maximalMinorPoly_mem_resultantIdeal K (by omega) hd hk1 _
      exact le_trans h1 (le_trans (Finset.card_le_card hsub)
        (by simpa using card_nondiv_reducedMinorSet_le K (by omega : 1 ≤ n) hd m))
    have hcast : (MvPolynomial.hilbertFunction (resultantIdeal K n d) m : ℝ) ≤
        ((n : ℝ) * (d : ℝ)) * (Nat.choose (m - 0 + n * d) (n * d) : ℝ) := by
      have hreal : (MvPolynomial.hilbertFunction (resultantIdeal K n d) m : ℝ) ≤
          (((n * d) * Nat.choose (m - 0 + n * d) (n * d) : ℕ) : ℝ) := Nat.cast_le.2 hup_nat
      push_cast at hreal
      exact hreal
    have hfac_nonneg : 0 ≤ (((n * d).factorial : ℝ) / (m : ℝ) ^ (n * d)) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hcast hfac_nonneg
    simp only [← mul_div_assoc] at hmul
    have hU_eq : U m =
        (n : ℝ) * (d : ℝ) * (Nat.choose (m - 0 + n * d) (n * d) : ℝ) *
          ((n * d).factorial : ℝ) / (m : ℝ) ^ (n * d) := by
      dsimp only [U]
      ring
    linarith

/-- **Main Gröbner basis theorem (`Theorem 4`, `\label{thm:minors}`)**: for any field `K` and
integers `2 ≤ n` and `1 ≤ d`, the reduced minor walk determinants `reducedMinorSet K n d` form a
Gröbner basis of the resultant ideal `resultantIdeal K n d` with respect to
`cascadingMonomialOrder n d`. -/
theorem isGroebnerBasis_reducedMinorSet
    (K : Type*) [Field K] {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    (cascadingMonomialOrder n d).IsGroebnerBasis (reducedMinorSet K n d)
      (resultantIdeal K n d) := by
  classical
  let ord := cascadingMonomialOrder n d
  have hsub_ideal : reducedMinorSet K n d ⊆ resultantIdeal K n d := by
    rintro g ⟨k, hk1, _, w, hw, rfl⟩
    exact maximalMinorPoly_mem_resultantIdeal K (by omega) hd hk1 _
  refine MonomialOrder.IsGroebnerBasis.mk hsub_ideal ?_
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨f, hfI, rfl⟩
    by_cases hf0 : f = 0
    · subst hf0
      simp
    · by_contra hnot_mem
      let e₀ := ord.degree f
      have he₀_not : MvPolynomial.monomial e₀ (1 : K) ∉
          ⨅ (s : Fin n) (t : Fin d), hittingIdeal K n d s t := by
        rw [← leadingTerm_reducedMinorSet_eq_iInf K (by omega : 1 ≤ n) hd]
        intro hmon
        apply hnot_mem
        have hlt_eq : ord.leadingTerm f =
            MvPolynomial.C (ord.leadingCoeff f) * MvPolynomial.monomial e₀ (1 : K) := by
          simp [MonomialOrder.leadingTerm, e₀, MvPolynomial.C_mul_monomial]
        rw [hlt_eq]
        exact Ideal.mul_mem_left _ _ hmon
      have hnd : 1 ≤ n * d := Nat.mul_pos (by omega) hd
      have hlim_eq :
          Tendsto (fun t ↦ (MvPolynomial.hilbertFunction (resultantIdeal K n d) t : ℝ) *
              ((n * d).factorial : ℝ) / (t : ℝ) ^ (n * d))
            atTop (𝓝 ((n * d : ℕ) : ℝ)) := by
        have hhd := hasHilbertDimDeg_resultantIdeal K hn hd
        rw [MvPolynomial.hasHilbertDimDeg_def] at hhd
        exact hhd.2
      let U_strict : ℕ → ℝ := fun m ↦
        (((n * d) * Nat.choose (m - 0 + n * d) (n * d) -
          Nat.choose (m - e₀.degree + n * d) (n * d) : ℕ) : ℝ) *
          ((n * d).factorial : ℝ) / (m : ℝ) ^ (n * d)
      have hU_tendsto : Tendsto U_strict atTop (𝓝 (((n * d : ℕ) : ℝ) - 1)) := by
        have h1 := (tendsto_choose_sub_add_mul_factorial_div_pow hnd 0).const_mul ((n * d : ℕ) : ℝ)
        have h2 := tendsto_choose_sub_add_mul_factorial_div_pow hnd e₀.degree
        have hsub := h1.sub h2
        rw [mul_one] at hsub
        refine hsub.congr' ?_
        filter_upwards [eventually_ge_atTop (e₀.degree + 1)] with m hm
        have hle_choose : Nat.choose (m - e₀.degree + n * d) (n * d) ≤
            (n * d) * Nat.choose (m - 0 + n * d) (n * d) := by
          have h1' : Nat.choose (m - e₀.degree + n * d) (n * d) ≤
              Nat.choose (m - 0 + n * d) (n * d) := Nat.choose_le_choose _ (by omega)
          exact le_trans h1' (Nat.le_mul_of_pos_left _ hnd)
        dsimp only [U_strict]
        rw [Nat.cast_sub hle_choose]
        push_cast
        ring
      have hle_ev : ∀ᶠ m : ℕ in atTop,
          (MvPolynomial.hilbertFunction (resultantIdeal K n d) m : ℝ) *
            ((n * d).factorial : ℝ) / (m : ℝ) ^ (n * d) ≤ U_strict m := by
        filter_upwards [eventually_ge_atTop (e₀.degree + 1)] with m hm
        have hup1 := finrank_gradedQuotient_le_standard_monomials K (resultantIdeal K n d)
          (isHomogeneous_resultantIdeal K n d) (resultantIdeal K n d : Set (CoeffRing K n d))
          Set.Subset.rfl (fun g hg hg0 ↦ ⟨g, hg, hg0, le_rfl⟩) m
        have hsub : ((Finset.univ : Finset (CoeffVar n d)).finsuppAntidiag m).filter
              (fun e ↦ ∀ g ∈ (resultantIdeal K n d : Set (CoeffRing K n d)), g ≠ 0 →
                ¬ ord.degree g ≤ e) ⊆
            ((Finset.univ : Finset (CoeffVar n d)).finsuppAntidiag m).filter
              (fun e ↦ (∀ g ∈ reducedMinorSet K n d, g ≠ 0 → ¬ ord.degree g ≤ e) ∧ ¬ e₀ ≤ e) := by
          intro e he
          rw [Finset.mem_filter] at he ⊢
          refine ⟨he.1, ⟨fun g hgG hg0 ↦ he.2 g (hsub_ideal hgG) hg0, ?_⟩⟩
          exact he.2 f hfI hf0
        have hup2 := le_trans hup1 (le_trans (Finset.card_le_card hsub)
          (card_nondiv_strict_super_le K (by omega : 1 ≤ n) hd he₀_not (by omega)))
        have hcast : (MvPolynomial.hilbertFunction (resultantIdeal K n d) m : ℝ) ≤
            (((n * d) * Nat.choose (m + n * d) (n * d) -
              Nat.choose (m - e₀.degree + n * d) (n * d) : ℕ) : ℝ) := Nat.cast_le.2 hup2
        have hfac_nonneg : 0 ≤ (((n * d).factorial : ℝ) / (m : ℝ) ^ (n * d)) := by positivity
        have hmul := mul_le_mul_of_nonneg_right hcast hfac_nonneg
        dsimp only [U_strict]
        simpa [mul_div_assoc] using hmul
      have hlim_le : ((n * d : ℕ) : ℝ) ≤ ((n * d : ℕ) : ℝ) - 1 :=
        le_of_tendsto_of_tendsto hlim_eq hU_tendsto hle_ev
      linarith
  · exact Ideal.span_mono (Set.image_mono hsub_ideal)

/-- **All maximal minors form a Gröbner basis (`Theorem 4`, `\label{thm:minors}`)**: for any field
`K` and integers `2 ≤ n` and `1 ≤ d`, the set `maximalMinorSet K n d` of all `(d + k) × (d + k)`
minors of `M_k` (`1 ≤ k ≤ d`) is a Gröbner basis of `resultantIdeal K n d` under
`cascadingMonomialOrder n d`. -/
theorem isGroebnerBasis_maximalMinorSet
    (K : Type*) [Field K] {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    (cascadingMonomialOrder n d).IsGroebnerBasis (maximalMinorSet K n d)
      (resultantIdeal K n d) := by
  have hred := isGroebnerBasis_reducedMinorSet K hn hd
  refine MonomialOrder.IsGroebnerBasis.mk ?_ ?_
  · rintro f ⟨k, hk1, _, row, rfl⟩
    exact maximalMinorPoly_mem_resultantIdeal K (by omega) hd hk1 row
  · apply le_antisymm
    · rw [hred.span_leadingTerm_image]
      exact Ideal.span_mono (Set.image_mono (reducedMinorSet_subset_maximalMinorSet K n d))
    · exact Ideal.span_mono (Set.image_mono (fun f hf ↦ by
        rcases hf with ⟨k, hk1, _, row, rfl⟩
        exact maximalMinorPoly_mem_resultantIdeal K (by omega) hd hk1 row))

/-- **Ideal generation (`Theorem 4`, `\label{thm:minors}`)**: for any field `K` and integers
`2 ≤ n` and `1 ≤ d`, the resultant ideal `I_{d,n}` is generated by the `(d + k) × (d + k)`
maximal minors of the cascading matrices `M_k` (`1 ≤ k ≤ d`). -/
theorem span_maximalMinorSet_eq_resultantIdeal
    (K : Type*) [Field K] {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    maximalMinorIdeal K n d = resultantIdeal K n d :=
  (isGroebnerBasis_maximalMinorSet K hn hd).ideal_eq_span.symm

end MainResults

end Papers.arxiv_2306_02085
