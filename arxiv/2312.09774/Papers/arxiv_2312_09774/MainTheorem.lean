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

public import Papers.arxiv_2312_09774.BenoistBound
public import Papers.arxiv_2312_09774.HilbertMumfordCriterion
public import Papers.arxiv_2312_09774.LocalBounds

import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# Main Semistability and Stability Criteria (Theorem 1.1 and Section 1.2)

This module formalizes Theorem 1.1, Section 1.2, and the Section 4.1 proof
from Thomas Mordant, *A note on the semistability of singular projective hypersurfaces*
(`arXiv:2312.09774`):

1. **Theorem 1.1**:
   - Part (1) (`mainThm_part1_semistable`, `mainThm_part1_stable`):
     if $d \ge \delta \min(N + 1, s + 3)$ (resp. $>$), then $H$ is semistable (resp. stable).
   - Part (2) (`mainThm_part2_semistable`, `mainThm_part2_stable`):
     if $N \ge 2$, at every point $P \in H(k)$ of maximal multiplicity $\delta$ the projective
     tangent cone $\mathbb{P}(C_P H)$ is not the cone over a hypersurface in a hyperplane of
     $\mathbb{P}^{N-1}_k$, and $d \ge (\delta - 1)\min(N + 1, s + 3)$ (resp. $>$), then $H$ is
     semistable (resp. stable).
2. **Section 1.2 Special Cases**:
   - Smooth hypersurfaces (`smooth_isGITSemistable`, `smooth_isGITStable`).
   - Hypersurfaces with isolated singularities for $N = 1$ (`isolated_dim_one_isGITSemistable`,
     `isolated_dim_one_isGITStable`) and $N \ge 2$
     (`isolated_isGITSemistable`, `isolated_isGITStable`).
   - Hypersurfaces with isolated singularities whose projective tangent cones are not hyperplane
     cones (`isolated_not_cone_isGITSemistable`, `isolated_not_cone_isGITStable`, `main.tex:636`).

## Main declarations

* `Papers.arxiv_2312_09774.mainThm_part1_semistable`,
  `Papers.arxiv_2312_09774.mainThm_part1_stable`,
  `Papers.arxiv_2312_09774.mainThm_part2_semistable`,
  `Papers.arxiv_2312_09774.mainThm_part2_stable`.
* `Papers.arxiv_2312_09774.smooth_isGITSemistable`,
  `Papers.arxiv_2312_09774.smooth_isGITStable`,
  `Papers.arxiv_2312_09774.isolated_dim_one_isGITSemistable`,
  `Papers.arxiv_2312_09774.isolated_dim_one_isGITStable`,
  `Papers.arxiv_2312_09774.isolated_isGITSemistable`,
  `Papers.arxiv_2312_09774.isolated_isGITStable`,
  `Papers.arxiv_2312_09774.isolated_not_cone_isGITSemistable`,
  `Papers.arxiv_2312_09774.isolated_not_cone_isGITStable`.

## Source correspondence

* `main.tex` (`arXiv:2312.09774`), Sections 1 and 4.1:
  * Theorem 1.1: `mainThm_part1_semistable`, `mainThm_part1_stable`,
    `mainThm_part2_semistable`, `mainThm_part2_stable`.
  * Section 1.2 (`\label{MainThmSmooth}`,
    `main.tex:636`): `smooth_isGITSemistable`, `smooth_isGITStable`,
    `isolated_dim_one_isGITSemistable`, `isolated_dim_one_isGITStable`, `isolated_isGITSemistable`,
    `isolated_isGITStable`, `isolated_not_cone_isGITSemistable`, `isolated_not_cone_isGITStable`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_09774

open MvPolynomial Polynomial
open scoped BigOperators Matrix

/-! ### 1. Arithmetic and Geometric Helpers for Section 4.1 -/

section Helpers

/-- If `α : Fin (N + 1) → ℤ` is monotone, nonzero, and sums to `0`, then `α (Fin.last N) > 0`. -/
theorem last_pos_of_monotone_ne_zero_sum_eq_zero {N : ℕ} {α : Fin (N + 1) → ℤ}
    (hmono : Monotone α) (hα : α ≠ 0) (hsum : ∑ i, α i = 0) :
    0 < α (Fin.last N) := by
  by_contra hle
  push Not at hle
  have hall0 : ∀ i ∈ Finset.univ, α i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonpos fun i _ ↦ (hmono (Fin.le_last i)).trans hle).mp hsum
  exact hα (funext fun i ↦ hall0 i (Finset.mem_univ i))

/-- Vanishing of the $X_N^d$ and $X_j X_N^{d-1}$ coefficients of $F \circ g$ when
$\mathrm{ord}_0(f) \ge 2$. -/
theorem coeff_single_last_eq_zero_of_two_le_polyOrderAtZero {N d : ℕ} {k : Type*}
    [Field k] (hd : 1 ≤ d) {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d)
    (g : GL (Fin (N + 1)) k) (hord : 2 ≤ polyOrderAtZero (chartPolyAt g F)) :
    (MvPolynomial.linearSubst g.val F).coeff (Finsupp.single (Fin.last N) d) = 0 ∧
      ∀ j : Fin N, (MvPolynomial.linearSubst g.val F).coeff
        (Finsupp.single (Fin.last N) (d - 1) + Finsupp.single j.castSucc 1) = 0 := by
  have hF₁ : (MvPolynomial.linearSubst g.val F).IsHomogeneous d := hF.linearSubst g.val
  constructor
  · let m₀ : Fin (N + 1) →₀ ℕ := Finsupp.single (Fin.last N) d
    have hm₀_deg : m₀.degree = d := by simp [m₀]
    have hs₀ : Finsupp.equivFunOnFinite.symm (m₀ ∘ (Fin.last N).succAbove) = 0 := by
      ext i; simp [m₀, (Fin.castSucc_lt_last i).ne]
    have hlt0 : (0 : Fin N →₀ ℕ).degree < polyOrderAtZero (chartPolyAt g F) := by simp; omega
    have hc0 := coeff_eq_zero_of_degree_lt_polyOrderAtZero hlt0
    rw [← hs₀, chartPolyAt_def,
      TauCeti.coeff_dehomogenize_of_isHomogeneous hF₁ (Fin.last N) hm₀_deg] at hc0
    exact hc0
  · intro j
    let s : Fin N →₀ ℕ := Finsupp.single j 1
    let m₁ : Fin (N + 1) →₀ ℕ :=
      Finsupp.single (Fin.last N) (d - 1) + Finsupp.single j.castSucc 1
    have hm₁_deg : m₁.degree = d := by
      dsimp only [m₁]
      rw [Finsupp.degree_eq_sum]
      simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      omega
    have hs₁ : Finsupp.equivFunOnFinite.symm (m₁ ∘ (Fin.last N).succAbove) = s := by
      ext i; simp [m₁, s, (Fin.castSucc_lt_last i).ne, Finsupp.single_apply, Fin.castSucc_inj]
    have hlts : s.degree < polyOrderAtZero (chartPolyAt g F) := by simp [s]; omega
    have hcs := coeff_eq_zero_of_degree_lt_polyOrderAtZero hlts
    rw [← hs₁, chartPolyAt_def,
      TauCeti.coeff_dehomogenize_of_isHomogeneous hF₁ (Fin.last N) hm₁_deg] at hcs
    exact hcs

private theorem linearSubst_inv_cancel_mt {N : ℕ} {k : Type*} [CommRing k]
    (g : GL (Fin (N + 1)) k) (f : MvPolynomial (Fin (N + 1)) k) :
    MvPolynomial.linearSubst g⁻¹.val (MvPolynomial.linearSubst g.val f) = f := by
  rw [← AlgHom.comp_apply, ← MvPolynomial.linearSubst_mul]
  have hmul : g.val * g⁻¹.val = 1 := by
    rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]
  rw [hmul, MvPolynomial.linearSubst_one, AlgHom.id_apply]

private theorem singularIdeal_linearSubst_mt {N : ℕ} {k : Type*} [CommRing k]
    (g : GL (Fin (N + 1)) k) (F : MvPolynomial (Fin (N + 1)) k) :
    singularIdeal (MvPolynomial.linearSubst g.val F) =
      (singularIdeal F).map (MvPolynomial.linearSubst g.val).toRingHom := by
  refine le_antisymm ?_ ?_
  · rw [singularIdeal_def, Ideal.span_le]
    rintro _ (rfl | ⟨j, rfl⟩)
    · exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inl rfl))
    · dsimp only
      rw [MvPolynomial.pderiv_linearSubst g.val j F]
      refine Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ ?_
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inr ⟨i, rfl⟩))
  · rw [singularIdeal_def, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, (rfl | ⟨i, rfl⟩), rfl⟩
    · exact Ideal.subset_span (Or.inl rfl)
    · have hp : MvPolynomial.pderiv i F =
          ∑ j, MvPolynomial.C ((g⁻¹.val) j i) *
            MvPolynomial.linearSubst g⁻¹.val
              (MvPolynomial.pderiv j (MvPolynomial.linearSubst g.val F)) := by
        nth_rw 1 [← linearSubst_inv_cancel_mt g F]
        exact MvPolynomial.pderiv_linearSubst g⁻¹.val i (MvPolynomial.linearSubst g.val F)
      change MvPolynomial.linearSubst g.val (MvPolynomial.pderiv i F) ∈ _
      rw [hp, map_sum]
      refine Ideal.sum_mem _ fun j _ ↦ ?_
      rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq]
      have hrt : MvPolynomial.linearSubst g.val
          (MvPolynomial.linearSubst g⁻¹.val
            (MvPolynomial.pderiv j (MvPolynomial.linearSubst g.val F))) =
          MvPolynomial.pderiv j (MvPolynomial.linearSubst g.val F) := by
        simpa using linearSubst_inv_cancel_mt g⁻¹
          (MvPolynomial.pderiv j (MvPolynomial.linearSubst g.val F))
      rw [hrt]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr ⟨j, rfl⟩))

/-- If $H$ has a point of multiplicity $\ge 2$, then $s = \dim H_{\mathrm{sing}} \ge 0$. -/
theorem projDim_singularIdeal_ge_zero_of_two_le_multiplicityAt {N d : ℕ} {k : Type*}
    [Field k] (hd : 2 ≤ d) {F : MvPolynomial (Fin (N + 1)) k}
    (hF : F.IsHomogeneous d)
    {P : Projectivization k (Fin (N + 1) → k)} (hmult : 2 ≤ multiplicityAt F P) :
    0 ≤ projDim (singularIdeal F) := by
  classical
  obtain ⟨g, rfl⟩ := exists_gl_pointOfLastCoord_eq P
  rw [multiplicityAt_eq_polyOrderAtZero_chartPolyAt hF rfl] at hmult
  obtain ⟨hc0, hc1⟩ :=
    coeff_single_last_eq_zero_of_two_le_polyOrderAtZero (by omega) hF g hmult
  let G := MvPolynomial.linearSubst g.val F
  have hG : G.IsHomogeneous d := hF.linearSubst g.val
  have hproj_eq : projDim (singularIdeal F) = projDim (singularIdeal G) := by
    rw [← projDim_map_linearSubst g, ← singularIdeal_linearSubst_mt g F]
  rw [hproj_eq]
  let S := MvPolynomial (Fin (N + 1)) k
  let evalLast : S →+* Polynomial k :=
    MvPolynomial.eval₂Hom Polynomial.C fun i ↦ if i = Fin.last N then Polynomial.X else 0
  let p₀ : Ideal S := RingHom.ker evalLast
  have hp₀_prime : p₀.IsPrime := RingHom.ker_isPrime evalLast
  have hnot_irr : ¬ irrelevantIdeal (N := N) (k := k) ≤ p₀ := by
    intro hle
    have hmem : MvPolynomial.X (Fin.last N) ∈ p₀ := hle (Ideal.subset_span ⟨Fin.last N, rfl⟩)
    rw [RingHom.mem_ker] at hmem
    dsimp only [evalLast] at hmem
    rw [MvPolynomial.eval₂Hom_X'] at hmem
    simp only [↓reduceIte] at hmem
    exact Polynomial.X_ne_zero hmem
  have hXcast_mem : ∀ j : Fin N, MvPolynomial.X j.castSucc ∈ p₀ := by
    intro j
    rw [RingHom.mem_ker]
    dsimp only [evalLast]
    rw [MvPolynomial.eval₂Hom_X']
    simp only [(Fin.castSucc_lt_last j).ne, ↓reduceIte]
  have hhom_mem_p₀ : ∀ {e : ℕ} {Q : S}, 1 ≤ e → Q.IsHomogeneous e →
      Q.coeff (Finsupp.single (Fin.last N) e) = 0 → Q ∈ p₀ := by
    intro e Q he hQ hcoeff
    rw [Q.as_sum]
    refine Ideal.sum_mem _ fun m hm ↦ ?_
    have hm_ne : m ≠ Finsupp.single (Fin.last N) e := fun h ↦
      MvPolynomial.mem_support_iff.mp hm (h ▸ hcoeff)
    have hm_deg : m.degree = e := by
      rw [Finsupp.degree_eq_weight_one]
      exact hQ (MvPolynomial.mem_support_iff.mp hm)
    have hex : ∃ j : Fin N, m j.castSucc ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hm_ne
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · have hsum := hm_deg
        rw [Finsupp.degree_eq_sum, Fin.sum_univ_castSucc] at hsum
        simp only [hall, Finset.sum_const_zero, zero_add] at hsum
        simp [hsum]
      · simp [hall j, (Fin.castSucc_lt_last j).ne]
    obtain ⟨j, hj⟩ := hex
    have hmon_eq : MvPolynomial.monomial m (Q.coeff m) =
        MvPolynomial.X j.castSucc * MvPolynomial.monomial (m - Finsupp.single j.castSucc 1)
          (Q.coeff m) := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
        add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hj))]
    rw [hmon_eq]
    exact Ideal.mul_mem_right _ _ (hXcast_mem j)
  have hsing_le : singularIdeal G ≤ p₀ := by
    rw [singularIdeal_def, Ideal.span_le]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact hhom_mem_p₀ (by omega) hG hc0
    · have hd1 : 1 ≤ d - 1 := by omega
      refine hhom_mem_p₀ hd1 (hG.pderiv (i := i)) ?_
      rw [MvPolynomial.coeff_pderiv]
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · have hadd : Finsupp.single (Fin.last N) (d - 1) + Finsupp.single (Fin.last N) 1 =
            Finsupp.single (Fin.last N) d := by
          rw [← Finsupp.single_add]; congr 1; omega
        rw [hadd, hc0, zero_mul]
      · rw [hc1 j, zero_mul]
  have hsurj : Function.Surjective evalLast := by
    intro q
    refine Polynomial.induction_on' q
      (fun p₁ p₂ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ ↦ ⟨a₁ + a₂, by simp [ha₁, ha₂]⟩)
      (fun n c ↦ ⟨MvPolynomial.C c * MvPolynomial.X (Fin.last N) ^ n, by
        dsimp only [evalLast]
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
  have hdim_eq : ringKrullDim (S ⧸ p₀) = 1 := by
    rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hsurj),
      ← ringKrullDim_eq_of_ringEquiv hpolyEquiv,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin, Nat.cast_one]
  rw [projDim_def]
  dsimp only
  have hmem0 : (0 : ℤ) ∈ { n : ℤ | 0 ≤ n ∧ ∃ p : Ideal S, p.IsPrime ∧ singularIdeal G ≤ p ∧
      ¬ irrelevantIdeal ≤ p ∧ ringKrullDim (S ⧸ p) = ((n + 1).toNat : WithBot ℕ∞) } :=
    ⟨le_rfl, p₀, hp₀_prime, hsing_le, hnot_irr, by simpa using hdim_eq⟩
  split_ifs with hne
  · refine le_csSup ⟨(N : ℤ), ?_⟩ hmem0
    rintro n ⟨hn0, p, _, _, _, hdim⟩
    have hle := ringKrullDim_quotient_le p
    rw [hdim, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin] at hle
    have hnat : (n + 1).toNat ≤ N + 1 := by exact_mod_cast hle
    have hle_z : n + 1 ≤ (N : ℤ) + 1 := by
      have hcast : ((n + 1).toNat : ℤ) = n + 1 := Int.toNat_of_nonneg (by omega)
      linarith [show ((n + 1).toNat : ℤ) ≤ (N : ℤ) + 1 by exact_mod_cast hnat]
    linarith
  · exact absurd ⟨0, hmem0⟩ hne

private noncomputable def sendLastToLinearEquiv {n : ℕ} {k : Type*} [Field k]
    (a : Fin (n + 1) → k) (ha : a (Fin.last n) ≠ 0) :
    (Fin (n + 1) → k) ≃ₗ[k] (Fin (n + 1) → k) where
  toFun x i :=
    if i = Fin.last n then
      (a (Fin.last n))⁻¹ * (x (Fin.last n) - ∑ j : Fin n, a j.castSucc * x j.castSucc)
    else x i
  map_add' x y := by
    ext i; by_cases hi : i = Fin.last n
    · subst hi; simp only [↓reduceIte, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
    · simp [hi]
  map_smul' c x := by
    ext i; by_cases hi : i = Fin.last n
    · subst hi
      simp only [↓reduceIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      have hsum : (∑ j : Fin n, a j.castSucc * (c * x j.castSucc)) =
          c * ∑ j : Fin n, a j.castSucc * x j.castSucc := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum]; ring
    · simp [hi]
  invFun y i :=
    if i = Fin.last n then
      ∑ j : Fin (n + 1), a j * y j
    else y i
  left_inv x := by
    ext i; by_cases hi : i = Fin.last n
    · subst hi
      simp only [↓reduceIte, Fin.sum_univ_castSucc, (Fin.castSucc_lt_last _).ne]
      have hne : a (Fin.last n) ≠ 0 := ha
      field_simp [hne]
      ring
    · simp [hi]
  right_inv y := by
    ext i; by_cases hi : i = Fin.last n
    · subst hi
      simp only [↓reduceIte, Fin.sum_univ_castSucc, (Fin.castSucc_lt_last _).ne]
      have hne : a (Fin.last n) ≠ 0 := ha
      field_simp [hne]
      ring
    · simp [hi]

private theorem isConeOverHyperplaneHypersurface_of_isHomogeneous_one {n : ℕ} {k : Type*}
    [Field k] (hn : 1 ≤ n) {L : MvPolynomial (Fin (n + 1)) k} (hL : L.IsHomogeneous 1) :
    IsConeOverHyperplaneHypersurface L := by
  classical
  by_cases hL0 : L = 0
  · subst hL0; exact ⟨1, fun m hm ↦ by simp at hm⟩
  have hex : ∃ i₀ : Fin (n + 1), L.coeff (Finsupp.single i₀ 1) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hL0
    ext m
    by_cases hm_deg : m.degree = 1
    · have hex1 : ∃ i₀ : Fin (n + 1), m = Finsupp.single i₀ 1 := by
        rw [Finsupp.degree_eq_sum] at hm_deg
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i, m i ≠ 0)
        refine ⟨i₀, ?_⟩
        ext j; by_cases hji : j = i₀
        · subst j
          have hle : m i₀ ≤ ∑ i, m i := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i₀)
          simp only [Finsupp.single_eq_same]; omega
        · have hsum_ge : m i₀ + m j ≤ ∑ i, m i := by
            have := Finset.add_sum_erase Finset.univ m (Finset.mem_univ i₀)
            have := Finset.single_le_sum (f := (m : Fin (n + 1) → ℕ))
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
            omega
          simp only [Finsupp.single_apply, Ne.symm hji, ↓reduceIte]; omega
      obtain ⟨i₀, rfl⟩ := hex1
      exact hall i₀
    · exact hL.coeff_eq_zero (by simpa [Finsupp.degree_eq_weight_one] using hm_deg)
  obtain ⟨i₀, hi₀⟩ := hex
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap (Fin.last n) i₀
  let L₁ := MvPolynomial.linearSubst (permGL k σ).val L
  have hL₁ : L₁.IsHomogeneous 1 := hL.linearSubst _
  let a : Fin (n + 1) → k := fun i ↦ L₁.coeff (Finsupp.single i 1)
  have ha_last : a (Fin.last n) ≠ 0 := by
    dsimp only [a, L₁]
    have hsingle : Finsupp.single (Fin.last n) 1 =
        Finsupp.mapDomain σ (Finsupp.single i₀ 1) := by
      rw [Finsupp.mapDomain_single]; simp [σ]
    rw [linearSubst_permGL, hsingle,
      MvPolynomial.coeff_rename_mapDomain σ σ.injective L (Finsupp.single i₀ 1)]
    exact hi₀
  let e := sendLastToLinearEquiv a ha_last
  let h₀ : GL (Fin (n + 1)) k :=
    Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv e)
  have hh₀_apply : ∀ x : Fin (n + 1) → k, h₀.val *ᵥ x = e x := fun x ↦
    LinearMap.congr_fun (congrArg Units.val (Matrix.GeneralLinearGroup.toLin.apply_symm_apply _)) x
  refine ⟨permGL k σ * (h₀ * permGL k (Equiv.swap 0 (Fin.last n))), fun m hm ↦ ?_⟩
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
    MvPolynomial.linearSubst_mul, AlgHom.comp_apply,
    MvPolynomial.linearSubst_mul, AlgHom.comp_apply] at hm
  change (MvPolynomial.linearSubst (permGL k (Equiv.swap 0 (Fin.last n))).val
    (MvPolynomial.linearSubst h₀.val L₁)).coeff m ≠ 0 at hm
  have hL₁_eq : L₁ = ∑ i : Fin (n + 1), MvPolynomial.C (a i) * MvPolynomial.X i := by
    ext s
    rw [MvPolynomial.coeff_sum]
    by_cases hs : s.degree = 1
    · rw [Finsupp.degree_eq_sum] at hs
      obtain ⟨i₁, _, hi₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i, s i ≠ 0)
      have hs_eq : s = Finsupp.single i₁ 1 := by
        ext j; by_cases hji : j = i₁
        · subst j
          have hle : s i₁ ≤ ∑ i, s i := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i₁)
          simp only [Finsupp.single_eq_same]; omega
        · have hsum_ge : s i₁ + s j ≤ ∑ i, s i := by
            have := Finset.add_sum_erase Finset.univ s (Finset.mem_univ i₁)
            have := Finset.single_le_sum (f := (s : Fin (n + 1) → ℕ))
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
            omega
          simp only [Finsupp.single_apply, Ne.symm hji, ↓reduceIte]; omega
      subst hs_eq
      rw [Finset.sum_eq_single i₁]
      · simp [a, MvPolynomial.coeff_X]
      · intro j _ hj
        simp only [a, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
          Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0), hj, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [hL₁.coeff_eq_zero (by simpa [Finsupp.degree_eq_weight_one] using hs)]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [MvPolynomial.coeff_X, show Finsupp.single i 1 ≠ s by intro h; subst h; simp at hs]
  have hsubst_eq : MvPolynomial.linearSubst h₀.val L₁ = MvPolynomial.X (Fin.last n) := by
    rw [hL₁_eq, map_sum]
    simp only [map_mul, MvPolynomial.algHom_C, MvPolynomial.linearSubst_X,
      MvPolynomial.algebraMap_eq]
    have hrow : ∀ j : Fin (n + 1),
        (∑ i : Fin (n + 1), a i * h₀.val i j) = if j = Fin.last n then 1 else 0 := by
      intro j
      have hvec := congrFun (hh₀_apply (Pi.single j (1 : k))) (Fin.last n)
      have hlhs : (h₀.val *ᵥ (Pi.single j (1 : k))) (Fin.last n) = h₀.val (Fin.last n) j := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      have hrhs : e (Pi.single j (1 : k)) (Fin.last n) =
          if j = Fin.last n then (a (Fin.last n))⁻¹ else -(a (Fin.last n))⁻¹ * a j := by
        by_cases hj : j = Fin.last n
        · subst j
          simp [e, sendLastToLinearEquiv, Fin.castSucc_ne_last]
        · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
          simp only [Fin.castSucc_ne_last, ↓reduceIte]
          have heval : e (Pi.single j'.castSucc (1 : k)) (Fin.last n) =
              (a (Fin.last n))⁻¹ *
                (0 - ∑ i : Fin n, a i.castSucc * (if j' = i then (1 : k) else 0)) := by
            simp [e, sendLastToLinearEquiv, Fin.castSucc_ne_last, Pi.single_apply]
          rw [heval, Finset.sum_eq_single j']
          · simp
          · intro l _ hl; simp [Ne.symm hl]
          · intro h; exact absurd (Finset.mem_univ _) h
      have h0 : h₀.val (Fin.last n) j =
          if j = Fin.last n then (a (Fin.last n))⁻¹ else -(a (Fin.last n))⁻¹ * a j := by
        rw [← hlhs, hvec, hrhs]
      have hother : ∀ i : Fin n, h₀.val i.castSucc j = if i.castSucc = j then 1 else 0 := by
        intro i
        have hv := congrFun (hh₀_apply (Pi.single j (1 : k))) i.castSucc
        have hl : (h₀.val *ᵥ (Pi.single j (1 : k))) i.castSucc = h₀.val i.castSucc j := by
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        have hr : e (Pi.single j (1 : k)) i.castSucc = if i.castSucc = j then 1 else 0 := by
          simp [e, sendLastToLinearEquiv, Fin.castSucc_ne_last, Pi.single_apply, eq_comm]
        rw [← hl, hv, hr]
      rw [Fin.sum_univ_castSucc]
      by_cases hj : j = Fin.last n
      · subst j
        simp only [hother, h0, Fin.castSucc_ne_last, ↓reduceIte, mul_zero,
          Finset.sum_const_zero, zero_add]
        exact mul_inv_cancel₀ ha_last
      · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
        simp only [hother, h0, Fin.castSucc_ne_last, ↓reduceIte, Fin.castSucc_inj]
        rw [Finset.sum_eq_single j']
        · simp only [↓reduceIte, mul_one]
          field_simp [ha_last]
          ring
        · intro l _ hl; simp [hl]
        · intro h; exact absurd (Finset.mem_univ _) h
    calc (∑ i : Fin (n + 1), MvPolynomial.C (a i) *
          ∑ j : Fin (n + 1), MvPolynomial.C (h₀.val i j) * MvPolynomial.X j)
        = ∑ j : Fin (n + 1), MvPolynomial.C (∑ i : Fin (n + 1), a i * h₀.val i j) *
            MvPolynomial.X j := by
          simp only [Finset.mul_sum, Finset.sum_mul, ← mul_assoc, ← map_mul, map_sum]
          exact Finset.sum_comm
      _ = _ := by
          rw [Finset.sum_eq_single (Fin.last n)]
          · simp [hrow]
          · intro j _ hj; simp [hrow j, hj]
          · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsubst_eq, linearSubst_permGL, MvPolynomial.rename_X, Equiv.swap_apply_right,
    MvPolynomial.X, MvPolynomial.coeff_monomial] at hm
  have hm_eq : m = Finsupp.single 0 1 := by
    by_contra hne; exact hm (ite_eq_right (Ne.symm hne))
  rw [hm_eq, Finsupp.single_eq_of_ne]
  intro h0n
  have := congrArg Fin.val h0n
  simp at this
  omega

private theorem sum_Ico_attach_congr {N : ℕ} (α : Fin (N + 1) → ℤ) {a b : ℕ}
    (hb : b ≤ N + 1) (hab : a = b) :
    (∑ i ∈ (Finset.Ico 1 a).attach, α ⟨i.1, by have := (Finset.mem_Ico.mp i.2).2; omega⟩) =
    (∑ i ∈ (Finset.Ico 1 b).attach, α ⟨i.1, by have := (Finset.mem_Ico.mp i.2).2; omega⟩) := by
  subst hab; rfl

private theorem sum_Ico_one_last_split {N : ℕ} (hN : 1 ≤ N) (α : Fin (N + 1) → ℤ)
    {M : ℕ} (hM1 : 1 ≤ M) (hMN : M ≤ N) :
    (∑ i ∈ Finset.Ico (1 : Fin (N + 1)) (Fin.last N), α i) =
      (∑ i ∈ (Finset.Ico 1 M).attach, α ⟨i.1, by have := (Finset.mem_Ico.mp i.2).2; omega⟩) +
      (∑ i ∈ (Finset.Ico M N).attach, α ⟨i.1, by have := (Finset.mem_Ico.mp i.2).2; omega⟩) := by
  classical
  have hmap1 : (∑ i ∈ (Finset.Ico 1 M).attach,
      α ⟨i.1, by have := (Finset.mem_Ico.mp i.2).2; omega⟩) =
      ∑ i ∈ (Finset.Ico 1 M).attach.image
        (fun i ↦ (⟨i.1, by have := (Finset.mem_Ico.mp i.2).2; omega⟩ : Fin (N + 1))), α i := by
    rw [Finset.sum_image]
    intro a _ b _ hab; exact Subtype.ext (congrArg Fin.val hab)
  have hmap2 : (∑ i ∈ (Finset.Ico M N).attach,
      α ⟨i.1, by have := (Finset.mem_Ico.mp i.2).2; omega⟩) =
      ∑ i ∈ (Finset.Ico M N).attach.image
        (fun i ↦ (⟨i.1, by have := (Finset.mem_Ico.mp i.2).2; omega⟩ : Fin (N + 1))), α i := by
    rw [Finset.sum_image]
    intro a _ b _ hab; exact Subtype.ext (congrArg Fin.val hab)
  rw [hmap1, hmap2, ← Finset.sum_union]
  · congr 1
    ext x
    simp only [Finset.mem_Ico, Fin.le_def, Fin.lt_def, Finset.mem_union, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists, Fin.val_last]
    have h1 : ((1 : Fin (N + 1)) : ℕ) = 1 := Nat.mod_eq_of_lt (by omega : (1 : ℕ) < N + 1)
    rw [h1]
    constructor
    · rintro ⟨hx1, hxN⟩
      by_cases hxM : x.1 < M
      · exact Or.inl ⟨x.1, ⟨hx1, hxM⟩, Fin.ext rfl⟩
      · exact Or.inr ⟨x.1, ⟨by omega, hxN⟩, Fin.ext rfl⟩
    · rintro (⟨n, ⟨hn1, hnM⟩, rfl⟩ | ⟨n, ⟨hnM, hnN⟩, rfl⟩) <;> dsimp only <;> omega
  · rw [Finset.disjoint_left]
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico]
    rintro _ ⟨a, ⟨ha1, haM⟩, rfl⟩ ⟨b, ⟨hbM, hbN⟩, hab⟩
    have : b = a := Fin.mk.inj hab
    omega

private theorem sum_Ico_one_sub_split {N : ℕ} (hN : 2 ≤ N) (α : Fin (N + 1) → ℤ)
    {M : ℕ} (hM1 : 1 ≤ M) (hMN : M ≤ N - 1) :
    (∑ i ∈ Finset.Ico (1 : Fin (N + 1)) ⟨N - 1, by omega⟩, α i) =
      (∑ i ∈ (Finset.Ico 1 M).attach, α ⟨i.1, by have := (Finset.mem_Ico.mp i.2).2; omega⟩) +
      (∑ i ∈ (Finset.Ico M (N - 1)).attach,
        α ⟨i.1, by have := (Finset.mem_Ico.mp i.2).2; omega⟩) := by
  classical
  have hmap1 : (∑ i ∈ (Finset.Ico 1 M).attach,
      α ⟨i.1, by have := (Finset.mem_Ico.mp i.2).2; omega⟩) =
      ∑ i ∈ (Finset.Ico 1 M).attach.image
        (fun i ↦ (⟨i.1, by have := (Finset.mem_Ico.mp i.2).2; omega⟩ : Fin (N + 1))), α i := by
    rw [Finset.sum_image]
    intro a _ b _ hab; exact Subtype.ext (congrArg Fin.val hab)
  have hmap2 : (∑ i ∈ (Finset.Ico M (N - 1)).attach,
      α ⟨i.1, by have := (Finset.mem_Ico.mp i.2).2; omega⟩) =
      ∑ i ∈ (Finset.Ico M (N - 1)).attach.image
        (fun i ↦ (⟨i.1, by have := (Finset.mem_Ico.mp i.2).2; omega⟩ : Fin (N + 1))), α i := by
    rw [Finset.sum_image]
    intro a _ b _ hab; exact Subtype.ext (congrArg Fin.val hab)
  rw [hmap1, hmap2, ← Finset.sum_union]
  · congr 1
    ext x
    simp only [Finset.mem_Ico, Fin.le_def, Fin.lt_def, Finset.mem_union, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists]
    have h1 : ((1 : Fin (N + 1)) : ℕ) = 1 := Nat.mod_eq_of_lt (by omega : (1 : ℕ) < N + 1)
    rw [h1]
    constructor
    · rintro ⟨hx1, hxN⟩
      by_cases hxM : x.1 < M
      · exact Or.inl ⟨x.1, ⟨hx1, hxM⟩, Fin.ext rfl⟩
      · exact Or.inr ⟨x.1, ⟨by omega, hxN⟩, Fin.ext rfl⟩
    · rintro (⟨n, ⟨hn1, hnM⟩, rfl⟩ | ⟨n, ⟨hnM, hnN⟩, rfl⟩) <;> dsimp only <;> omega
  · rw [Finset.disjoint_left]
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico]
    rintro _ ⟨a, ⟨ha1, haM⟩, rfl⟩ ⟨b, ⟨hbM, hbN⟩, hab⟩
    have : b = a := Fin.mk.inj hab
    omega

private theorem alphaDeg_ge_of_multiplicityAt_le_of_cor35 {N d : ℕ} {k : Type*} [Field k]
    (hN : 1 ≤ N) (hd : 1 ≤ d) {F : MvPolynomial (Fin (N + 1)) k}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (g : GL (Fin (N + 1)) k) (α : Fin (N + 1) → ℤ)
    (hα : α ≠ 0) (hmono : Monotone α) (hsum : ∑ i, α i = 0)
    {s : ℤ} (hs_lo : -1 ≤ s) (hs_hi : s ≤ (N : ℤ))
    {B : ℕ} (hB : pointOfLastCoord g ∈ F.projectiveZeroSet k →
      multiplicityAt F (pointOfLastCoord g) ≤ B)
    (hCor35 : s ≤ (N : ℤ) - 2 →
      (d : ℤ) * ∑ i ∈ (Finset.Ico 1 (((N : ℤ) - s - 1).toNat)).attach,
        α ⟨i.1, by have := (Finset.mem_Ico.mp i.2).2; omega⟩ ≤
        ((N : ℤ) - s - 2) *
          alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0)) :
    0 < alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0) ∨
      ((d : ℤ) - (B : ℤ) * min ((N : ℤ) + 1) (s + 3)) * α (Fin.last N) ≤
        alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0) := by
  have hlast_pos := last_pos_of_monotone_ne_zero_sum_eq_zero hmono hα hsum
  by_cases hP : pointOfLastCoord g ∈ F.projectiveZeroSet k
  · by_cases hsum_pos :
        0 < ∑ i ∈ (Finset.Ico 1 (((N : ℤ) - s - 1).toNat)).attach,
          α ⟨i.1, by have := (Finset.mem_Ico.mp i.2).2; omega⟩
    · left
      have hK1 : 1 < ((N : ℤ) - s - 1).toNat := by
        by_contra hle
        have hemp : (Finset.Ico 1 (((N : ℤ) - s - 1).toNat)).attach = ∅ :=
          Finset.eq_empty_of_forall_notMem fun i ↦ by
            have := Finset.mem_Ico.mp i.2; omega
        rw [hemp, Finset.sum_empty] at hsum_pos
        exact lt_irrefl 0 hsum_pos
      have hK_int : 1 < (N : ℤ) - s - 1 := Int.lt_toNat.mp hK1
      have hcoeff_pos : 0 < (N : ℤ) - s - 2 := by linarith [hK_int]
      have hs_le2 : s ≤ (N : ℤ) - 2 := by linarith [hK_int]
      have hmul_pos : 0 < ((N : ℤ) - s - 2) *
          alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0) :=
        lt_of_lt_of_le (mul_pos (by omega) hsum_pos) (hCor35 hs_le2)
      exact (mul_pos_iff_of_pos_left hcoeff_pos).mp hmul_pos
    · right
      push Not at hsum_pos
      let M : ℕ := max 1 (((N : ℤ) - s - 1).toNat)
      have hM1 : 1 ≤ M := le_max_left _ _
      have hMN : M ≤ N := by
        dsimp only [M]
        exact max_le hN (by omega)
      have hsum_M : (∑ i ∈ (Finset.Ico 1 M).attach,
          α ⟨i.1, by have := (Finset.mem_Ico.mp i.2).2; omega⟩) ≤ 0 := by
        by_cases hlt1 : 1 ≤ ((N : ℤ) - s - 1).toNat
        · rw [sum_Ico_attach_congr α (by omega) (max_eq_right hlt1)]
          exact hsum_pos
        · have hMeq : M = 1 := max_eq_left (by omega)
          rw [sum_Ico_attach_congr α (by omega) hMeq]
          exact le_of_eq (Finset.sum_eq_zero fun i _ ↦ by
            have := Finset.mem_Ico.mp i.2; omega)
      have htail : (∑ i ∈ (Finset.Ico M N).attach,
          α ⟨i.1, by have := (Finset.mem_Ico.mp i.2).2; omega⟩) ≤
          ((N : ℤ) - (M : ℤ)) * α (Fin.last N) := by
        calc (∑ i ∈ (Finset.Ico M N).attach,
              α ⟨i.1, by have := (Finset.mem_Ico.mp i.2).2; omega⟩)
            ≤ ∑ _i ∈ (Finset.Ico M N).attach, α (Fin.last N) :=
              Finset.sum_le_sum fun i _ ↦ hmono (Fin.le_last _)
          _ = ((N : ℤ) - (M : ℤ)) * α (Fin.last N) := by
              rw [Finset.sum_const, Finset.card_attach, Nat.card_Ico, nsmul_eq_mul,
                Nat.cast_sub hMN]
      have hloc := alphaDeg_ge_of_multiplicityAt hF hF0 g hP α hα hmono hsum
      have hsplit := sum_Ico_one_last_split hN α hM1 hMN
      set δP : ℤ := (multiplicityAt F (pointOfLastCoord g) : ℤ)
      set δB : ℤ := (B : ℤ)
      have hδP_nonneg : 0 ≤ δP := Nat.cast_nonneg _
      have hδP_le : δP ≤ δB := Nat.cast_le.mpr (hB hP)
      have hmin_eq : 2 + (N : ℤ) - (M : ℤ) = min ((N : ℤ) + 1) (s + 3) := by
        dsimp only [M]
        by_cases hcase : s ≤ (N : ℤ) - 2
        · have hmax : max 1 (((N : ℤ) - s - 1).toNat) = ((N : ℤ) - s - 1).toNat :=
            max_eq_right (by omega)
          rw [hmax]
          have : (((N : ℤ) - s - 1).toNat : ℤ) = (N : ℤ) - s - 1 :=
            Int.toNat_of_nonneg (by omega)
          omega
        · have hmax : max 1 (((N : ℤ) - s - 1).toNat) = 1 := max_eq_left (by omega)
          rw [hmax]
          omega
      have hcoeff_le : δP * min ((N : ℤ) + 1) (s + 3) ≤ δB * min ((N : ℤ) + 1) (s + 3) :=
        mul_le_mul_of_nonneg_right hδP_le (by omega)
      calc ((d : ℤ) - δB * min ((N : ℤ) + 1) (s + 3)) * α (Fin.last N)
          ≤ ((d : ℤ) - δP * min ((N : ℤ) + 1) (s + 3)) * α (Fin.last N) :=
            mul_le_mul_of_nonneg_right (by linarith) hlast_pos.le
        _ = ((d : ℤ) - 2 * δP) * α (Fin.last N) -
              δP * (((N : ℤ) - (M : ℤ)) * α (Fin.last N)) := by
            rw [← hmin_eq]; ring
        _ ≤ ((d : ℤ) - 2 * δP) * α (Fin.last N) -
              δP * ∑ i ∈ Finset.Ico (1 : Fin (N + 1)) (Fin.last N), α i := by
            rw [hsplit]
            have hsum_le : (∑ i ∈ (Finset.Ico 1 M).attach,
                α ⟨i.1, by have := (Finset.mem_Ico.mp i.2).2; omega⟩) +
                (∑ i ∈ (Finset.Ico M N).attach,
                α ⟨i.1, by have := (Finset.mem_Ico.mp i.2).2; omega⟩) ≤
                ((N : ℤ) - (M : ℤ)) * α (Fin.last N) := by linarith
            nlinarith
        _ ≤ alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0) := hloc
  · left
    have hnot := alphaDeg_ge_of_notMem_projectiveZeroSet hd hF hF0 g hP α hα hmono hsum
    exact lt_of_lt_of_le hnot.2 hnot.1

/-- Shared Section 4.1 reduction for Part (1) of Theorem 1.1 and Variant 4.2.1. -/
theorem alphaDeg_ge_part1_of_cor35 {N d : ℕ} {k : Type*} [Field k]
    (hN : 1 ≤ N) (hd : 1 ≤ d) {F : MvPolynomial (Fin (N + 1)) k}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (g : GL (Fin (N + 1)) k) (α : Fin (N + 1) → ℤ)
    (hα : α ≠ 0) (hmono : Monotone α) (hsum : ∑ i, α i = 0)
    {s : ℤ} (hs_lo : -1 ≤ s) (hs_hi : s ≤ (N : ℤ))
    (hCor35 : s ≤ (N : ℤ) - 2 →
      (d : ℤ) * ∑ i ∈ (Finset.Ico 1 (((N : ℤ) - s - 1).toNat)).attach,
        α ⟨i.1, by have := (Finset.mem_Ico.mp i.2).2; omega⟩ ≤
        ((N : ℤ) - s - 2) *
          alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0)) :
    0 < alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0) ∨
      ((d : ℤ) - (maxMultiplicity F : ℤ) * min ((N : ℤ) + 1) (s + 3)) * α (Fin.last N) ≤
        alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0) :=
  alphaDeg_ge_of_multiplicityAt_le_of_cor35 hN hd hF hF0 g α hα hmono hsum hs_lo hs_hi
    (fun hP ↦ multiplicityAt_le_maxMultiplicity hF hF0 hP) hCor35

/-- Shared Section 4.1 reduction for Part (2) of Theorem 1.1 and Variant 4.2.1. -/
theorem alphaDeg_ge_part2_of_cor35 {N d : ℕ} {k : Type*} [Field k] [IsAlgClosed k]
    (hN : 2 ≤ N) (hd : 2 ≤ d) {F : MvPolynomial (Fin (N + 1)) k}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (hcone : ∀ g : GL (Fin (N + 1)) k,
      pointOfLastCoord g ∈ F.projectiveZeroSet k →
      multiplicityAt F (pointOfLastCoord g) = maxMultiplicity F →
      ¬ IsConeOverHyperplaneHypersurface
        (MvPolynomial.rename (finCongr (by omega : N = (N - 1) + 1)) (initialFormAt g F)))
    (g : GL (Fin (N + 1)) k) (α : Fin (N + 1) → ℤ)
    (hα : α ≠ 0) (hmono : Monotone α) (hsum : ∑ i, α i = 0)
    {s : ℤ} (hs_lo : -1 ≤ s) (hs_hi : s ≤ (N : ℤ))
    (hs_of_two_le : ∀ {P : Projectivization k (Fin (N + 1) → k)},
      2 ≤ multiplicityAt F P → 0 ≤ s)
    (hCor35 : s ≤ (N : ℤ) - 2 →
      (d : ℤ) * ∑ i ∈ (Finset.Ico 1 (((N : ℤ) - s - 1).toNat)).attach,
        α ⟨i.1, by have := (Finset.mem_Ico.mp i.2).2; omega⟩ ≤
        ((N : ℤ) - s - 2) *
          alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0)) :
    0 < alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0) ∨
      ((d : ℤ) - ((maxMultiplicity F : ℤ) - 1) * min ((N : ℤ) + 1) (s + 3)) * α (Fin.last N) ≤
        alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0) := by
  have hlast_pos := last_pos_of_monotone_ne_zero_sum_eq_zero hmono hα hsum
  have hδ_ge1 : 1 ≤ maxMultiplicity F := one_le_maxMultiplicity (by omega) (by omega) hF hF0
  by_cases hP : pointOfLastCoord g ∈ F.projectiveZeroSet k
  · by_cases hlt_max : multiplicityAt F (pointOfLastCoord g) < maxMultiplicity F
    · have hsub := alphaDeg_ge_of_multiplicityAt_le_of_cor35 (by omega) (by omega) hF hF0
        g α hα hmono hsum hs_lo hs_hi (B := maxMultiplicity F - 1)
        (fun _ ↦ Nat.le_pred_of_lt hlt_max) hCor35
      have hcast : ((maxMultiplicity F - 1 : ℕ) : ℤ) = (maxMultiplicity F : ℤ) - 1 :=
        Nat.cast_sub hδ_ge1
      rwa [hcast] at hsub
    · have heq_max : multiplicityAt F (pointOfLastCoord g) = maxMultiplicity F :=
        le_antisymm (multiplicityAt_le_maxMultiplicity hF hF0 hP) (by omega)
      have hδ_ne1 : maxMultiplicity F ≠ 1 := by
        intro hδ1
        apply hcone g hP heq_max
        refine isConeOverHyperplaneHypersurface_of_isHomogeneous_one (by omega) ?_
        have hord1 : polyOrderAtZero (chartPolyAt g F) = 1 := by
          rw [← multiplicityAt_eq_polyOrderAtZero_chartPolyAt hF rfl, heq_max, hδ1]
        have hinit1 : (initialFormAt g F).IsHomogeneous 1 := by
          rw [← hord1]
          exact MvPolynomial.homogeneousComponent_isHomogeneous _ _
        intro m hm
        rw [← MvPolynomial.mem_support_iff,
          MvPolynomial.support_rename_of_injective (finCongr _).injective,
          Finset.mem_image] at hm
        obtain ⟨m₀, hm₀, rfl⟩ := hm
        have hw1 : (Finsupp.weight (1 : Fin (N - 1 + 1) → ℕ))
            (Finsupp.mapDomain (⇑(finCongr (by omega : N = (N - 1) + 1))) m₀) =
            (Finsupp.weight (1 : Fin N → ℕ)) m₀ := by
          simp [Finsupp.weight_apply, Finsupp.sum_mapDomain_index]
        rw [hw1]
        exact hinit1 (MvPolynomial.mem_support_iff.mp hm₀)
      by_cases hsum_pos :
          0 < ∑ i ∈ (Finset.Ico 1 (((N : ℤ) - s - 1).toNat)).attach,
            α ⟨i.1, by have := (Finset.mem_Ico.mp i.2).2; omega⟩
      · left
        have hK1 : 1 < ((N : ℤ) - s - 1).toNat := by
          by_contra hle
          have hemp : (Finset.Ico 1 (((N : ℤ) - s - 1).toNat)).attach = ∅ :=
            Finset.eq_empty_of_forall_notMem fun i ↦ by
              have := Finset.mem_Ico.mp i.2; omega
          rw [hemp, Finset.sum_empty] at hsum_pos
          exact lt_irrefl 0 hsum_pos
        have hK_int : 1 < (N : ℤ) - s - 1 := Int.lt_toNat.mp hK1
        have hcoeff_pos : 0 < (N : ℤ) - s - 2 := by linarith [hK_int]
        have hs_le2 : s ≤ (N : ℤ) - 2 := by linarith [hK_int]
        have hmul_pos : 0 < ((N : ℤ) - s - 2) *
            alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0) :=
          lt_of_lt_of_le (mul_pos (by omega) hsum_pos) (hCor35 hs_le2)
        exact (mul_pos_iff_of_pos_left hcoeff_pos).mp hmul_pos
      · right
        push Not at hsum_pos
        set δ : ℤ := (maxMultiplicity F : ℤ)
        have hloc := alphaDeg_ge_of_not_isConeOverHyperplane hN hF hF0 g hP
          (hcone g hP heq_max) α hmono hsum
        rw [heq_max] at hloc
        have hs_ge0 : 0 ≤ s := hs_of_two_le (heq_max ▸ (by omega : 2 ≤ maxMultiplicity F))
        let M : ℕ := max 1 (((N : ℤ) - s - 1).toNat)
        have hM1 : 1 ≤ M := le_max_left _ _
        have hMN1 : M ≤ N - 1 := max_le (by omega) (by omega)
        have hsum_M : (∑ i ∈ (Finset.Ico 1 M).attach,
            α ⟨i.1, by have := (Finset.mem_Ico.mp i.2).2; omega⟩) ≤ 0 := by
          by_cases hlt1 : 1 ≤ ((N : ℤ) - s - 1).toNat
          · rw [sum_Ico_attach_congr α (by omega) (max_eq_right hlt1)]
            exact hsum_pos
          · have hMeq : M = 1 := max_eq_left (by omega)
            rw [sum_Ico_attach_congr α (by omega) hMeq]
            exact le_of_eq (Finset.sum_eq_zero fun i _ ↦ by
              have := Finset.mem_Ico.mp i.2; omega)
        have htail : (∑ i ∈ (Finset.Ico M (N - 1)).attach,
            α ⟨i.1, by have := (Finset.mem_Ico.mp i.2).2; omega⟩) ≤
            ((N : ℤ) - 1 - (M : ℤ)) * α (Fin.last N) := by
          calc _ ≤ ∑ _i ∈ (Finset.Ico M (N - 1)).attach, α (Fin.last N) :=
                  Finset.sum_le_sum fun i _ ↦ hmono (Fin.le_last _)
            _ = ((N : ℤ) - 1 - (M : ℤ)) * α (Fin.last N) := by
                rw [Finset.sum_const, Finset.card_attach, Nat.card_Ico, nsmul_eq_mul,
                  Nat.cast_sub hMN1, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
        have hsplit := sum_Ico_one_sub_split hN α hM1 hMN1
        have hmin_eq : 2 + (N : ℤ) - (M : ℤ) = min ((N : ℤ) + 1) (s + 3) := by
          dsimp only [M]
          by_cases hcase : s ≤ (N : ℤ) - 2
          · rw [max_eq_right (by omega)]
            have : (((N : ℤ) - s - 1).toNat : ℤ) = (N : ℤ) - s - 1 :=
              Int.toNat_of_nonneg (by omega)
            omega
          · rw [max_eq_left (by omega)]
            omega
        have hδ_sub1 : 0 ≤ δ - 1 := by omega
        have hδ_sub2 : 0 ≤ δ - 2 := by omega
        have hlast_N1 : α ⟨N - 1, by omega⟩ ≤ α (Fin.last N) := hmono (Fin.le_last _)
        calc ((d : ℤ) - (δ - 1) * min ((N : ℤ) + 1) (s + 3)) * α (Fin.last N)
            = ((d : ℤ) - 2 * δ + 1) * α (Fin.last N) -
                (δ - 1) * (((N : ℤ) - 1 - (M : ℤ)) * α (Fin.last N)) -
                (δ - 2) * α (Fin.last N) := by
              rw [← hmin_eq]; ring
          _ ≤ ((d : ℤ) - 2 * δ + 1) * α (Fin.last N) -
                (δ - 1) * ∑ i ∈ Finset.Ico (1 : Fin (N + 1)) ⟨N - 1, by omega⟩, α i -
                (δ - 2) * α ⟨N - 1, by omega⟩ := by
              rw [hsplit]
              have hsum_le : (∑ i ∈ (Finset.Ico 1 M).attach,
                  α ⟨i.1, by have := (Finset.mem_Ico.mp i.2).2; omega⟩) +
                  (∑ i ∈ (Finset.Ico M (N - 1)).attach,
                  α ⟨i.1, by have := (Finset.mem_Ico.mp i.2).2; omega⟩) ≤
                  ((N : ℤ) - 1 - (M : ℤ)) * α (Fin.last N) := by linarith
              nlinarith
          _ ≤ alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0) := hloc
  · left
    have hnot := alphaDeg_ge_of_notMem_projectiveZeroSet (by omega) hF hF0 g hP α hα hmono hsum
    exact lt_of_lt_of_le hnot.2 hnot.1

private theorem projDim_bot_le {N : ℕ} {k : Type*} [Field k] :
    projDim (⊥ : Ideal (MvPolynomial (Fin (N + 1)) k)) ≤ (N : ℤ) := by
  rw [projDim_def]
  dsimp only
  split_ifs with hne
  · refine csSup_le hne ?_
    rintro n ⟨hn0, p, _, _, _, hdim⟩
    have hle : ringKrullDim (MvPolynomial (Fin (N + 1)) k ⧸ p) ≤
        ringKrullDim (MvPolynomial (Fin (N + 1)) k) := ringKrullDim_quotient_le p
    rw [hdim, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin] at hle
    have hnat : (n + 1).toNat ≤ N + 1 := by exact_mod_cast hle
    have hle_z : n + 1 ≤ (N : ℤ) + 1 := by
      have hcast : ((n + 1).toNat : ℤ) = n + 1 := Int.toNat_of_nonneg (by omega)
      linarith [show ((n + 1).toNat : ℤ) ≤ (N : ℤ) + 1 by exact_mod_cast hnat]
    linarith
  · omega

/-- Every ideal in `MvPolynomial (Fin (N + 1)) k` has projective dimension at most `N`. -/
theorem projDim_le {N : ℕ} {k : Type*} [Field k]
    (I : Ideal (MvPolynomial (Fin (N + 1)) k)) :
    projDim I ≤ (N : ℤ) :=
  (projDim_le_of_le bot_le).trans projDim_bot_le

end Helpers

/-! ### 2. Theorem 1.1 -/

section MainTheorem11

/-- **Theorem 1.1 (1) (`\label{MainThm}`, semistability)**:
if $N \ge 1$, $d \ge 2$, and $d \ge \delta \min(N + 1, s + 3)$, then $H = V(F_H)$ is GIT
semistable under $\mathrm{SL}_{N+1}(k)$. -/
theorem mainThm_part1_semistable {N d : ℕ} {k : Type*} [Field k] [IsAlgClosed k]
    (hN : 1 ≤ N) (hd : 2 ≤ d) {F : MvPolynomial (Fin (N + 1)) k}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (hdeg : (maxMultiplicity F : ℤ) * min ((N : ℤ) + 1) (projDim (singularIdeal F) + 3) ≤
      (d : ℤ)) :
    IsGITSemistable d F := by
  rw [isGITSemistable_iff_forall_monotone_alphaDeg_nonneg hF hF0]
  intro g α hmono hα hsum
  have hlast_pos := last_pos_of_monotone_ne_zero_sum_eq_zero hmono hα hsum
  rcases alphaDeg_ge_part1_of_cor35 hN (by omega) hF hF0 g α hα hmono hsum
    (projDim_ge_neg_one _) (projDim_le _)
    (fun hs ↦ sum_le_mul_alphaDeg_of_projDim hd hF hF0 g hmono hs) with hpos | hbound
  · exact hpos.le
  · exact (mul_nonneg (by omega) hlast_pos.le).trans hbound

/-- **Theorem 1.1 (1) (`\label{MainThm}`, stability)**:
if $N \ge 1$, $d \ge 2$, and $d > \delta \min(N + 1, s + 3)$, then $H = V(F_H)$ is GIT
stable under $\mathrm{SL}_{N+1}(k)$. -/
theorem mainThm_part1_stable {N d : ℕ} {k : Type*} [Field k] [IsAlgClosed k]
    (hN : 1 ≤ N) (hd : 2 ≤ d) {F : MvPolynomial (Fin (N + 1)) k}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (hdeg : (maxMultiplicity F : ℤ) * min ((N : ℤ) + 1) (projDim (singularIdeal F) + 3) <
      (d : ℤ)) :
    IsGITStable d F := by
  rw [isGITStable_iff_forall_monotone_alphaDeg_pos hF hF0]
  intro g α hmono hα hsum
  have hlast_pos := last_pos_of_monotone_ne_zero_sum_eq_zero hmono hα hsum
  rcases alphaDeg_ge_part1_of_cor35 hN (by omega) hF hF0 g α hα hmono hsum
    (projDim_ge_neg_one _) (projDim_le _)
    (fun hs ↦ sum_le_mul_alphaDeg_of_projDim hd hF hF0 g hmono hs) with hpos | hbound
  · exact hpos
  · exact (mul_pos (by omega) hlast_pos).trans_le hbound

/-- **Theorem 1.1 (2) (`\label{MainThm}`, semistability)**:
if $N \ge 2$, $d \ge 2$, at every point $P \in H(k)$ of maximal multiplicity $\delta$ the
projective tangent cone $\mathbb{P}(C_P H)$ is not the cone over a hypersurface in a hyperplane
of $\mathbb{P}^{N-1}_k$, and $d \ge (\delta - 1)\min(N + 1, s + 3)$, then $H$ is GIT semistable. -/
theorem mainThm_part2_semistable {N d : ℕ} {k : Type*} [Field k] [IsAlgClosed k]
    (hN : 2 ≤ N) (hd : 2 ≤ d) {F : MvPolynomial (Fin (N + 1)) k}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (hcone : ∀ g : GL (Fin (N + 1)) k,
      pointOfLastCoord g ∈ F.projectiveZeroSet k →
      multiplicityAt F (pointOfLastCoord g) = maxMultiplicity F →
      ¬ IsConeOverHyperplaneHypersurface
        (MvPolynomial.rename (finCongr (by omega : N = (N - 1) + 1)) (initialFormAt g F)))
    (hdeg : ((maxMultiplicity F : ℤ) - 1) * min ((N : ℤ) + 1) (projDim (singularIdeal F) + 3) ≤
      (d : ℤ)) :
    IsGITSemistable d F := by
  rw [isGITSemistable_iff_forall_monotone_alphaDeg_nonneg hF hF0]
  intro g α hmono hα hsum
  have hlast_pos := last_pos_of_monotone_ne_zero_sum_eq_zero hmono hα hsum
  rcases alphaDeg_ge_part2_of_cor35 hN hd hF hF0 hcone g α hα hmono hsum
    (projDim_ge_neg_one _) (projDim_le _)
    (projDim_singularIdeal_ge_zero_of_two_le_multiplicityAt hd hF)
    (fun hs ↦ sum_le_mul_alphaDeg_of_projDim hd hF hF0 g hmono hs) with hpos | hbound
  · exact hpos.le
  · exact (mul_nonneg (by omega) hlast_pos.le).trans hbound

/-- **Theorem 1.1 (2) (`\label{MainThm}`, stability)**:
if $N \ge 2$, $d \ge 2$, at every point $P \in H(k)$ of maximal multiplicity $\delta$ the
projective tangent cone $\mathbb{P}(C_P H)$ is not the cone over a hypersurface in a hyperplane
of $\mathbb{P}^{N-1}_k$, and $d > (\delta - 1)\min(N + 1, s + 3)$, then $H$ is GIT stable. -/
theorem mainThm_part2_stable {N d : ℕ} {k : Type*} [Field k] [IsAlgClosed k]
    (hN : 2 ≤ N) (hd : 2 ≤ d) {F : MvPolynomial (Fin (N + 1)) k}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (hcone : ∀ g : GL (Fin (N + 1)) k,
      pointOfLastCoord g ∈ F.projectiveZeroSet k →
      multiplicityAt F (pointOfLastCoord g) = maxMultiplicity F →
      ¬ IsConeOverHyperplaneHypersurface
        (MvPolynomial.rename (finCongr (by omega : N = (N - 1) + 1)) (initialFormAt g F)))
    (hdeg : ((maxMultiplicity F : ℤ) - 1) * min ((N : ℤ) + 1) (projDim (singularIdeal F) + 3) <
      (d : ℤ)) :
    IsGITStable d F := by
  rw [isGITStable_iff_forall_monotone_alphaDeg_pos hF hF0]
  intro g α hmono hα hsum
  have hlast_pos := last_pos_of_monotone_ne_zero_sum_eq_zero hmono hα hsum
  rcases alphaDeg_ge_part2_of_cor35 hN hd hF hF0 hcone g α hα hmono hsum
    (projDim_ge_neg_one _) (projDim_le _)
    (projDim_singularIdeal_ge_zero_of_two_le_multiplicityAt hd hF)
    (fun hs ↦ sum_le_mul_alphaDeg_of_projDim hd hF hF0 g hmono hs) with hpos | hbound
  · exact hpos
  · exact (mul_pos (by omega) hlast_pos).trans_le hbound

end MainTheorem11

/-! ### 3. Section 1.2 Special Cases -/

section Section12Corollaries

/-- **Section 1.2.1 (`\label{MainThmSmooth}`, semistability)**: a smooth projective hypersurface
(`maxMultiplicity F = 1`, `projDim (singularIdeal F) = -1`) of degree $d \ge 2$ is GIT
semistable. -/
theorem smooth_isGITSemistable {N d : ℕ} {k : Type*} [Field k] [IsAlgClosed k]
    (hN : 1 ≤ N) (hd : 2 ≤ d) {F : MvPolynomial (Fin (N + 1)) k}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (hmult : maxMultiplicity F = 1) (hs : projDim (singularIdeal F) = -1) :
    IsGITSemistable d F := by
  refine mainThm_part1_semistable hN hd hF hF0 ?_
  rw [hmult, hs]
  omega

/-- **Section 1.2.1 (`\label{MainThmSmooth}`, stability)**: a smooth projective hypersurface
(`maxMultiplicity F = 1`, `projDim (singularIdeal F) = -1`) of degree $d > 2$ is GIT stable. -/
theorem smooth_isGITStable {N d : ℕ} {k : Type*} [Field k] [IsAlgClosed k]
    (hN : 1 ≤ N) (hd : 2 < d) {F : MvPolynomial (Fin (N + 1)) k}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (hmult : maxMultiplicity F = 1) (hs : projDim (singularIdeal F) = -1) :
    IsGITStable d F := by
  refine mainThm_part1_stable hN (by omega) hF hF0 ?_
  rw [hmult, hs]
  omega

/-- **Section 1.2.2 (`\label{N1isolated}`, semistability)**: when $N = 1$ and $H$ has isolated
singularities (`projDim (singularIdeal F) = 0`), $d \ge 2\delta$ implies semistability. -/
theorem isolated_dim_one_isGITSemistable {d : ℕ} {k : Type*} [Field k] [IsAlgClosed k]
    (hd : 2 ≤ d) {F : MvPolynomial (Fin 2) k}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (hs : projDim (singularIdeal F) = 0)
    (hdeg : 2 * maxMultiplicity F ≤ d) :
    IsGITSemistable d F := by
  refine mainThm_part1_semistable (N := 1) le_rfl hd hF hF0 ?_
  rw [hs]
  have hmin : min (((1 : ℕ) : ℤ) + 1) (0 + 3) = 2 := by omega
  rw [hmin]
  omega

/-- **Section 1.2.2 (`\label{N1isolated}`, stability)**: when $N = 1$ and $H$ has isolated
singularities (`projDim (singularIdeal F) = 0`), $d > 2\delta$ implies stability. -/
theorem isolated_dim_one_isGITStable {d : ℕ} {k : Type*} [Field k] [IsAlgClosed k]
    (hd : 2 ≤ d) {F : MvPolynomial (Fin 2) k}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (hs : projDim (singularIdeal F) = 0)
    (hdeg : 2 * maxMultiplicity F < d) :
    IsGITStable d F := by
  refine mainThm_part1_stable (N := 1) le_rfl hd hF hF0 ?_
  rw [hs]
  have hmin : min (((1 : ℕ) : ℤ) + 1) (0 + 3) = 2 := by omega
  rw [hmin]
  omega

/-- **Section 1.2.2 (`\label{N>1isolated}`, semistability)**: when $N \ge 2$ and $H$ has isolated
singularities (`projDim (singularIdeal F) = 0`), $d \ge 3\delta$ implies semistability. -/
theorem isolated_isGITSemistable {N d : ℕ} {k : Type*} [Field k] [IsAlgClosed k]
    (hN : 2 ≤ N) (hd : 2 ≤ d) {F : MvPolynomial (Fin (N + 1)) k}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (hs : projDim (singularIdeal F) = 0)
    (hdeg : 3 * maxMultiplicity F ≤ d) :
    IsGITSemistable d F := by
  refine mainThm_part1_semistable (by omega) hd hF hF0 ?_
  rw [hs]
  have hmin : min ((N : ℤ) + 1) (0 + 3) = 3 := by omega
  rw [hmin]
  omega

/-- **Section 1.2.2 (`\label{N>1isolated}`, stability)**: when $N \ge 2$ and $H$ has isolated
singularities (`projDim (singularIdeal F) = 0`), $d > 3\delta$ implies stability. -/
theorem isolated_isGITStable {N d : ℕ} {k : Type*} [Field k] [IsAlgClosed k]
    (hN : 2 ≤ N) (hd : 2 ≤ d) {F : MvPolynomial (Fin (N + 1)) k}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (hs : projDim (singularIdeal F) = 0)
    (hdeg : 3 * maxMultiplicity F < d) :
    IsGITStable d F := by
  refine mainThm_part1_stable (by omega) hd hF hF0 ?_
  rw [hs]
  have hmin : min ((N : ℤ) + 1) (0 + 3) = 3 := by omega
  rw [hmin]
  omega

/-- **Section 1.2.3 (`main.tex:636`, semistability)**: when $N \ge 2$, $\delta \ge 2$,
`projDim (singularIdeal F) = 0`, and no tangent cone at a point of maximal multiplicity is a
hyperplane cone, $d \ge 3(\delta - 1)$ implies semistability. -/
theorem isolated_not_cone_isGITSemistable {N d : ℕ} {k : Type*} [Field k] [IsAlgClosed k]
    (hN : 2 ≤ N) (hd : 2 ≤ d) {F : MvPolynomial (Fin (N + 1)) k}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (hs : projDim (singularIdeal F) = 0)
    (hcone : ∀ g : GL (Fin (N + 1)) k,
      pointOfLastCoord g ∈ F.projectiveZeroSet k →
      multiplicityAt F (pointOfLastCoord g) = maxMultiplicity F →
      ¬ IsConeOverHyperplaneHypersurface
        (MvPolynomial.rename (finCongr (by omega : N = (N - 1) + 1)) (initialFormAt g F)))
    (hdeg : 3 * (maxMultiplicity F - 1) ≤ d) :
    IsGITSemistable d F := by
  have hδ1 := one_le_maxMultiplicity (by omega) (by omega) hF hF0
  refine mainThm_part2_semistable hN hd hF hF0 hcone ?_
  rw [hs]
  have hmin : min ((N : ℤ) + 1) (0 + 3) = 3 := by omega
  rw [hmin]
  omega

/-- **Section 1.2.3 (`main.tex:636`, stability)**: when $N \ge 2$, $\delta \ge 2$,
`projDim (singularIdeal F) = 0`, and no tangent cone at a point of maximal multiplicity is a
hyperplane cone, $d > 3(\delta - 1)$ implies stability. -/
theorem isolated_not_cone_isGITStable {N d : ℕ} {k : Type*} [Field k] [IsAlgClosed k]
    (hN : 2 ≤ N) (hd : 2 ≤ d) {F : MvPolynomial (Fin (N + 1)) k}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (hs : projDim (singularIdeal F) = 0)
    (hcone : ∀ g : GL (Fin (N + 1)) k,
      pointOfLastCoord g ∈ F.projectiveZeroSet k →
      multiplicityAt F (pointOfLastCoord g) = maxMultiplicity F →
      ¬ IsConeOverHyperplaneHypersurface
        (MvPolynomial.rename (finCongr (by omega : N = (N - 1) + 1)) (initialFormAt g F)))
    (hdeg : 3 * (maxMultiplicity F - 1) < d) :
    IsGITStable d F := by
  have hδ1 := one_le_maxMultiplicity (by omega) (by omega) hF hF0
  refine mainThm_part2_stable hN hd hF hF0 hcone ?_
  rw [hs]
  have hmin : min ((N : ℤ) + 1) (0 + 3) = 3 := by omega
  rw [hmin]
  omega

end Section12Corollaries

end Papers.arxiv_2312_09774
