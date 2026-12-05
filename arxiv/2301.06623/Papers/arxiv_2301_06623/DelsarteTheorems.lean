module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Universal minima of
   potentials of certain spherical designs contained in the fewest parallel hyperplanes",
   arXiv:2301.06623, https://arxiv.org/abs/2301.06623. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06623.GegenbauerAndDesigns
public import Papers.arxiv_2301_06623.HermiteAndRolle

import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Delsarte–Yudin Universal Optimality Theorems (`Theorem 2m-1` and `Theorem generalth`)

Formalizes `Theorem \ref{2m-1}` (`main.tex:223–231`) and `Theorem \ref{generalth}`
(`main.tex:235–246`) of Sergiy Borodachov's paper *"Universal minima of potentials of certain
spherical designs contained in the fewest parallel hyperplanes"* (`arXiv:2301.06623`), proved
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2301.06623».theorem_2m_sub_1`: universal optimality of `D_m(ω)` for
  `m`-stiff configurations when `g^{(2m - 2)}` is convex (`Theorem \ref{2m-1}`).
* `Papers.«arxiv-2301.06623».sphericalGegenbauerPoly_coeff_two_mul_sub_two_div`: ratio
  `P_{2m}^{(d)}.coeff (2m - 2) / P_{2m}^{(d)}.coeff (2m) = -m(2m - 1)/(4m + d - 3)` from the
  Gegenbauer ODE.
* `Papers.«arxiv-2301.06623».theorem_generalth`: "skip one add two" universal optimality theorem
  (`Theorem \ref{generalth}`, `\eqref{sumsq}`, `\eqref{star}`).

## Source correspondence & errata
* `main.tex` lines 223–246. Source discrepancies: None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_06623

open Finset MeasureTheory Polynomial Quadrature Set
open InnerProductSpace (zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly)
open MvPolynomial (harmonicSubmodule sphericalHarmonicEquivLp sphericalHarmonicLpSubmodule
  zonalHarmonic_apply_eq_sum_orthonormalBasis)
open scoped RealInnerProductSpace

/-! ### 1. Potential Equality Helpers and `Theorem \ref{2m-1}` -/

private lemma potential_eq_coe_sum_eval_of_dot_subset {d N m : ℕ} {ω : Fin N → UnitSphere d}
    {g : ℝ → EReal} (hg : IsAdmissiblePotential g) {t : Fin m → ℝ}
    (htI : ∀ j, t j ∈ Set.Ioo (-1 : ℝ) 1) {z : UnitSphere d} (hz : dotSet ω z ⊆ Set.range t)
    {q : ℝ[X]} (hq : ∀ j : Fin m, q.eval (t j) = (g (t j)).toReal) :
    potential g ω z =
      ((∑ i : Fin N,
        q.eval ⟪(z : EuclideanSpace ℝ (Fin (d + 1))),
          (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ : ℝ) : EReal) := by
  have htop : ∀ i : Fin N,
      g ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ < ⊤ :=
    fun i ↦ by
      rcases hz ((mem_dotSet_iff ω z _).mpr ⟨i, rfl⟩) with ⟨j, hj⟩
      rw [← hj]
      exact hg.lt_top ⟨(htI j).1.le, (htI j).2⟩
  rw [potential_eq_coe_sum_of_lt_top hg ω htop]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hz ((mem_dotSet_iff ω z _).mpr ⟨i, rfl⟩) with ⟨j, hj⟩
  rw [← hj, hq j]

private lemma notMem_range_dot_of_not_subset_range {d N m : ℕ} {ω : Fin N → UnitSphere d}
    {t : Fin m → ℝ} {x : UnitSphere d} (hx : ¬ dotSet ω x ⊆ Set.range t) :
    ∃ i₀ : Fin N,
      ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (ω i₀ : EuclideanSpace ℝ (Fin (d + 1)))⟫ ∉
        Set.range t := by
  rw [Set.not_subset] at hx
  rcases hx with ⟨s, hs_dot, hs_not⟩
  rw [mem_dotSet_iff] at hs_dot
  rcases hs_dot with ⟨i₀, rfl⟩
  exact ⟨i₀, hs_not⟩

/-- **`Theorem \ref{2m-1}` (`main.tex` lines 223–231)**: for an `m`-stiff configuration `ω` on
`S^d` and an admissible potential `g` whose `(2m - 2)`-th derivative is convex on `(-1, 1)`,
every point `z ∈ D_m(ω)` minimizes `potential g ω` on `S^d` (and `infPotential g ω =
potential g ω z`). If `g^{(2m - 2)}` is strictly convex on `(-1, 1)`, only points of `D_m(ω)`
minimize `potential g ω` on `S^d`. -/
theorem theorem_2m_sub_1 {m d N : ℕ} {ω : Fin N → UnitSphere d} (hω : IsMStiff m ω)
    {g : ℝ → EReal} (hg : IsAdmissiblePotential g)
    (hreg : ∀ k < 2 * m - 2,
      DifferentiableOn ℝ (iteratedDeriv k (fun s ↦ (g s).toReal)) (Set.Ioo (-1 : ℝ) 1))
    (hconv : ConvexOn ℝ (Set.Ioo (-1 : ℝ) 1)
      (iteratedDeriv (2 * m - 2) (fun s ↦ (g s).toReal))) :
    (∀ z ∈ dualConfig m ω,
      IsMinOnSphere (potential g ω) z ∧ infPotential g ω = potential g ω z) ∧
      (StrictConvexOn ℝ (Set.Ioo (-1 : ℝ) 1)
        (iteratedDeriv (2 * m - 2) (fun s ↦ (g s).toReal)) →
        ∀ x : UnitSphere d, IsMinOnSphere (potential g ω) x → x ∈ dualConfig m ω) := by
  have hd : 1 ≤ d := hω.one_le_dim
  have hm : 1 ≤ m := hω.one_le_order
  have hdes : IsSphericalDesign d (2 * m - 1) ω := hω.isSphericalDesign
  let t := sphereGegenbauerZero d m
  have ht : StrictMono t := strictMono_sphereGegenbauerZero hd m
  have htI : ∀ j : Fin m, t j ∈ Set.Ioo (-1 : ℝ) 1 := sphereGegenbauerZero_mem_Ioo hd m
  let q := hermitePoly t (fun j ↦ (g (t j)).toReal)
    (fun j ↦ deriv (fun s ↦ (g s).toReal) (t j))
  have hq_deg : q.natDegree ≤ 2 * m - 1 := natDegree_hermitePoly_le t _ _
  have hq_eval : ∀ j : Fin m, q.eval (t j) = (g (t j)).toReal :=
    fun j ↦ eval_hermitePoly ht.injective _ _ j
  have hq_le : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ((q.eval s : ℝ) : EReal) ≤ g s :=
    hermite_le_of_convex_deriv hm ht htI hg hreg hconv
  have hconst : ∀ y : UnitSphere d,
      ∑ i : Fin N,
        q.eval ⟪(y : EuclideanSpace ℝ (Fin (d + 1))),
          (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
        gegenbauerZeroCoeff d q * (N : ℝ) :=
    fun y ↦ isSphericalDesign_sum_eval_inner_eq hd hdes hq_deg y
  have hdual_val : ∀ z ∈ dualConfig m ω,
      potential g ω z = ((gegenbauerZeroCoeff d q * (N : ℝ) : ℝ) : EReal) := by
    intro z hz
    have hdot := (proposition_mtight hω hz).1
    rw [potential_eq_coe_sum_eval_of_dot_subset hg htI hdot.le hq_eval, hconst z]
  have hlower : ∀ y : UnitSphere d,
      ((gegenbauerZeroCoeff d q * (N : ℝ) : ℝ) : EReal) ≤ potential g ω y := by
    intro y
    rw [← hconst y]
    exact sum_poly_le_potential q hq_le ω y
  refine ⟨fun z hz ↦ ?_, fun hstrict x hx ↦ ?_⟩
  · have hmin : IsMinOnSphere (potential g ω) z := (isMinOnSphere_iff _ _).mpr fun y ↦ by
      rw [hdual_val z hz]
      exact hlower y
    exact ⟨hmin, hmin.potential_eq_infPotential.symm⟩
  · obtain ⟨z₀, hz₀⟩ := hω.dualConfig_nonempty
    by_contra hx_not
    have hx_sub : ¬ dotSet ω x ⊆ Set.range t := by
      intro hsub
      apply hx_not
      rw [mem_dualConfig_iff]
      refine (Set.encard_le_encard hsub).trans ?_
      simpa [Set.image_univ] using (Set.encard_image_le t Set.univ).trans (by simp)
    obtain ⟨i₀, hi₀⟩ := notMem_range_dot_of_not_subset_range hx_sub
    have hlt_pt := hermite_lt_of_strictConvex_deriv hm ht htI hg hreg hstrict
      _ (sphere_inner_mem_Icc x (ω i₀)) hi₀
    have hlt_pot := sum_poly_lt_potential q hq_le ω ⟨i₀, hlt_pt⟩
    rw [hconst x, ← hdual_val z₀ hz₀] at hlt_pot
    exact ((isMinOnSphere_iff _ _).mp hx z₀).not_gt hlt_pot

/-! ### 2. Coefficient Ratio of `P_{2m}^{(d)}` and `Theorem \ref{generalth}` -/

/-- For `1 ≤ d` and `1 ≤ m`, the ratio of the `(2m - 2)`-th and `(2m)`-th coefficients of
`P_{2m}^{(d)}` equals `-m * (2m - 1) / (4m + d - 3)`. -/
theorem sphericalGegenbauerPoly_coeff_two_mul_sub_two_div {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    (sphericalGegenbauerPoly ℝ (d + 1) (2 * m)).coeff (2 * m - 2) /
        (sphericalGegenbauerPoly ℝ (d + 1) (2 * m)).coeff (2 * m) =
      -((m : ℝ) * (2 * (m : ℝ) - 1)) / (4 * (m : ℝ) + (d : ℝ) - 3) := by
  set P := sphericalGegenbauerPoly ℝ (d + 1) (2 * m)
  have hP_deg : P.natDegree = 2 * m :=
    natDegree_sphericalGegenbauerPoly ℝ (by omega : 2 ≤ d + 1) (2 * m)
  have hP_lc : P.coeff (2 * m) ≠ 0 := by
    rw [← hP_deg]
    exact leadingCoeff_ne_zero.mpr (fun h0 ↦ by rw [h0, natDegree_zero] at hP_deg; omega)
  have hode := congrArg (fun q : ℝ[X] ↦ q.coeff (2 * m - 2))
    (sphericalGegenbauerPoly_ode ℝ (D := d + 1) (by omega : 2 ≤ d + 1) (2 * m))
  have hc_P'' : P.derivative.derivative.coeff (2 * m - 2) =
      (2 * (m : ℝ)) * (2 * (m : ℝ) - 1) * P.coeff (2 * m) := by
    rw [coeff_derivative, coeff_derivative,
      show 2 * m - 2 + 1 = 2 * m - 1 by omega,
      show 2 * m - 1 + 1 = 2 * m by omega]
    push_cast [show 1 ≤ 2 * m by omega, show 2 ≤ 2 * m by omega]
    ring
  have hc_X2 : (X ^ 2 * P.derivative.derivative).coeff (2 * m - 2) =
      ((2 * (m : ℝ) - 2) * (2 * (m : ℝ) - 3)) * P.coeff (2 * m - 2) := by
    rcases lt_or_ge (2 * m - 2) 2 with hlt | hge
    · have hm1 : m = 1 := by omega
      subst hm1
      simp only [Nat.mul_one, Nat.sub_self, pow_two, mul_assoc, mul_coeff_zero, coeff_X_zero,
        zero_mul, Nat.cast_one]
      ring
    · obtain ⟨r, hr⟩ : ∃ r, 2 * m - 2 = r + 2 := ⟨2 * m - 4, by omega⟩
      rw [hr, pow_two, mul_assoc, coeff_X_mul, coeff_X_mul, coeff_derivative, coeff_derivative,
        show r + 1 + 1 = 2 * m - 2 by omega]
      have hm2 : (2 : ℕ) ≤ 2 * m := by omega
      have hm3 : (3 : ℕ) ≤ 2 * m := by omega
      have hcast1 : (r : ℝ) + 1 = 2 * (m : ℝ) - 3 := by
        have h : ((r + 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 3 := by
          rw [show r + 1 = 2 * m - 3 by omega, Nat.cast_sub hm3]
          push_cast
          ring
        push_cast at h
        exact h
      have hcast2 : (r : ℝ) + 2 = 2 * (m : ℝ) - 2 := by
        have h : ((r + 2 : ℕ) : ℝ) = 2 * (m : ℝ) - 2 := by
          rw [← hr, Nat.cast_sub hm2]
          push_cast
          ring
        push_cast at h
        exact h
      push_cast
      rw [hcast1]
      ring
  have hc_XP' : (C (((d + 1 : ℕ) : ℝ) - 1) * X * P.derivative).coeff (2 * m - 2) =
      (d : ℝ) * (2 * (m : ℝ) - 2) * P.coeff (2 * m - 2) := by
    rw [mul_assoc, coeff_C_mul, show ((d + 1 : ℕ) : ℝ) - 1 = (d : ℝ) by push_cast; ring]
    rcases eq_or_ne (2 * m - 2) 0 with h0 | hne
    · have hm1 : m = 1 := by omega
      subst hm1
      simp only [Nat.mul_one, Nat.sub_self, mul_coeff_zero, coeff_X_zero, Nat.cast_one]
      ring
    · obtain ⟨r, hr⟩ : ∃ r, 2 * m - 2 = r + 1 := ⟨2 * m - 3, by omega⟩
      rw [hr, coeff_X_mul, coeff_derivative, ← hr]
      have hm2 : (2 : ℕ) ≤ 2 * m := by omega
      have hcast1 : (r : ℝ) + 1 = 2 * (m : ℝ) - 2 := by
        have h : ((r + 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 2 := by
          rw [← hr, Nat.cast_sub hm2]
          push_cast
          ring
        push_cast at h
        exact h
      rw [hcast1]
      ring
  have hden_pos : (0 : ℝ) < 4 * (m : ℝ) + (d : ℝ) - 3 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hlin : (2 * (m : ℝ)) * (2 * (m : ℝ) - 1) * P.coeff (2 * m) +
      2 * (4 * (m : ℝ) + (d : ℝ) - 3) * P.coeff (2 * m - 2) = 0 := by
    rw [coeff_add, coeff_sub, sub_mul, one_mul, coeff_sub, hc_P'', hc_X2, hc_XP', coeff_C_mul,
      coeff_zero] at hode
    push_cast at hode
    linear_combination hode
  rw [div_eq_iff hP_lc, div_eq_mul_inv]
  have hden_ne : (4 * (m : ℝ) + (d : ℝ) - 3) ≠ 0 := hden_pos.ne'
  apply mul_left_cancel₀ hden_ne
  have hstep : (4 * (m : ℝ) + (d : ℝ) - 3) *
      (-((m : ℝ) * (2 * (m : ℝ) - 1)) * (4 * (m : ℝ) + (d : ℝ) - 3)⁻¹ * P.coeff (2 * m)) =
      -((m : ℝ) * (2 * (m : ℝ) - 1)) * P.coeff (2 * m) := by
    field_simp [hden_ne]
  rw [hstep]
  linarith

private lemma coeff_sphericalGegenbauerPoly_self_pos {d : ℕ} (hd : 1 ≤ d) (l : ℕ) :
    0 < (sphericalGegenbauerPoly ℝ (d + 1) l).coeff l := by
  induction l using Nat.strongRecOn with | ind l ih =>
  match l with
  | 0 | 1 => simp
  | k + 2 =>
    rw [sphericalGegenbauerPoly_add_two, coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_sphericalGegenbauerPoly_le ℝ (d + 1) k) (by omega)), mul_zero,
      sub_zero, mul_assoc, coeff_C_mul, coeff_X_mul]
    have hnum : (0 : ℝ) < 2 * (k : ℝ) + ((d + 1 : ℕ) : ℝ) := by positivity
    have hden : (0 : ℝ) < (k : ℝ) + ((d + 1 : ℕ) : ℝ) - 1 := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      push_cast; linarith
    exact mul_pos (div_pos hnum hden) (ih (k + 1) (by omega))

private lemma coeff_two_mul_sub_two_sq_prod {m : ℕ} (hm : 2 ≤ m) (t : Fin m → ℝ) :
    (∏ j : Fin m, (X - C (t j)) ^ 2).coeff (2 * m) = 1 ∧
      (∏ j : Fin m, (X - C (t j)) ^ 2).coeff (2 * m - 1) = -2 * ∑ j : Fin m, t j ∧
      (∏ j : Fin m, (X - C (t j)) ^ 2).coeff (2 * m - 2) =
        2 * (∑ j : Fin m, t j) ^ 2 - ∑ j : Fin m, t j ^ 2 := by
  have hgen : ∀ s : Finset (Fin m),
      let Q := ∏ j ∈ s, (X - C (t j)) ^ 2
      Q.natDegree = 2 * #s ∧
        Q.coeff (2 * #s) = 1 ∧
        (1 ≤ #s → Q.coeff (2 * #s - 1) = -2 * ∑ j ∈ s, t j) ∧
        (1 ≤ #s → Q.coeff (2 * #s - 2) =
          2 * (∑ j ∈ s, t j) ^ 2 - ∑ j ∈ s, t j ^ 2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      dsimp only at ih ⊢
      obtain ⟨hdeg, hc0, hc1, hc2⟩ := ih
      set Q := ∏ j ∈ s, (X - C (t j)) ^ 2
      have hmon : (∏ j ∈ insert a s, (X - C (t j)) ^ 2).Monic :=
        monic_prod_of_monic _ _ fun j _ ↦ (monic_X_sub_C (t j)).pow 2
      have hdeg' : (∏ j ∈ insert a s, (X - C (t j)) ^ 2).natDegree = 2 * #(insert a s) := by
        rw [Finset.prod_insert ha, natDegree_mul ((monic_X_sub_C (t a)).pow 2).ne_zero
          (monic_prod_of_monic _ _ fun j _ ↦ (monic_X_sub_C (t j)).pow 2).ne_zero,
          natDegree_pow, natDegree_X_sub_C, hdeg, Finset.card_insert_of_notMem ha]
        ring
      have hc0' : (∏ j ∈ insert a s, (X - C (t j)) ^ 2).coeff (2 * #(insert a s)) = 1 := by
        rw [← hdeg']; exact hmon.leadingCoeff
      have hsq : (X - C (t a)) ^ 2 = X ^ 2 - C (2 * t a) * X + C (t a ^ 2) := by
        simp only [map_mul, map_ofNat, map_pow]; ring
      have hmul_eq : (X - C (t a)) ^ 2 * Q =
          X ^ 2 * Q - C (2 * t a) * (X * Q) + C (t a ^ 2) * Q := by
        rw [hsq]; ring
      have hQ1 : Q.coeff (2 * #s + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have hX2 : ∀ n, (X ^ 2 * Q).coeff (n + 2) = Q.coeff n := fun n ↦ by
        rw [pow_two, mul_assoc, coeff_X_mul, coeff_X_mul]
      refine ⟨hdeg', hc0', fun _ ↦ ?_, fun _ ↦ ?_⟩
      · rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, hmul_eq,
          show 2 * (#s + 1) - 1 = 2 * #s + 1 by omega, coeff_add, coeff_sub, coeff_C_mul,
          coeff_C_mul, hQ1]
        rcases Nat.eq_zero_or_pos #s with hs0 | hspos
        · have hs_emp := Finset.card_eq_zero.mp hs0
          subst hs_emp
          simp [Q]
        · have hstep1 : 2 * #s + 1 = (2 * #s - 1) + 2 := by omega
          have hstep2 : 2 * #s + 1 = (2 * #s) + 1 := by omega
          rw [hstep1, hX2, ← hstep1, hstep2, coeff_X_mul, hc0, hc1 hspos, Finset.sum_insert ha]
          ring
      · rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, hmul_eq,
          show 2 * (#s + 1) - 2 = 2 * #s by omega, coeff_add, coeff_sub, coeff_C_mul,
          coeff_C_mul]
        rcases Nat.eq_zero_or_pos #s with hs0 | hspos
        · have hs_emp := Finset.card_eq_zero.mp hs0
          subst hs_emp
          simp only [Finset.card_empty, Nat.mul_zero, Finset.sum_insert ha, Finset.sum_empty,
            add_zero, Q, Finset.prod_empty, mul_one, coeff_X_pow, coeff_X_zero, coeff_one]
          norm_num; ring
        · have hstep1 : 2 * #s = (2 * #s - 2) + 2 := by omega
          have hstep2 : 2 * #s = (2 * #s - 1) + 1 := by omega
          rw [hstep1, hX2, ← hstep1, hstep2, coeff_X_mul, ← hstep2, hc0, hc1 hspos, hc2 hspos,
            Finset.sum_insert ha, Finset.sum_insert ha]
          ring
  obtain ⟨_, hc0, hc1, hc2⟩ := hgen Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin] at hc0 hc1 hc2
  exact ⟨hc0, hc1 (by omega), hc2 (by omega)⟩

private lemma poly_eq_sum_gegenbauer {d n : ℕ} (hd : 1 ≤ d) {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    ∃ a : Fin (n + 1) → ℝ,
      p = ∑ k : Fin (n + 1), C (a k) * sphericalGegenbauerPoly ℝ (d + 1) k.1 := by
  induction n generalizing p with
  | zero =>
    refine ⟨fun _ ↦ p.coeff 0, ?_⟩
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, sphericalGegenbauerPoly_zero, mul_one]
    exact eq_C_of_natDegree_le_zero hp
  | succ n ih =>
    set Pm := sphericalGegenbauerPoly ℝ (d + 1) (n + 1)
    have hPm_deg : Pm.natDegree = n + 1 :=
      natDegree_sphericalGegenbauerPoly ℝ (by omega : 2 ≤ d + 1) (n + 1)
    have hPm_lc : Pm.coeff (n + 1) ≠ 0 :=
      (coeff_sphericalGegenbauerPoly_self_pos hd (n + 1)).ne'
    set c : ℝ := p.coeff (n + 1) / Pm.coeff (n + 1)
    set r : ℝ[X] := p - C c * Pm
    have hr_deg : r.natDegree ≤ n := by
      have hr_le : r.natDegree ≤ n + 1 :=
        (natDegree_sub_le _ _).trans (max_le hp ((natDegree_C_mul_le _ _).trans hPm_deg.le))
      have hr_c : r.coeff (n + 1) = 0 := by
        change (p - C c * Pm).coeff (n + 1) = 0
        rw [coeff_sub, coeff_C_mul, div_mul_cancel₀ _ hPm_lc, sub_self]
      by_contra hlt
      push Not at hlt
      have heq : r.natDegree = n + 1 := le_antisymm hr_le hlt
      have hne : r ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at heq; omega
      have hrc := leadingCoeff_ne_zero.mpr hne
      rw [leadingCoeff, heq] at hrc
      exact hrc hr_c
    obtain ⟨b, hb⟩ := ih hr_deg
    let a : Fin (n + 2) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) b c
    refine ⟨a, ?_⟩
    rw [Fin.sum_univ_castSucc]
    have hinit : (∑ k : Fin (n + 1), C (a k.castSucc) *
        sphericalGegenbauerPoly ℝ (d + 1) k.castSucc.1) = r := by
      rw [hb]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [a]
    have hlast : C (a (Fin.last (n + 1))) *
        sphericalGegenbauerPoly ℝ (d + 1) (Fin.last (n + 1)).1 = C c * Pm := by
      simp [a, Pm]
    rw [hinit, hlast]
    simp [r]

private lemma gegenbauerZeroCoeff_eq_coeff_zero_of_expansion {d n : ℕ} (hd : 1 ≤ d)
    (a : Fin (n + 1) → ℝ) :
    gegenbauerZeroCoeff d (∑ k : Fin (n + 1), C (a k) * sphericalGegenbauerPoly ℝ (d + 1) k.1) =
      a 0 := by
  have hsum_eval :
      (∑ k : Fin (n + 1), C (a k) * sphericalGegenbauerPoly ℝ (d + 1) k.1) =
        C (a 0) * sphericalGegenbauerPoly ℝ (d + 1) 0 +
          ∑ k : Fin n, C (a k.succ) * sphericalGegenbauerPoly ℝ (d + 1) k.succ.1 :=
    Fin.sum_univ_succ _
  rw [hsum_eval, gegenbauerZeroCoeff_add hd, gegenbauerZeroCoeff_C_mul,
    sphericalGegenbauerPoly_zero, gegenbauerZeroCoeff_one hd, mul_one]
  have hzero : gegenbauerZeroCoeff d
      (∑ k : Fin n, C (a k.succ) * sphericalGegenbauerPoly ℝ (d + 1) k.succ.1) = 0 := by
    have hcont : ∀ k : Fin n,
        ContinuousOn (fun t ↦ (C (a k.succ) * sphericalGegenbauerPoly ℝ (d + 1) k.succ.1).eval t)
          (Set.Icc (-1 : ℝ) 1) :=
      fun k ↦ (C (a k.succ) * sphericalGegenbauerPoly ℝ (d + 1) k.succ.1).continuous.continuousOn
    have hint : ∀ k : Fin n,
        IntervalIntegrable
          (fun t ↦ gegenbauerWeight d t *
            (C (a k.succ) * sphericalGegenbauerPoly ℝ (d + 1) k.succ.1).eval t)
          volume (-1) 1 :=
      fun k ↦ intervalIntegrable_gegenbauerWeight_mul hd (hcont k)
    rw [gegenbauerZeroCoeff_def]
    have hcongr :
        (fun t ↦ gegenbauerWeight d t *
          (∑ k : Fin n, C (a k.succ) * sphericalGegenbauerPoly ℝ (d + 1) k.succ.1).eval t) =
          fun t ↦ ∑ k : Fin n,
            (gegenbauerWeight d t *
              (C (a k.succ) * sphericalGegenbauerPoly ℝ (d + 1) k.succ.1).eval t) := by
      ext t
      rw [eval_finsetSum, Finset.mul_sum]
    rw [hcongr, intervalIntegral.integral_finsetSum (fun k _ ↦ hint k)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hterm : ∫ t in (-1 : ℝ)..1, gegenbauerWeight d t *
        (C (a k.succ) * sphericalGegenbauerPoly ℝ (d + 1) k.succ.1).eval t =
        gegenbauerZeroCoeff d (C (a k.succ) * sphericalGegenbauerPoly ℝ (d + 1) k.succ.1) := by
      rw [gegenbauerZeroCoeff_def]
    rw [hterm, gegenbauerZeroCoeff_C_mul,
      gegenbauerZeroCoeff_sphericalGegenbauerPoly_eq_zero hd (Fin.val_succ k ▸ Nat.succ_pos k.1),
      mul_zero]
  rw [hzero, add_zero]

private lemma coeff_sphericalGegenbauerPoly_odd_eq_zero {d k j : ℕ} (hk : k % 2 ≠ j % 2) :
    (sphericalGegenbauerPoly ℝ (d + 1) k).coeff j = 0 := by
  have h1 := congrArg (fun q : ℝ[X] ↦ q.coeff j)
    (sphericalGegenbauerPoly_comp_neg_X ℝ (d + 1) k)
  have hcomp : ∀ (p : ℝ[X]) (m : ℕ), (p.comp (-X)).coeff m = (-1 : ℝ) ^ m * p.coeff m := by
    intro p m
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [add_comp, hp, hq, mul_add]
    | monomial n c =>
      rw [monomial_comp, show (-X : ℝ[X]) ^ n = C ((-1 : ℝ) ^ n) * X ^ n by
        rw [show (-X : ℝ[X]) = C (-1 : ℝ) * X by simp, mul_pow, ← map_pow],
        ← mul_assoc, ← map_mul, C_mul_X_pow_eq_monomial]
      simp only [coeff_monomial, Finsupp.single_apply]
      split_ifs with h <;> [subst h; skip] <;> ring
  rw [hcomp, smul_eq_C_mul, coeff_C_mul] at h1
  have hsign : (-1 : ℝ) ^ j = -((-1 : ℝ) ^ k) := by
    rcases Nat.even_or_odd j with ⟨r, hr⟩ | ⟨r, hr⟩ <;>
      rcases Nat.even_or_odd k with ⟨s, hs⟩ | ⟨s, hs⟩ <;> (try omega) <;>
      (rw [hr, hs]; simp [pow_add, pow_mul, ← mul_pow])
  rw [hsign] at h1
  have h2 : (2 : ℝ) * ((-1 : ℝ) ^ k * (sphericalGegenbauerPoly ℝ (d + 1) k).coeff j) = 0 := by
    linear_combination -h1
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left two_ne_zero)).resolve_left
    (pow_ne_zero k (by norm_num))

private lemma gegenbauer_coeff_two_mul_sub_two_pos_of_sq_prod {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m)
    {t : Fin m → ℝ}
    (hsum2 : ∑ j : Fin m, t j ^ 2 - 2 * (∑ j : Fin m, t j) ^ 2 <
      ((m : ℝ) * (2 * (m : ℝ) - 1)) / (4 * (m : ℝ) + (d : ℝ) - 3)) :
    ∃ a : Fin (2 * m + 1) → ℝ,
      (∏ j : Fin m, (X - C (t j)) ^ 2) =
        ∑ k : Fin (2 * m + 1), C (a k) * sphericalGegenbauerPoly ℝ (d + 1) k.1 ∧
      gegenbauerZeroCoeff d (∏ j : Fin m, (X - C (t j)) ^ 2) = a 0 ∧
      0 < a ⟨2 * m - 2, by omega⟩ := by
  set Q : ℝ[X] := ∏ j : Fin m, (X - C (t j)) ^ 2
  have hQ_deg : Q.natDegree ≤ 2 * m :=
    (natDegree_prod_le _ _).trans (by simp [mul_comm])
  obtain ⟨a, ha⟩ := poly_eq_sum_gegenbauer (d := d) (n := 2 * m) hd hQ_deg
  have ha0 : gegenbauerZeroCoeff d Q = a 0 := by
    conv_lhs => rw [ha]
    exact gegenbauerZeroCoeff_eq_coeff_zero_of_expansion hd a
  obtain ⟨hc2m, _, hc2m2⟩ := coeff_two_mul_sub_two_sq_prod hm t
  set Pm2 := sphericalGegenbauerPoly ℝ (d + 1) (2 * m)
  set Pm0 := sphericalGegenbauerPoly ℝ (d + 1) (2 * m - 2)
  have hcQ_2m : Q.coeff (2 * m) = a ⟨2 * m, by omega⟩ * Pm2.coeff (2 * m) := by
    conv_lhs => rw [ha]
    rw [finsetSum_coeff, Finset.sum_eq_single ⟨2 * m, by omega⟩]
    · simp [Pm2]
    · intro k _ hk
      have hdeg_k : (sphericalGegenbauerPoly ℝ (d + 1) k.1).natDegree < 2 * m :=
        (natDegree_sphericalGegenbauerPoly_le ℝ (d + 1) k.1).trans_lt
          (Nat.lt_of_le_of_ne (by omega) (fun heq ↦ hk (Fin.ext heq)))
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt hdeg_k, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hcQ_2m2 : Q.coeff (2 * m - 2) =
      a ⟨2 * m, by omega⟩ * Pm2.coeff (2 * m - 2) +
        a ⟨2 * m - 2, by omega⟩ * Pm0.coeff (2 * m - 2) := by
    conv_lhs => rw [ha]
    rw [finsetSum_coeff]
    have hkill : ∀ k : Fin (2 * m + 1), k ≠ ⟨2 * m, by omega⟩ → k ≠ ⟨2 * m - 2, by omega⟩ →
        (C (a k) * sphericalGegenbauerPoly ℝ (d + 1) k.1).coeff (2 * m - 2) = 0 := by
      intro k hk1 hk2
      rw [coeff_C_mul]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk2) with hlt | hgt
      · have hdeg_k : (sphericalGegenbauerPoly ℝ (d + 1) k.1).natDegree < 2 * m - 2 :=
          (natDegree_sphericalGegenbauerPoly_le ℝ (d + 1) k.1).trans_lt hlt
        exact mul_eq_zero_of_right _ (coeff_eq_zero_of_natDegree_lt hdeg_k)
      · have hk1' : k.1 ≠ 2 * m := fun heq ↦ hk1 (Fin.ext heq)
        have hk2' : (2 * m - 2) < k.1 := hgt
        have hk_lt : k.1 < 2 * m + 1 := k.isLt
        have hk_eq : k.1 = 2 * m - 1 := by omega
        have hodd : k.1 % 2 ≠ (2 * m - 2) % 2 := by omega
        exact mul_eq_zero_of_right _ (coeff_sphericalGegenbauerPoly_odd_eq_zero hodd)
    let k2m : Fin (2 * m + 1) := ⟨2 * m, by omega⟩
    let k2m2 : Fin (2 * m + 1) := ⟨2 * m - 2, by omega⟩
    have hne : k2m2 ≠ k2m := by simp [k2m, k2m2, Fin.ext_iff]; omega
    have hsplit :
        ∑ k : Fin (2 * m + 1), (C (a k) * sphericalGegenbauerPoly ℝ (d + 1) k.1).coeff (2 * m - 2) =
          (C (a k2m) * Pm2).coeff (2 * m - 2) + (C (a k2m2) * Pm0).coeff (2 * m - 2) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k2m),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k2m2⟩)]
      have hzero : ∑ k ∈ (Finset.univ.erase k2m).erase k2m2,
          (C (a k) * sphericalGegenbauerPoly ℝ (d + 1) k.1).coeff (2 * m - 2) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ hkill k
          (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1
      rw [hzero, add_zero]
    rw [hsplit, coeff_C_mul, coeff_C_mul]
  have hPm2_pos : 0 < Pm2.coeff (2 * m) := coeff_sphericalGegenbauerPoly_self_pos hd (2 * m)
  have hPm0_pos : 0 < Pm0.coeff (2 * m - 2) := coeff_sphericalGegenbauerPoly_self_pos hd (2 * m - 2)
  have ha2m_eq : a ⟨2 * m, by omega⟩ = (Pm2.coeff (2 * m))⁻¹ := by
    rw [hc2m] at hcQ_2m
    exact eq_inv_of_mul_eq_one_left hcQ_2m.symm
  have hratio := sphericalGegenbauerPoly_coeff_two_mul_sub_two_div hd (by omega : 1 ≤ m)
  have ha_mul : a ⟨2 * m - 2, by omega⟩ * Pm0.coeff (2 * m - 2) =
      ((m : ℝ) * (2 * (m : ℝ) - 1)) / (4 * (m : ℝ) + (d : ℝ) - 3) -
        (∑ j : Fin m, t j ^ 2 - 2 * (∑ j : Fin m, t j) ^ 2) := by
    rw [hc2m2] at hcQ_2m2
    rw [ha2m_eq] at hcQ_2m2
    change 2 * (∑ j : Fin m, t j) ^ 2 - ∑ j : Fin m, t j ^ 2 =
      (Pm2.coeff (2 * m))⁻¹ * Pm2.coeff (2 * m - 2) +
        a ⟨2 * m - 2, by omega⟩ * Pm0.coeff (2 * m - 2) at hcQ_2m2
    have h1 : (Pm2.coeff (2 * m))⁻¹ * Pm2.coeff (2 * m - 2) =
        -(((m : ℝ) * (2 * (m : ℝ) - 1)) / (4 * (m : ℝ) + (d : ℝ) - 3)) := by
      rw [inv_mul_eq_div, hratio, neg_div]
    linarith
  refine ⟨a, ha, ha0, ?_⟩
  have hpos_rhs : 0 < a ⟨2 * m - 2, by omega⟩ * Pm0.coeff (2 * m - 2) := by
    rw [ha_mul]; linarith
  exact (mul_pos_iff_of_pos_right hPm0_pos).mp hpos_rhs

private lemma sum_sum_sphericalGegenbauerPoly_eq_zero_of_mem_indexSet {d N : ℕ} (hd : 1 ≤ d)
    {k : ℕ} {ω : Fin N → UnitSphere d} (hk : k ∈ indexSet ω) (y : UnitSphere d) :
    ∑ i : Fin N,
      (sphericalGegenbauerPoly ℝ (d + 1) k).eval
        ⟪(y : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 0 := by
  rw [mem_indexSet_iff] at hk
  let b := stdOrthonormalBasis ℝ (sphericalHarmonicLpSubmodule (Fin (d + 1)) k)
  let Y := fun m ↦ ((sphericalHarmonicEquivLp k).symm (b m) : C(UnitSphere d, ℝ))
  have hpt : ∀ i j : Fin N,
      (Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ k) : ℝ) *
          (sphericalGegenbauerPoly ℝ (d + 1) k).eval
            ⟪(ω i : EuclideanSpace ℝ (Fin (d + 1))),
              (ω j : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
        ∑ m, Y m (ω i) * Y m (ω j) := fun i j ↦ by
    have h1 := (zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly
      (D := d + 1) (by omega) k (ω j) (ω i)).symm.trans
      (zonalHarmonic_apply_eq_sum_orthonormalBasis k b (ω j) (ω i))
    refine h1.trans (Finset.sum_congr rfl fun m _ ↦ ?_)
    rw [mul_comm]
  have hsum_sq :
      ∑ m, (∑ i : Fin N, Y m (ω i)) ^ 2 = 0 := by
    have hmul :
        ∑ m, (∑ i : Fin N, Y m (ω i)) ^ 2 =
          (Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ k) : ℝ) *
            ∑ i : Fin N, ∑ j : Fin N,
              (sphericalGegenbauerPoly ℝ (d + 1) k).eval
                ⟪(ω i : EuclideanSpace ℝ (Fin (d + 1))),
                  (ω j : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
      calc
        ∑ m, (∑ i : Fin N, Y m (ω i)) ^ 2
            = ∑ m, ∑ i : Fin N, ∑ j : Fin N, Y m (ω i) * Y m (ω j) := by
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [sq, Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
        _ = ∑ i : Fin N, ∑ m, ∑ j : Fin N, Y m (ω i) * Y m (ω j) := Finset.sum_comm
        _ = ∑ i : Fin N, ∑ j : Fin N, ∑ m, Y m (ω i) * Y m (ω j) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ i : Fin N, ∑ j : Fin N,
              (Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ k) : ℝ) *
                (sphericalGegenbauerPoly ℝ (d + 1) k).eval
                  ⟪(ω i : EuclideanSpace ℝ (Fin (d + 1))),
                    (ω j : EuclideanSpace ℝ (Fin (d + 1)))⟫ :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (hpt i j).symm
        _ = (Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ k) : ℝ) *
              ∑ i : Fin N, ∑ j : Fin N,
                (sphericalGegenbauerPoly ℝ (d + 1) k).eval
                  ⟪(ω i : EuclideanSpace ℝ (Fin (d + 1))),
                    (ω j : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
            simp_rw [← Finset.mul_sum]
    rw [hmul, hk.2, mul_zero]
  have hY0 : ∀ m, ∑ i : Fin N, Y m (ω i) = 0 := by
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_sq
    intro m; exact sq_eq_zero_iff.mp (hall m (Finset.mem_univ m))
  have hcongr : (fun i : Fin N ↦
      (Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ k) : ℝ) *
        (sphericalGegenbauerPoly ℝ (d + 1) k).eval
          ⟪(y : EuclideanSpace ℝ (Fin (d + 1))),
            (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫) =
      fun i : Fin N ↦ ∑ m, Y m (ω i) * Y m y := by
    ext i
    have h1 := (zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly
      (D := d + 1) (by omega) k (ω i) y).symm.trans
      (zonalHarmonic_apply_eq_sum_orthonormalBasis k b (ω i) y)
    refine h1.trans (Finset.sum_congr rfl fun m _ ↦ ?_)
    dsimp only [Y]; rw [mul_comm]
  have hprod0 :
      (Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ k) : ℝ) *
        ∑ i : Fin N,
          (sphericalGegenbauerPoly ℝ (d + 1) k).eval
            ⟪(y : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 0 := by
    rw [Finset.mul_sum, hcongr, Finset.sum_comm]
    exact Finset.sum_eq_zero fun m _ ↦ by rw [← Finset.sum_mul, hY0 m, zero_mul]
  have hfin_pos : (0 : ℝ) < Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ k) := by
    have : Nonempty (Fin (d + 1)) := ⟨0⟩
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one (by omega : k ≤ 1), Fintype.card_fin]
      rw [Nat.multichoose_eq]; exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    · obtain ⟨e, rfl⟩ : ∃ e, k = e + 2 := ⟨k - 2, by omega⟩
      rw [MvPolynomial.finrank_harmonicSubmodule_add_two, Fintype.card_fin,
        Nat.multichoose_eq, Nat.multichoose_eq]
      have h1 : d + 1 + (e + 2) - 1 = d + e + 2 := by omega
      have h2 : d + 1 + e - 1 = d + e := by omega
      have hstep1 : (d + e).choose e ≤ (d + e + 1).choose (e + 1) := by
        rw [Nat.choose_succ_succ (d + e) e]
        exact Nat.le_add_right _ _
      have hstep2 : (d + e + 1).choose (e + 1) < (d + e + 2).choose (e + 2) := by
        rw [Nat.choose_succ_succ (d + e + 1) (e + 1)]
        exact Nat.lt_add_of_pos_right (Nat.choose_pos (by omega))
      rw [h1, h2]
      exact Nat.cast_pos.mpr (Nat.sub_pos_of_lt (lt_of_le_of_lt hstep1 hstep2))
  exact (mul_eq_zero.mp hprod0).resolve_left hfin_pos.ne'

private lemma sum_gegenbauerExpansion_eq_of_indexSet {d n N : ℕ} (hd : 1 ≤ d)
    {ω : Fin N → UnitSphere d} (a : Fin (n + 1) → ℝ)
    (hidx : ∀ k : Fin (n + 1), k.1 ≠ 0 → a k ≠ 0 → k.1 ∈ indexSet ω) (y : UnitSphere d) :
    ∑ i : Fin N,
        (∑ k : Fin (n + 1), C (a k) * sphericalGegenbauerPoly ℝ (d + 1) k.1).eval
          ⟪(y : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
      a 0 * (N : ℝ) := by
  have hsum_swap :
      ∑ i : Fin N,
          (∑ k : Fin (n + 1), C (a k) * sphericalGegenbauerPoly ℝ (d + 1) k.1).eval
            ⟪(y : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
        ∑ k : Fin (n + 1), a k * ∑ i : Fin N,
          (sphericalGegenbauerPoly ℝ (d + 1) k.1).eval
            ⟪(y : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
    have hinner : ∀ i : Fin N,
        (∑ k : Fin (n + 1), C (a k) * sphericalGegenbauerPoly ℝ (d + 1) k.1).eval
          ⟪(y : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
          ∑ k : Fin (n + 1), a k * (sphericalGegenbauerPoly ℝ (d + 1) k.1).eval
            ⟪(y : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
      intro i
      simp only [eval_finsetSum, eval_mul, eval_C]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hsum_swap, Fin.sum_univ_succ]
  simp only [Fin.val_zero, sphericalGegenbauerPoly_zero, eval_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have htail : ∑ k : Fin n, a k.succ * ∑ i : Fin N,
      (sphericalGegenbauerPoly ℝ (d + 1) k.succ.1).eval
        ⟪(y : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hak : a k.succ = 0
    · rw [hak, zero_mul]
    · rw [sum_sum_sphericalGegenbauerPoly_eq_zero_of_mem_indexSet hd
        (hidx k.succ (Nat.succ_ne_zero k.1) hak), mul_zero]
  rw [htail, add_zero]

/-- **`Theorem \ref{generalth}` (`main.tex` lines 235–246, "skip one add two")**: for `1 ≤ d`,
`2 ≤ m`, `1 ≤ N`, `ω : Fin N → UnitSphere d` whose index set contains
`{1, ..., 2m} \ {2m - 2}`, strictly increasing nodes `-1 < t_0 < ... < t_{m-1} < 1` satisfying
`∑ t_j < t_{m-1} / 2` and `∑ t_j^2 - 2 (∑ t_j)^2 < m(2m - 1)/(4m + d - 3)`, and nonempty
`D := {x : UnitSphere d | dotSet ω x ⊆ Set.range t}`, any admissible potential `g` with
nonnegative derivatives `g^{(2m - 2)}, g^{(2m - 1)}, g^{(2m)}` on `(-1, 1)` attains its sphere
minimum at every `x* ∈ D`. If `g^{(2m)} > 0` on `(-1, 1)`, only points of `D` achieve this
minimum. -/
theorem theorem_generalth {d m N : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m)
    (ω : Fin N → UnitSphere d)
    (hidx : ∀ k ∈ Set.Icc 1 (2 * m), k ≠ 2 * m - 2 → k ∈ indexSet ω)
    (t : Fin m → ℝ) (ht : StrictMono t) (htI : ∀ j, t j ∈ Set.Ioo (-1 : ℝ) 1)
    (hsum1 : ∑ j : Fin m, t j < t ⟨m - 1, by omega⟩ / 2)
    (hsum2 : ∑ j : Fin m, t j ^ 2 - 2 * (∑ j : Fin m, t j) ^ 2 <
      ((m : ℝ) * (2 * (m : ℝ) - 1)) / (4 * (m : ℝ) + (d : ℝ) - 3))
    (hD_ne : ({x : UnitSphere d | dotSet ω x ⊆ Set.range t} : Set (UnitSphere d)).Nonempty)
    {g : ℝ → EReal} (hg : IsAdmissiblePotential g)
    (hreg : ∀ k < 2 * m,
      DifferentiableOn ℝ (iteratedDeriv k (fun s ↦ (g s).toReal)) (Set.Ioo (-1 : ℝ) 1))
    (hnonneg2 : ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
      0 ≤ iteratedDeriv (2 * m - 2) (fun s ↦ (g s).toReal) s)
    (hnonneg1 : ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
      0 ≤ iteratedDeriv (2 * m - 1) (fun s ↦ (g s).toReal) s)
    (hnonneg0 : ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
      0 ≤ iteratedDeriv (2 * m) (fun s ↦ (g s).toReal) s) :
    let D := {x : UnitSphere d | dotSet ω x ⊆ Set.range t}
    (∀ xstar ∈ D, IsMinOnSphere (potential g ω) xstar ∧ infPotential g ω = potential g ω xstar) ∧
      ((∀ s ∈ Set.Ioo (-1 : ℝ) 1, 0 < iteratedDeriv (2 * m) (fun s ↦ (g s).toReal) s) →
        ∀ x : UnitSphere d, IsMinOnSphere (potential g ω) x → x ∈ D) := by
  intro D
  let h : ℝ[X] := hermitePoly t (fun j ↦ (g (t j)).toReal)
    (fun j ↦ deriv (fun s ↦ (g s).toReal) (t j))
  let Q : ℝ[X] := ∏ j : Fin m, (X - C (t j)) ^ 2
  have hh_deg : h.natDegree ≤ 2 * m - 1 := natDegree_hermitePoly_le t _ _
  obtain ⟨b, hb_eq⟩ := poly_eq_sum_gegenbauer (d := d) (n := 2 * m - 1) hd hh_deg
  obtain ⟨c, hc_eq, _, hc_pos⟩ := gegenbauer_coeff_two_mul_sub_two_pos_of_sq_prod hd hm hsum2
  set Pm0 := sphericalGegenbauerPoly ℝ (d + 1) (2 * m - 2)
  have hPm0_pos : 0 < Pm0.coeff (2 * m - 2) := coeff_sphericalGegenbauerPoly_self_pos hd (2 * m - 2)
  have hh_nonneg : 0 ≤ h.coeff (2 * m - 2) :=
    coeff_two_mul_sub_two_hermite_nonneg hm ht htI hsum1 hg hreg hnonneg2 hnonneg1
  have hb_nonneg : 0 ≤ b ⟨2 * m - 2, by omega⟩ := by
    have hc_coeff : h.coeff (2 * m - 2) = b ⟨2 * m - 2, by omega⟩ * Pm0.coeff (2 * m - 2) := by
      conv_lhs => rw [hb_eq]
      rw [finsetSum_coeff]
      have hkill : ∀ k : Fin (2 * m - 1 + 1), k ≠ ⟨2 * m - 2, by omega⟩ →
          (C (b k) * sphericalGegenbauerPoly ℝ (d + 1) k.1).coeff (2 * m - 2) = 0 := by
        intro k hk
        rw [coeff_C_mul]
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with hlt | hgt
        · exact mul_eq_zero_of_right _ (coeff_eq_zero_of_natDegree_lt
            ((natDegree_sphericalGegenbauerPoly_le ℝ (d + 1) k.1).trans_lt hlt))
        · have hk_lt : k.1 < 2 * m - 1 + 1 := k.isLt
          have hlt2 : 2 * m - 2 < k.1 := hgt
          have hk_eq : k.1 = 2 * m - 1 := by omega
          exact mul_eq_zero_of_right _ (coeff_sphericalGegenbauerPoly_odd_eq_zero (by omega))
      rw [Finset.sum_eq_single ⟨2 * m - 2, by omega⟩ (fun k _ hk ↦ hkill k hk)
        (fun hmem ↦ absurd (Finset.mem_univ _) hmem), coeff_C_mul]
    rw [hc_coeff] at hh_nonneg
    exact (mul_nonneg_iff_of_pos_right hPm0_pos).mp hh_nonneg
  let α : ℝ := -(b ⟨2 * m - 2, by omega⟩ / c ⟨2 * m - 2, by omega⟩)
  have hα_nonpos : α ≤ 0 := neg_nonpos.mpr (div_nonneg hb_nonneg hc_pos.le)
  let q : ℝ[X] := h + C α * Q
  let a : Fin (2 * m + 1) → ℝ := fun k ↦
    (if hk : k.1 ≤ 2 * m - 1 then b ⟨k.1, by omega⟩ else 0) + α * c k
  have hq_exp : q = ∑ k : Fin (2 * m + 1), C (a k) * sphericalGegenbauerPoly ℝ (d + 1) k.1 := by
    have hsplit_h : h =
        ∑ k : Fin (2 * m + 1),
          C (if hk : k.1 ≤ 2 * m - 1 then b ⟨k.1, by omega⟩ else 0) *
            sphericalGegenbauerPoly ℝ (d + 1) k.1 := by
      have hsucc := Fin.sum_univ_castSucc (n := 2 * m)
        (fun k : Fin (2 * m + 1) ↦
          C (if hk : k.1 ≤ 2 * m - 1 then b ⟨k.1, by omega⟩ else 0) *
            sphericalGegenbauerPoly ℝ (d + 1) k.1)
      rw [hsucc]
      simp only [Fin.val_castSucc, Fin.val_last, show ¬ (2 * m ≤ 2 * m - 1) by omega,
        ↓reduceDIte, map_zero, zero_mul, add_zero]
      rw [hb_eq]
      let e : Fin (2 * m - 1 + 1) ≃ Fin (2 * m) := finCongr (by omega)
      refine Fintype.sum_equiv e _ _ fun k ↦ ?_
      have hk : k.1 ≤ 2 * m - 1 := by omega
      have hcast : (e k).1 = k.1 := rfl
      simp only [hcast, hk, ↓reduceDIte]
    have hmul_c : C α * Q = ∑ k : Fin (2 * m + 1), C (α * c k) *
        sphericalGegenbauerPoly ℝ (d + 1) k.1 := by
      rw [show Q = ∏ j : Fin m, (X - C (t j)) ^ 2 from rfl, hc_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_assoc, ← map_mul]
    dsimp only [q]
    rw [hsplit_h, hmul_c, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [a, map_add, add_mul]
  have ha_2m2 : a ⟨2 * m - 2, by omega⟩ = 0 := by
    have hk' : (⟨2 * m - 2, by omega⟩ : Fin (2 * m + 1)).1 ≤ 2 * m - 1 := by dsimp; omega
    dsimp only [a, α]
    simp only [hk', ↓reduceDIte]
    have hfin : (⟨(⟨2 * m - 2, by omega⟩ : Fin (2 * m + 1)).1, by omega⟩ :
        Fin (2 * m - 1 + 1)) = ⟨2 * m - 2, by omega⟩ := rfl
    rw [hfin]
    field_simp [hc_pos.ne']
    ring
  have hq_const : ∀ y : UnitSphere d,
      ∑ i : Fin N,
        q.eval ⟪(y : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
        a 0 * (N : ℝ) := by
    intro y
    rw [hq_exp]
    refine sum_gegenbauerExpansion_eq_of_indexSet hd a (fun k hk0 hak ↦ ?_) y
    refine hidx k.1 ⟨by omega, by omega⟩ (fun hk_bad ↦ hak ?_)
    have heq : k = ⟨2 * m - 2, by omega⟩ := Fin.ext hk_bad
    rw [heq, ha_2m2]
  have hq_eval : ∀ j : Fin m, q.eval (t j) = (g (t j)).toReal := fun j ↦ by
    have hQj : Q.eval (t j) = 0 := by
      dsimp only [Q]
      rw [eval_prod, Finset.prod_eq_zero (Finset.mem_univ j)]
      simp
    dsimp only [q]
    rw [eval_add, eval_mul, eval_C, hQj, mul_zero, add_zero]
    exact eval_hermitePoly ht.injective _ _ j
  have hq_le : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ((q.eval s : ℝ) : EReal) ≤ g s :=
    hermite_add_sq_prod_le_of_nonneg_deriv hm ht htI hα_nonpos hg hreg hnonneg0
  have hD_val : ∀ xstar ∈ D,
      potential g ω xstar = ((a 0 * (N : ℝ) : ℝ) : EReal) := fun xstar hx ↦ by
    rw [potential_eq_coe_sum_eval_of_dot_subset hg htI hx hq_eval, hq_const xstar]
  have hlower : ∀ y : UnitSphere d,
      ((a 0 * (N : ℝ) : ℝ) : EReal) ≤ potential g ω y := fun y ↦ by
    rw [← hq_const y]
    exact sum_poly_le_potential q hq_le ω y
  refine ⟨fun xstar hx ↦ ?_, fun hpos x hx ↦ ?_⟩
  · have hmin : IsMinOnSphere (potential g ω) xstar := (isMinOnSphere_iff _ _).mpr fun y ↦ by
      rw [hD_val xstar hx]
      exact hlower y
    exact ⟨hmin, hmin.potential_eq_infPotential.symm⟩
  · obtain ⟨x₀, hx₀⟩ := hD_ne
    by_contra hx_not
    obtain ⟨i₀, hi₀⟩ := notMem_range_dot_of_not_subset_range hx_not
    have hlt_pt := hermite_add_sq_prod_lt_of_pos_deriv hm ht htI hα_nonpos hg hreg hpos
      _ (sphere_inner_mem_Icc x (ω i₀)) hi₀
    have hlt_pot := sum_poly_lt_potential q hq_le ω ⟨i₀, hlt_pt⟩
    rw [hq_const x, ← hD_val x₀ hx₀] at hlt_pot
    exact ((isMinOnSphere_iff _ _).mp hx x₀).not_gt hlt_pot

end Papers.arxiv_2301_06623

end
