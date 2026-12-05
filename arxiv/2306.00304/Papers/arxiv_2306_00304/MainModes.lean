module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shinsuke Iwao, "On flagged $K$-theoretic
   symmetric polynomials", arXiv:2306.00304 (v1), https://arxiv.org/abs/2306.00304v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00304.MainFermionic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Adjoint Mode-Series Reduction for `conjA` and `conjB`

This module formalizes Step 2 of the proof of Theorem `\ref{thm:main}` (`main.tex:582-651`) in
`arXiv:2306.00304v1`, expressing the `d`-th `β`-coefficient of the conjugated operators `conjA`
and `conjB` acting on `FockSpace R` as `Laurentβ R` mode series governed by `laurentA` and
`laurentB`. All declarations hold under standard Lean axioms.

## Main declarations

* `laurentA`, `dualFactorLaurent`, `laurentB`: `Laurentβ R` generating series governing `conjA`
  and `conjB`.
* `invGenSeriesDoubleBracket_mul_binomialSeriesZInv_neg_one`, `dualFactorLaurent_eq_factor`,
  `coeff_laurentA_eq_zero_of_lt`, `coeff_laurentB_eq_zero_of_lt`: algebraic identities and
  `z`-degree lower bounds for `laurentA` and `laurentB`.
* `coeff_conjA_apply`, `coeff_conjB_apply`: exact action of `PowerSeries.coeff d (conjA ...)`
  and `PowerSeries.coeff d (conjB ...)` on `FockSpace R`.

## Source correspondence

* Section 3.2 Step 2 (`main.tex:582-651`): `laurentA`, `dualFactorLaurent`, `laurentB`,
  `coeff_conjA_apply`, `coeff_conjB_apply`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_00304

open FreeFermion

/-! ### `Laurentβ R` mode series `laurentA` and `laurentB` -/

section LaurentModes

variable {R : Type*} [CommRing R]

/-- `Laurentβ R` series governing `conjA` on `FockSpace R`. -/
def laurentA (x : ℤ → R) (r : ℕ) (q0 f_i : ℤ) (i : ℕ) : Laurentβ R :=
  genSeriesDoubleBracket x f_i 1 * binomialSeriesZInv (-((r : ℤ) - 1 - (i : ℤ))) *
    zSeriesToLaurentβ (grothZUnit x 0 q0 : PowerSeries R)

theorem laurentA_def (x : ℤ → R) (r : ℕ) (q0 f_i : ℤ) (i : ℕ) :
    laurentA x r q0 f_i i =
      genSeriesDoubleBracket x f_i 1 * binomialSeriesZInv (-((r : ℤ) - 1 - (i : ℤ))) *
        zSeriesToLaurentβ (grothZUnit x 0 q0 : PowerSeries R) := by
  rw [laurentA]

/-- Pure interval factor `(∏_{k=1}^{g_j-1} (1+β x_k)/(1-x_k z))⁻¹` in `Laurentβ R`. -/
def dualFactorLaurent (x : ℤ → R) (g_j : ℤ) : Laurentβ R :=
  ((intervalProdUnit (fun k ↦ grothFactorUnit (x k)) 1 (g_j - 1))⁻¹ : (Laurentβ R)ˣ).val

theorem dualFactorLaurent_def (x : ℤ → R) (g_j : ℤ) :
    dualFactorLaurent x g_j =
      ((intervalProdUnit (fun k ↦ grothFactorUnit (x k)) 1 (g_j - 1))⁻¹ : (Laurentβ R)ˣ).val := by
  rw [dualFactorLaurent]

/-- `Laurentβ R` series governing `conjB` on `FockSpace R`. -/
def laurentB (x : ℤ → R) (r : ℕ) (q0 g_j : ℤ) (j : ℕ) : Laurentβ R :=
  dualFactorLaurent x g_j * binomialSeriesZInv ((r : ℤ) - 1 - (j : ℤ)) *
    zSeriesToLaurentβ ((grothZUnit x 0 q0)⁻¹ : (PowerSeries R)ˣ).val

theorem laurentB_def (x : ℤ → R) (r : ℕ) (q0 g_j : ℤ) (j : ℕ) :
    laurentB x r q0 g_j j =
      dualFactorLaurent x g_j * binomialSeriesZInv ((r : ℤ) - 1 - (j : ℤ)) *
        zSeriesToLaurentβ ((grothZUnit x 0 q0)⁻¹ : (PowerSeries R)ˣ).val := by
  rw [laurentB]

/-- Multiplying `invGenSeriesDoubleBracket x (g_j - 1) 1` by `(1 + β z⁻¹)⁻¹` cancels the prefactor
and leaves `dualFactorLaurent x g_j`. -/
theorem invGenSeriesDoubleBracket_mul_binomialSeriesZInv_neg_one (x : ℤ → R) (g_j : ℤ) :
    invGenSeriesDoubleBracket x (g_j - 1) 1 * binomialSeriesZInv (-1) =
      dualFactorLaurent x g_j := by
  rw [invGenSeriesDoubleBracket_def, binomialSeriesZInv_neg_one, dualFactorLaurent_def,
    mul_right_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

/-- Factorization of `dualFactorLaurent x g_j` into a `β`-series unit and a `z`-series unit. -/
theorem dualFactorLaurent_eq_factor (x : ℤ → R) (g_j : ℤ) :
    dualFactorLaurent x g_j =
      betaSeriesToLaurentβ ((grothBetaUnit x (g_j - 1) 1)⁻¹ : (PowerSeries R)ˣ).val *
        zSeriesToLaurentβ ((grothZUnit x (g_j - 1) 1)⁻¹ : (PowerSeries R)ˣ).val := by
  rw [← invGenSeriesDoubleBracket_mul_binomialSeriesZInv_neg_one,
    invGenSeriesDoubleBracket_eq_factor, binomialSeriesZInv_neg_one]
  calc
    betaSeriesToLaurentβ ((grothBetaUnit x (g_j - 1) 1)⁻¹ : (PowerSeries R)ˣ).val *
        ((oneAddBetaZInvUnit R : Laurentβ R) *
          zSeriesToLaurentβ ((grothZUnit x (g_j - 1) 1)⁻¹ : (PowerSeries R)ˣ).val) *
        ((oneAddBetaZInvUnit R)⁻¹ : (Laurentβ R)ˣ).val
      = betaSeriesToLaurentβ ((grothBetaUnit x (g_j - 1) 1)⁻¹ : (PowerSeries R)ˣ).val *
          zSeriesToLaurentβ ((grothZUnit x (g_j - 1) 1)⁻¹ : (PowerSeries R)ˣ).val *
          ((oneAddBetaZInvUnit R : Laurentβ R) *
            ((oneAddBetaZInvUnit R)⁻¹ : (Laurentβ R)ˣ).val) := by ring
    _ = _ := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

private lemma coeff_zSeriesToLaurentβ_mul_nonneg {f : Laurentβ R} {g : PowerSeries R}
    (hf : ∀ (d : ℕ) {p : ℤ}, p < -(d : ℤ) → (PowerSeries.coeff d f).coeff p = 0)
    (d : ℕ) {p : ℤ} (hp : p < -(d : ℤ)) :
    (PowerSeries.coeff d (f * zSeriesToLaurentβ g)).coeff p = 0 := by
  rw [PowerSeries.coeff_mul, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun ab hab ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  rw [coeff_zSeriesToLaurentβ]
  split_ifs with hb2
  · rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    rw [Finset.mem_antidiagonal] at hpq
    by_cases hq : pq.2 < 0
    · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range, mul_zero]
      rintro ⟨k, hk⟩
      exact (not_le_of_gt hq) (by rw [← hk]; exact Int.natCast_nonneg k)
    · rw [hf ab.1 (by lia), zero_mul]
  · simp

private lemma coeff_mul_binomialSeriesZInv_eq_zero_of_lt {S : Laurentβ R} (k : ℤ)
    (hS : ∀ (d : ℕ) {m : ℤ}, m < -(d : ℤ) → (PowerSeries.coeff d S).coeff m = 0)
    (d : ℕ) {n : ℤ} (hn : n < -(d : ℤ)) :
    (PowerSeries.coeff d (S * binomialSeriesZInv k)).coeff n = 0 := by
  rw [PowerSeries.coeff_mul, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun ab hab ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  rw [coeff_binomialSeriesZInv, mul_smul_comm, HahnSeries.coeff_smul,
    HahnSeries.coeff_mul_single, mul_one, sub_neg_eq_add, hS ab.1 (by lia), smul_zero]

private lemma coeff_dualFactorLaurent_eq_zero_of_lt (x : ℤ → R) (g_j : ℤ) (d : ℕ) {n : ℤ}
    (hn : n < 0) :
    (PowerSeries.coeff d (dualFactorLaurent x g_j)).coeff n = 0 := by
  rw [dualFactorLaurent_eq_factor, PowerSeries.coeff_mul, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun ab _ ↦ ?_
  rw [coeff_zSeriesToLaurentβ]
  split_ifs with hb2
  · rw [coeff_betaSeriesToLaurentβ, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
      HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range, smul_zero]
    rintro ⟨k, hk⟩
    exact (not_le_of_gt hn) (by rw [← hk]; exact Int.natCast_nonneg k)
  · simp

/-- Vanishing of `[β^d z^p] (laurentA x r q0 f_i i)` whenever `p < -d`. -/
theorem coeff_laurentA_eq_zero_of_lt (x : ℤ → R) (r : ℕ) (q0 f_i : ℤ) (i : ℕ) (d : ℕ)
    {p : ℤ} (hp : p < -(d : ℤ)) :
    (PowerSeries.coeff d (laurentA x r q0 f_i i)).coeff p = 0 := by
  rw [laurentA_def]
  exact coeff_zSeriesToLaurentβ_mul_nonneg
    (coeff_mul_binomialSeriesZInv_eq_zero_of_lt _
      (fun c {m} hm ↦ coeff_genSeriesDoubleBracket_eq_zero_of_lt x f_i 1 c hm)) d hp

/-- Vanishing of `[β^d z^p] (laurentB x r q0 g_j j)` whenever `p < -d`. -/
theorem coeff_laurentB_eq_zero_of_lt (x : ℤ → R) (r : ℕ) (q0 g_j : ℤ) (j : ℕ) (d : ℕ)
    {p : ℤ} (hp : p < -(d : ℤ)) :
    (PowerSeries.coeff d (laurentB x r q0 g_j j)).coeff p = 0 := by
  rw [laurentB_def]
  exact coeff_zSeriesToLaurentβ_mul_nonneg
    (coeff_mul_binomialSeriesZInv_eq_zero_of_lt _
      (fun c {m} hm ↦ coeff_dualFactorLaurent_eq_zero_of_lt x g_j c (by lia))) d hp

end LaurentModes

/-! ### Action of `conjA` and `conjB` on `FockSpace R` -/

section ModeSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma coeff_mul_eq_of_coeff_le {A : Type*} [Semiring A] (d : ℕ)
    {F₁ F₂ G₁ G₂ : PowerSeries A}
    (hF : ∀ e ≤ d, PowerSeries.coeff e F₁ = PowerSeries.coeff e F₂)
    (hG : ∀ e ≤ d, PowerSeries.coeff e G₁ = PowerSeries.coeff e G₂) :
    ∀ e ≤ d, PowerSeries.coeff e (F₁ * G₁) = PowerSeries.coeff e (F₂ * G₂) := by
  intro e he
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  have hab' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  rw [hF ab.1 (by omega), hG ab.2 (by omega)]

private lemma finsum_add_right_of_subset {M : Type*} [AddCommMonoid M] (g : ℤ → M) (s : ℤ)
    {S : Finset ℤ} (hS : Function.support g ⊆ ↑S) :
    (∑ᶠ a : ℤ, g a) = ∑ᶠ m : ℤ, g (m + s) := by
  have hS' : (Function.support fun m : ℤ ↦ g (m + s)) ⊆
      ↑(S.map ⟨fun x : ℤ ↦ x - s, fun a b h ↦ sub_left_inj.mp h⟩) := by
    intro m hm
    rw [Function.mem_support] at hm
    rw [Finset.mem_coe, Finset.mem_map]
    exact ⟨m + s, Finset.mem_coe.mp (hS hm), add_sub_cancel_right m s⟩
  rw [finsum_eq_sum_of_support_subset _ hS, finsum_eq_sum_of_support_subset _ hS',
    Finset.sum_map]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  change g m = g ((m - s) + s)
  rw [sub_add_cancel]

omit [Algebra ℚ R] in
private lemma exists_bound_op_finset {ι : Type*} (s : Finset ι)
    (op : ℤ → Module.End R (FockSpace R)) (step : ℤ)
    (hvanish : ∀ u : FockSpace R, ∃ M : ℤ, ∀ m : ℤ, M < step * m → op m u = 0)
    (u : ι → FockSpace R) :
    ∃ M : ℤ, ∀ i ∈ s, ∀ m : ℤ, M < step * m → op m (u i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ hi ↦ by simp at hi⟩
  | insert a s _ ih =>
    obtain ⟨Ma, hMa⟩ := hvanish (u a)
    obtain ⟨Ms, hMs⟩ := ih
    refine ⟨max Ma Ms, fun i hi m hm ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact hMa m (lt_of_le_of_lt (le_max_left _ _) hm)
    · exact hMs i his m (lt_of_le_of_lt (le_max_right _ _) hm)

private lemma coeff_innerA_apply (x : ℤ → R) (f_i a : ℤ) (d : ℕ) (w : FockSpace R) :
    PowerSeries.coeff d (innerA x f_i a) w =
      ∑ᶠ m : ℤ, (PowerSeries.coeff d (genSeriesDoubleBracket x f_i 1)).coeff m •
        psiEnd (a + (-1) * m) w := by
  have hprod : ∀ m : ℤ, (expNegBetaUnit R : PowerSeries (Module.End R (FockSpace R))) *
        rhsGrothOp x f_i 1 (a - m) * PowerSeries.C (expPosVertex x 0 (f_i + 1)) =
      PowerSeries.C (psiEnd (a - m)) := fun m ↦ by
    rw [rhsGrothOp_def]
    calc
      (expNegBetaUnit R : PowerSeries (Module.End R (FockSpace R))) *
          ((↑(expNegBetaUnit R)⁻¹ : PowerSeries (Module.End R (FockSpace R))) *
            PowerSeries.C (psiEnd (a - m)) * PowerSeries.C (expPosVertex x f_i 1)) *
          PowerSeries.C (expPosVertex x 0 (f_i + 1))
        = (((expNegBetaUnit R : PowerSeries (Module.End R (FockSpace R))) *
              (↑(expNegBetaUnit R)⁻¹ : PowerSeries (Module.End R (FockSpace R)))) *
            PowerSeries.C (psiEnd (a - m))) *
            (PowerSeries.C (expPosVertex x f_i 1) *
              PowerSeries.C (expPosVertex x 0 (f_i + 1))) := by
            simp only [mul_assoc]
      _ = PowerSeries.C (psiEnd (a - m)) := by
          have hexp : expPosVertex x f_i 1 * expPosVertex x 0 (f_i + 1) = 1 := by
            simpa [zero_add] using expPosVertex_mul_inv (R := R) x f_i 1
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, ← map_mul,
            hexp, map_one, mul_one]
  rw [innerA_def, coeff_sandwich_lhsGrothOp_apply, Finset.sum_eq_single (d, 0)]
  · refine finsum_congr fun m ↦ ?_
    rw [hprod m, PowerSeries.coeff_zero_C, GDoubleBracket_eq_coeff,
      show a - m = a + (-1) * m by lia]
  · intro ab hab hne
    have hab' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have hab2 : ab.2 ≠ 0 := fun h0 ↦ hne (Prod.ext (by omega) h0)
    simp_rw [hprod, PowerSeries.coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h hab2),
      LinearMap.zero_apply, smul_zero, finsum_zero]
  · intro hnot
    exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero d))).elim

private lemma coeff_innerB_apply (x : ℤ → R) (g_j b : ℤ) (d : ℕ) (w : FockSpace R) :
    PowerSeries.coeff d (innerB x g_j b) w =
      ∑ᶠ m : ℤ, (PowerSeries.coeff d (dualFactorLaurent x g_j)).coeff m •
        psiStarEnd (b + 1 * m) w := by
  let S := PowerSeries (Module.End R (FockSpace R))
  let P : S := PowerSeries.C (expPosVertex x (g_j - 1) 1)
  let Pinv : S := PowerSeries.C (expPosVertex x 0 g_j)
  let N : S := expNegBetaUnit R
  let Ninv : S := ↑(expNegBetaUnit R)⁻¹
  have hPPinv : P * Pinv = 1 := by
    change PowerSeries.C (expPosVertex x (g_j - 1) 1) *
        PowerSeries.C (expPosVertex x 0 g_j) = 1
    have hexp : expPosVertex x (g_j - 1) 1 * expPosVertex x 0 g_j = 1 := by
      simpa [zero_add, sub_add_cancel] using expPosVertex_mul_inv (R := R) x (g_j - 1) 1
    rw [← map_mul, hexp, map_one]
  have hNNinv : N * Ninv = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hNinvN : Ninv * N = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  let F : S := PowerSeries.mk fun s ↦ Ring.choose (-1 : ℤ) s • psiStarEnd (b - (s : ℤ))
  have hinner_eq : innerB x g_j b = P * N * F * Pinv * Ninv := by
    rw [innerB_def]
    change P * PowerSeries.C (psiStarEnd b) * N * Pinv * Ninv = P * N * F * Pinv * Ninv
    have hconj : Ninv * PowerSeries.C (psiStarEnd b) * N = F :=
      expNegBetaUnit_inv_conj_psiStarEnd (R := R) b
    have hC : PowerSeries.C (psiStarEnd b) = N * F * Ninv := by
      calc
        PowerSeries.C (psiStarEnd b)
          = (N * Ninv) * PowerSeries.C (psiStarEnd b) * (N * Ninv) := by
              rw [hNNinv, one_mul, mul_one]
        _ = N * (Ninv * PowerSeries.C (psiStarEnd b) * N) * Ninv := by simp only [mul_assoc]
        _ = N * F * Ninv := by rw [hconj]
    rw [hC]
    calc
      P * (N * F * Ninv) * N * Pinv * Ninv
        = P * N * F * (Ninv * N) * Pinv * Ninv := by simp only [mul_assoc]
      _ = P * N * F * Pinv * Ninv := by rw [hNinvN, mul_one]
  let F_trunc : S := ∑ s ∈ Finset.range (d + 1),
    Ring.choose (-1 : ℤ) s • (PowerSeries.X ^ s * PowerSeries.C (psiStarEnd (b - (s : ℤ))))
  have hF_trunc : ∀ e ≤ d, PowerSeries.coeff e F = PowerSeries.coeff e F_trunc := by
    intro e he
    rw [map_sum, PowerSeries.coeff_mk, Finset.sum_eq_single e]
    · rw [map_zsmul, PowerSeries.coeff_X_pow_mul',
        ite_eq_left_iff.mpr (fun h ↦ absurd (le_refl e) h),
        Nat.sub_self, PowerSeries.coeff_zero_C]
    · intro s _ hne
      rw [map_zsmul, PowerSeries.coeff_X_pow_mul']
      split_ifs with hle
      · have hsub : e - s ≠ 0 := by omega
        rw [PowerSeries.coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h hsub), smul_zero]
      · rw [smul_zero]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le he))).elim
  have htrunc_prod : PowerSeries.coeff d (innerB x g_j b) =
      PowerSeries.coeff d (P * N * F_trunc * Pinv * Ninv) := by
    rw [hinner_eq]
    refine coeff_mul_eq_of_coeff_le d (coeff_mul_eq_of_coeff_le d
      (coeff_mul_eq_of_coeff_le d (coeff_mul_eq_of_coeff_le d
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)) hF_trunc)
      (fun _ _ ↦ rfl)) (fun _ _ ↦ rfl) d (le_refl d)
  have hterm : ∀ s ∈ Finset.range (d + 1),
      (PowerSeries.coeff d (P * N * (Ring.choose (-1 : ℤ) s •
          (PowerSeries.X ^ s * PowerSeries.C (psiStarEnd (b - (s : ℤ))))) * Pinv * Ninv) :
          Module.End R (FockSpace R)) w =
        Ring.choose (-1 : ℤ) s • ∑ᶠ a : ℤ,
          (PowerSeries.coeff (d - s) (invGenSeriesDoubleBracket x (g_j - 1) 1)).coeff a •
            psiStarEnd (b - (s : ℤ) + a) w := by
    intro s hs
    have hs_le : s ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hX_comm : ∀ Q : S, Q * PowerSeries.X ^ s = PowerSeries.X ^ s * Q := fun Q ↦ by
      have hXc : (PowerSeries.X : S) ^ s =
          centralSeries (E := Module.End R (FockSpace R))
            ((PowerSeries.X : PowerSeries R) ^ s) := by
        rw [map_pow, centralSeries_X]
      rw [hXc]
      exact (commute_centralSeries _ Q).symm.eq
    have hrearr :
        P * N * (Ring.choose (-1 : ℤ) s •
            (PowerSeries.X ^ s * PowerSeries.C (psiStarEnd (b - (s : ℤ))))) * Pinv * Ninv =
          Ring.choose (-1 : ℤ) s • (PowerSeries.X ^ s *
            (P * lhsDualGrothOp x (g_j - 1) 1 (b - (s : ℤ)) * Ninv)) := by
      have hlhs : lhsDualGrothOp x (g_j - 1) 1 (b - (s : ℤ)) =
          N * PowerSeries.C (psiStarEnd (b - (s : ℤ))) * Pinv := by
        rw [lhsDualGrothOp_def, show (1 : ℤ) - 1 = 0 from rfl,
          show (g_j - 1) + 1 = g_j by lia]
      rw [hlhs]
      calc
        P * N * (Ring.choose (-1 : ℤ) s •
              (PowerSeries.X ^ s * PowerSeries.C (psiStarEnd (b - (s : ℤ))))) * Pinv * Ninv
          = Ring.choose (-1 : ℤ) s •
              (P * (N * (PowerSeries.X ^ s * PowerSeries.C (psiStarEnd (b - (s : ℤ))))) *
                Pinv * Ninv) := by
              simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
        _ = Ring.choose (-1 : ℤ) s •
              (P * ((N * PowerSeries.X ^ s) * PowerSeries.C (psiStarEnd (b - (s : ℤ)))) *
                Pinv * Ninv) := by
              simp only [mul_assoc]
        _ = Ring.choose (-1 : ℤ) s •
              (P * ((PowerSeries.X ^ s * N) * PowerSeries.C (psiStarEnd (b - (s : ℤ)))) *
                Pinv * Ninv) := by
              rw [hX_comm N]
        _ = Ring.choose (-1 : ℤ) s •
              ((P * PowerSeries.X ^ s) * (N * PowerSeries.C (psiStarEnd (b - (s : ℤ)))) *
                Pinv * Ninv) := by
              simp only [mul_assoc]
        _ = Ring.choose (-1 : ℤ) s •
              ((PowerSeries.X ^ s * P) * (N * PowerSeries.C (psiStarEnd (b - (s : ℤ)))) *
                Pinv * Ninv) := by
              rw [hX_comm P]
        _ = Ring.choose (-1 : ℤ) s • (PowerSeries.X ^ s *
              (P * (N * PowerSeries.C (psiStarEnd (b - (s : ℤ))) * Pinv) * Ninv)) := by
              simp only [mul_assoc]
    rw [hrearr, map_zsmul, PowerSeries.coeff_X_pow_mul',
      ite_eq_left_iff.mpr (fun h ↦ absurd hs_le h)]
    change Ring.choose (-1 : ℤ) s •
        ((PowerSeries.coeff (d - s) (P * lhsDualGrothOp x (g_j - 1) 1 (b - (s : ℤ)) * Ninv)) w) = _
    congr 1
    rw [coeff_sandwich_lhsDualGrothOp_apply, Finset.sum_eq_single (d - s, 0)]
    · refine finsum_congr fun a ↦ ?_
      have hprod : P * rhsDualGrothOp x (g_j - 1) 1 (b - (s : ℤ) + a) * Ninv =
          PowerSeries.C (psiStarEnd (b - (s : ℤ) + a)) := by
        rw [rhsDualGrothOp_def, show (1 : ℤ) - 1 = 0 from rfl,
          show (g_j - 1) + 1 = g_j by lia]
        change P * (Pinv * PowerSeries.C (psiStarEnd (b - (s : ℤ) + a)) * N) * Ninv = _
        calc
          P * (Pinv * PowerSeries.C (psiStarEnd (b - (s : ℤ) + a)) * N) * Ninv
            = (P * Pinv) * PowerSeries.C (psiStarEnd (b - (s : ℤ) + a)) * (N * Ninv) := by
                simp only [mul_assoc]
          _ = PowerSeries.C (psiStarEnd (b - (s : ℤ) + a)) := by
                rw [hPPinv, hNNinv, one_mul, mul_one]
      rw [hprod, PowerSeries.coeff_zero_C]
    · intro ab hab hne
      have hab' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      have hab2 : ab.2 ≠ 0 := fun h0 ↦ hne (Prod.ext (by omega) h0)
      have hprod : ∀ a : ℤ, P * rhsDualGrothOp x (g_j - 1) 1 (b - (s : ℤ) + a) * Ninv =
          PowerSeries.C (psiStarEnd (b - (s : ℤ) + a)) := fun a ↦ by
        rw [rhsDualGrothOp_def, show (1 : ℤ) - 1 = 0 from rfl,
          show (g_j - 1) + 1 = g_j by lia]
        change P * (Pinv * PowerSeries.C (psiStarEnd (b - (s : ℤ) + a)) * N) * Ninv = _
        calc
          P * (Pinv * PowerSeries.C (psiStarEnd (b - (s : ℤ) + a)) * N) * Ninv
            = (P * Pinv) * PowerSeries.C (psiStarEnd (b - (s : ℤ) + a)) * (N * Ninv) := by
                simp only [mul_assoc]
          _ = PowerSeries.C (psiStarEnd (b - (s : ℤ) + a)) := by
                rw [hPPinv, hNNinv, one_mul, mul_one]
      simp_rw [hprod, PowerSeries.coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h hab2),
        LinearMap.zero_apply, smul_zero, finsum_zero]
    · intro hnot
      exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero (d - s)))).elim
  rw [htrunc_prod]
  have hsum_op : P * N * F_trunc * Pinv * Ninv = ∑ s ∈ Finset.range (d + 1),
      P * N * (Ring.choose (-1 : ℤ) s •
        (PowerSeries.X ^ s * PowerSeries.C (psiStarEnd (b - (s : ℤ))))) * Pinv * Ninv := by
    simp only [F_trunc, Finset.mul_sum, Finset.sum_mul]
  rw [hsum_op, map_sum, LinearMap.sum_apply, Finset.sum_congr rfl hterm]
  obtain ⟨B, hB⟩ := exists_gt_psiStarEnd_eq_zero w
  let T : Finset ℤ := Finset.Icc (-1 - (d : ℤ)) (max (B - b) 0)
  have hshift_s : ∀ s ∈ Finset.range (d + 1),
      (∑ᶠ a : ℤ,
        (PowerSeries.coeff (d - s) (invGenSeriesDoubleBracket x (g_j - 1) 1)).coeff a •
          psiStarEnd (b - (s : ℤ) + a) w) =
      ∑ m ∈ T,
        (PowerSeries.coeff (d - s) (invGenSeriesDoubleBracket x (g_j - 1) 1)).coeff
          (m + (s : ℤ)) • psiStarEnd (b + m) w := by
    intro s hs
    have hs_le : s ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hsub_a : (Function.support fun a : ℤ ↦
        (PowerSeries.coeff (d - s) (invGenSeriesDoubleBracket x (g_j - 1) 1)).coeff a •
          psiStarEnd (b - (s : ℤ) + a) w) ⊆
        ↑(Finset.Icc (-1 : ℤ) (max (B - b + (s : ℤ)) (s : ℤ))) := by
      intro a ha
      rw [Function.mem_support] at ha
      rw [Finset.mem_coe, Finset.mem_Icc]
      refine ⟨?_, ?_⟩
      · by_contra hlt
        apply ha
        rw [coeff_invGenSeriesDoubleBracket_eq_zero_of_lt x (g_j - 1) 1 (d - s) (by lia),
          zero_smul]
      · by_contra hgt
        apply ha
        rw [hB (b - (s : ℤ) + a) (by lia), smul_zero]
    rw [finsum_add_right_of_subset _ (s : ℤ) hsub_a]
    have hsub_m : (Function.support fun m : ℤ ↦
        (PowerSeries.coeff (d - s) (invGenSeriesDoubleBracket x (g_j - 1) 1)).coeff
          (m + (s : ℤ)) • psiStarEnd (b - (s : ℤ) + (m + (s : ℤ))) w) ⊆ ↑T := by
      intro m hm
      rw [Function.mem_support] at hm
      rw [Finset.mem_coe, Finset.mem_Icc]
      refine ⟨?_, ?_⟩
      · by_contra hlt
        apply hm
        rw [coeff_invGenSeriesDoubleBracket_eq_zero_of_lt x (g_j - 1) 1 (d - s) (by lia),
          zero_smul]
      · by_contra hgt
        apply hm
        rw [show b - (s : ℤ) + (m + (s : ℤ)) = b + m by lia, hB (b + m) (by lia), smul_zero]
    rw [finsum_eq_sum_of_support_subset _ hsub_m]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show b - (s : ℤ) + (m + (s : ℤ)) = b + m by lia]
  have hshift_eq : (∑ s ∈ Finset.range (d + 1), Ring.choose (-1 : ℤ) s •
        ∑ᶠ a : ℤ,
          (PowerSeries.coeff (d - s) (invGenSeriesDoubleBracket x (g_j - 1) 1)).coeff a •
            psiStarEnd (b - (s : ℤ) + a) w) =
      ∑ s ∈ Finset.range (d + 1), Ring.choose (-1 : ℤ) s •
        ∑ m ∈ T,
          (PowerSeries.coeff (d - s) (invGenSeriesDoubleBracket x (g_j - 1) 1)).coeff
            (m + (s : ℤ)) • psiStarEnd (b + m) w :=
    Finset.sum_congr rfl fun s hs ↦ congrArg (Ring.choose (-1 : ℤ) s • ·) (hshift_s s hs)
  rw [hshift_eq]
  have hrhs_sub : (Function.support fun m : ℤ ↦
      (PowerSeries.coeff d (dualFactorLaurent x g_j)).coeff m • psiStarEnd (b + 1 * m) w) ⊆ ↑T := by
    intro m hm
    rw [Function.mem_support] at hm
    rw [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · by_contra hlt
      apply hm
      rw [coeff_dualFactorLaurent_eq_zero_of_lt x g_j d (by lia), zero_smul]
    · by_contra hgt
      apply hm
      rw [one_mul, hB (b + m) (by lia), smul_zero]
  rw [finsum_eq_sum_of_support_subset _ hrhs_sub]
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [one_mul]
  have hcast : ∀ s : ℕ, Ring.choose (-1 : ℤ) s •
        ((PowerSeries.coeff (d - s) (invGenSeriesDoubleBracket x (g_j - 1) 1)).coeff
          (m + (s : ℤ)) • psiStarEnd (b + m) w) =
      (((Ring.choose (-1 : ℤ) s : ℤ) : R) *
        (PowerSeries.coeff (d - s) (invGenSeriesDoubleBracket x (g_j - 1) 1)).coeff
          (m + (s : ℤ))) • psiStarEnd (b + m) w := fun s ↦ by
    rw [← Int.cast_smul_eq_zsmul R, smul_smul]
  rw [Finset.sum_congr rfl fun s _ ↦ hcast s, ← Finset.sum_smul]
  congr 1
  rw [← invGenSeriesDoubleBracket_mul_binomialSeriesZInv_neg_one, mul_comm,
    PowerSeries.coeff_mul, HahnSeries.coeff_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [coeff_binomialSeriesZInv, smul_mul_assoc, HahnSeries.coeff_smul,
    HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add, zsmul_eq_mul]

private lemma coeff_zpow_conj_modeSeries_apply
    (op : ℤ → Module.End R (FockSpace R)) (step : ℤ) (hstep : step * step = 1)
    (hconj : ∀ k m : ℤ,
      (↑(expNegBetaUnit R ^ k) : PowerSeries (Module.End R (FockSpace R))) *
        PowerSeries.C (op m) *
        (↑(expNegBetaUnit R ^ (-k)) : PowerSeries (Module.End R (FockSpace R))) =
      PowerSeries.mk fun s ↦ Ring.choose (step * k) s • op (m - step * (s : ℤ)))
    (hvanish : ∀ u : FockSpace R, ∃ M : ℤ, ∀ m : ℤ, M < step * m → op m u = 0)
    (Φ : PowerSeries (Module.End R (FockSpace R))) (S : Laurentβ R) (a k : ℤ)
    (hS_lt : ∀ (d : ℕ) {m : ℤ}, m < -(d : ℤ) → (PowerSeries.coeff d S).coeff m = 0)
    (hΦ : ∀ (d : ℕ) (w : FockSpace R),
      PowerSeries.coeff d Φ w = ∑ᶠ m : ℤ, (PowerSeries.coeff d S).coeff m • op (a + step * m) w)
    (d : ℕ) (v : FockSpace R) :
    PowerSeries.coeff d ((↑(expNegBetaUnit R ^ k) : PowerSeries (Module.End R (FockSpace R))) *
        Φ * (↑(expNegBetaUnit R ^ (-k)) : PowerSeries (Module.End R (FockSpace R)))) v =
      ∑ᶠ n : ℤ, (PowerSeries.coeff d (S * binomialSeriesZInv (step * k))).coeff n •
        op (a + step * n) v := by
  let Uk : PowerSeries (Module.End R (FockSpace R)) := ↑(expNegBetaUnit R ^ k)
  let Umk : PowerSeries (Module.End R (FockSpace R)) := ↑(expNegBetaUnit R ^ (-k))
  obtain ⟨M1, hM1⟩ := exists_bound_op_finset (Finset.range (d + 1)) op step hvanish
    fun e ↦ PowerSeries.coeff e Umk v
  obtain ⟨M2, hM2⟩ := hvanish v
  let M0 := max M1 M2
  let M : ℤ := max (M0 - step * a) (d : ℤ)
  have hvan_n : ∀ n : ℤ, M < n →
      op (a + step * n) v = 0 ∧ ∀ e ≤ d, op (a + step * n) (PowerSeries.coeff e Umk v) = 0 := by
    intro n hn
    have hlt : M0 < step * (a + step * n) := by
      have h1 : step * (a + step * n) = step * a + n := by
        calc
          step * (a + step * n) = step * a + (step * step) * n := by ring
          _ = step * a + n := by rw [hstep, one_mul]
      lia
    exact ⟨hM2 _ (lt_of_le_of_lt (le_max_right _ _) hlt),
      fun e he ↦ hM1 e (Finset.mem_range.mpr (Nat.lt_succ_of_le he)) _
        (lt_of_le_of_lt (le_max_left _ _) hlt)⟩
  let T : Finset ℤ := Finset.Icc (-(d : ℤ)) (M + (d : ℤ))
  let T' : Finset ℤ := Finset.Icc (-(d : ℤ)) M
  have hL : PowerSeries.coeff d (Uk * Φ * Umk) v =
      ∑ c ∈ Finset.range (d + 1), ∑ m ∈ T,
        (PowerSeries.coeff c S).coeff m •
          ((Ring.choose (step * k) (d - c) : ℤ) •
            op (a + step * m - step * ((d - c : ℕ) : ℤ)) v) := by
    rw [PowerSeries.coeff_mul, LinearMap.sum_apply]
    have hsplit : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
          (PowerSeries.coeff p.1 (Uk * Φ) * PowerSeries.coeff p.2 Umk) v) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
          ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.1, ∑ m ∈ T,
            (PowerSeries.coeff q.2 S).coeff m •
              (PowerSeries.coeff q.1 Uk (op (a + step * m) (PowerSeries.coeff p.2 Umk v))) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [mul_apply_eq_comp, PowerSeries.coeff_mul, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq' := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      rw [mul_apply_eq_comp, hΦ]
      have hsub : (Function.support fun m : ℤ ↦
          (PowerSeries.coeff q.2 S).coeff m •
            op (a + step * m) (PowerSeries.coeff p.2 Umk v)) ⊆ ↑T := by
        intro m hm
        rw [Function.mem_support] at hm
        rw [Finset.mem_coe, Finset.mem_Icc]
        refine ⟨?_, ?_⟩
        · by_contra hlt
          apply hm
          rw [hS_lt q.2 (by lia), zero_smul]
        · by_contra hgt
          apply hm
          rw [(hvan_n m (by lia)).2 p.2 (by omega), smul_zero]
      rw [finsum_eq_sum_of_support_subset _ hsub, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul]
    rw [hsplit]
    have hreassoc :
        (∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
            ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.1, ∑ m ∈ T,
              (PowerSeries.coeff q.2 S).coeff m •
                (PowerSeries.coeff q.1 Uk (op (a + step * m) (PowerSeries.coeff p.2 Umk v)))) =
          ∑ c ∈ Finset.range (d + 1), ∑ m ∈ T,
            (PowerSeries.coeff c S).coeff m •
              ∑ be ∈ Finset.HasAntidiagonal.antidiagonal (d - c),
                PowerSeries.coeff be.1 Uk (op (a + step * m) (PowerSeries.coeff be.2 Umk v)) := by
      have hsigma1 :
          (∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
              ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.1, ∑ m ∈ T,
                (PowerSeries.coeff q.2 S).coeff m •
                  (PowerSeries.coeff q.1 Uk
                    (op (a + step * m) (PowerSeries.coeff p.2 Umk v)))) =
            ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal d).sigma
              (fun p ↦ Finset.HasAntidiagonal.antidiagonal p.1),
              ∑ m ∈ T, (PowerSeries.coeff x.2.2 S).coeff m •
                (PowerSeries.coeff x.2.1 Uk
                  (op (a + step * m) (PowerSeries.coeff x.1.2 Umk v))) :=
        Finset.sum_sigma' _ _ _
      have hsigma2 :
          (∑ c ∈ Finset.range (d + 1), ∑ m ∈ T,
              (PowerSeries.coeff c S).coeff m •
                ∑ be ∈ Finset.HasAntidiagonal.antidiagonal (d - c),
                  PowerSeries.coeff be.1 Uk
                    (op (a + step * m) (PowerSeries.coeff be.2 Umk v))) =
            ∑ y ∈ (Finset.range (d + 1)).sigma
              (fun c ↦ Finset.HasAntidiagonal.antidiagonal (d - c)),
              ∑ m ∈ T, (PowerSeries.coeff y.1 S).coeff m •
                (PowerSeries.coeff y.2.1 Uk
                  (op (a + step * m) (PowerSeries.coeff y.2.2 Umk v))) := by
        have hstep1 :
            (∑ c ∈ Finset.range (d + 1), ∑ m ∈ T,
                (PowerSeries.coeff c S).coeff m •
                  ∑ be ∈ Finset.HasAntidiagonal.antidiagonal (d - c),
                    PowerSeries.coeff be.1 Uk
                      (op (a + step * m) (PowerSeries.coeff be.2 Umk v))) =
              ∑ c ∈ Finset.range (d + 1),
                ∑ be ∈ Finset.HasAntidiagonal.antidiagonal (d - c),
                  ∑ m ∈ T, (PowerSeries.coeff c S).coeff m •
                    PowerSeries.coeff be.1 Uk
                      (op (a + step * m) (PowerSeries.coeff be.2 Umk v)) := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun be _ ↦ ?_
          simp only [Finset.smul_sum]
        rw [hstep1]
        exact Finset.sum_sigma' (Finset.range (d + 1))
          (fun c ↦ Finset.HasAntidiagonal.antidiagonal (d - c))
          (fun c be ↦ ∑ m ∈ T, (PowerSeries.coeff c S).coeff m •
            PowerSeries.coeff be.1 Uk (op (a + step * m) (PowerSeries.coeff be.2 Umk v)))
      rw [hsigma1, hsigma2]
      refine Finset.sum_bij'
        (fun x _ ↦ ⟨x.2.2, (x.2.1, x.1.2)⟩)
        (fun y _ ↦ ⟨(y.2.1 + y.1, y.2.2), (y.2.1, y.1)⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ hx
        simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal,
          Finset.mem_range] at hx ⊢
        omega
      · rintro ⟨c, ⟨b, e⟩⟩ hy
        simp only [Finset.mem_sigma, Finset.mem_range,
          Finset.HasAntidiagonal.mem_antidiagonal] at hy ⊢
        rcases hy with ⟨hc, hbe⟩
        have hc_le : c ≤ d := Nat.lt_succ_iff.mp hc
        exact ⟨by omega, trivial⟩
      · rintro ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ hx
        simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hx
        exact Sigma.ext (Prod.ext hx.2 rfl) (heq_of_eq (Prod.ext rfl rfl))
      · rintro ⟨c, ⟨b, e⟩⟩ _
        rfl
      · intro x _; rfl
    rw [hreassoc]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    have hconj_m := congrArg (fun (Φ' : PowerSeries (Module.End R (FockSpace R))) ↦
        PowerSeries.coeff (d - c) Φ' v)
      (hconj k (a + step * m))
    have hlhs : PowerSeries.coeff (d - c) (Uk * PowerSeries.C (op (a + step * m)) * Umk) v =
        ∑ be ∈ Finset.HasAntidiagonal.antidiagonal (d - c),
          PowerSeries.coeff be.1 Uk (op (a + step * m) (PowerSeries.coeff be.2 Umk v)) := by
      rw [PowerSeries.coeff_mul, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun be _ ↦ ?_
      rw [mul_apply_eq_comp, PowerSeries.coeff_mul_C, mul_apply_eq_comp]
    rw [← hlhs, hconj_m, PowerSeries.coeff_mk]
    rfl
  have hrhs_sub : (Function.support fun n : ℤ ↦
      (PowerSeries.coeff d (S * binomialSeriesZInv (step * k))).coeff n •
        op (a + step * n) v) ⊆ ↑T' := by
    intro n hn
    rw [Function.mem_support] at hn
    rw [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · by_contra hlt
      apply hn
      rw [coeff_mul_binomialSeriesZInv_eq_zero_of_lt _ hS_lt d (by lia), zero_smul]
    · by_contra hgt
      apply hn
      rw [(hvan_n n (by lia)).1, smul_zero]
  rw [hL, finsum_eq_sum_of_support_subset _ hrhs_sub]
  have hRHS_expand :
      (∑ n ∈ T',
          (PowerSeries.coeff d (S * binomialSeriesZInv (step * k))).coeff n •
            op (a + step * n) v) =
        ∑ c ∈ Finset.range (d + 1), ∑ n ∈ T',
          ((PowerSeries.coeff c S).coeff (n + ((d - c : ℕ) : ℤ)) *
              (Ring.choose (step * k) (d - c) : ℤ)) • op (a + step * n) v := by
    simp only [PowerSeries.coeff_mul, HahnSeries.coeff_sum, Finset.sum_smul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [coeff_binomialSeriesZInv, mul_smul_comm, HahnSeries.coeff_smul,
      HahnSeries.coeff_mul_single, mul_one, sub_neg_eq_add, zsmul_eq_mul, mul_comm]
  rw [hRHS_expand]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [Finset.mem_range] at hc
  let s : ℕ := d - c
  have hsub_L : Finset.Icc (-(d : ℤ) + (s : ℤ)) (M + (s : ℤ)) ⊆ T :=
    Finset.Icc_subset_Icc (by lia) (by lia)
  have hL_trunc :
      (∑ m ∈ T, (PowerSeries.coeff c S).coeff m •
          ((Ring.choose (step * k) s : ℤ) • op (a + step * m - step * (s : ℤ)) v)) =
        ∑ m ∈ Finset.Icc (-(d : ℤ) + (s : ℤ)) (M + (s : ℤ)),
          (PowerSeries.coeff c S).coeff m •
            ((Ring.choose (step * k) s : ℤ) • op (a + step * m - step * (s : ℤ)) v) := by
    symm
    refine Finset.sum_subset hsub_L fun m hm hnot ↦ ?_
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_Icc, not_and, not_le] at hnot
    by_cases hm1 : -(d : ℤ) + (s : ℤ) ≤ m
    · have hgt : M + (s : ℤ) < m := hnot hm1
      have harg : a + step * m - step * (s : ℤ) = a + step * (m - (s : ℤ)) := by ring
      rw [harg, (hvan_n (m - (s : ℤ)) (by lia)).1, smul_zero, smul_zero]
    · rw [not_le] at hm1
      rw [hS_lt c (by lia), zero_smul]
  rw [hL_trunc]
  refine Finset.sum_bij (fun m _ ↦ m - (s : ℤ)) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_Icc] at hm ⊢
    lia
  · intro m₁ _ m₂ _ heq; lia
  · intro n hn
    rw [Finset.mem_Icc] at hn
    refine ⟨n + (s : ℤ), Finset.mem_Icc.mpr (by lia), by lia⟩
  · intro m _
    have harg : a + step * m - step * (s : ℤ) = a + step * (m - (s : ℤ)) := by ring
    rw [sub_add_cancel, harg, ← Int.cast_smul_eq_zsmul R, smul_smul, mul_comm]

private lemma coeff_conj_expPosVertex_modeSeries_apply
    (x : ℤ → R) (op : ℤ → Module.End R (FockSpace R)) (step : ℤ) (hstep : step * step = 1)
    (Z : PowerSeries R) (shiftOp : PowerSeries R → ℤ → Module.End R (FockSpace R)) (p q : ℤ)
    (hconj : ∀ m : ℤ,
      expPosVertex x p q * op m * expPosVertex x (q - 1) (p + 1) = shiftOp Z m)
    (hshift : ∀ (m : ℤ) (u : FockSpace R),
      shiftOp Z m u = ∑ᶠ t : ℕ, PowerSeries.coeff t Z • op (m + step * (t : ℤ)) u)
    (hvanish : ∀ u : FockSpace R, ∃ M : ℤ, ∀ m : ℤ, M < step * m → op m u = 0)
    (Φ : PowerSeries (Module.End R (FockSpace R))) (S : Laurentβ R) (a : ℤ)
    (hS_lt : ∀ (d : ℕ) {m : ℤ}, m < -(d : ℤ) → (PowerSeries.coeff d S).coeff m = 0)
    (hΦ : ∀ (d : ℕ) (w : FockSpace R),
      PowerSeries.coeff d Φ w = ∑ᶠ m : ℤ, (PowerSeries.coeff d S).coeff m • op (a + step * m) w)
    (d : ℕ) (v : FockSpace R) :
    PowerSeries.coeff d (PowerSeries.C (expPosVertex x p q) * Φ *
        PowerSeries.C (expPosVertex x (q - 1) (p + 1))) v =
      ∑ᶠ n : ℤ, (PowerSeries.coeff d (S * zSeriesToLaurentβ Z)).coeff n •
        op (a + step * n) v := by
  let P := expPosVertex x p q
  let Pinv := expPosVertex x (q - 1) (p + 1)
  obtain ⟨M1, hM1⟩ := hvanish v
  obtain ⟨M2, hM2⟩ := hvanish (Pinv v)
  let M0 := max M1 M2
  let M : ℤ := max (M0 - step * a) (d : ℤ)
  have hvan_n : ∀ n : ℤ, M < n → op (a + step * n) v = 0 ∧ op (a + step * n) (Pinv v) = 0 := by
    intro n hn
    have hlt : M0 < step * (a + step * n) := by
      have h1 : step * (a + step * n) = step * a + n := by
        calc
          step * (a + step * n) = step * a + (step * step) * n := by ring
          _ = step * a + n := by rw [hstep, one_mul]
      lia
    exact ⟨hM1 _ (lt_of_le_of_lt (le_max_left _ _) hlt),
      hM2 _ (lt_of_le_of_lt (le_max_right _ _) hlt)⟩
  let T : Finset ℤ := Finset.Icc (-(d : ℤ)) M
  have hL : PowerSeries.coeff d (PowerSeries.C P * Φ * PowerSeries.C Pinv) v =
      ∑ m ∈ T, (PowerSeries.coeff d S).coeff m • shiftOp Z (a + step * m) v := by
    rw [PowerSeries.coeff_mul_C, mul_apply_eq_comp, PowerSeries.coeff_C_mul, mul_apply_eq_comp,
      hΦ d (Pinv v)]
    have hsub : (Function.support fun m : ℤ ↦
        (PowerSeries.coeff d S).coeff m • op (a + step * m) (Pinv v)) ⊆ ↑T := by
      intro m hm
      rw [Function.mem_support] at hm
      rw [Finset.mem_coe, Finset.mem_Icc]
      refine ⟨?_, ?_⟩
      · by_contra hlt; apply hm; rw [hS_lt d (by lia), zero_smul]
      · by_contra hgt; apply hm; rw [(hvan_n m (by lia)).2, smul_zero]
    rw [finsum_eq_sum_of_support_subset _ hsub, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, ← hconj (a + step * m), mul_apply_eq_comp, mul_apply_eq_comp]
  let K : ℕ := (M + (d : ℤ) + 1).toNat
  have hK : ∀ m ∈ T, ∀ t : ℕ, K ≤ t → op ((a + step * m) + step * (t : ℤ)) v = 0 := by
    intro m hm t ht
    rw [Finset.mem_Icc] at hm
    have harg : (a + step * m) + step * (t : ℤ) = a + step * (m + (t : ℤ)) := by ring
    rw [harg]
    exact (hvan_n (m + (t : ℤ)) (by lia)).1
  have hL_sum : PowerSeries.coeff d (PowerSeries.C P * Φ * PowerSeries.C Pinv) v =
      ∑ m ∈ T, ∑ t ∈ Finset.range K,
        ((PowerSeries.coeff d S).coeff m * PowerSeries.coeff t Z) •
          op (a + step * (m + (t : ℤ))) v := by
    rw [hL]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [hshift]
    have hsub : (Function.support fun t : ℕ ↦
        PowerSeries.coeff t Z • op ((a + step * m) + step * (t : ℤ)) v) ⊆ ↑(Finset.range K) := by
      intro t ht
      rw [Function.mem_support] at ht
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      exact ht (by rw [hK m hm t (not_lt.mp hge), smul_zero])
    rw [finsum_eq_sum_of_support_subset _ hsub, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have harg : (a + step * m) + step * (t : ℤ) = a + step * (m + (t : ℤ)) := by ring
    rw [smul_smul, harg]
  let T' : Finset ℤ := Finset.Icc (-(d : ℤ)) (M + (K : ℤ))
  have hrhs_sub : (Function.support fun n : ℤ ↦
      (PowerSeries.coeff d (S * zSeriesToLaurentβ Z)).coeff n • op (a + step * n) v) ⊆ ↑T' := by
    intro n hn
    rw [Function.mem_support] at hn
    rw [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · by_contra hlt
      apply hn
      rw [coeff_zSeriesToLaurentβ_mul_nonneg hS_lt d (by lia), zero_smul]
    · by_contra hgt
      apply hn
      rw [(hvan_n n (by lia)).1, smul_zero]
  rw [hL_sum, finsum_eq_sum_of_support_subset _ hrhs_sub]
  have hRHS_expand :
      (∑ n ∈ T',
          (PowerSeries.coeff d (S * zSeriesToLaurentβ Z)).coeff n • op (a + step * n) v) =
        ∑ n ∈ T', ∑ t ∈ Finset.range (n + (d : ℤ) + 1).toNat,
          ((PowerSeries.coeff d S).coeff (n - (t : ℤ)) * PowerSeries.coeff t Z) •
            op (a + step * n) v := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (d, 0)]
    · rw [coeff_zSeriesToLaurentβ, ite_eq_left rfl, HahnSeries.coeff_mul, ← Finset.sum_smul]
      congr 1
      let A := Finset.antidiagonal (PowerSeries.coeff d S).isPWO_support
        (HahnSeries.ofPowerSeries ℤ R Z).isPWO_support n
      rw [Finset.sum_subset (s₁ := A) (s₂ := (Finset.range (n + (d : ℤ) + 1).toNat).image
          fun t : ℕ ↦ (n - (t : ℤ), (t : ℤ)))]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [HahnSeries.ofPowerSeries_apply_coeff]
        · intro t₁ _ t₂ _ heq
          exact Int.ofNat.inj (congrArg Prod.snd heq)
      · intro pq hpq
        rcases Finset.mem_antidiagonal.mp hpq with ⟨hpS, hqZ, hsum⟩
        rw [Finset.mem_image]
        have hq0 : 0 ≤ pq.2 := by
          by_contra hlt
          rw [HahnSeries.mem_support, HahnSeries.ofPowerSeries_apply,
            HahnSeries.embDomain_of_notMem_range] at hqZ
          · exact hqZ rfl
          · rintro ⟨k, hk⟩; exact hlt (by rw [← hk]; exact Int.natCast_nonneg k)
        have hp_ge : -(d : ℤ) ≤ pq.1 := by
          by_contra hlt
          rw [HahnSeries.mem_support] at hpS
          exact hpS (hS_lt d (by lia))
        refine ⟨pq.2.toNat, Finset.mem_range.mpr (by lia), Prod.ext (by lia) (by lia)⟩
      · intro pq hpq hnot
        rcases Finset.mem_image.mp hpq with ⟨t, _, rfl⟩
        rw [Finset.mem_antidiagonal] at hnot
        by_cases hp0 : (PowerSeries.coeff d S).coeff (n - (t : ℤ)) = 0
        · rw [hp0, zero_mul]
        · by_cases hq0 : (HahnSeries.ofPowerSeries ℤ R Z).coeff (t : ℤ) = 0
          · rw [hq0, mul_zero]
          · exfalso
            exact hnot ⟨(HahnSeries.mem_support _ _).mpr hp0,
              (HahnSeries.mem_support _ _).mpr hq0, by lia⟩
    · intro ab hab hne
      have hab' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      have hb0 : ab.2 ≠ 0 := fun h0 ↦ hne (Prod.ext (by omega) h0)
      rw [coeff_zSeriesToLaurentβ, ite_eq_right_iff.mpr (fun h ↦ absurd h hb0), mul_zero]
    · intro hnot
      exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero d))).elim
  rw [hRHS_expand]
  have hRHS_extend :
      (∑ n ∈ T', ∑ t ∈ Finset.range (n + (d : ℤ) + 1).toNat,
          ((PowerSeries.coeff d S).coeff (n - (t : ℤ)) * PowerSeries.coeff t Z) •
            op (a + step * n) v) =
        ∑ n ∈ T', ∑ t ∈ Finset.range K,
          if n - (t : ℤ) ∈ T then
            ((PowerSeries.coeff d S).coeff (n - (t : ℤ)) * PowerSeries.coeff t Z) •
              op (a + step * n) v
          else 0 := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    trans ∑ t ∈ Finset.range (n + (d : ℤ) + 1).toNat,
        if n - (t : ℤ) ∈ T then
          ((PowerSeries.coeff d S).coeff (n - (t : ℤ)) * PowerSeries.coeff t Z) •
            op (a + step * n) v
        else 0
    · refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Finset.mem_range] at ht
      by_cases hmem : n - (t : ℤ) ∈ T
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmem)]
        rw [Finset.mem_Icc, not_and, not_le] at hmem
        have hgt : M < n - (t : ℤ) := hmem (by lia)
        rw [(hvan_n n (by lia)).1, smul_zero]
    · by_cases hle : (n + (d : ℤ) + 1).toNat ≤ K
      · refine Finset.sum_subset (Finset.range_mono hle) fun t ht hnot ↦ ?_
        rw [Finset.mem_range, not_lt] at hnot
        rw [ite_eq_right]
        intro hmem
        rw [Finset.mem_Icc] at hmem
        lia
      · rw [not_le] at hle
        symm
        refine Finset.sum_subset (Finset.range_mono (le_of_lt hle)) fun t ht hnot ↦ ?_
        rw [Finset.mem_range] at ht
        rw [Finset.mem_range, not_lt] at hnot
        have h1 : (K : ℤ) ≤ (t : ℤ) := Int.ofNat_le.mpr hnot
        have h2 : M + (d : ℤ) + 1 ≤ (K : ℤ) := Int.self_le_toNat (M + (d : ℤ) + 1)
        have h3 : (t : ℤ) < ((n + (d : ℤ) + 1).toNat : ℤ) := Int.ofNat_lt.mpr ht
        have h4 : ((n + (d : ℤ) + 1).toNat : ℤ) = n + (d : ℤ) + 1 :=
          Int.toNat_of_nonneg (by lia)
        have hn_gt : M < n := by lia
        rw [(hvan_n n hn_gt).1, smul_zero, ite_self]
  rw [hRHS_extend, Finset.sum_comm (s := T') (t := Finset.range K),
    Finset.sum_comm (s := T) (t := Finset.range K)]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun m _ ↦ m + (t : ℤ)) (fun n _ ↦ n - (t : ℤ))
    ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc]
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_range] at ht
    refine ⟨⟨by lia, by lia⟩, ?_⟩
    rw [add_sub_cancel_right]
    exact Finset.mem_Icc.mpr hm
  · intro n hn
    exact (Finset.mem_filter.mp hn).2
  · intro m _; exact add_sub_cancel_right m (t : ℤ)
  · intro n _; exact sub_add_cancel n (t : ℤ)
  · intro m _; rw [add_sub_cancel_right]

/-- Action of `PowerSeries.coeff d (conjA x r lam f q0 i)` on `FockSpace R`. -/
theorem coeff_conjA_apply (x : ℤ → R) (r : ℕ) (lam : Fin r → ℕ) (f : Fin r → ℤ) (q0 : ℤ)
    (i : Fin r) (d : ℕ) (v : FockSpace R) :
    PowerSeries.coeff d (conjA x r lam f q0 i) v =
      ∑ᶠ n : ℤ, (PowerSeries.coeff d (laurentA x r q0 (f i) i)).coeff n •
        psiEnd ((lam i : ℤ) - ((i : ℤ) + 1) - n) v := by
  let a : ℤ := (lam i : ℤ) - ((i : ℤ) + 1)
  let k : ℤ := (r : ℤ) - 1 - (i : ℕ)
  have hstep : (-1 : ℤ) * (-1 : ℤ) = 1 := by decide
  have hvanish : ∀ u : FockSpace R, ∃ M : ℤ, ∀ m : ℤ, M < (-1 : ℤ) * m → psiEnd m u = 0 :=
    fun u ↦ let ⟨B, hB⟩ := exists_lt_psiEnd_eq_zero u; ⟨-B, fun m hm ↦ hB m (by lia)⟩
  have hconj_zpow : ∀ k' m : ℤ,
      (↑(expNegBetaUnit R ^ k') : PowerSeries (Module.End R (FockSpace R))) *
        PowerSeries.C (psiEnd m) *
        (↑(expNegBetaUnit R ^ (-k')) : PowerSeries (Module.End R (FockSpace R))) =
      PowerSeries.mk fun s ↦ Ring.choose ((-1 : ℤ) * k') s • psiEnd (m - (-1 : ℤ) * (s : ℤ)) := by
    intro k' m
    rw [expNegBetaUnit_zpow_conj_psiEnd k' m]
    ext s
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, neg_one_mul, neg_mul, sub_neg_eq_add,
      one_mul]
  have h1 := coeff_zpow_conj_modeSeries_apply psiEnd (-1) hstep hconj_zpow hvanish
    (innerA x (f i) a) (genSeriesDoubleBracket x (f i) 1) a k
    (fun c {m} hm ↦ coeff_genSeriesDoubleBracket_eq_zero_of_lt x (f i) 1 c hm)
    (coeff_innerA_apply x (f i) a)
  have hS1_lt : ∀ (c : ℕ) {m : ℤ}, m < -(c : ℤ) →
      (PowerSeries.coeff c (genSeriesDoubleBracket x (f i) 1 *
        binomialSeriesZInv ((-1 : ℤ) * k))).coeff m = 0 :=
    coeff_mul_binomialSeriesZInv_eq_zero_of_lt _
      (fun c {m} hm ↦ coeff_genSeriesDoubleBracket_eq_zero_of_lt x (f i) 1 c hm)
  have hconj_pos : ∀ m : ℤ,
      expPosVertex x 0 q0 * psiEnd m * expPosVertex x (q0 - 1) (0 + 1) =
        psiShiftSeriesOp (grothZUnit x 0 q0 : PowerSeries R) m :=
    fun m ↦ expPosVertex_conj_psiEnd x 0 q0 m
  have hshift : ∀ (m : ℤ) (u : FockSpace R),
      psiShiftSeriesOp (grothZUnit x 0 q0 : PowerSeries R) m u =
        ∑ᶠ t : ℕ, PowerSeries.coeff t (grothZUnit x 0 q0 : PowerSeries R) •
          psiEnd (m + (-1 : ℤ) * (t : ℤ)) u := by
    intro m u
    rw [psiShiftSeriesOp_apply_eq_finsum]
    refine finsum_congr fun t ↦ ?_
    rw [show m - (t : ℤ) = m + (-1 : ℤ) * (t : ℤ) by lia]
  have h2 := coeff_conj_expPosVertex_modeSeries_apply x psiEnd (-1) hstep
    (grothZUnit x 0 q0 : PowerSeries R) psiShiftSeriesOp 0 q0 hconj_pos hshift hvanish _
    (genSeriesDoubleBracket x (f i) 1 * binomialSeriesZInv ((-1 : ℤ) * k)) a hS1_lt h1 d v
  rw [conjA_def]
  change PowerSeries.coeff d (PowerSeries.C (expPosVertex x 0 q0) *
      ((↑(expNegBetaUnit R ^ k) : PowerSeries (Module.End R (FockSpace R))) *
        innerA x (f i) a *
        (↑(expNegBetaUnit R ^ (-k)) : PowerSeries (Module.End R (FockSpace R)))) *
      PowerSeries.C (expPosVertex x (q0 - 1) (0 + 1))) v = _
  rw [h2, laurentA_def]
  refine finsum_congr fun n ↦ ?_
  have hk_eq : (-1 : ℤ) * k = -((r : ℤ) - 1 - (i : ℤ)) := by dsimp [k]; lia
  rw [hk_eq, show a + (-1 : ℤ) * n = (lam i : ℤ) - ((i : ℤ) + 1) - n by dsimp [a]; lia]

/-- Action of `PowerSeries.coeff d (conjB x r mu g q0 j)` on `FockSpace R`. -/
theorem coeff_conjB_apply (x : ℤ → R) (r : ℕ) (mu : Fin r → ℕ) (g : Fin r → ℤ) (q0 : ℤ)
    (j : Fin r) (d : ℕ) (v : FockSpace R) :
    PowerSeries.coeff d (conjB x r mu g q0 j) v =
      ∑ᶠ n : ℤ, (PowerSeries.coeff d (laurentB x r q0 (g j) j)).coeff n •
        psiStarEnd ((mu j : ℤ) - ((j : ℤ) + 1) + n) v := by
  let b : ℤ := (mu j : ℤ) - ((j : ℤ) + 1)
  let k : ℤ := (r : ℤ) - 1 - (j : ℕ)
  have hstep : (1 : ℤ) * (1 : ℤ) = 1 := by decide
  have hvanish : ∀ u : FockSpace R, ∃ M : ℤ, ∀ m : ℤ, M < (1 : ℤ) * m → psiStarEnd m u = 0 :=
    fun u ↦ let ⟨B, hB⟩ := exists_gt_psiStarEnd_eq_zero u; ⟨B, fun m hm ↦ hB m (by lia)⟩
  have hconj_zpow : ∀ k' m : ℤ,
      (↑(expNegBetaUnit R ^ k') : PowerSeries (Module.End R (FockSpace R))) *
        PowerSeries.C (psiStarEnd m) *
        (↑(expNegBetaUnit R ^ (-k')) : PowerSeries (Module.End R (FockSpace R))) =
      PowerSeries.mk fun s ↦ Ring.choose ((1 : ℤ) * k') s • psiStarEnd (m - (1 : ℤ) * (s : ℤ)) := by
    intro k' m
    rw [expNegBetaUnit_zpow_conj_psiStarEnd k' m]
    ext s
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, one_mul, one_mul]
  have h1 := coeff_zpow_conj_modeSeries_apply psiStarEnd 1 hstep hconj_zpow hvanish
    (innerB x (g j) b) (dualFactorLaurent x (g j)) b k
    (fun c {m} hm ↦ coeff_dualFactorLaurent_eq_zero_of_lt x (g j) c (by lia))
    (coeff_innerB_apply x (g j) b)
  have hS1_lt : ∀ (c : ℕ) {m : ℤ}, m < -(c : ℤ) →
      (PowerSeries.coeff c (dualFactorLaurent x (g j) *
        binomialSeriesZInv ((1 : ℤ) * k))).coeff m = 0 :=
    coeff_mul_binomialSeriesZInv_eq_zero_of_lt _
      (fun c {m} hm ↦ coeff_dualFactorLaurent_eq_zero_of_lt x (g j) c (by lia))
  have hconj_pos : ∀ m : ℤ,
      expPosVertex x 0 q0 * psiStarEnd m * expPosVertex x (q0 - 1) (0 + 1) =
        psiStarShiftSeriesOp ((grothZUnit x 0 q0)⁻¹ : (PowerSeries R)ˣ).val m :=
    fun m ↦ expPosVertex_conj_psiStarEnd x 0 q0 m
  have hshift : ∀ (m : ℤ) (u : FockSpace R),
      psiStarShiftSeriesOp ((grothZUnit x 0 q0)⁻¹ : (PowerSeries R)ˣ).val m u =
        ∑ᶠ t : ℕ, PowerSeries.coeff t ((grothZUnit x 0 q0)⁻¹ : (PowerSeries R)ˣ).val •
          psiStarEnd (m + (1 : ℤ) * (t : ℤ)) u := by
    intro m u
    rw [psiStarShiftSeriesOp_apply_eq_finsum]
    refine finsum_congr fun t ↦ ?_
    rw [one_mul]
  have h2 := coeff_conj_expPosVertex_modeSeries_apply x psiStarEnd 1 hstep
    ((grothZUnit x 0 q0)⁻¹ : (PowerSeries R)ˣ).val psiStarShiftSeriesOp 0 q0 hconj_pos hshift
    hvanish _ (dualFactorLaurent x (g j) * binomialSeriesZInv ((1 : ℤ) * k)) b hS1_lt h1 d v
  rw [conjB_def]
  change PowerSeries.coeff d (PowerSeries.C (expPosVertex x 0 q0) *
      ((↑(expNegBetaUnit R ^ k) : PowerSeries (Module.End R (FockSpace R))) *
        innerB x (g j) b *
        (↑(expNegBetaUnit R ^ (-k)) : PowerSeries (Module.End R (FockSpace R)))) *
      PowerSeries.C (expPosVertex x (q0 - 1) (0 + 1))) v = _
  rw [h2, laurentB_def]
  refine finsum_congr fun n ↦ ?_
  have hk_eq : (1 : ℤ) * k = (r : ℤ) - 1 - (j : ℤ) := by dsimp [k]; lia
  rw [hk_eq, show b + (1 : ℤ) * n = (mu j : ℤ) - ((j : ℤ) + 1) + n by dsimp [b]; lia]

end ModeSeries

end Papers.arxiv_2306_00304
