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

public import Papers.arxiv_2306_00304.VertexInterval

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Operator-Level Grothendieck Vertex Commutation Laws

This module proves the operator-level mode-series commutation laws `\eqref{eq:comm_Groth}` and
`\eqref{eq:comm_dual_Groth}` of `arXiv:2306.00304v1` (Section 3.1) for arbitrary left/right
`PowerSeries (Module.End R (FockSpace R))` factors, under standard Lean axioms.

## Main declarations

* `lhsGrothOp`, `rhsGrothOp`, `lhsDualGrothOp`, `rhsDualGrothOp`: mode operators for
  `e^{H(x^{[p/q]})} ψ_n e^{-H^*(-β)}`, `e^{-H^*(-β)} ψ_k e^{H(x^{[p/q]})}`,
  `e^{H^*(-β)} ψ*_n e^{-H(x^{[p/q]})}`, and `e^{-H(x^{[p/q]})} ψ*_k e^{H^*(-β)}`.
* `coeff_lhsGrothOp_apply`, `coeff_sandwich_lhsGrothOp_apply`: operator-level mode commutation
  `\eqref{eq:comm_Groth}`.
* `coeff_lhsDualGrothOp_apply`, `coeff_sandwich_lhsDualGrothOp_apply`: operator-level mode
  commutation `\eqref{eq:comm_dual_Groth}`.

## Source correspondence

* Section 3.1 (`main.tex:367-388`), mode-coefficient commutation forms of `\eqref{eq:comm_Groth}`
  and `\eqref{eq:comm_dual_Groth}`: `coeff_lhsGrothOp_apply`, `coeff_sandwich_lhsGrothOp_apply`,
  `coeff_lhsDualGrothOp_apply`, `coeff_sandwich_lhsDualGrothOp_apply`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_00304

open FreeFermion

section ModeCommutation

variable {R : Type*} [CommRing R]

private lemma sum_antidiagonal_assoc {α : Type*} [AddCommMonoid α] (d : ℕ)
    (f : ℕ → ℕ → ℕ → α) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.1, f q.1 q.2 p.2 =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2, f p.1 q.1 q.2 := by
  have h1 :
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
          ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.1, f q.1 q.2 p.2) =
        ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal d).sigma
          (fun p ↦ Finset.HasAntidiagonal.antidiagonal p.1), f x.2.1 x.2.2 x.1.2 :=
    Finset.sum_sigma' (Finset.HasAntidiagonal.antidiagonal d)
      (fun p ↦ Finset.HasAntidiagonal.antidiagonal p.1)
      (fun p q ↦ f q.1 q.2 p.2)
  have h2 :
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
          ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2, f p.1 q.1 q.2) =
        ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal d).sigma
          (fun p ↦ Finset.HasAntidiagonal.antidiagonal p.2), f x.1.1 x.2.1 x.2.2 :=
    Finset.sum_sigma' (Finset.HasAntidiagonal.antidiagonal d)
      (fun p ↦ Finset.HasAntidiagonal.antidiagonal p.2)
      (fun p q ↦ f p.1 q.1 q.2)
  rw [h1, h2]
  refine Finset.sum_bij'
    (fun x _ ↦ ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩)
    (fun y _ ↦ ⟨(y.1.1 + y.2.1, y.2.2), (y.1.1, y.2.1)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
    exact ⟨by omega, trivial⟩
  · rintro ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ hy
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hy ⊢
    exact ⟨by omega, trivial⟩
  · rintro ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hx
    exact Sigma.ext (Prod.ext hx.2 rfl) HEq.rfl
  · rintro ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ hy
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hy
    exact Sigma.ext (Prod.ext rfl hy.2) HEq.rfl
  · intro x _; rfl

private lemma coeff_oneAddBetaZInvUnit_inv_mul_zSeriesToLaurentβ (F : PowerSeries R) (s : ℕ)
    (m : ℤ) :
    (PowerSeries.coeff s
        (((oneAddBetaZInvUnit R)⁻¹ : (Laurentβ R)ˣ).val * zSeriesToLaurentβ F)).coeff m =
      if 0 ≤ m + (s : ℤ) then
        (Ring.choose (-1 : ℤ) s : ℤ) • PowerSeries.coeff (m + (s : ℤ)).toNat F
      else 0 := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (s, 0)]
  · dsimp only
    rw [coeff_zSeriesToLaurentβ, ite_eq_left rfl,
      coeff_oneAddBetaZInvUnit_inv, smul_mul_assoc, HahnSeries.coeff_smul,
      HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add]
    split_ifs with h
    · have hcast : m + (s : ℤ) = ((m + (s : ℤ)).toNat : ℤ) := by lia
      conv_lhs => rw [hcast]
      rw [HahnSeries.ofPowerSeries_apply_coeff]
    · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range, smul_zero]
      rintro ⟨k, hk⟩
      exact h (by rw [← hk]; exact Int.natCast_nonneg k)
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have hb0 : b ≠ 0 := fun hb ↦ hne (Prod.ext (by lia) hb)
    rw [coeff_zSeriesToLaurentβ, ite_eq_right hb0, mul_zero]
  · intro hmem
    exact (hmem (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero s))).elim

private lemma coeff_oneAddBetaZInvUnit_mul_zSeriesToLaurentβ (G : PowerSeries R) (s : ℕ)
    (a : ℤ) :
    (PowerSeries.coeff s ((oneAddBetaZInvUnit R : Laurentβ R) * zSeriesToLaurentβ G)).coeff a =
      if s = 0 then if 0 ≤ a then PowerSeries.coeff a.toNat G else 0
      else if s = 1 then if 0 ≤ a + 1 then PowerSeries.coeff (a + 1).toNat G else 0
      else 0 := by
  rw [val_oneAddBetaZInvUnit, add_mul, one_mul, mul_assoc, map_add, HahnSeries.coeff_add,
    coeff_zSeriesToLaurentβ, betaVar_def]
  cases s with
  | zero =>
    rw [ite_eq_left rfl, PowerSeries.coeff_zero_X_mul, HahnSeries.coeff_zero,
      add_zero, ite_eq_left rfl]
    split_ifs with h
    · have hcast : a = (a.toNat : ℤ) := by lia
      conv_lhs => rw [hcast]
      rw [HahnSeries.ofPowerSeries_apply_coeff]
    · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
      rintro ⟨k, hk⟩
      exact h (by rw [← hk]; exact Int.natCast_nonneg k)
  | succ s =>
    rw [ite_eq_right (Nat.succ_ne_zero s), HahnSeries.coeff_zero,
      zero_add, PowerSeries.coeff_succ_X_mul, zPow_def, PowerSeries.coeff_C_mul,
      coeff_zSeriesToLaurentβ]
    cases s with
    | zero =>
      rw [ite_eq_left rfl, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add,
        ite_eq_right (Nat.succ_ne_zero 0), ite_eq_left rfl]
      split_ifs with h
      · have hcast : a + 1 = ((a + 1).toNat : ℤ) := by lia
        conv_lhs => rw [hcast]
        rw [HahnSeries.ofPowerSeries_apply_coeff]
      · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
        rintro ⟨k, hk⟩
        exact h (by rw [← hk]; exact Int.natCast_nonneg k)
    | succ s =>
      rw [ite_eq_right (Nat.succ_ne_zero s), mul_zero,
        HahnSeries.coeff_zero, ite_eq_right (Nat.succ_ne_zero _),
        ite_eq_right (by omega)]

private lemma sandwich_antidiag_reassoc
    (ΦL ΦR : PowerSeries (Module.End R (FockSpace R))) (T : Finset ℤ)
    (c : ℕ → ℤ → R) (op : ℤ → PowerSeries (Module.End R (FockSpace R)))
    (d : ℕ) (v : FockSpace R) :
    (∑ p' ∈ Finset.HasAntidiagonal.antidiagonal d,
        ∑ q' ∈ Finset.HasAntidiagonal.antidiagonal p'.1,
        ∑ r ∈ Finset.HasAntidiagonal.antidiagonal q'.2, ∑ m ∈ T,
          c r.1 m • (PowerSeries.coeff q'.1 ΦL * PowerSeries.coeff r.2 (op m))
            (PowerSeries.coeff p'.2 ΦR v)) =
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal d, ∑ m ∈ T,
        c ab.1 m •
          (∑ u ∈ Finset.HasAntidiagonal.antidiagonal ab.2,
            ∑ w ∈ Finset.HasAntidiagonal.antidiagonal u.1,
            (PowerSeries.coeff w.1 ΦL * PowerSeries.coeff w.2 (op m))
              (PowerSeries.coeff u.2 ΦR v)) := by
  calc
    (∑ p' ∈ Finset.HasAntidiagonal.antidiagonal d,
        ∑ q' ∈ Finset.HasAntidiagonal.antidiagonal p'.1,
        ∑ r ∈ Finset.HasAntidiagonal.antidiagonal q'.2, ∑ m ∈ T,
          c r.1 m • (PowerSeries.coeff q'.1 ΦL * PowerSeries.coeff r.2 (op m))
            (PowerSeries.coeff p'.2 ΦR v))
      = ∑ p' ∈ Finset.HasAntidiagonal.antidiagonal d,
          ∑ q' ∈ Finset.HasAntidiagonal.antidiagonal p'.1,
          ∑ r ∈ Finset.HasAntidiagonal.antidiagonal q'.2, ∑ m ∈ T,
            c q'.1 m • (PowerSeries.coeff r.1 ΦL * PowerSeries.coeff r.2 (op m))
              (PowerSeries.coeff p'.2 ΦR v) := by
        refine Finset.sum_congr rfl fun p' _ ↦ ?_
        rw [← sum_antidiagonal_assoc p'.1 (f := fun a b c' ↦ ∑ m ∈ T,
          c b m • (PowerSeries.coeff a ΦL * PowerSeries.coeff c' (op m))
            (PowerSeries.coeff p'.2 ΦR v))]
        have hswap :
            (∑ q' ∈ Finset.HasAntidiagonal.antidiagonal p'.1,
                ∑ r ∈ Finset.HasAntidiagonal.antidiagonal q'.1, ∑ m ∈ T,
                  c r.2 m • (PowerSeries.coeff r.1 ΦL * PowerSeries.coeff q'.2 (op m))
                    (PowerSeries.coeff p'.2 ΦR v)) =
              ∑ q' ∈ Finset.HasAntidiagonal.antidiagonal p'.1,
                ∑ r ∈ Finset.HasAntidiagonal.antidiagonal q'.1, ∑ m ∈ T,
                  c r.1 m • (PowerSeries.coeff r.2 ΦL * PowerSeries.coeff q'.2 (op m))
                    (PowerSeries.coeff p'.2 ΦR v) := by
          refine Finset.sum_congr rfl fun q' _ ↦ ?_
          rw [← Finset.Nat.sum_antidiagonal_swap (f := fun r : ℕ × ℕ ↦ ∑ m ∈ T,
            c r.2 m • (PowerSeries.coeff r.1 ΦL * PowerSeries.coeff q'.2 (op m))
              (PowerSeries.coeff p'.2 ΦR v))]
          simp only [Prod.fst_swap, Prod.snd_swap]
        rw [hswap]
        exact sum_antidiagonal_assoc p'.1 (f := fun a b c' ↦ ∑ m ∈ T,
          c a m • (PowerSeries.coeff b ΦL * PowerSeries.coeff c' (op m))
            (PowerSeries.coeff p'.2 ΦR v))
    _ = ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal d, ∑ m ∈ T,
          c ab.1 m •
            (∑ u ∈ Finset.HasAntidiagonal.antidiagonal ab.2,
              ∑ w ∈ Finset.HasAntidiagonal.antidiagonal u.1,
              (PowerSeries.coeff w.1 ΦL * PowerSeries.coeff w.2 (op m))
                (PowerSeries.coeff u.2 ΦR v)) := by
        rw [sum_antidiagonal_assoc d (f := fun a b c' ↦
          ∑ r ∈ Finset.HasAntidiagonal.antidiagonal b, ∑ m ∈ T,
            c a m • (PowerSeries.coeff r.1 ΦL * PowerSeries.coeff r.2 (op m))
              (PowerSeries.coeff c' ΦR v))]
        refine Finset.sum_congr rfl fun ab _ ↦ ?_
        rw [Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.smul_sum]

variable [Algebra ℚ R]

/-- Left-hand side mode `n` of `\eqref{eq:comm_Groth}`:
`e^{H(x^{[p/q]})} ψ_n e^{-H^*(-\beta)}`. -/
def lhsGrothOp (x : ℤ → R) (p q n : ℤ) : PowerSeries (Module.End R (FockSpace R)) :=
  PowerSeries.C (expPosVertex x p q) * PowerSeries.C (psiEnd n) *
    (↑(expNegBetaUnit R)⁻¹ : PowerSeries (Module.End R (FockSpace R)))

theorem lhsGrothOp_def (x : ℤ → R) (p q n : ℤ) :
    lhsGrothOp x p q n =
      PowerSeries.C (expPosVertex x p q) * PowerSeries.C (psiEnd n) *
        (↑(expNegBetaUnit R)⁻¹ : PowerSeries (Module.End R (FockSpace R))) := by
  rw [lhsGrothOp]

/-- Right-hand side mode `k` of `\eqref{eq:comm_Groth}`:
`e^{-H^*(-\beta)} ψ_k e^{H(x^{[p/q]})}`. -/
def rhsGrothOp (x : ℤ → R) (p q k : ℤ) : PowerSeries (Module.End R (FockSpace R)) :=
  (↑(expNegBetaUnit R)⁻¹ : PowerSeries (Module.End R (FockSpace R))) * PowerSeries.C (psiEnd k) *
    PowerSeries.C (expPosVertex x p q)

theorem rhsGrothOp_def (x : ℤ → R) (p q k : ℤ) :
    rhsGrothOp x p q k =
      (↑(expNegBetaUnit R)⁻¹ : PowerSeries (Module.End R (FockSpace R))) *
        PowerSeries.C (psiEnd k) * PowerSeries.C (expPosVertex x p q) := by
  rw [rhsGrothOp]

/-- Left-hand side mode `n` of `\eqref{eq:comm_dual_Groth}`:
`e^{H^*(-\beta)} ψ*_n e^{-H(x^{[p/q]})}`. -/
def lhsDualGrothOp (x : ℤ → R) (p q n : ℤ) : PowerSeries (Module.End R (FockSpace R)) :=
  (expNegBetaUnit R : PowerSeries (Module.End R (FockSpace R))) * PowerSeries.C (psiStarEnd n) *
    PowerSeries.C (expPosVertex x (q - 1) (p + 1))

theorem lhsDualGrothOp_def (x : ℤ → R) (p q n : ℤ) :
    lhsDualGrothOp x p q n =
      (expNegBetaUnit R : PowerSeries (Module.End R (FockSpace R))) * PowerSeries.C (psiStarEnd n) *
        PowerSeries.C (expPosVertex x (q - 1) (p + 1)) := by
  rw [lhsDualGrothOp]

/-- Right-hand side mode `k` of `\eqref{eq:comm_dual_Groth}`:
`e^{-H(x^{[p/q]})} ψ*_k e^{H^*(-\beta)}`. -/
def rhsDualGrothOp (x : ℤ → R) (p q k : ℤ) : PowerSeries (Module.End R (FockSpace R)) :=
  PowerSeries.C (expPosVertex x (q - 1) (p + 1)) * PowerSeries.C (psiStarEnd k) *
    (expNegBetaUnit R : PowerSeries (Module.End R (FockSpace R)))

theorem rhsDualGrothOp_def (x : ℤ → R) (p q k : ℤ) :
    rhsDualGrothOp x p q k =
      PowerSeries.C (expPosVertex x (q - 1) (p + 1)) * PowerSeries.C (psiStarEnd k) *
        (expNegBetaUnit R : PowerSeries (Module.End R (FockSpace R))) := by
  rw [rhsDualGrothOp]

private lemma coeff_psiShiftSeriesOp_mul_expNegBetaUnit_inv (F : PowerSeries R) (n : ℤ)
    (d : ℕ) (u : FockSpace R) :
    PowerSeries.coeff d
        (PowerSeries.C (psiShiftSeriesOp F n) *
          (↑(expNegBetaUnit R)⁻¹ : PowerSeries (Module.End R (FockSpace R)))) u =
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal d, ∑ᶠ m : ℤ,
        (PowerSeries.coeff ab.1
          (((oneAddBetaZInvUnit R)⁻¹ : (Laurentβ R)ˣ).val * zSeriesToLaurentβ F)).coeff m •
          PowerSeries.coeff (R := Module.End R (FockSpace R)) ab.2
            ((↑(expNegBetaUnit R)⁻¹ : PowerSeries (Module.End R (FockSpace R))) *
              PowerSeries.C (psiEnd (n - m))) u := by
  let Ninv : PowerSeries (Module.End R (FockSpace R)) := ↑(expNegBetaUnit R)⁻¹
  obtain ⟨Bd, hBd⟩ := exists_lt_psiEnd_eq_zero (PowerSeries.coeff d Ninv u)
  obtain ⟨Bu, hBu⟩ := exists_lt_psiEnd_eq_zero u
  let B := min Bd Bu
  have hB : ∀ m < B, psiEnd m (PowerSeries.coeff d Ninv u) = 0 ∧ psiEnd m u = 0 := fun m hm ↦
    ⟨hBd m (lt_of_lt_of_le hm (min_le_left _ _)), hBu m (lt_of_lt_of_le hm (min_le_right _ _))⟩
  let K : ℕ := (n - B + (d : ℤ) + 1).toNat
  have hK_bound : ∀ k : ℕ, K ≤ k → ∀ s : ℕ, s ≤ d → psiEnd (n - (k : ℤ) + (s : ℤ)) u = 0 :=
    fun k hk s hs ↦ (hB _ (by lia)).2
  have hK_dn : ∀ k : ℕ, K ≤ k → psiEnd (n - (k : ℤ)) (PowerSeries.coeff d Ninv u) = 0 :=
    fun k hk ↦ (hB _ (by lia)).1
  have hlhs_fin : PowerSeries.coeff d (PowerSeries.C (psiShiftSeriesOp F n) * Ninv) u =
      ∑ k ∈ Finset.range K, PowerSeries.coeff k F •
        psiEnd (n - (k : ℤ)) (PowerSeries.coeff d Ninv u) := by
    rw [PowerSeries.coeff_C_mul, mul_apply_eq_comp, psiShiftSeriesOp_apply_eq_finsum]
    refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
    rw [Function.mem_support] at hk
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    exact hk (by rw [hK_dn k (not_lt.mp hge), smul_zero])
  have hterm : ∀ k ∈ Finset.range K,
      PowerSeries.coeff k F • psiEnd (n - (k : ℤ)) (PowerSeries.coeff d Ninv u) =
        ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal d,
          (PowerSeries.coeff k F * (Ring.choose (-1 : ℤ) ab.1 : ℤ)) •
            PowerSeries.coeff ab.2 Ninv (psiEnd (n - (k : ℤ) + (ab.1 : ℤ)) u) := by
    intro k _
    have hswap : PowerSeries.C (psiEnd (n - (k : ℤ))) * Ninv =
        Ninv * PowerSeries.mk fun s ↦ Ring.choose (-1 : ℤ) s • psiEnd (n - (k : ℤ) + (s : ℤ)) := by
      have hconj := expNegBetaUnit_conj_psiEnd (R := R) (n - (k : ℤ))
      calc
        PowerSeries.C (psiEnd (n - (k : ℤ))) * Ninv
            = Ninv * ((expNegBetaUnit R : PowerSeries (Module.End R (FockSpace R))) *
                PowerSeries.C (psiEnd (n - (k : ℤ))) * Ninv) := by
              rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
                one_mul]
        _ = _ := by rw [hconj]
    have hcoeff : psiEnd (n - (k : ℤ)) (PowerSeries.coeff d Ninv u) =
        PowerSeries.coeff (R := Module.End R (FockSpace R)) d
          (PowerSeries.C (psiEnd (n - (k : ℤ))) * Ninv) u := by
      rw [PowerSeries.coeff_C_mul, mul_apply_eq_comp]
    rw [hcoeff, hswap, PowerSeries.coeff_mul, LinearMap.sum_apply, Finset.smul_sum,
      ← Finset.Nat.sum_antidiagonal_swap]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    simp only [Prod.fst_swap, Prod.snd_swap, PowerSeries.coeff_mk, mul_apply_eq_comp,
      LinearMap.smul_apply, map_zsmul]
    rw [smul_comm (PowerSeries.coeff k F), ← Int.cast_smul_eq_zsmul R, smul_smul,
      mul_comm (PowerSeries.coeff k F)]
  rw [hlhs_fin, Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  have hab_sum : ab.1 + ab.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  let T := Finset.Icc (-(ab.1 : ℤ)) ((K : ℤ) - 1 - (ab.1 : ℤ))
  have hsub : (Function.support fun m : ℤ ↦
      (PowerSeries.coeff ab.1
        (((oneAddBetaZInvUnit R)⁻¹ : (Laurentβ R)ˣ).val * zSeriesToLaurentβ F)).coeff m •
        PowerSeries.coeff (R := Module.End R (FockSpace R)) ab.2
          (Ninv * PowerSeries.C (psiEnd (n - m))) u) ⊆ ↑T := by
    intro m hm
    rw [Function.mem_support] at hm
    rw [Finset.mem_coe, Finset.mem_Icc]
    have h1 : -(ab.1 : ℤ) ≤ m := by
      by_contra hlt
      rw [not_le] at hlt
      apply hm
      rw [coeff_oneAddBetaZInvUnit_inv_mul_zSeriesToLaurentβ,
        ite_eq_right (by lia), zero_smul]
    have h2 : m ≤ (K : ℤ) - 1 - (ab.1 : ℤ) := by
      by_contra hgt
      rw [not_le] at hgt
      apply hm
      rw [PowerSeries.coeff_mul_C, mul_apply_eq_comp]
      have hmn : n - m < B := by lia
      rw [(hB _ hmn).2, map_zero, smul_zero]
    exact ⟨h1, h2⟩
  rw [finsum_eq_sum_of_support_subset _ hsub]
  refine Finset.sum_bij (fun k _ ↦ (k : ℤ) - (ab.1 : ℤ)) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    lia
  · intro k₁ _ k₂ _ heq
    lia
  · intro m hm
    rw [Finset.mem_Icc] at hm
    refine ⟨(m + (ab.1 : ℤ)).toNat, Finset.mem_range.mpr (by lia), by lia⟩
  · intro k _
    rw [coeff_oneAddBetaZInvUnit_inv_mul_zSeriesToLaurentβ, ite_eq_left (by lia),
      PowerSeries.coeff_mul_C, mul_apply_eq_comp, zsmul_eq_mul,
      mul_comm (PowerSeries.coeff k F)]
    have hto : ((k : ℤ) - (ab.1 : ℤ) + (ab.1 : ℤ)).toNat = k := by lia
    have hnm : n - ((k : ℤ) - (ab.1 : ℤ)) = n - (k : ℤ) + (ab.1 : ℤ) := by lia
    rw [hto, hnm]

/-- Operator-level mode commutation `\eqref{eq:comm_Groth}`:
`e^{H(x^{[p/q]})} ψ_n e^{-H^*(-\beta)}` expressed as a convolution with `G^{[[p/q]]}`. -/
theorem coeff_lhsGrothOp_apply (x : ℤ → R) (p q n : ℤ) (d : ℕ) (v : FockSpace R) :
    PowerSeries.coeff d (lhsGrothOp x p q n) v =
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal d, ∑ᶠ m : ℤ,
        PowerSeries.coeff ab.1 (GDoubleBracket x p q m) •
          PowerSeries.coeff ab.2 (rhsGrothOp x p q (n - m)) v := by
  let P := PowerSeries.C (expPosVertex x p q)
  let Ninv : PowerSeries (Module.End R (FockSpace R)) := ↑(expNegBetaUnit R)⁻¹
  let B := centralSeries (E := Module.End R (FockSpace R)) (grothBetaUnit x p q : PowerSeries R)
  have hlhs_eq : lhsGrothOp x p q n =
      B * (PowerSeries.C (psiShiftSeriesOp (grothZUnit x p q : PowerSeries R) n) * Ninv) * P := by
    have hconj : P * PowerSeries.C (psiEnd n) =
        PowerSeries.C (psiShiftSeriesOp (grothZUnit x p q : PowerSeries R) n) * P := by
      calc
        P * PowerSeries.C (psiEnd n)
            = PowerSeries.C (expPosVertex x p q * psiEnd n * expPosVertex x (q - 1) (p + 1)) *
                P := by
              rw [← map_mul, ← map_mul, mul_assoc (expPosVertex x p q * psiEnd n),
                expPosVertex_inv_mul, mul_one]
        _ = _ := by rw [expPosVertex_conj_psiEnd]
    rw [lhsGrothOp_def, hconj, mul_assoc, expPosVertex_mul_expNegBetaUnit_inv]
    simp only [B, P, Ninv]
    rw [← mul_assoc (PowerSeries.C (psiShiftSeriesOp (grothZUnit x p q : PowerSeries R) n)),
      ← mul_assoc (PowerSeries.C (psiShiftSeriesOp (grothZUnit x p q : PowerSeries R) n)),
      ← centralSeries_mul_comm]
    simp only [mul_assoc]
  rw [hlhs_eq, PowerSeries.coeff_mul_C, mul_apply_eq_comp, PowerSeries.coeff_mul,
    LinearMap.sum_apply]
  have hB_eq : ∀ q1 q2 : ℕ,
      (PowerSeries.coeff q1 B *
          PowerSeries.coeff q2
            (PowerSeries.C (psiShiftSeriesOp (grothZUnit x p q : PowerSeries R) n) * Ninv))
          (expPosVertex x p q v) =
        PowerSeries.coeff q1 (grothBetaUnit x p q : PowerSeries R) •
          PowerSeries.coeff q2
            (PowerSeries.C (psiShiftSeriesOp (grothZUnit x p q : PowerSeries R) n) * Ninv)
            (expPosVertex x p q v) := by
    intro q1 q2
    rw [coeff_centralSeries, mul_apply_eq_comp, Module.algebraMap_end_eq_smul_id,
      LinearMap.smul_apply, LinearMap.id_apply]
  simp_rw [hB_eq]
  dsimp only [Ninv]
  simp_rw [coeff_psiShiftSeriesOp_mul_expNegBetaUnit_inv]
  obtain ⟨Bv, hBv⟩ := exists_lt_psiEnd_eq_zero (expPosVertex x p q v)
  let M : ℤ := max (n - Bv) (d : ℤ)
  let T : Finset ℤ := Finset.Icc (-(d : ℤ)) M
  have hrhs_eq : ∀ b1 b2 : ℕ, b1 + b2 ≤ d →
      (∑ᶠ m : ℤ,
        PowerSeries.coeff b1 (GDoubleBracket x p q m) •
          PowerSeries.coeff b2 (rhsGrothOp x p q (n - m)) v) =
        ∑ m ∈ T,
          PowerSeries.coeff b1 (GDoubleBracket x p q m) •
            PowerSeries.coeff b2 (rhsGrothOp x p q (n - m)) v := by
    intro b1 b2 hb
    refine finsum_eq_sum_of_support_subset _ fun m hm ↦ ?_
    rw [Function.mem_support] at hm
    rw [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · by_contra hlt
      apply hm
      rw [coeff_GDoubleBracket_eq_zero_of_lt x p q b1 (by lia), zero_smul]
    · by_contra hgt
      apply hm
      rw [rhsGrothOp_def, PowerSeries.coeff_mul_C, mul_apply_eq_comp, PowerSeries.coeff_mul_C,
        mul_apply_eq_comp, hBv (n - m) (by lia), map_zero, smul_zero]
  have hmid_eq : ∀ q1 q2 : ℕ, q1 + q2 = d →
      PowerSeries.coeff q1 (grothBetaUnit x p q : PowerSeries R) •
        (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal q2, ∑ᶠ m : ℤ,
          (PowerSeries.coeff ab.1 (((oneAddBetaZInvUnit R)⁻¹ : (Laurentβ R)ˣ).val *
            zSeriesToLaurentβ (grothZUnit x p q : PowerSeries R))).coeff m •
            PowerSeries.coeff (R := Module.End R (FockSpace R)) ab.2
              (Ninv * PowerSeries.C (psiEnd (n - m))) (expPosVertex x p q v)) =
        ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal q2, ∑ m ∈ T,
          (PowerSeries.coeff q1 (grothBetaUnit x p q : PowerSeries R) *
            (PowerSeries.coeff ab.1 (((oneAddBetaZInvUnit R)⁻¹ : (Laurentβ R)ˣ).val *
              zSeriesToLaurentβ (grothZUnit x p q : PowerSeries R))).coeff m) •
            PowerSeries.coeff ab.2 (rhsGrothOp x p q (n - m)) v := by
    intro q1 q2 hq
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hab' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have hsub : (Function.support fun m : ℤ ↦
        (PowerSeries.coeff ab.1 (((oneAddBetaZInvUnit R)⁻¹ : (Laurentβ R)ˣ).val *
          zSeriesToLaurentβ (grothZUnit x p q : PowerSeries R))).coeff m •
          PowerSeries.coeff (R := Module.End R (FockSpace R)) ab.2
            (Ninv * PowerSeries.C (psiEnd (n - m))) (expPosVertex x p q v)) ⊆ ↑T := by
      intro m hm
      rw [Function.mem_support] at hm
      rw [Finset.mem_coe, Finset.mem_Icc]
      refine ⟨?_, ?_⟩
      · by_contra hlt
        apply hm
        rw [coeff_oneAddBetaZInvUnit_inv_mul_zSeriesToLaurentβ,
          ite_eq_right_iff.mpr (by lia), zero_smul]
      · by_contra hgt
        apply hm
        rw [PowerSeries.coeff_mul_C, mul_apply_eq_comp, hBv (n - m) (by lia), map_zero,
          smul_zero]
    rw [finsum_eq_sum_of_support_subset _ hsub, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [rhsGrothOp_def, PowerSeries.coeff_mul_C, mul_apply_eq_comp, PowerSeries.coeff_mul_C,
      mul_apply_eq_comp, PowerSeries.coeff_mul_C, mul_apply_eq_comp, smul_smul]
  rw [Finset.sum_congr rfl fun p' hp' ↦
    hmid_eq p'.1 p'.2 (Finset.HasAntidiagonal.mem_antidiagonal.mp hp')]
  rw [← sum_antidiagonal_assoc d (f := fun a b c ↦ ∑ m ∈ T,
    (PowerSeries.coeff a (grothBetaUnit x p q : PowerSeries R) *
      (PowerSeries.coeff b (((oneAddBetaZInvUnit R)⁻¹ : (Laurentβ R)ˣ).val *
        zSeriesToLaurentβ (grothZUnit x p q : PowerSeries R))).coeff m) •
      PowerSeries.coeff c (rhsGrothOp x p q (n - m)) v)]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  have hab' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  rw [hrhs_eq ab.1 ab.2 (by omega),
    Finset.sum_comm (s := Finset.HasAntidiagonal.antidiagonal ab.1) (t := T)]
  simp_rw [← Finset.sum_smul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  rw [GDoubleBracket_eq_coeff, genSeriesDoubleBracket_eq_factor, PowerSeries.coeff_mul,
    HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [coeff_betaSeriesToLaurentβ, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

/-- Sandwiched operator-level mode commutation `\eqref{eq:comm_Groth}` with arbitrary left/right
factors `ΦL, ΦR : PowerSeries (Module.End R (FockSpace R))`. -/
theorem coeff_sandwich_lhsGrothOp_apply
    (ΦL ΦR : PowerSeries (Module.End R (FockSpace R)))
    (x : ℤ → R) (p q n : ℤ) (d : ℕ) (v : FockSpace R) :
    PowerSeries.coeff d (ΦL * lhsGrothOp x p q n * ΦR) v =
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal d, ∑ᶠ m : ℤ,
        PowerSeries.coeff ab.1 (GDoubleBracket x p q m) •
          PowerSeries.coeff ab.2 (ΦL * rhsGrothOp x p q (n - m) * ΦR) v := by
  obtain ⟨B, hB⟩ := exists_lt_psiEnd_eq_zero_finset (Finset.range (d + 1))
    fun c ↦ expPosVertex x p q (PowerSeries.coeff c ΦR v)
  let T := Finset.Icc (-(d : ℤ)) (n - B)
  have hrhs_trunc : ∀ b1 b2 : ℕ, b1 + b2 ≤ d →
      (∑ᶠ m : ℤ, PowerSeries.coeff b1 (GDoubleBracket x p q m) •
        PowerSeries.coeff b2 (ΦL * rhsGrothOp x p q (n - m) * ΦR) v) =
      ∑ m ∈ T, PowerSeries.coeff b1 (GDoubleBracket x p q m) •
        PowerSeries.coeff b2 (ΦL * rhsGrothOp x p q (n - m) * ΦR) v := by
    intro b1 b2 hb
    refine finsum_eq_sum_of_support_subset _ fun m hm ↦ ?_
    rw [Function.mem_support] at hm
    rw [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · by_contra hlt
      apply hm
      rw [coeff_GDoubleBracket_eq_zero_of_lt x p q b1 (by lia), zero_smul]
    · by_contra hgt
      apply hm
      rw [PowerSeries.coeff_mul, LinearMap.sum_apply, Finset.sum_eq_zero, smul_zero]
      intro u hu
      have hu' := Finset.HasAntidiagonal.mem_antidiagonal.mp hu
      rw [mul_apply_eq_comp, PowerSeries.coeff_mul, LinearMap.sum_apply, Finset.sum_eq_zero]
      intro w hw
      have hw' := Finset.HasAntidiagonal.mem_antidiagonal.mp hw
      rw [mul_apply_eq_comp, rhsGrothOp_def,
        PowerSeries.coeff_mul_C, mul_apply_eq_comp, PowerSeries.coeff_mul_C, mul_apply_eq_comp,
        hB u.2 (Finset.mem_range.mpr (by omega)) (n - m) (by lia), map_zero, map_zero]
  have hlhs_step : ∀ p' ∈ Finset.HasAntidiagonal.antidiagonal d,
      ∀ q' ∈ Finset.HasAntidiagonal.antidiagonal p'.1,
      (PowerSeries.coeff q'.1 ΦL * PowerSeries.coeff q'.2 (lhsGrothOp x p q n))
        (PowerSeries.coeff p'.2 ΦR v) =
      ∑ r ∈ Finset.HasAntidiagonal.antidiagonal q'.2, ∑ m ∈ T,
        PowerSeries.coeff r.1 (GDoubleBracket x p q m) •
          (PowerSeries.coeff q'.1 ΦL * PowerSeries.coeff r.2 (rhsGrothOp x p q (n - m)))
            (PowerSeries.coeff p'.2 ΦR v) := by
    intro p' hp' q' hq'
    have hp'' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp'
    have hq'' := Finset.HasAntidiagonal.mem_antidiagonal.mp hq'
    rw [mul_apply_eq_comp, coeff_lhsGrothOp_apply, map_sum, Finset.sum_congr rfl]
    intro r hr
    have hr'' := Finset.HasAntidiagonal.mem_antidiagonal.mp hr
    have hsub : (Function.support fun m : ℤ ↦
        PowerSeries.coeff r.1 (GDoubleBracket x p q m) •
          PowerSeries.coeff r.2 (rhsGrothOp x p q (n - m)) (PowerSeries.coeff p'.2 ΦR v)) ⊆
        ↑T := by
      intro m hm
      rw [Function.mem_support] at hm
      rw [Finset.mem_coe, Finset.mem_Icc]
      refine ⟨?_, ?_⟩
      · by_contra hlt
        apply hm
        rw [coeff_GDoubleBracket_eq_zero_of_lt x p q r.1 (by lia), zero_smul]
      · by_contra hgt
        apply hm
        rw [rhsGrothOp_def,
          PowerSeries.coeff_mul_C, mul_apply_eq_comp, PowerSeries.coeff_mul_C,
          mul_apply_eq_comp,
          hB p'.2 (Finset.mem_range.mpr (by omega)) (n - m) (by lia), map_zero, smul_zero]
    rw [finsum_eq_sum_of_support_subset _ hsub, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, mul_apply_eq_comp]
  have hlhs_expand : PowerSeries.coeff d (ΦL * lhsGrothOp x p q n * ΦR) v =
      ∑ p' ∈ Finset.HasAntidiagonal.antidiagonal d,
        ∑ q' ∈ Finset.HasAntidiagonal.antidiagonal p'.1,
          (PowerSeries.coeff q'.1 ΦL * PowerSeries.coeff q'.2 (lhsGrothOp x p q n))
            (PowerSeries.coeff p'.2 ΦR v) := by
    rw [PowerSeries.coeff_mul, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun p' _ ↦ ?_
    rw [mul_apply_eq_comp, PowerSeries.coeff_mul, LinearMap.sum_apply]
  rw [hlhs_expand,
    Finset.sum_congr rfl fun p' hp' ↦ Finset.sum_congr rfl fun q' hq' ↦
      hlhs_step p' hp' q' hq',
    sandwich_antidiag_reassoc ΦL ΦR T (fun k m ↦ PowerSeries.coeff k (GDoubleBracket x p q m))
      (fun m ↦ rhsGrothOp x p q (n - m)) d v]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  have hab' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  rw [hrhs_trunc ab.1 ab.2 (by omega)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  symm
  rw [PowerSeries.coeff_mul, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [mul_apply_eq_comp, PowerSeries.coeff_mul, LinearMap.sum_apply]

private lemma coeff_expNegBetaUnit_mul_psiStarShiftSeriesOp (G : PowerSeries R) (n : ℤ)
    (d : ℕ) (v : FockSpace R) :
    PowerSeries.coeff d
        ((expNegBetaUnit R : PowerSeries (Module.End R (FockSpace R))) *
          PowerSeries.C (psiStarShiftSeriesOp G n)) v =
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal d, ∑ᶠ a : ℤ,
        (PowerSeries.coeff ab.1
          ((oneAddBetaZInvUnit R : Laurentβ R) * zSeriesToLaurentβ G)).coeff a •
          PowerSeries.coeff (R := Module.End R (FockSpace R)) ab.2
            (PowerSeries.C (psiStarEnd (n + a)) *
              (expNegBetaUnit R : PowerSeries (Module.End R (FockSpace R)))) v := by
  let N : PowerSeries (Module.End R (FockSpace R)) := expNegBetaUnit R
  obtain ⟨Bv, hBv⟩ := exists_gt_psiStarEnd_eq_zero v
  obtain ⟨Bd, hBd⟩ := exists_gt_psiStarEnd_eq_zero (PowerSeries.coeff d N v)
  obtain ⟨Bd1, hBd1⟩ := exists_gt_psiStarEnd_eq_zero (PowerSeries.coeff (d - 1) N v)
  let B := max Bv (max Bd Bd1)
  have hB : ∀ m : ℤ, B < m →
      psiStarEnd m v = 0 ∧
      psiStarEnd m (PowerSeries.coeff d N v) = 0 ∧
      psiStarEnd m (PowerSeries.coeff (d - 1) N v) = 0 := fun m hm ↦
    ⟨hBv m (lt_of_le_of_lt (le_max_left _ _) hm),
      hBd m (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hm),
      hBd1 m (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hm)⟩
  let K : ℕ := (B - n + 2).toNat
  have hK_v : ∀ k : ℕ, K ≤ k → psiStarEnd (n + (k : ℤ)) v = 0 := fun k hk ↦
    (hB _ (by lia)).1
  have hlhs_fin : PowerSeries.coeff d (N * PowerSeries.C (psiStarShiftSeriesOp G n)) v =
      ∑ k ∈ Finset.range K, PowerSeries.coeff k G •
        PowerSeries.coeff (R := Module.End R (FockSpace R)) d
          (N * PowerSeries.C (psiStarEnd (n + (k : ℤ)))) v := by
    rw [PowerSeries.coeff_mul_C, mul_apply_eq_comp, psiStarShiftSeriesOp_apply_eq_finsum]
    have hsub : (Function.support fun k : ℕ ↦
        PowerSeries.coeff k G • psiStarEnd (n + (k : ℤ)) v) ⊆ ↑(Finset.range K) := by
      intro k hk
      rw [Function.mem_support] at hk
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      exact hk (by rw [hK_v k (not_lt.mp hge), smul_zero])
    rw [finsum_eq_sum_of_support_subset _ hsub, map_sum, Finset.sum_congr rfl]
    intro k _
    rw [map_smul, PowerSeries.coeff_mul_C, mul_apply_eq_comp]
  have hswap : ∀ m : ℤ, N * PowerSeries.C (psiStarEnd m) =
      PowerSeries.C (psiStarEnd m) * N + PowerSeries.X * (PowerSeries.C (psiStarEnd (m - 1)) * N) :=
    fun m ↦ by
      have hconj := expNegBetaUnit_conj_psiStarEnd (R := R) m
      calc
        N * PowerSeries.C (psiStarEnd m)
            = (N * PowerSeries.C (psiStarEnd m) * ↑(expNegBetaUnit R)⁻¹) * N := by
              rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
        _ = (PowerSeries.C (psiStarEnd m) + PowerSeries.X * PowerSeries.C (psiStarEnd (m - 1))) *
              N := by rw [hconj]
        _ = _ := by rw [add_mul, mul_assoc]
  rw [hlhs_fin]
  simp_rw [hswap]
  have hrhs_term : ∀ b1 b2 : ℕ, b1 + b2 = d →
      (∑ᶠ a : ℤ,
        (PowerSeries.coeff b1
          ((oneAddBetaZInvUnit R : Laurentβ R) * zSeriesToLaurentβ G)).coeff a •
          PowerSeries.coeff (R := Module.End R (FockSpace R)) b2
            (PowerSeries.C (psiStarEnd (n + a)) * N) v) =
        if b1 = 0 then
          ∑ k ∈ Finset.range K, PowerSeries.coeff k G •
            PowerSeries.coeff (R := Module.End R (FockSpace R)) d
              (PowerSeries.C (psiStarEnd (n + (k : ℤ))) * N) v
        else if b1 = 1 then
          ∑ k ∈ Finset.range K, PowerSeries.coeff k G •
            PowerSeries.coeff (R := Module.End R (FockSpace R)) (d - 1)
              (PowerSeries.C (psiStarEnd (n + (k : ℤ) - 1)) * N) v
        else 0 := by
    intro b1 b2 hb
    rcases b1 with _ | _ | b1
    · have hb2 : b2 = d := by omega
      rw [hb2]
      simp only [↓reduceIte]
      have hsub : (Function.support fun a : ℤ ↦
          (PowerSeries.coeff 0
            ((oneAddBetaZInvUnit R : Laurentβ R) * zSeriesToLaurentβ G)).coeff a •
            PowerSeries.coeff (R := Module.End R (FockSpace R)) d
              (PowerSeries.C (psiStarEnd (n + a)) * N) v) ⊆
          ↑((Finset.range K).image (fun k : ℕ ↦ (k : ℤ))) := by
        intro a ha
        rw [Function.mem_support] at ha
        rw [Finset.mem_coe, Finset.mem_image]
        have ha0 : 0 ≤ a := by
          by_contra hlt
          apply ha
          rw [coeff_oneAddBetaZInvUnit_mul_zSeriesToLaurentβ, ite_eq_left rfl,
            ite_eq_right (by lia), zero_smul]
        have haK : a.toNat < K := by
          by_contra hge
          apply ha
          rw [PowerSeries.coeff_C_mul, mul_apply_eq_comp,
            (hB (n + a) (by lia)).2.1, smul_zero]
        exact ⟨a.toNat, Finset.mem_range.mpr haK, by lia⟩
      rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_image]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [coeff_oneAddBetaZInvUnit_mul_zSeriesToLaurentβ, ite_eq_left rfl,
          ite_eq_left (by lia), Int.toNat_natCast]
      · intro k₁ _ k₂ _ heq; exact Int.ofNat.inj heq
    · have hb2 : b2 = d - 1 := by omega
      rw [hb2]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hsub : (Function.support fun a : ℤ ↦
          (PowerSeries.coeff 1
            ((oneAddBetaZInvUnit R : Laurentβ R) * zSeriesToLaurentβ G)).coeff a •
            PowerSeries.coeff (R := Module.End R (FockSpace R)) (d - 1)
              (PowerSeries.C (psiStarEnd (n + a)) * N) v) ⊆
          ↑((Finset.range K).image (fun k : ℕ ↦ (k : ℤ) - 1)) := by
        intro a ha
        rw [Function.mem_support] at ha
        rw [Finset.mem_coe, Finset.mem_image]
        have ha1 : 0 ≤ a + 1 := by
          by_contra hlt
          apply ha
          rw [coeff_oneAddBetaZInvUnit_mul_zSeriesToLaurentβ, ite_eq_right (by omega),
            ite_eq_left rfl, ite_eq_right (by lia), zero_smul]
        have haK : (a + 1).toNat < K := by
          by_contra hge
          apply ha
          rw [PowerSeries.coeff_C_mul, mul_apply_eq_comp,
            (hB (n + a) (by lia)).2.2, smul_zero]
        exact ⟨(a + 1).toNat, Finset.mem_range.mpr haK, by lia⟩
      rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_image]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [coeff_oneAddBetaZInvUnit_mul_zSeriesToLaurentβ, ite_eq_right (by omega),
          ite_eq_left rfl, ite_eq_left (by lia)]
        have hto : ((k : ℤ) - 1 + 1).toNat = k := by lia
        have hidx : n + ((k : ℤ) - 1) = n + (k : ℤ) - 1 := by lia
        rw [hto, hidx]
      · intro k₁ _ k₂ _ heq; lia
    · simp only [Nat.succ_ne_zero, ↓reduceIte,
        coeff_oneAddBetaZInvUnit_mul_zSeriesToLaurentβ, Nat.succ_inj, zero_smul, finsum_zero]
  rw [Finset.sum_congr rfl fun ab hab ↦
    hrhs_term ab.1 ab.2 (Finset.HasAntidiagonal.mem_antidiagonal.mp hab)]
  cases d with
  | zero =>
    simp [map_add, PowerSeries.coeff_zero_X_mul]
  | succ d =>
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ',
      Finset.sum_range_succ']
    have hne : ∀ x : ℕ, x + 1 + 1 ≠ 1 := fun x ↦ by omega
    simp only [Nat.succ_ne_zero, ↓reduceIte, hne, Finset.sum_const_zero, zero_add,
      Nat.add_sub_cancel, map_add, PowerSeries.coeff_succ_X_mul, LinearMap.add_apply,
      smul_add, Finset.sum_add_distrib]
    rw [add_comm]

/-- Operator-level mode commutation `\eqref{eq:comm_dual_Groth}`:
`e^{H^*(-\beta)} ψ*_n e^{-H(x^{[p/q]})}` expressed as a convolution with
`(G^{[[p/q]]}(w^{-1}))^{-1}`. -/
theorem coeff_lhsDualGrothOp_apply (x : ℤ → R) (p q n : ℤ) (d : ℕ) (v : FockSpace R) :
    PowerSeries.coeff d (lhsDualGrothOp x p q n) v =
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal d, ∑ᶠ a : ℤ,
        (PowerSeries.coeff ab.1 (invGenSeriesDoubleBracket x p q)).coeff a •
          PowerSeries.coeff ab.2 (rhsDualGrothOp x p q (n + a)) v := by
  let Pinv := PowerSeries.C (expPosVertex x (q - 1) (p + 1))
  let N : PowerSeries (Module.End R (FockSpace R)) := expNegBetaUnit R
  let G := ((grothZUnit x p q)⁻¹ : (PowerSeries R)ˣ).val
  let Binv := centralSeries (E := Module.End R (FockSpace R))
    ((grothBetaUnit x p q)⁻¹ : (PowerSeries R)ˣ).val
  have hlhs_eq : lhsDualGrothOp x p q n =
      Binv * Pinv * (N * PowerSeries.C (psiStarShiftSeriesOp G n)) := by
    have hconj : PowerSeries.C (psiStarEnd n) * Pinv =
        Pinv * PowerSeries.C (psiStarShiftSeriesOp G n) := by
      calc
        PowerSeries.C (psiStarEnd n) * Pinv
            = Pinv * PowerSeries.C (expPosVertex x p q * psiStarEnd n *
                expPosVertex x (q - 1) (p + 1)) := by
              rw [← map_mul, ← map_mul,
                ← mul_assoc (expPosVertex x (q - 1) (p + 1)),
                ← mul_assoc (expPosVertex x (q - 1) (p + 1)),
                expPosVertex_inv_mul, one_mul]
        _ = Pinv * PowerSeries.C (psiStarShiftSeriesOp G n) := by
            rw [expPosVertex_conj_psiStarEnd]
    rw [lhsDualGrothOp_def, mul_assoc N, hconj, ← mul_assoc N,
      expNegBetaUnit_mul_expPosVertex_inv, mul_assoc (Binv * Pinv), mul_assoc Binv Pinv]
  rw [hlhs_eq, mul_assoc Binv Pinv, PowerSeries.coeff_mul, LinearMap.sum_apply]
  have hB_eq : ∀ q1 q2 : ℕ,
      (PowerSeries.coeff q1 Binv *
          PowerSeries.coeff q2 (Pinv * (N * PowerSeries.C (psiStarShiftSeriesOp G n)))) v =
        PowerSeries.coeff q1 ((grothBetaUnit x p q)⁻¹ : (PowerSeries R)ˣ).val •
          expPosVertex x (q - 1) (p + 1)
            (PowerSeries.coeff q2 (N * PowerSeries.C (psiStarShiftSeriesOp G n)) v) := by
    intro q1 q2
    rw [coeff_centralSeries, mul_apply_eq_comp, Module.algebraMap_end_eq_smul_id,
      LinearMap.smul_apply, LinearMap.id_apply, PowerSeries.coeff_C_mul, mul_apply_eq_comp]
  simp_rw [hB_eq]
  dsimp only [N]
  simp_rw [coeff_expNegBetaUnit_mul_psiStarShiftSeriesOp]
  obtain ⟨Bv0, hBv0⟩ := exists_gt_psiStarEnd_eq_zero v
  obtain ⟨BvN, hBvN⟩ := exists_gt_psiStarEnd_eq_zero_finset (Finset.range (d + 1))
    fun c ↦ PowerSeries.coeff c N v
  let Bv := max Bv0 BvN
  have hBv : ∀ m : ℤ, Bv < m → psiStarEnd m v = 0 := fun m hm ↦
    hBv0 m (lt_of_le_of_lt (le_max_left _ _) hm)
  have hBN : ∀ c ≤ d, ∀ m : ℤ, Bv < m → psiStarEnd m (PowerSeries.coeff c N v) = 0 :=
    fun c hc m hm ↦ hBvN c (Finset.mem_range.mpr (Nat.lt_succ_of_le hc)) m
      (lt_of_le_of_lt (le_max_right _ _) hm)
  let M : ℤ := Bv - n
  let T : Finset ℤ := Finset.Icc (-1 : ℤ) M
  have hrhs_eq : ∀ b1 b2 : ℕ, b1 + b2 ≤ d →
      (∑ᶠ a : ℤ,
        (PowerSeries.coeff b1 (invGenSeriesDoubleBracket x p q)).coeff a •
          PowerSeries.coeff b2 (rhsDualGrothOp x p q (n + a)) v) =
        ∑ a ∈ T,
          (PowerSeries.coeff b1 (invGenSeriesDoubleBracket x p q)).coeff a •
            PowerSeries.coeff b2 (rhsDualGrothOp x p q (n + a)) v := by
    intro b1 b2 hb
    refine finsum_eq_sum_of_support_subset _ fun a ha ↦ ?_
    rw [Function.mem_support] at ha
    rw [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · by_contra hlt
      apply ha
      rw [coeff_invGenSeriesDoubleBracket_eq_zero_of_lt x p q b1 (by lia), zero_smul]
    · by_contra hgt
      apply ha
      rw [rhsDualGrothOp_def, mul_assoc Pinv, PowerSeries.coeff_C_mul, mul_apply_eq_comp,
        PowerSeries.coeff_C_mul, mul_apply_eq_comp,
        hBN b2 (by omega) (n + a) (by lia), map_zero, smul_zero]
  have hmid_eq : ∀ q1 q2 : ℕ, q1 + q2 = d →
      PowerSeries.coeff q1 ((grothBetaUnit x p q)⁻¹ : (PowerSeries R)ˣ).val •
        expPosVertex x (q - 1) (p + 1)
          (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal q2, ∑ᶠ a : ℤ,
            (PowerSeries.coeff ab.1
              ((oneAddBetaZInvUnit R : Laurentβ R) * zSeriesToLaurentβ G)).coeff a •
              PowerSeries.coeff (R := Module.End R (FockSpace R)) ab.2
                (PowerSeries.C (psiStarEnd (n + a)) * N) v) =
        ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal q2, ∑ a ∈ T,
          (PowerSeries.coeff q1 ((grothBetaUnit x p q)⁻¹ : (PowerSeries R)ˣ).val *
            (PowerSeries.coeff ab.1
              ((oneAddBetaZInvUnit R : Laurentβ R) * zSeriesToLaurentβ G)).coeff a) •
            PowerSeries.coeff ab.2 (rhsDualGrothOp x p q (n + a)) v := by
    intro q1 q2 hq
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hab' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have hsub : (Function.support fun a : ℤ ↦
        (PowerSeries.coeff ab.1
          ((oneAddBetaZInvUnit R : Laurentβ R) * zSeriesToLaurentβ G)).coeff a •
          PowerSeries.coeff (R := Module.End R (FockSpace R)) ab.2
            (PowerSeries.C (psiStarEnd (n + a)) * N) v) ⊆ ↑T := by
      intro a ha
      rw [Function.mem_support] at ha
      rw [Finset.mem_coe, Finset.mem_Icc]
      refine ⟨?_, ?_⟩
      · by_contra hlt
        apply ha
        rw [coeff_oneAddBetaZInvUnit_mul_zSeriesToLaurentβ]
        split_ifs <;> first | omega | (exfalso; lia) | rw [zero_smul]
      · by_contra hgt
        apply ha
        rw [PowerSeries.coeff_C_mul, mul_apply_eq_comp,
          hBN ab.2 (by omega) (n + a) (by lia), smul_zero]
    rw [finsum_eq_sum_of_support_subset _ hsub, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul, smul_smul, rhsDualGrothOp_def, mul_assoc Pinv, PowerSeries.coeff_C_mul,
      mul_apply_eq_comp, PowerSeries.coeff_C_mul, mul_apply_eq_comp,
      PowerSeries.coeff_C_mul, mul_apply_eq_comp]
  rw [Finset.sum_congr rfl fun p' hp' ↦
    hmid_eq p'.1 p'.2 (Finset.HasAntidiagonal.mem_antidiagonal.mp hp')]
  rw [← sum_antidiagonal_assoc d (f := fun a b c ↦ ∑ m ∈ T,
    (PowerSeries.coeff a ((grothBetaUnit x p q)⁻¹ : (PowerSeries R)ˣ).val *
      (PowerSeries.coeff b
        ((oneAddBetaZInvUnit R : Laurentβ R) * zSeriesToLaurentβ G)).coeff m) •
      PowerSeries.coeff c (rhsDualGrothOp x p q (n + m)) v)]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  have hab' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  rw [hrhs_eq ab.1 ab.2 (by omega),
    Finset.sum_comm (s := Finset.HasAntidiagonal.antidiagonal ab.1) (t := T)]
  simp_rw [← Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  rw [invGenSeriesDoubleBracket_eq_factor, PowerSeries.coeff_mul, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [coeff_betaSeriesToLaurentβ, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

/-- Sandwiched operator-level mode commutation `\eqref{eq:comm_dual_Groth}` with arbitrary
left/right factors `ΦL, ΦR : PowerSeries (Module.End R (FockSpace R))`. -/
theorem coeff_sandwich_lhsDualGrothOp_apply
    (ΦL ΦR : PowerSeries (Module.End R (FockSpace R)))
    (x : ℤ → R) (p q n : ℤ) (d : ℕ) (v : FockSpace R) :
    PowerSeries.coeff d (ΦL * lhsDualGrothOp x p q n * ΦR) v =
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal d, ∑ᶠ a : ℤ,
        (PowerSeries.coeff ab.1 (invGenSeriesDoubleBracket x p q)).coeff a •
          PowerSeries.coeff ab.2 (ΦL * rhsDualGrothOp x p q (n + a) * ΦR) v := by
  let N : PowerSeries (Module.End R (FockSpace R)) := expNegBetaUnit R
  obtain ⟨B, hB⟩ := exists_gt_psiStarEnd_eq_zero_finset
    (Finset.product (Finset.range (d + 1)) (Finset.range (d + 1)))
    fun bc ↦ PowerSeries.coeff bc.1 N (PowerSeries.coeff bc.2 ΦR v)
  let T := Finset.Icc (-1 : ℤ) (B - n)
  have hrhs_trunc : ∀ b1 b2 : ℕ, b1 + b2 ≤ d →
      (∑ᶠ a : ℤ, (PowerSeries.coeff b1 (invGenSeriesDoubleBracket x p q)).coeff a •
        PowerSeries.coeff b2 (ΦL * rhsDualGrothOp x p q (n + a) * ΦR) v) =
      ∑ a ∈ T, (PowerSeries.coeff b1 (invGenSeriesDoubleBracket x p q)).coeff a •
        PowerSeries.coeff b2 (ΦL * rhsDualGrothOp x p q (n + a) * ΦR) v := by
    intro b1 b2 hb
    refine finsum_eq_sum_of_support_subset _ fun a ha ↦ ?_
    rw [Function.mem_support] at ha
    rw [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · by_contra hlt
      apply ha
      rw [coeff_invGenSeriesDoubleBracket_eq_zero_of_lt x p q b1 (by lia), zero_smul]
    · by_contra hgt
      apply ha
      rw [PowerSeries.coeff_mul, LinearMap.sum_apply, Finset.sum_eq_zero, smul_zero]
      intro u hu
      have hu' := Finset.HasAntidiagonal.mem_antidiagonal.mp hu
      rw [mul_apply_eq_comp, PowerSeries.coeff_mul, LinearMap.sum_apply, Finset.sum_eq_zero]
      intro w hw
      have hw' := Finset.HasAntidiagonal.mem_antidiagonal.mp hw
      rw [mul_apply_eq_comp, rhsDualGrothOp_def, mul_assoc, PowerSeries.coeff_C_mul,
        mul_apply_eq_comp, PowerSeries.coeff_C_mul, mul_apply_eq_comp,
        hB (w.2, u.2) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr (by omega)⟩) (n + a) (by lia), map_zero, map_zero]
  have hlhs_step : ∀ p' ∈ Finset.HasAntidiagonal.antidiagonal d,
      ∀ q' ∈ Finset.HasAntidiagonal.antidiagonal p'.1,
      (PowerSeries.coeff q'.1 ΦL * PowerSeries.coeff q'.2 (lhsDualGrothOp x p q n))
        (PowerSeries.coeff p'.2 ΦR v) =
      ∑ r ∈ Finset.HasAntidiagonal.antidiagonal q'.2, ∑ a ∈ T,
        (PowerSeries.coeff r.1 (invGenSeriesDoubleBracket x p q)).coeff a •
          (PowerSeries.coeff q'.1 ΦL * PowerSeries.coeff r.2 (rhsDualGrothOp x p q (n + a)))
            (PowerSeries.coeff p'.2 ΦR v) := by
    intro p' hp' q' hq'
    have hp'' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp'
    have hq'' := Finset.HasAntidiagonal.mem_antidiagonal.mp hq'
    rw [mul_apply_eq_comp, coeff_lhsDualGrothOp_apply, map_sum, Finset.sum_congr rfl]
    intro r hr
    have hr'' := Finset.HasAntidiagonal.mem_antidiagonal.mp hr
    have hsub : (Function.support fun a : ℤ ↦
        (PowerSeries.coeff r.1 (invGenSeriesDoubleBracket x p q)).coeff a •
          PowerSeries.coeff r.2 (rhsDualGrothOp x p q (n + a)) (PowerSeries.coeff p'.2 ΦR v)) ⊆
        ↑T := by
      intro a ha
      rw [Function.mem_support] at ha
      rw [Finset.mem_coe, Finset.mem_Icc]
      refine ⟨?_, ?_⟩
      · by_contra hlt
        apply ha
        rw [coeff_invGenSeriesDoubleBracket_eq_zero_of_lt x p q r.1 (by lia), zero_smul]
      · by_contra hgt
        apply ha
        rw [rhsDualGrothOp_def, mul_assoc, PowerSeries.coeff_C_mul, mul_apply_eq_comp,
          PowerSeries.coeff_C_mul, mul_apply_eq_comp,
          hB (r.2, p'.2) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
            Finset.mem_range.mpr (by omega)⟩) (n + a) (by lia), map_zero, smul_zero]
    rw [finsum_eq_sum_of_support_subset _ hsub, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul, mul_apply_eq_comp]
  have hlhs_expand : PowerSeries.coeff d (ΦL * lhsDualGrothOp x p q n * ΦR) v =
      ∑ p' ∈ Finset.HasAntidiagonal.antidiagonal d,
        ∑ q' ∈ Finset.HasAntidiagonal.antidiagonal p'.1,
          (PowerSeries.coeff q'.1 ΦL * PowerSeries.coeff q'.2 (lhsDualGrothOp x p q n))
            (PowerSeries.coeff p'.2 ΦR v) := by
    rw [PowerSeries.coeff_mul, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun p' _ ↦ ?_
    rw [mul_apply_eq_comp, PowerSeries.coeff_mul, LinearMap.sum_apply]
  rw [hlhs_expand,
    Finset.sum_congr rfl fun p' hp' ↦ Finset.sum_congr rfl fun q' hq' ↦
      hlhs_step p' hp' q' hq',
    sandwich_antidiag_reassoc ΦL ΦR T
      (fun k a ↦ (PowerSeries.coeff k (invGenSeriesDoubleBracket x p q)).coeff a)
      (fun a ↦ rhsDualGrothOp x p q (n + a)) d v]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  have hab' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  rw [hrhs_trunc ab.1 ab.2 (by omega)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  symm
  rw [PowerSeries.coeff_mul, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [mul_apply_eq_comp, PowerSeries.coeff_mul, LinearMap.sum_apply]

end ModeCommutation

end Papers.arxiv_2306_00304
