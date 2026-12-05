module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayaz Ahmed, P. Ramadevi, Shoaib Akhtar,
   "Quantum $3j$-symbols for $U_q(\mathfrak{sl}_3)$", arXiv:2304.01738,
   https://arxiv.org/abs/2304.01738. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Papers.arxiv_2304_01738.UqSl2ClebschGordan

import Mathlib.Tactic
import Papers.arxiv_2304_01738.UqSl2SpinHalfMinus
import Papers.arxiv_2304_01738.UqSl2SpinHalfPlus

/-!
# Spin-$1/2$ $U_q(\mathfrak{sl}_2)$ Row and Column Orthogonality Relations

This module proves the spin-$1/2$ row and column orthogonality relations (`\label{ortho2}`,
Eq. (12)) in Section 2 of Ayaz Ahmed, P. Ramadevi, and Shoaib Akhtar,
*Quantum $3j$-symbols for $U_q(\mathfrak{sl}_3)$* (`arXiv:2304.01738`), using the closed-form
evaluations from `UqSl2SpinHalfPlus` and `UqSl2SpinHalfMinus`.

## Main declarations

- `Papers.arxiv_2304_01738.uqSl2QCG_spin_half_row_orthogonality`,
  `Papers.arxiv_2304_01738.uqSl2QCG_spin_half_col_orthogonality`: row and column orthogonality
  relations (`\label{ortho2}`, Eq. (12)) for spin-$1/2$ coupling $j_1 \otimes \frac{1}{2}$ across
  all $j_1 = n/2$ ($n \in \mathbb{N}$).

## Source correspondence

- `main.tex` (`\label{sec2}`, line 192):
  - Eq. (12): `uqSl2QCG_spin_half_row_orthogonality`,
    `uqSl2QCG_spin_half_col_orthogonality`

## Formalization Notes

None for the spin-$1/2$ orthogonality relations.
-/

public section

namespace Papers.arxiv_2304_01738

open Finset

/-! ### Helper identities under `PosQParam` -/

private lemma complex_sqrt_of_real_nonneg_ortho {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x : ℂ) = ((Real.sqrt x : ℝ) : ℂ) := by
  rw [Complex.sqrt_of_nonneg (by exact_mod_cast hx)]
  simp

private lemma qNumber_add_decomp {s : ℂ} (hs0 : s ≠ 0) (n r : ℕ) (hr : r ≤ n) :
    s ^ (r : ℤ) * qNumber s ((n - r : ℕ) : ℤ) +
      s ^ (-((n - r : ℕ) : ℤ)) * qNumber s (r : ℤ) = qNumber s (n : ℤ) := by
  rw [qNumber_def, qNumber_def, qNumber_def]
  have h1 : s ^ (r : ℤ) * s ^ ((n - r : ℕ) : ℤ) = s ^ (n : ℤ) := by
    rw [← zpow_add₀ hs0]
    congr 1
    omega
  have h2 : s ^ (r : ℤ) * s ^ (-((n - r : ℕ) : ℤ)) =
      s ^ (-((n - r : ℕ) : ℤ)) * s ^ (r : ℤ) := mul_comm _ _
  have h3 : s ^ (-((n - r : ℕ) : ℤ)) * s ^ (-(r : ℤ)) = s ^ (-(n : ℤ)) := by
    rw [← zpow_add₀ hs0]
    congr 1
    omega
  field_simp
  congr 1
  calc s ^ (r : ℤ) * (s ^ ((n - r : ℕ) : ℤ) - s ^ (-((n - r : ℕ) : ℤ))) +
        s ^ (-((n - r : ℕ) : ℤ)) * (s ^ (r : ℤ) - s ^ (-(r : ℤ)))
      = s ^ (r : ℤ) * s ^ ((n - r : ℕ) : ℤ) -
          s ^ (r : ℤ) * s ^ (-((n - r : ℕ) : ℤ)) +
          s ^ (-((n - r : ℕ) : ℤ)) * s ^ (r : ℤ) -
          s ^ (-((n - r : ℕ) : ℤ)) * s ^ (-(r : ℤ)) := by ring
    _ = s ^ (n : ℤ) - s ^ (-(n : ℤ)) := by rw [h1, h2, h3]; ring

private lemma complex_sqrt_sq_of_real_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x : ℂ) * Complex.sqrt (x : ℂ) = (x : ℂ) := by
  rw [complex_sqrt_of_real_nonneg_ortho hx]
  exact_mod_cast Real.mul_self_sqrt hx

private lemma spin_half_block_unit_norm {s : ℂ} (n r : ℕ) (hs : PosQParam s (n + 1))
    (hr1 : 1 ≤ r) (hr : r ≤ n) :
    let q : ℂ := s ^ 2
    let a := q ^ ((r : ℂ) / 4) *
      Complex.sqrt (qNumber s ((n + 1 - r : ℕ) : ℤ) / qNumber s ((n + 1 : ℕ) : ℤ))
    let b := q ^ (-((n + 1 - r : ℕ) : ℂ) / 4) *
      Complex.sqrt (qNumber s (r : ℤ) / qNumber s ((n + 1 : ℕ) : ℤ))
    a * a + b * b = 1 := by
  intro q a b
  have hs_ne : s ≠ 0 := hs.ne_zero
  have hq_ne : q ≠ 0 := pow_ne_zero 2 hs_ne
  have hden_ne : qNumber s ((n + 1 : ℕ) : ℤ) ≠ 0 := hs.qNumber_ne_zero (by omega) le_rfl
  have ha_nonneg : 0 ≤ (qNumber s ((n + 1 - r : ℕ) : ℤ)).re / (qNumber s ((n + 1 : ℕ) : ℤ)).re :=
    div_nonneg (hs.qNumber_re_nonneg (by omega)) (hs.qNumber_re_nonneg le_rfl)
  have hb_nonneg : 0 ≤ (qNumber s (r : ℤ)).re / (qNumber s ((n + 1 : ℕ) : ℤ)).re :=
    div_nonneg (hs.qNumber_re_nonneg (by omega)) (hs.qNumber_re_nonneg le_rfl)
  have ha_num : qNumber s ((n + 1 - r : ℕ) : ℤ) / qNumber s ((n + 1 : ℕ) : ℤ) =
      (((qNumber s ((n + 1 - r : ℕ) : ℤ)).re / (qNumber s ((n + 1 : ℕ) : ℤ)).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_div]
    congr 1
    · exact hs.qNumber_eq_re (by omega)
    · exact hs.qNumber_eq_re le_rfl
  have hb_num : qNumber s (r : ℤ) / qNumber s ((n + 1 : ℕ) : ℤ) =
      (((qNumber s (r : ℤ)).re / (qNumber s ((n + 1 : ℕ) : ℤ)).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_div]
    congr 1
    · exact hs.qNumber_eq_re (by omega)
    · exact hs.qNumber_eq_re le_rfl
  have ha_sq : a * a = s ^ (r : ℤ) *
      (qNumber s ((n + 1 - r : ℕ) : ℤ) / qNumber s ((n + 1 : ℕ) : ℤ)) := by
    dsimp only [a]
    have hpow : q ^ ((r : ℂ) / 4) * q ^ ((r : ℂ) / 4) = s ^ (r : ℤ) := by
      dsimp only [q]
      rw [← Complex.cpow_add _ _ hq_ne,
        show (r : ℂ) / 4 + (r : ℂ) / 4 = (((r : ℤ) : ℂ) / 2) by push_cast; ring,
        hs.sq_cpow_div_two (r : ℤ)]
    calc (q ^ ((r : ℂ) / 4) *
            Complex.sqrt (qNumber s ((n + 1 - r : ℕ) : ℤ) / qNumber s ((n + 1 : ℕ) : ℤ))) *
          (q ^ ((r : ℂ) / 4) *
            Complex.sqrt (qNumber s ((n + 1 - r : ℕ) : ℤ) / qNumber s ((n + 1 : ℕ) : ℤ)))
        = (q ^ ((r : ℂ) / 4) * q ^ ((r : ℂ) / 4)) *
            (Complex.sqrt (qNumber s ((n + 1 - r : ℕ) : ℤ) / qNumber s ((n + 1 : ℕ) : ℤ)) *
             Complex.sqrt (qNumber s ((n + 1 - r : ℕ) : ℤ) / qNumber s ((n + 1 : ℕ) : ℤ))) := by
          ring
      _ = s ^ (r : ℤ) * (qNumber s ((n + 1 - r : ℕ) : ℤ) / qNumber s ((n + 1 : ℕ) : ℤ)) := by
          rw [hpow, ha_num, complex_sqrt_sq_of_real_nonneg ha_nonneg]
  have hb_sq : b * b = s ^ (-((n + 1 - r : ℕ) : ℤ)) *
      (qNumber s (r : ℤ) / qNumber s ((n + 1 : ℕ) : ℤ)) := by
    dsimp only [b]
    have hpow : q ^ (-((n + 1 - r : ℕ) : ℂ) / 4) * q ^ (-((n + 1 - r : ℕ) : ℂ) / 4) =
        s ^ (-((n + 1 - r : ℕ) : ℤ)) := by
      dsimp only [q]
      rw [← Complex.cpow_add _ _ hq_ne,
        show -((n + 1 - r : ℕ) : ℂ) / 4 + -((n + 1 - r : ℕ) : ℂ) / 4 =
          (((-((n + 1 - r : ℕ) : ℤ) : ℤ) : ℂ) / 2) by push_cast; ring,
        hs.sq_cpow_div_two (-((n + 1 - r : ℕ) : ℤ))]
    calc (q ^ (-((n + 1 - r : ℕ) : ℂ) / 4) *
            Complex.sqrt (qNumber s (r : ℤ) / qNumber s ((n + 1 : ℕ) : ℤ))) *
          (q ^ (-((n + 1 - r : ℕ) : ℂ) / 4) *
            Complex.sqrt (qNumber s (r : ℤ) / qNumber s ((n + 1 : ℕ) : ℤ)))
        = (q ^ (-((n + 1 - r : ℕ) : ℂ) / 4) * q ^ (-((n + 1 - r : ℕ) : ℂ) / 4)) *
            (Complex.sqrt (qNumber s (r : ℤ) / qNumber s ((n + 1 : ℕ) : ℤ)) *
             Complex.sqrt (qNumber s (r : ℤ) / qNumber s ((n + 1 : ℕ) : ℤ))) := by ring
      _ = s ^ (-((n + 1 - r : ℕ) : ℤ)) * (qNumber s (r : ℤ) / qNumber s ((n + 1 : ℕ) : ℤ)) := by
          rw [hpow, hb_num, complex_sqrt_sq_of_real_nonneg hb_nonneg]
  have hdecomp := qNumber_add_decomp hs_ne (n + 1) r (by omega)
  rw [ha_sq, hb_sq, ← mul_div_assoc, ← mul_div_assoc, ← add_div, hdecomp, div_self hden_ne]

/-! ### Row and column orthogonality relations (`\label{ortho2}`, Eq. (12)) -/

/-- **Row orthogonality of $U_q(\mathfrak{sl}_2)$ q-CG symbols (`\label{ortho2}`, Eq. (12))** for
spin-$1/2$ coupling ($j_1 = n/2$, $j_2 = 1/2$):
$$\sum_{m_1, m_2} \begin{bmatrix} n/2 & 1/2 & j \\ m_1 & m_2 & m \end{bmatrix}
  \begin{bmatrix} n/2 & 1/2 & j' \\ m_1 & m_2 & m' \end{bmatrix} =
  \delta_{j, j'} \delta_{m, m'} \delta(n/2, 1/2, j).$$ -/
theorem uqSl2QCG_spin_half_row_orthogonality {s : ℂ} (n twoJ twoJ' : ℕ)
    (hs : PosQParam s (n + 2)) (twoM twoM' : ℤ) :
    let q : ℂ := s ^ 2
    ∑ twoM1 ∈ Finset.Icc (-(n : ℤ)) n, ∑ twoM2 ∈ ({-1, 1} : Finset ℤ),
      uqSl2QCG q s n 1 twoJ twoM1 twoM2 twoM *
        uqSl2QCG q s n 1 twoJ' twoM1 twoM2 twoM' =
    if twoJ = twoJ' ∧ twoM = twoM' ∧
        ((n = 0 ∧ twoJ = 1) ∨ (1 ≤ n ∧ (twoJ = n - 1 ∨ twoJ = n + 1))) ∧
        -(twoJ : ℤ) ≤ twoM ∧ twoM ≤ twoJ ∧ 2 ∣ ((twoJ : ℤ) - twoM) then 1 else 0 := by
  intro q
  simp only [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({1} : Finset ℤ)),
    Finset.sum_singleton]
  have hterm_zero_of_ne : twoM ≠ twoM' →
      (∑ twoM1 ∈ Finset.Icc (-(n : ℤ)) n,
        (uqSl2QCG q s n 1 twoJ twoM1 (-1) twoM * uqSl2QCG q s n 1 twoJ' twoM1 (-1) twoM' +
          uqSl2QCG q s n 1 twoJ twoM1 1 twoM * uqSl2QCG q s n 1 twoJ' twoM1 1 twoM')) = 0 := by
    intro hne
    refine Finset.sum_eq_zero fun twoM1 _ ↦ ?_
    have h1 : twoM = twoM1 + (-1) ∨ twoM ≠ twoM1 + (-1) := eq_or_ne _ _
    have h2 : twoM = twoM1 + 1 ∨ twoM ≠ twoM1 + 1 := eq_or_ne _ _
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · omega
    · have hv' : ¬ IsValidSl2QCGArgs n 1 twoJ' twoM1 (-1) twoM' := fun h ↦ hne (h1.trans h.1.symm)
      have hv2 : ¬ IsValidSl2QCGArgs n 1 twoJ twoM1 1 twoM := fun h ↦ h2 h.1
      rw [uqSl2QCG_eq_zero_of_not_valid _ _ _ _ _ _ _ _ hv',
        uqSl2QCG_eq_zero_of_not_valid _ _ _ _ _ _ _ _ hv2]
      ring
    · have hv1 : ¬ IsValidSl2QCGArgs n 1 twoJ twoM1 (-1) twoM := fun h ↦ h1 h.1
      have hv' : ¬ IsValidSl2QCGArgs n 1 twoJ' twoM1 1 twoM' := fun h ↦ hne (h2.trans h.1.symm)
      rw [uqSl2QCG_eq_zero_of_not_valid _ _ _ _ _ _ _ _ hv1,
        uqSl2QCG_eq_zero_of_not_valid _ _ _ _ _ _ _ _ hv']
      ring
    · have hv1 : ¬ IsValidSl2QCGArgs n 1 twoJ twoM1 (-1) twoM := fun h ↦ h1 h.1
      have hv2 : ¬ IsValidSl2QCGArgs n 1 twoJ twoM1 1 twoM := fun h ↦ h2 h.1
      rw [uqSl2QCG_eq_zero_of_not_valid _ _ _ _ _ _ _ _ hv1,
        uqSl2QCG_eq_zero_of_not_valid _ _ _ _ _ _ _ _ hv2]
      ring
  by_cases hM_eq : twoM = twoM'
  · subst hM_eq
    have hsum_split :
        (∑ twoM1 ∈ Finset.Icc (-(n : ℤ)) n,
          (uqSl2QCG q s n 1 twoJ twoM1 (-1) twoM * uqSl2QCG q s n 1 twoJ' twoM1 (-1) twoM +
            uqSl2QCG q s n 1 twoJ twoM1 1 twoM * uqSl2QCG q s n 1 twoJ' twoM1 1 twoM)) =
        (if (twoM + 1) ∈ Finset.Icc (-(n : ℤ)) n then
            uqSl2QCG q s n 1 twoJ (twoM + 1) (-1) twoM *
              uqSl2QCG q s n 1 twoJ' (twoM + 1) (-1) twoM
          else 0) +
        (if (twoM - 1) ∈ Finset.Icc (-(n : ℤ)) n then
            uqSl2QCG q s n 1 twoJ (twoM - 1) 1 twoM *
              uqSl2QCG q s n 1 twoJ' (twoM - 1) 1 twoM
          else 0) := by
      rw [Finset.sum_add_distrib]
      congr 1
      · by_cases hmem : (twoM + 1) ∈ Finset.Icc (-(n : ℤ)) n
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
          refine Finset.sum_eq_single (twoM + 1) (fun x _ hx ↦ ?_) (fun h ↦ absurd hmem h)
          have hv : ¬ IsValidSl2QCGArgs n 1 twoJ x (-1) twoM := fun h ↦ hx (by have := h.1; omega)
          rw [uqSl2QCG_eq_zero_of_not_valid _ _ _ _ _ _ _ _ hv, zero_mul]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem]
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hne : x ≠ twoM + 1 := fun h ↦ hmem (h ▸ hx)
          have hv : ¬ IsValidSl2QCGArgs n 1 twoJ x (-1) twoM := fun h ↦ hne (by have := h.1; omega)
          rw [uqSl2QCG_eq_zero_of_not_valid _ _ _ _ _ _ _ _ hv, zero_mul]
      · by_cases hmem : (twoM - 1) ∈ Finset.Icc (-(n : ℤ)) n
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
          refine Finset.sum_eq_single (twoM - 1) (fun x _ hx ↦ ?_) (fun h ↦ absurd hmem h)
          have hv : ¬ IsValidSl2QCGArgs n 1 twoJ x 1 twoM := fun h ↦ hx (by have := h.1; omega)
          rw [uqSl2QCG_eq_zero_of_not_valid _ _ _ _ _ _ _ _ hv, zero_mul]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem]
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hne : x ≠ twoM - 1 := fun h ↦ hmem (h ▸ hx)
          have hv : ¬ IsValidSl2QCGArgs n 1 twoJ x 1 twoM := fun h ↦ hne (by have := h.1; omega)
          rw [uqSl2QCG_eq_zero_of_not_valid _ _ _ _ _ _ _ _ hv, zero_mul]
    rw [hsum_split]
    by_cases hrange :
        ((n = 0 ∧ twoJ = 1) ∨ (1 ≤ n ∧ (twoJ = n - 1 ∨ twoJ = n + 1))) ∧
        -(twoJ : ℤ) ≤ twoM ∧ twoM ≤ twoJ ∧ 2 ∣ ((twoJ : ℤ) - twoM) ∧
        ((n = 0 ∧ twoJ' = 1) ∨ (1 ≤ n ∧ (twoJ' = n - 1 ∨ twoJ' = n + 1)))
    · obtain ⟨hJ, hlo, hhi, hpar, hJ'⟩ := hrange
      have hpar_n : 2 ∣ ((n : ℤ) + 1 - twoM) := by
        rcases hJ with ⟨hn0, hJ0⟩ | ⟨hn1, hJm | hJp⟩
        · obtain ⟨k, hk⟩ := hpar; exact ⟨k, by omega⟩
        · obtain ⟨k, hk⟩ := hpar; exact ⟨k + 1, by omega⟩
        · obtain ⟨k, hk⟩ := hpar; exact ⟨k, by omega⟩
      obtain ⟨r, hr_eq⟩ : ∃ r : ℕ, (n : ℤ) + 1 - twoM = 2 * r := by
        obtain ⟨k, hk⟩ := hpar_n
        have hk0 : 0 ≤ k := by
          rcases hJ with ⟨hn0, hJ0⟩ | ⟨hn1, hJm | hJp⟩ <;> omega
        exact ⟨k.toNat, by omega⟩
      have hr_le : r ≤ n + 1 := by
        rcases hJ with ⟨hn0, hJ0⟩ | ⟨hn1, hJm | hJp⟩ <;> omega
      have hM_r : twoM = (n : ℤ) + 1 - 2 * r := by omega
      have hden_ne : qNumber s ((n + 1 : ℕ) : ℤ) ≠ 0 := hs.qNumber_ne_zero (by omega) (by omega)
      have hs_sub : PosQParam s (n + 1) := hs.mono (Nat.le_succ (n + 1))
      rcases eq_or_ne r 0 with rfl | hr_pos
      · have hJ_eq : twoJ = n + 1 := by
          rcases hJ with ⟨hn0, hJ0⟩ | ⟨hn1, hJm | hJp⟩ <;> omega
        subst hJ_eq
        have hnot1 : (twoM + 1) ∉ Finset.Icc (-(n : ℤ)) n := by
          simp only [Finset.mem_Icc]; omega
        have hmem2 : (twoM - 1) ∈ Finset.Icc (-(n : ℤ)) n := by
          simp only [Finset.mem_Icc]; omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot1,
          ite_eq_left_iff.mpr fun h ↦ absurd hmem2 h, zero_add]
        rcases eq_or_ne twoJ' (n + 1) with rfl | hJ'_ne
        · have hval : uqSl2QCG q s n 1 (n + 1) (twoM - 1) 1 twoM = 1 := by
            rw [show twoM - 1 = (n : ℤ) - 2 * (0 : ℕ) by omega,
              show twoM = (n : ℤ) + 1 - 2 * (0 : ℕ) by omega,
              uqSl2QCG_spin_half_plus_up n 0 hs (Nat.zero_le n)]
            push_cast at hden_ne
            simp [div_self hden_ne]
          rw [hval, mul_one,
            ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl, hJ, hlo, hhi, hpar⟩ h]
        · have hv' : ¬ IsValidSl2QCGArgs n 1 twoJ' (twoM - 1) 1 twoM := by
            intro h
            rcases h with ⟨_, _, _, _, _, _, _, _, hhi', _, _, _⟩
            rcases hJ' with ⟨hn0', hJ'0⟩ | ⟨hn1', hJ'm | hJ'p⟩
            · omega
            · have : ((twoJ' : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
              omega
            · omega
          rw [uqSl2QCG_eq_zero_of_not_valid _ _ _ _ _ _ _ _ hv', mul_zero,
            ite_eq_right_iff.mpr fun h ↦ absurd h.1 hJ'_ne.symm]
      · rcases eq_or_ne r (n + 1) with rfl | hr_lt
        · have hJ_eq : twoJ = n + 1 := by
            rcases hJ with ⟨hn0, hJ0⟩ | ⟨hn1, hJm | hJp⟩ <;> omega
          subst hJ_eq
          have hmem1 : (twoM + 1) ∈ Finset.Icc (-(n : ℤ)) n := by
            simp only [Finset.mem_Icc]; omega
          have hnot2 : (twoM - 1) ∉ Finset.Icc (-(n : ℤ)) n := by
            simp only [Finset.mem_Icc]; omega
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem1 h,
            ite_eq_right_iff.mpr fun h ↦ absurd h hnot2, add_zero]
          rcases eq_or_ne twoJ' (n + 1) with rfl | hJ'_ne
          · have hval : uqSl2QCG q s n 1 (n + 1) (twoM + 1) (-1) twoM = 1 := by
              rw [show twoM + 1 = (n : ℤ) - 2 * n by omega,
                show twoM = (n : ℤ) - 1 - 2 * n by omega,
                uqSl2QCG_spin_half_plus_down n n hs le_rfl]
              push_cast at hden_ne
              simp [div_self hden_ne]
            rw [hval, mul_one,
              ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl, hJ, hlo, hhi, hpar⟩ h]
          · have hv' : ¬ IsValidSl2QCGArgs n 1 twoJ' (twoM + 1) (-1) twoM := by
              intro h
              rcases h with ⟨_, _, _, _, _, _, _, hlo', _, _, _, _⟩
              rcases hJ' with ⟨hn0', hJ'0⟩ | ⟨hn1', hJ'm | hJ'p⟩
              · omega
              · have : ((twoJ' : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
                omega
              · omega
            rw [uqSl2QCG_eq_zero_of_not_valid _ _ _ _ _ _ _ _ hv', mul_zero,
              ite_eq_right_iff.mpr fun h ↦ absurd h.1 hJ'_ne.symm]
        · have hr1 : 1 ≤ r := by omega
          have hr_n : r ≤ n := by omega
          have hn1 : 1 ≤ n := by omega
          have hmem1 : (twoM + 1) ∈ Finset.Icc (-(n : ℤ)) n := by
            simp only [Finset.mem_Icc]; omega
          have hmem2 : (twoM - 1) ∈ Finset.Icc (-(n : ℤ)) n := by
            simp only [Finset.mem_Icc]; omega
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem1 h,
            ite_eq_left_iff.mpr fun h ↦ absurd hmem2 h]
          have h1_eq : twoM + 1 = (n : ℤ) - 2 * (r - 1 : ℕ) := by omega
          have h2_eq : twoM - 1 = (n : ℤ) - 2 * r := by omega
          have hM_eq1 : twoM = (n : ℤ) - 1 - 2 * (r - 1 : ℕ) := by omega
          have hM_eq2 : twoM = (n : ℤ) + 1 - 2 * r := hM_r
          have hnr_sub : n - (r - 1) = n + 1 - r := by omega
          have hr1_add : (r - 1) + 1 = r := by omega
          set a := q ^ ((r : ℂ) / 4) *
            Complex.sqrt (qNumber s ((n + 1 - r : ℕ) : ℤ) / qNumber s ((n + 1 : ℕ) : ℤ))
          set b := q ^ (-((n + 1 - r : ℕ) : ℂ) / 4) *
            Complex.sqrt (qNumber s (r : ℤ) / qNumber s ((n + 1 : ℕ) : ℤ))
          have hnorm : a * a + b * b = 1 := spin_half_block_unit_norm n r hs_sub hr1 hr_n
          have hplus_down : uqSl2QCG q s n 1 (n + 1) (twoM + 1) (-1) twoM = b := by
            rw [h1_eq, hM_eq1, uqSl2QCG_spin_half_plus_down n (r - 1) hs (by omega),
              hnr_sub, hr1_add]
          have hplus_up : uqSl2QCG q s n 1 (n + 1) (twoM - 1) 1 twoM = a := by
            rw [h2_eq, hM_eq2, uqSl2QCG_spin_half_plus_up n r hs hr_n]
          have hminus_down : uqSl2QCG q s n 1 (n - 1) (twoM + 1) (-1) twoM = a := by
            rw [h1_eq, hM_eq1, uqSl2QCG_spin_half_minus_down n (r - 1) hs_sub (by omega),
              hr1_add, hnr_sub]
          have hminus_up : uqSl2QCG q s n 1 (n - 1) (twoM - 1) 1 twoM = -b := by
            rw [h2_eq, hM_eq2, uqSl2QCG_spin_half_minus_up n r hs_sub hr1 hr_n]
            dsimp only [b]
            ring
          rcases hJ with ⟨hn0, _⟩ | ⟨_, hJ_eq | hJ_eq⟩
          · omega
          · rcases hJ' with ⟨hn0', _⟩ | ⟨_, hJ'_eq | hJ'_eq⟩
            · omega
            · rw [hJ_eq, hJ'_eq, hminus_down, hminus_up,
                ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl, Or.inr ⟨hn1, Or.inl rfl⟩,
                  hJ_eq ▸ hlo, hJ_eq ▸ hhi, hJ_eq ▸ hpar⟩ h]
              linear_combination hnorm
            · rw [hJ_eq, hJ'_eq, hminus_down, hplus_down, hminus_up, hplus_up,
                ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by omega)]
              ring
          · rcases hJ' with ⟨hn0', _⟩ | ⟨_, hJ'_eq | hJ'_eq⟩
            · omega
            · rw [hJ_eq, hJ'_eq, hplus_down, hminus_down, hplus_up, hminus_up,
                ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by omega)]
              ring
            · rw [hJ_eq, hJ'_eq, hplus_down, hplus_up,
                ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl, Or.inr ⟨hn1, Or.inr rfl⟩,
                  hJ_eq ▸ hlo, hJ_eq ▸ hhi, hJ_eq ▸ hpar⟩ h]
              linear_combination hnorm
    · have hfalse : ¬ (twoJ = twoJ' ∧ twoM = twoM ∧
          ((n = 0 ∧ twoJ = 1) ∨ (1 ≤ n ∧ (twoJ = n - 1 ∨ twoJ = n + 1))) ∧
          -(twoJ : ℤ) ≤ twoM ∧ twoM ≤ twoJ ∧ 2 ∣ ((twoJ : ℤ) - twoM)) := by
        intro h
        exact hrange ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, h.1 ▸ h.2.2.1⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hfalse]
      have hinvalid_or :
          (¬ ((n = 0 ∧ twoJ = 1) ∨ (1 ≤ n ∧ (twoJ = n - 1 ∨ twoJ = n + 1))) ∨
            ¬ (-(twoJ : ℤ) ≤ twoM ∧ twoM ≤ twoJ ∧ 2 ∣ ((twoJ : ℤ) - twoM))) ∨
          ¬ ((n = 0 ∧ twoJ' = 1) ∨ (1 ≤ n ∧ (twoJ' = n - 1 ∨ twoJ' = n + 1))) := by
        by_cases h1 : (n = 0 ∧ twoJ = 1) ∨ (1 ≤ n ∧ (twoJ = n - 1 ∨ twoJ = n + 1))
        · by_cases h2 : -(twoJ : ℤ) ≤ twoM ∧ twoM ≤ twoJ ∧ 2 ∣ ((twoJ : ℤ) - twoM)
          · exact Or.inr fun h3 ↦ hrange ⟨h1, h2.1, h2.2.1, h2.2.2, h3⟩
          · exact Or.inl (Or.inr h2)
        · exact Or.inl (Or.inl h1)
      have hv_zero (j : ℕ) (m1 m2 : ℤ)
          (hbad : ¬ ((n = 0 ∧ j = 1) ∨ (1 ≤ n ∧ (j = n - 1 ∨ j = n + 1))) ∨
            ¬ (-(j : ℤ) ≤ twoM ∧ twoM ≤ j ∧ 2 ∣ ((j : ℤ) - twoM))) :
          uqSl2QCG q s n 1 j m1 m2 twoM = 0 := by
        refine uqSl2QCG_eq_zero_of_not_valid _ _ _ _ _ _ _ _ fun hv ↦ ?_
        obtain ⟨_, htri1, htri2, _, _, _, _, hm_lo, hm_hi, _, _, hpar_j⟩ := hv
        have hj_ok : (n = 0 ∧ j = 1) ∨ (1 ≤ n ∧ (j = n - 1 ∨ j = n + 1)) := by
          cases abs_cases ((n : ℤ) - 1) <;> obtain ⟨c, hc⟩ := hpar_j <;> omega
        rcases hbad with hbad | hbad
        · exact hbad hj_ok
        · exact hbad ⟨hm_lo, hm_hi, hpar_j⟩
      rcases hinvalid_or with hbad | hbad'
      · rw [hv_zero twoJ (twoM + 1) (-1) hbad, hv_zero twoJ (twoM - 1) 1 hbad]
        simp
      · rw [hv_zero twoJ' (twoM + 1) (-1) (Or.inl hbad'),
          hv_zero twoJ' (twoM - 1) 1 (Or.inl hbad')]
        simp
  · rw [hterm_zero_of_ne hM_eq, ite_eq_right_iff.mpr fun h ↦ absurd h.2.1 hM_eq]

/-- **Column orthogonality of $U_q(\mathfrak{sl}_2)$ q-CG symbols (`\label{ortho2}`, Eq. (12))** for
spin-$1/2$ coupling ($j_1 = n/2$, $j_2 = 1/2$):
$$\sum_{j, m} \begin{bmatrix} n/2 & 1/2 & j \\ m_1 & m_2 & m \end{bmatrix}
  \begin{bmatrix} n/2 & 1/2 & j \\ m_1' & m_2' & m \end{bmatrix} =
  \delta_{m_1, m_1'} \delta_{m_2, m_2'}.$$ -/
theorem uqSl2QCG_spin_half_col_orthogonality {s : ℂ} (n : ℕ) (hs : PosQParam s (n + 2))
    (twoM1 twoM2 twoM1' twoM2' : ℤ) :
    let q : ℂ := s ^ 2
    ∑ twoJ ∈ ({n - 1, n + 1} : Finset ℕ),
      ∑ twoM ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1),
        uqSl2QCG q s n 1 twoJ twoM1 twoM2 twoM *
          uqSl2QCG q s n 1 twoJ twoM1' twoM2' twoM =
    if twoM1 = twoM1' ∧ twoM2 = twoM2' ∧
        -(n : ℤ) ≤ twoM1 ∧ twoM1 ≤ n ∧ 2 ∣ ((n : ℤ) - twoM1) ∧
        (twoM2 = -1 ∨ twoM2 = 1) then 1 else 0 := by
  intro q
  by_cases hvalid1 :
      -(n : ℤ) ≤ twoM1 ∧ twoM1 ≤ n ∧ 2 ∣ ((n : ℤ) - twoM1) ∧ (twoM2 = -1 ∨ twoM2 = 1)
  · obtain ⟨hm1_lo, hm1_hi, hm1_par, hm2_cases⟩ := hvalid1
    have hM_mem : (twoM1 + twoM2) ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1) := by
      simp only [Finset.mem_Icc]
      rcases hm2_cases with rfl | rfl <;> omega
    have hcollapse :
        (∑ twoJ ∈ ({n - 1, n + 1} : Finset ℕ),
          ∑ twoM ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1),
            uqSl2QCG q s n 1 twoJ twoM1 twoM2 twoM *
              uqSl2QCG q s n 1 twoJ twoM1' twoM2' twoM) =
        ∑ twoJ ∈ ({n - 1, n + 1} : Finset ℕ),
          uqSl2QCG q s n 1 twoJ twoM1 twoM2 (twoM1 + twoM2) *
            uqSl2QCG q s n 1 twoJ twoM1' twoM2' (twoM1 + twoM2) := by
      refine Finset.sum_congr rfl fun twoJ _ ↦ Finset.sum_eq_single (twoM1 + twoM2) ?_ ?_
      · intro twoM _ hne
        have hv : ¬ IsValidSl2QCGArgs n 1 twoJ twoM1 twoM2 twoM := fun h ↦ hne h.1
        rw [uqSl2QCG_eq_zero_of_not_valid _ _ _ _ _ _ _ _ hv, zero_mul]
      · intro hnot
        exact absurd hM_mem hnot
    rw [hcollapse]
    by_cases hsum_eq : twoM1 + twoM2 = twoM1' + twoM2'
    · by_cases hvalid2 :
          -(n : ℤ) ≤ twoM1' ∧ twoM1' ≤ n ∧ 2 ∣ ((n : ℤ) - twoM1') ∧ (twoM2' = -1 ∨ twoM2' = 1)
      · obtain ⟨hm1'_lo, hm1'_hi, hm1'_par, hm2'_cases⟩ := hvalid2
        obtain ⟨r, hr_eq⟩ : ∃ r : ℕ, (n : ℤ) - twoM1 = 2 * r := by
          obtain ⟨k, hk⟩ := hm1_par
          exact ⟨k.toNat, by omega⟩
        have hr_le : r ≤ n := by omega
        have hm1_r : twoM1 = (n : ℤ) - 2 * r := by omega
        have hden_ne : qNumber s ((n + 1 : ℕ) : ℤ) ≠ 0 := hs.qNumber_ne_zero (by omega) (by omega)
        have hs_sub : PosQParam s (n + 1) := hs.mono (Nat.le_succ (n + 1))
        rcases hm2_cases with rfl | rfl <;> rcases hm2'_cases with rfl | rfl
        · have hm1'_eq : twoM1' = twoM1 := by omega
          subst hm1'_eq
          simp only [true_and, hm1_lo, hm1_hi, hm1_par, true_or, ↓reduceIte]
          rcases eq_or_ne r n with hr_n | hr_ne
          · rw [hr_n] at hm1_r
            have hnot_minus : ¬ IsValidSl2QCGArgs n 1 (n - 1) ((n : ℤ) - 2 * (n : ℕ)) (-1)
                ((n : ℤ) - 2 * (n : ℕ) + (-1)) := by
              intro h; obtain ⟨_, htri1, htri2, _, _, _, _, _, _, _, _, _⟩ := h
              cases abs_cases ((n : ℤ) - 1) <;> omega
            have hminus0 : uqSl2QCG q s n 1 (n - 1) ((n : ℤ) - 2 * (n : ℕ)) (-1)
                ((n : ℤ) - 2 * (n : ℕ) + (-1)) = 0 :=
              uqSl2QCG_eq_zero_of_not_valid _ _ _ _ _ _ _ _ hnot_minus
            have hplus1 : uqSl2QCG q s n 1 (n + 1) ((n : ℤ) - 2 * (n : ℕ)) (-1)
                ((n : ℤ) - 2 * (n : ℕ) + (-1)) = 1 := by
              rw [show (n : ℤ) - 2 * (n : ℕ) + (-1) = (n : ℤ) - 1 - 2 * (n : ℕ) by omega,
                uqSl2QCG_spin_half_plus_down n n hs le_rfl]
              push_cast at hden_ne
              simp [div_self hden_ne]
            by_cases hn0 : n = 0
            · rw [hn0] at hm1_r hminus0 hplus1 ⊢
              simp only [Nat.zero_sub, Nat.zero_add, Finset.mem_singleton, zero_ne_one,
                not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
              rw [hm1_r, hminus0, hplus1]
              ring
            · rw [Finset.sum_pair (by omega), hm1_r, hminus0, hplus1]
              ring
          · have hr_lt : r < n := by omega
            have hn1 : 1 ≤ n := by omega
            have hplus_eq : uqSl2QCG q s n 1 (n + 1) ((n : ℤ) - 2 * r) (-1)
                ((n : ℤ) - 2 * r + (-1)) =
                q ^ (-((n - r : ℕ) : ℂ) / 4) *
                  Complex.sqrt (qNumber s ((r + 1 : ℕ) : ℤ) / qNumber s ((n + 1 : ℕ) : ℤ)) := by
              rw [show (n : ℤ) - 2 * r + (-1) = (n : ℤ) - 1 - 2 * r by omega]
              exact uqSl2QCG_spin_half_plus_down n r hs hr_le
            have hminus_eq : uqSl2QCG q s n 1 (n - 1) ((n : ℤ) - 2 * r) (-1)
                ((n : ℤ) - 2 * r + (-1)) =
                q ^ (((r + 1 : ℕ) : ℂ) / 4) *
                  Complex.sqrt (qNumber s ((n - r : ℕ) : ℤ) / qNumber s ((n + 1 : ℕ) : ℤ)) := by
              rw [show (n : ℤ) - 2 * r + (-1) = (n : ℤ) - 1 - 2 * r by omega]
              exact uqSl2QCG_spin_half_minus_down n r hs_sub hr_lt
            have hnorm := spin_half_block_unit_norm n (r + 1) hs_sub (by omega) (by omega)
            rw [Finset.sum_pair (by omega), hm1_r, hminus_eq, hplus_eq]
            have hnr1 : n + 1 - (r + 1) = n - r := by omega
            rw [hnr1] at hnorm
            linear_combination hnorm
        · have hne2 : (-1 : ℤ) ≠ 1 := by decide
          simp only [hne2, false_and, and_false, ↓reduceIte]
          have hn1 : 1 ≤ n := by omega
          have hm1'_eq : twoM1' = (n : ℤ) - 2 * (r + 1 : ℕ) := by omega
          rw [Finset.sum_pair (by omega), hm1_r, hm1'_eq]
          have hplus_d : uqSl2QCG q s n 1 (n + 1) ((n : ℤ) - 2 * r) (-1)
              ((n : ℤ) - 2 * r + (-1)) =
              q ^ (-((n - r : ℕ) : ℂ) / 4) *
                Complex.sqrt (qNumber s ((r + 1 : ℕ) : ℤ) / qNumber s ((n + 1 : ℕ) : ℤ)) := by
            rw [show (n : ℤ) - 2 * r + (-1) = (n : ℤ) - 1 - 2 * r by omega]
            exact uqSl2QCG_spin_half_plus_down n r hs hr_le
          have hplus_u : uqSl2QCG q s n 1 (n + 1) ((n : ℤ) - 2 * (r + 1 : ℕ)) 1
              ((n : ℤ) - 2 * r + (-1)) =
              q ^ (((r + 1 : ℕ) : ℂ) / 4) *
                Complex.sqrt (qNumber s ((n - r : ℕ) : ℤ) / qNumber s ((n + 1 : ℕ) : ℤ)) := by
            rw [show (n : ℤ) - 2 * r + (-1) = (n : ℤ) + 1 - 2 * (r + 1 : ℕ) by omega,
              uqSl2QCG_spin_half_plus_up n (r + 1) hs (by omega),
              show n + 1 - (r + 1) = n - r by omega]
          have hminus_d : uqSl2QCG q s n 1 (n - 1) ((n : ℤ) - 2 * r) (-1)
              ((n : ℤ) - 2 * r + (-1)) =
              q ^ (((r + 1 : ℕ) : ℂ) / 4) *
                Complex.sqrt (qNumber s ((n - r : ℕ) : ℤ) / qNumber s ((n + 1 : ℕ) : ℤ)) := by
            rw [show (n : ℤ) - 2 * r + (-1) = (n : ℤ) - 1 - 2 * r by omega]
            exact uqSl2QCG_spin_half_minus_down n r hs_sub (by omega)
          have hminus_u : uqSl2QCG q s n 1 (n - 1) ((n : ℤ) - 2 * (r + 1 : ℕ)) 1
              ((n : ℤ) - 2 * r + (-1)) =
              -q ^ (-((n - r : ℕ) : ℂ) / 4) *
                Complex.sqrt (qNumber s (((r + 1 : ℕ) : ℤ)) / qNumber s ((n + 1 : ℕ) : ℤ)) := by
            rw [show (n : ℤ) - 2 * r + (-1) = (n : ℤ) + 1 - 2 * (r + 1 : ℕ) by omega,
              uqSl2QCG_spin_half_minus_up n (r + 1) hs_sub (by omega) (by omega),
              show n + 1 - (r + 1) = n - r by omega]
          rw [hminus_d, hminus_u, hplus_d, hplus_u]
          ring
        · have hne2 : (1 : ℤ) ≠ -1 := by decide
          simp only [hne2, false_and, and_false, ↓reduceIte]
          have hn1 : 1 ≤ n := by omega
          have hr1 : 1 ≤ r := by omega
          have hm1'_eq : twoM1' = (n : ℤ) - 2 * (r - 1 : ℕ) := by omega
          rw [Finset.sum_pair (by omega), hm1_r, hm1'_eq]
          have hplus_u : uqSl2QCG q s n 1 (n + 1) ((n : ℤ) - 2 * r) 1
              ((n : ℤ) - 2 * r + 1) =
              q ^ ((r : ℂ) / 4) *
                Complex.sqrt (qNumber s ((n + 1 - r : ℕ) : ℤ) / qNumber s ((n + 1 : ℕ) : ℤ)) := by
            rw [show (n : ℤ) - 2 * r + 1 = (n : ℤ) + 1 - 2 * r by omega]
            exact uqSl2QCG_spin_half_plus_up n r hs hr_le
          have hplus_d : uqSl2QCG q s n 1 (n + 1) ((n : ℤ) - 2 * (r - 1 : ℕ)) (-1)
              ((n : ℤ) - 2 * r + 1) =
              q ^ (-((n + 1 - r : ℕ) : ℂ) / 4) *
                Complex.sqrt (qNumber s (r : ℤ) / qNumber s ((n + 1 : ℕ) : ℤ)) := by
            rw [show (n : ℤ) - 2 * r + 1 = (n : ℤ) - 1 - 2 * (r - 1 : ℕ) by omega,
              uqSl2QCG_spin_half_plus_down n (r - 1) hs (by omega),
              show n - (r - 1) = n + 1 - r by omega, show (r - 1) + 1 = r by omega]
          have hminus_u : uqSl2QCG q s n 1 (n - 1) ((n : ℤ) - 2 * r) 1
              ((n : ℤ) - 2 * r + 1) =
              -q ^ (-((n + 1 - r : ℕ) : ℂ) / 4) *
                Complex.sqrt (qNumber s (r : ℤ) / qNumber s ((n + 1 : ℕ) : ℤ)) := by
            rw [show (n : ℤ) - 2 * r + 1 = (n : ℤ) + 1 - 2 * r by omega]
            exact uqSl2QCG_spin_half_minus_up n r hs_sub hr1 hr_le
          have hminus_d : uqSl2QCG q s n 1 (n - 1) ((n : ℤ) - 2 * (r - 1 : ℕ)) (-1)
              ((n : ℤ) - 2 * r + 1) =
              q ^ ((r : ℂ) / 4) *
                Complex.sqrt (qNumber s ((n + 1 - r : ℕ) : ℤ) / qNumber s ((n + 1 : ℕ) : ℤ)) := by
            rw [show (n : ℤ) - 2 * r + 1 = (n : ℤ) - 1 - 2 * (r - 1 : ℕ) by omega,
              uqSl2QCG_spin_half_minus_down n (r - 1) hs_sub (by omega),
              show (r - 1) + 1 = r by omega, show n - (r - 1) = n + 1 - r by omega]
          rw [hminus_u, hminus_d, hplus_u, hplus_d]
          ring
        · have hm1'_eq : twoM1' = twoM1 := by omega
          subst hm1'_eq
          simp only [true_and, hm1_lo, hm1_hi, hm1_par, or_true, ↓reduceIte]
          rcases eq_or_ne r 0 with rfl | hr_ne
          · have hnot_minus : ¬ IsValidSl2QCGArgs n 1 (n - 1) ((n : ℤ) - 2 * (0 : ℕ)) 1
                ((n : ℤ) - 2 * (0 : ℕ) + 1) := by
              intro h; obtain ⟨_, htri1, htri2, _, _, _, _, _, _, _, _, _⟩ := h
              cases abs_cases ((n : ℤ) - 1) <;> omega
            have hminus0 : uqSl2QCG q s n 1 (n - 1) ((n : ℤ) - 2 * (0 : ℕ)) 1
                ((n : ℤ) - 2 * (0 : ℕ) + 1) = 0 :=
              uqSl2QCG_eq_zero_of_not_valid _ _ _ _ _ _ _ _ hnot_minus
            have hplus1 : uqSl2QCG q s n 1 (n + 1) ((n : ℤ) - 2 * (0 : ℕ)) 1
                ((n : ℤ) - 2 * (0 : ℕ) + 1) = 1 := by
              rw [show (n : ℤ) - 2 * (0 : ℕ) + 1 = (n : ℤ) + 1 - 2 * (0 : ℕ) by omega,
                uqSl2QCG_spin_half_plus_up n 0 hs (Nat.zero_le n)]
              push_cast at hden_ne
              simp [div_self hden_ne]
            by_cases hn0 : n = 0
            · rw [hn0] at hm1_r hminus0 hplus1 ⊢
              simp only [Nat.zero_sub, Nat.zero_add, Finset.mem_singleton, zero_ne_one,
                not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
              rw [hm1_r, hminus0, hplus1]
              ring
            · rw [Finset.sum_pair (by omega), hm1_r, hminus0, hplus1]
              ring
          · have hr1 : 1 ≤ r := by omega
            have hn1 : 1 ≤ n := by omega
            have hplus_eq : uqSl2QCG q s n 1 (n + 1) ((n : ℤ) - 2 * r) 1
                ((n : ℤ) - 2 * r + 1) =
                q ^ ((r : ℂ) / 4) *
                  Complex.sqrt (qNumber s ((n + 1 - r : ℕ) : ℤ) /
                    qNumber s ((n + 1 : ℕ) : ℤ)) := by
              rw [show (n : ℤ) - 2 * r + 1 = (n : ℤ) + 1 - 2 * r by omega]
              exact uqSl2QCG_spin_half_plus_up n r hs hr_le
            have hminus_eq : uqSl2QCG q s n 1 (n - 1) ((n : ℤ) - 2 * r) 1
                ((n : ℤ) - 2 * r + 1) =
                -q ^ (-((n + 1 - r : ℕ) : ℂ) / 4) *
                  Complex.sqrt (qNumber s (r : ℤ) / qNumber s ((n + 1 : ℕ) : ℤ)) := by
              rw [show (n : ℤ) - 2 * r + 1 = (n : ℤ) + 1 - 2 * r by omega]
              exact uqSl2QCG_spin_half_minus_up n r hs_sub hr1 hr_le
            have hnorm := spin_half_block_unit_norm n r hs_sub hr1 hr_le
            rw [Finset.sum_pair (by omega), hm1_r, hminus_eq, hplus_eq]
            linear_combination hnorm
      · have hne_pair : ¬ (twoM1 = twoM1' ∧ twoM2 = twoM2') := fun h ↦
          hvalid2 ⟨h.1 ▸ hm1_lo, h.1 ▸ hm1_hi, h.1 ▸ hm1_par, h.2 ▸ hm2_cases⟩
        rw [ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hne_pair]
        refine Finset.sum_eq_zero fun twoJ _ ↦ ?_
        have hv : ¬ IsValidSl2QCGArgs n 1 twoJ twoM1' twoM2' (twoM1 + twoM2) := by
          intro h
          obtain ⟨_, _, _, hm1'_lo, hm1'_hi, hm2'_lo, hm2'_hi, _, _, hpar1', hpar2', _⟩ := h
          exact hvalid2 ⟨hm1'_lo, hm1'_hi, hpar1', by obtain ⟨c, hc⟩ := hpar2'; omega⟩
        rw [uqSl2QCG_eq_zero_of_not_valid _ _ _ _ _ _ _ _ hv, mul_zero]
    · have hite0 :
          (if twoM1 = twoM1' ∧ twoM2 = twoM2' ∧ -(n : ℤ) ≤ twoM1 ∧ twoM1 ≤ n ∧
              2 ∣ ((n : ℤ) - twoM1) ∧ (twoM2 = -1 ∨ twoM2 = 1) then (1 : ℂ) else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd (congrArg₂ (· + ·) h.1 h.2.1) hsum_eq
      rw [hite0]
      refine Finset.sum_eq_zero fun twoJ _ ↦ ?_
      have hv : ¬ IsValidSl2QCGArgs n 1 twoJ twoM1' twoM2' (twoM1 + twoM2) := fun h ↦
        hsum_eq h.1
      rw [uqSl2QCG_eq_zero_of_not_valid _ _ _ _ _ _ _ _ hv, mul_zero]
  · have hite0 :
        (if twoM1 = twoM1' ∧ twoM2 = twoM2' ∧ -(n : ℤ) ≤ twoM1 ∧ twoM1 ≤ n ∧
            2 ∣ ((n : ℤ) - twoM1) ∧ (twoM2 = -1 ∨ twoM2 = 1) then (1 : ℂ) else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦
        absurd ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩ hvalid1
    rw [hite0]
    refine Finset.sum_eq_zero fun twoJ _ ↦ Finset.sum_eq_zero fun twoM _ ↦ ?_
    have hv : ¬ IsValidSl2QCGArgs n 1 twoJ twoM1 twoM2 twoM := by
      intro h
      obtain ⟨_, _, _, hm1'_lo, hm1'_hi, hm2'_lo, hm2'_hi, _, _, hpar1', hpar2', _⟩ := h
      exact hvalid1 ⟨hm1'_lo, hm1'_hi, hpar1', by obtain ⟨c, hc⟩ := hpar2'; omega⟩
    rw [uqSl2QCG_eq_zero_of_not_valid _ _ _ _ _ _ _ _ hv, zero_mul]

end Papers.arxiv_2304_01738
