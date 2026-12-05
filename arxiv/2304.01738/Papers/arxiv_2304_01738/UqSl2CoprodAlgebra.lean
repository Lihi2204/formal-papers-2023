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

public import Papers.arxiv_2304_01738.UqSl2ClebschGordan

import Mathlib.Tactic

/-!
# Coproduct Ladder Algebra for $U_q(\mathfrak{sl}_2)$ Weight Grids

This module defines the discrete $U_q(\mathfrak{sl}_2)$ coproduct ladder operators
$\Delta(E^\pm)$ on doubled-weight grids (`sl2WeightGrid`), proves their transpose/adjointness
pairing (`sl2CoprodLowering_adj_raising`), and establishes the quantum Lie commutator
$[\Delta(E^+), \Delta(E^-)] = [2H]_s$ (`sl2Coprod_commutator`) for complex $s$ under `PosQParam`.

## Main declarations

- `Papers.arxiv_2304_01738.sl2WeightGrid`, `Papers.arxiv_2304_01738.mem_sl2WeightGrid_iff`:
  finite doubled-weight grid $\{-n, -n+2, \dots, n\}$.
- `Papers.arxiv_2304_01738.sl2LowerCoeff`, `Papers.arxiv_2304_01738.sl2RaiseCoeff`,
  `Papers.arxiv_2304_01738.sl2LowerCoeff_ne_zero`: single-factor ladder matrix elements.
- `Papers.arxiv_2304_01738.sl2RaiseCoeff_sq_sub_sl2LowerCoeff_sq`: single-factor Casimir
  commutator $[j+m][j-m+1] - [j+m+1][j-m] = [2m]_s$.
- `Papers.arxiv_2304_01738.sl2CoprodLowering`, `Papers.arxiv_2304_01738.sl2CoprodRaising`:
  discrete coproduct lowering and raising operators on $\mathbb{Z} \times \mathbb{Z} \to
  \mathbb{C}$.
- `Papers.arxiv_2304_01738.sl2CoprodLowering_adj_raising`: transpose pairing identity on
  `sl2WeightGrid n1 ×ˢ sl2WeightGrid n2`.
- `Papers.arxiv_2304_01738.sl2Coprod_commutator`: quantum Lie commutator identity
  $[\Delta(E^+), \Delta(E^-)] u(2m_1, 2m_2) = [2m_1 + 2m_2]_s\,u(2m_1, 2m_2)$.

## Source correspondence

- `main.tex` (`\label{sec2}`, lines 129--157):
  - Eq. (2), Eqs. (6)--(8): `sl2RaiseCoeff_sq_sub_sl2LowerCoeff_sq`, `sl2Coprod_commutator`

## Formalization Notes

None for the $U_q(\mathfrak{sl}_2)$ coproduct ladder algebra.
-/

@[expose] public section

namespace Papers.arxiv_2304_01738

/-! ### Helper identities for $q$-numbers under `PosQParam` -/

private lemma complex_sqrt_sq_of_nonneg_raise {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x : ℂ) * Complex.sqrt (x : ℂ) = (x : ℂ) := by
  rw [Complex.sqrt_of_nonneg (by exact_mod_cast hx)]
  exact_mod_cast Real.mul_self_sqrt hx

private lemma cpow_half_sq_of_ne_zero {s : ℂ} (hs0 : s ≠ 0) (y : ℤ) :
    s ^ ((y : ℂ) / 2) * s ^ ((y : ℂ) / 2) = s ^ y := by
  rw [← Complex.cpow_add _ _ hs0,
    show (y : ℂ) / 2 + (y : ℂ) / 2 = (y : ℂ) by ring, Complex.cpow_intCast]


/-! ### Doubled-weight grid and ladder matrix elements -/

/-- Finite doubled-weight grid $\{-n, -n+2, \dots, n\}$ for spin $j = n/2$. -/
def sl2WeightGrid (n : ℕ) : Finset ℤ :=
  (Finset.range (n + 1)).image fun k : ℕ ↦ -(n : ℤ) + 2 * (k : ℤ)

/-- Definitional unfolding of `sl2WeightGrid`. -/
theorem sl2WeightGrid_def (n : ℕ) :
    sl2WeightGrid n =
      (Finset.range (n + 1)).image fun k : ℕ ↦ -(n : ℤ) + 2 * (k : ℤ) := rfl

/-- Characterization of membership in `sl2WeightGrid n`. -/
theorem mem_sl2WeightGrid_iff (n : ℕ) (twoM : ℤ) :
    twoM ∈ sl2WeightGrid n ↔ -(n : ℤ) ≤ twoM ∧ twoM ≤ n ∧ (2 : ℤ) ∣ ((n : ℤ) - twoM) := by
  simp only [sl2WeightGrid, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨by omega, by omega, ⟨(n : ℤ) - k, by omega⟩⟩
  · rintro ⟨hlo, hhi, c, hc⟩
    refine ⟨(((n : ℤ) + twoM) / 2).toNat, by omega, by omega⟩

private lemma sum_sl2WeightGrid_shift (n : ℕ) (f : ℤ → ℂ) (hf_top : f (n : ℤ) = 0)
    (hf_bot : f (-(n : ℤ) - 2) = 0) :
    ∑ x ∈ sl2WeightGrid n, f x = ∑ x ∈ sl2WeightGrid n, f (x - 2) := by
  have hinj : Function.Injective (fun k : ℕ ↦ -(n : ℤ) + 2 * (k : ℤ)) := fun k1 k2 h ↦ by
    dsimp only at h; omega
  dsimp only [sl2WeightGrid]
  rw [Finset.sum_image fun _ _ _ _ h ↦ hinj h, Finset.sum_image fun _ _ _ _ h ↦ hinj h,
    Finset.sum_range_succ, Finset.sum_range_succ']
  have htop_idx : -(n : ℤ) + 2 * (n : ℤ) = (n : ℤ) := by omega
  have hbot_idx : -(n : ℤ) + 2 * ((0 : ℕ) : ℤ) - 2 = -(n : ℤ) - 2 := by omega
  rw [htop_idx, hf_top, add_zero, hbot_idx, hf_bot, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  push_cast
  omega

/-- Single-factor $E^-$-lowering matrix element $\sqrt{[j+m+1][j-m]}$ on doubled spin $n = 2j$ and
doubled weight $\mathrm{twoM} = 2m$, vanishing at the bottom weight $\mathrm{twoM} = -n$ or outside
the weight grid. -/
noncomputable def sl2LowerCoeff (s : ℂ) (n : ℕ) (twoM : ℤ) : ℂ :=
  if -(n : ℤ) ≤ twoM ∧ twoM + 2 ≤ n ∧ (2 : ℤ) ∣ ((n : ℤ) - twoM) then
    Complex.sqrt
      (qNumber s ((((n : ℤ) + twoM) / 2) + 1) *
        qNumber s (((n : ℤ) - twoM) / 2))
  else 0

/-- Definitional unfolding of `sl2LowerCoeff`. -/
theorem sl2LowerCoeff_def (s : ℂ) (n : ℕ) (twoM : ℤ) :
    sl2LowerCoeff s n twoM =
      if -(n : ℤ) ≤ twoM ∧ twoM + 2 ≤ n ∧ (2 : ℤ) ∣ ((n : ℤ) - twoM) then
        Complex.sqrt
          (qNumber s ((((n : ℤ) + twoM) / 2) + 1) *
            qNumber s (((n : ℤ) - twoM) / 2))
      else 0 := rfl

/-- Single-factor $E^+$-raising matrix element $\sqrt{[j+m][j-m+1]}$ on doubled spin $n = 2j$ and
doubled weight $\mathrm{twoM} = 2m$, equal to `sl2LowerCoeff s n (twoM - 2)`. -/
noncomputable def sl2RaiseCoeff (s : ℂ) (n : ℕ) (twoM : ℤ) : ℂ :=
  sl2LowerCoeff s n (twoM - 2)

/-- Definitional unfolding of `sl2RaiseCoeff`. -/
theorem sl2RaiseCoeff_def (s : ℂ) (n : ℕ) (twoM : ℤ) :
    sl2RaiseCoeff s n twoM = sl2LowerCoeff s n (twoM - 2) := rfl

@[simp]
lemma sl2RaiseCoeff_add_two (s : ℂ) (n : ℕ) (twoM : ℤ) :
    sl2RaiseCoeff s n (twoM + 2) = sl2LowerCoeff s n twoM := by
  dsimp only [sl2RaiseCoeff]
  ring_nf

@[simp]
lemma sl2LowerCoeff_top (s : ℂ) (n : ℕ) : sl2LowerCoeff s n (n : ℤ) = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h.2.1 (by omega)

@[simp]
lemma sl2RaiseCoeff_bot (s : ℂ) (n : ℕ) : sl2RaiseCoeff s n (-(n : ℤ)) = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by omega)

private lemma sl2LowerCoeff_sq {s : ℂ} (n : ℕ) (hs : PosQParam s n) (twoM : ℤ)
    (hlo : -(n : ℤ) ≤ twoM) (hhi : twoM ≤ n) (hpar : (2 : ℤ) ∣ ((n : ℤ) - twoM)) :
    sl2LowerCoeff s n twoM * sl2LowerCoeff s n twoM =
      qNumber s ((((n : ℤ) + twoM) / 2) + 1) *
        qNumber s (((n : ℤ) - twoM) / 2) := by
  rcases eq_or_lt_of_le hhi with rfl | hlt
  · simp [sl2LowerCoeff_top]
  · have hcond : -(n : ℤ) ≤ twoM ∧ twoM + 2 ≤ n ∧ (2 : ℤ) ∣ ((n : ℤ) - twoM) :=
      ⟨hlo, by omega, hpar⟩
    dsimp only [sl2LowerCoeff]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
    set a := (((n : ℤ) - twoM) / 2).toNat
    set b := (((n : ℤ) + twoM) / 2).toNat
    have ha_eq : ((n : ℤ) - twoM) / 2 = (a : ℤ) := by dsimp [a]; omega
    have hb_eq : (((n : ℤ) + twoM) / 2) + 1 = ((b + 1 : ℕ) : ℤ) := by dsimp [b]; omega
    have ha_le : a ≤ n := by dsimp [a]; omega
    have hb_le : b + 1 ≤ n := by dsimp [b]; omega
    have hprod_eq : qNumber s ((b + 1 : ℕ) : ℤ) * qNumber s (a : ℤ) =
        (((qNumber s ((b + 1 : ℕ) : ℤ)).re * (qNumber s (a : ℕ)).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul]
      congr 1
      · exact hs.qNumber_eq_re hb_le
      · exact hs.qNumber_eq_re ha_le
    rw [hb_eq, ha_eq, hprod_eq]
    exact complex_sqrt_sq_of_nonneg_raise
      (mul_nonneg (hs.qNumber_re_nonneg hb_le) (hs.qNumber_re_nonneg ha_le))

private lemma sl2RaiseCoeff_sq {s : ℂ} (n : ℕ) (hs : PosQParam s n) (twoM : ℤ)
    (hlo : -(n : ℤ) ≤ twoM) (hhi : twoM ≤ n) (hpar : (2 : ℤ) ∣ ((n : ℤ) - twoM)) :
    sl2RaiseCoeff s n twoM * sl2RaiseCoeff s n twoM =
      qNumber s (((n : ℤ) + twoM) / 2) *
        qNumber s ((((n : ℤ) - twoM) / 2) + 1) := by
  rcases eq_or_lt_of_le hlo with rfl | hgt
  · simp [sl2RaiseCoeff_bot]
  · dsimp only [sl2RaiseCoeff]
    have hpar' : (2 : ℤ) ∣ ((n : ℤ) - (twoM - 2)) := by
      rw [show (n : ℤ) - (twoM - 2) = (n : ℤ) - twoM + 2 by ring]
      exact dvd_add hpar (dvd_refl 2)
    rw [sl2LowerCoeff_sq n hs (twoM - 2) (by omega) (by omega) hpar']
    congr 2 <;> omega

/-- Non-vanishing of `sl2LowerCoeff s n twoM` away from the bottom weight `twoM = -n`. -/
theorem sl2LowerCoeff_ne_zero {s : ℂ} (n : ℕ) (hs : PosQParam s n) (twoM : ℤ)
    (hlo : -(n : ℤ) ≤ twoM) (hlt : twoM + 2 ≤ n) (hpar : (2 : ℤ) ∣ ((n : ℤ) - twoM)) :
    sl2LowerCoeff s n twoM ≠ 0 := by
  intro h0
  have hsq := sl2LowerCoeff_sq n hs twoM hlo (by omega) hpar
  rw [h0, zero_mul] at hsq
  set a := (((n : ℤ) - twoM) / 2).toNat
  set b := (((n : ℤ) + twoM) / 2).toNat
  have ha_eq : ((n : ℤ) - twoM) / 2 = (a : ℤ) := by dsimp [a]; omega
  have hb_eq : (((n : ℤ) + twoM) / 2) + 1 = ((b + 1 : ℕ) : ℤ) := by dsimp [b]; omega
  have hne1 : qNumber s ((((n : ℤ) + twoM) / 2) + 1) ≠ 0 := by
    rw [hb_eq]
    exact hs.qNumber_ne_zero (Nat.succ_pos b) (by dsimp [b]; omega)
  have hne2 : qNumber s (((n : ℤ) - twoM) / 2) ≠ 0 := by
    rw [ha_eq]
    exact hs.qNumber_ne_zero (by dsimp [a]; omega) (by dsimp [a]; omega)
  exact mul_ne_zero hne1 hne2 hsq.symm

private lemma qNumber_raising_comm {s : ℂ} (hs0 : s ≠ 0) (hd : s - s⁻¹ ≠ 0) (a b : ℕ) :
    qNumber s (b : ℤ) * qNumber s ((a : ℤ) + 1) -
      qNumber s ((b : ℤ) + 1) * qNumber s (a : ℤ) =
    qNumber s ((b : ℤ) - (a : ℤ)) := by
  simp only [qNumber_eq_tauCeti]
  rw [TauCeti.quantumInteger_def, TauCeti.quantumInteger_def, TauCeti.quantumInteger_def,
    TauCeti.quantumInteger_def, TauCeti.quantumInteger_def]
  have hp1 : s ^ (b : ℤ) * s ^ ((a : ℤ) + 1) =
      s ^ ((b : ℤ) + 1) * s ^ (a : ℤ) := by
    rw [← zpow_add₀ hs0, ← zpow_add₀ hs0]; congr 1; ring
  have hp2 : s ^ (-(b : ℤ)) * s ^ (-((a : ℤ) + 1)) =
      s ^ (-((b : ℤ) + 1)) * s ^ (-(a : ℤ)) := by
    rw [← zpow_add₀ hs0, ← zpow_add₀ hs0]; congr 1; ring
  have hp3 : s ^ ((b : ℤ) + 1) * s ^ (-(a : ℤ)) -
      s ^ (b : ℤ) * s ^ (-((a : ℤ) + 1)) =
      s ^ ((b : ℤ) - (a : ℤ)) * (s - s⁻¹) := by
    rw [← zpow_add₀ hs0, ← zpow_add₀ hs0, mul_sub, ← zpow_add_one₀ hs0,
      ← zpow_sub_one₀ hs0]
    congr 2 <;> ring
  have hp4 : s ^ (-(b : ℤ)) * s ^ ((a : ℤ) + 1) -
      s ^ (-((b : ℤ) + 1)) * s ^ (a : ℤ) =
      s ^ (-((b : ℤ) - (a : ℤ))) * (s - s⁻¹) := by
    rw [← zpow_add₀ hs0, ← zpow_add₀ hs0, mul_sub, ← zpow_add_one₀ hs0,
      ← zpow_sub_one₀ hs0]
    congr 2 <;> ring
  set D : ℂ := s - s⁻¹
  have hnum :
      (s ^ (b : ℤ) - s ^ (-(b : ℤ))) *
          (s ^ ((a : ℤ) + 1) - s ^ (-((a : ℤ) + 1))) -
        (s ^ ((b : ℤ) + 1) - s ^ (-((b : ℤ) + 1))) *
          (s ^ (a : ℤ) - s ^ (-(a : ℤ))) =
      (s ^ ((b : ℤ) - (a : ℤ)) - s ^ (-((b : ℤ) - (a : ℤ)))) * D := by
    linear_combination hp1 + hp2 + hp3 - hp4
  rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, hnum, mul_div_mul_right _ _ hd]

/-- Commutator identity $[j+m][j-m+1] - [j+m+1][j-m] = [2m]_s$ on the weight grid. -/
theorem sl2RaiseCoeff_sq_sub_sl2LowerCoeff_sq {s : ℂ} (n : ℕ) (hs : PosQParam s n)
    (twoM : ℤ) (hmem : twoM ∈ sl2WeightGrid n) :
    sl2RaiseCoeff s n twoM * sl2RaiseCoeff s n twoM -
      sl2LowerCoeff s n twoM * sl2LowerCoeff s n twoM =
    qNumber s twoM := by
  obtain ⟨hlo, hhi, hpar⟩ := (mem_sl2WeightGrid_iff n twoM).mp hmem
  rw [sl2RaiseCoeff_sq n hs twoM hlo hhi hpar, sl2LowerCoeff_sq n hs twoM hlo hhi hpar]
  set a := (((n : ℤ) - twoM) / 2).toNat
  set b := (((n : ℤ) + twoM) / 2).toNat
  have ha_eq : ((n : ℤ) - twoM) / 2 = (a : ℤ) := by dsimp [a]; omega
  have hb_eq : ((n : ℤ) + twoM) / 2 = (b : ℤ) := by dsimp [b]; omega
  have h2m_eq : twoM = (b : ℤ) - (a : ℤ) := by omega
  rw [ha_eq, hb_eq, h2m_eq]
  exact qNumber_raising_comm hs.ne_zero hs.sub_inv_ne_zero a b

private lemma qNumber_coprod_cartan {s : ℂ} (hs0 : s ≠ 0) (x y : ℤ) :
    s ^ y * qNumber s x + s ^ (-x) * qNumber s y = qNumber s (x + y) := by
  simp only [qNumber_eq_tauCeti]
  rw [TauCeti.quantumInteger_def, TauCeti.quantumInteger_def, TauCeti.quantumInteger_def]
  have hp1 : s ^ y * s ^ x = s ^ (x + y) := by
    rw [← zpow_add₀ hs0]; congr 1; ring
  have hp2 : s ^ y * s ^ (-x) = s ^ (-x) * s ^ y := mul_comm _ _
  have hp3 : s ^ (-x) * s ^ (-y) = s ^ (-(x + y)) := by
    rw [← zpow_add₀ hs0]; congr 1; ring
  calc s ^ y * ((s ^ x - s ^ (-x)) / (s - s⁻¹)) +
        s ^ (-x) * ((s ^ y - s ^ (-y)) / (s - s⁻¹))
      = (s ^ y * s ^ x - s ^ y * s ^ (-x) +
          s ^ (-x) * s ^ y - s ^ (-x) * s ^ (-y)) /
          (s - s⁻¹) := by ring
    _ = (s ^ (x + y) - s ^ (-(x + y))) / (s - s⁻¹) := by
        rw [hp1, hp2, hp3]; ring

/-! ### Discrete coproduct ladder operators, transpose pairing, and commutator -/

/-- Discrete $U_q(\mathfrak{sl}_2)$ coproduct lowering operator $\Delta(E^-) = E^- \otimes K +
K^{-1} \otimes E^-$ acting on functions on doubled weights $(2m_1, 2m_2)$. -/
noncomputable def sl2CoprodLowering (s : ℂ) (n1 n2 : ℕ) (u : ℤ × ℤ → ℂ) (p : ℤ × ℤ) : ℂ :=
  s ^ ((p.2 : ℂ) / 2) * sl2LowerCoeff s n1 p.1 * u (p.1 + 2, p.2) +
    s ^ (-(p.1 : ℂ) / 2) * sl2LowerCoeff s n2 p.2 * u (p.1, p.2 + 2)

/-- Definitional unfolding of `sl2CoprodLowering`. -/
theorem sl2CoprodLowering_def (s : ℂ) (n1 n2 : ℕ) (u : ℤ × ℤ → ℂ) (p : ℤ × ℤ) :
    sl2CoprodLowering s n1 n2 u p =
      s ^ ((p.2 : ℂ) / 2) * sl2LowerCoeff s n1 p.1 * u (p.1 + 2, p.2) +
        s ^ (-(p.1 : ℂ) / 2) * sl2LowerCoeff s n2 p.2 * u (p.1, p.2 + 2) := rfl

/-- Discrete $U_q(\mathfrak{sl}_2)$ coproduct raising operator $\Delta(E^+) = E^+ \otimes K +
K^{-1} \otimes E^+$ acting on functions on doubled weights $(2m_1, 2m_2)$, transpose to
`sl2CoprodLowering`. -/
noncomputable def sl2CoprodRaising (s : ℂ) (n1 n2 : ℕ) (u : ℤ × ℤ → ℂ) (p : ℤ × ℤ) : ℂ :=
  s ^ ((p.2 : ℂ) / 2) * sl2RaiseCoeff s n1 p.1 * u (p.1 - 2, p.2) +
    s ^ (-(p.1 : ℂ) / 2) * sl2RaiseCoeff s n2 p.2 * u (p.1, p.2 - 2)

/-- Definitional unfolding of `sl2CoprodRaising`. -/
theorem sl2CoprodRaising_def (s : ℂ) (n1 n2 : ℕ) (u : ℤ × ℤ → ℂ) (p : ℤ × ℤ) :
    sl2CoprodRaising s n1 n2 u p =
      s ^ ((p.2 : ℂ) / 2) * sl2RaiseCoeff s n1 p.1 * u (p.1 - 2, p.2) +
        s ^ (-(p.1 : ℂ) / 2) * sl2RaiseCoeff s n2 p.2 * u (p.1, p.2 - 2) := rfl

/-- **Transpose / adjointness pairing**: on the finite tensor weight grid
`sl2WeightGrid n1 ×ˢ sl2WeightGrid n2`, $\Delta(E^-)$ and $\Delta(E^+)$ are formal transposes:
$$\sum_{p} (\Delta(E^-) u)(p)\,w(p) = \sum_{p} u(p)\,(\Delta(E^+) w)(p).$$ -/
theorem sl2CoprodLowering_adj_raising (s : ℂ) (n1 n2 : ℕ) (u w : ℤ × ℤ → ℂ) :
    ∑ p ∈ sl2WeightGrid n1 ×ˢ sl2WeightGrid n2, sl2CoprodLowering s n1 n2 u p * w p =
      ∑ p ∈ sl2WeightGrid n1 ×ˢ sl2WeightGrid n2, u p * sl2CoprodRaising s n1 n2 w p := by
  simp only [sl2CoprodLowering, sl2CoprodRaising, add_mul, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_product, Finset.sum_product]
    dsimp only
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hshift := sum_sl2WeightGrid_shift n1
      (fun a ↦ s ^ ((y : ℂ) / 2) * sl2LowerCoeff s n1 a * u (a + 2, y) * w (a, y))
      (by simp)
      (by
        have hbot : sl2LowerCoeff s n1 (-(n1 : ℤ) - 2) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by omega)
        simp [hbot])
    rw [hshift]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have ha_sub : a - 2 + 2 = a := by omega
    rw [ha_sub, ← sl2RaiseCoeff_add_two, ha_sub]
    ring
  · rw [Finset.sum_product, Finset.sum_product]
    dsimp only
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hshift := sum_sl2WeightGrid_shift n2
      (fun b ↦ s ^ (-(x : ℂ) / 2) * sl2LowerCoeff s n2 b * u (x, b + 2) * w (x, b))
      (by simp)
      (by
        have hbot : sl2LowerCoeff s n2 (-(n2 : ℤ) - 2) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by omega)
        simp [hbot])
    rw [hshift]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hb_sub : b - 2 + 2 = b := by omega
    rw [hb_sub, ← sl2RaiseCoeff_add_two, hb_sub]
    ring

/-- **Quantum Lie commutator** $[\Delta(E^+), \Delta(E^-)] = [2H]_s$ on the tensor weight grid. -/
theorem sl2Coprod_commutator {s : ℂ} (n1 n2 : ℕ) (hs : PosQParam s (max n1 n2))
    (u : ℤ × ℤ → ℂ) (twoM1 twoM2 : ℤ)
    (hm1 : twoM1 ∈ sl2WeightGrid n1) (hm2 : twoM2 ∈ sl2WeightGrid n2) :
    sl2CoprodRaising s n1 n2 (sl2CoprodLowering s n1 n2 u) (twoM1, twoM2) -
      sl2CoprodLowering s n1 n2 (sl2CoprodRaising s n1 n2 u) (twoM1, twoM2) =
    qNumber s (twoM1 + twoM2) * u (twoM1, twoM2) := by
  have hs0 : s ≠ 0 := hs.ne_zero
  have hs1 : PosQParam s n1 := hs.mono (le_max_left n1 n2)
  have hs2 : PosQParam s n2 := hs.mono (le_max_right n1 n2)
  dsimp only [sl2CoprodRaising, sl2CoprodLowering]
  have h1_sub : twoM1 - 2 + 2 = twoM1 := by omega
  have h1_add : twoM1 + 2 - 2 = twoM1 := by omega
  have h2_sub : twoM2 - 2 + 2 = twoM2 := by omega
  have h2_add : twoM2 + 2 - 2 = twoM2 := by omega
  have hr1 : sl2RaiseCoeff s n1 (twoM1 + 2) = sl2LowerCoeff s n1 twoM1 :=
    sl2RaiseCoeff_add_two s n1 twoM1
  have hr2 : sl2RaiseCoeff s n2 (twoM2 + 2) = sl2LowerCoeff s n2 twoM2 :=
    sl2RaiseCoeff_add_two s n2 twoM2
  have hl1 : sl2LowerCoeff s n1 (twoM1 - 2) = sl2RaiseCoeff s n1 twoM1 := rfl
  have hl2 : sl2LowerCoeff s n2 (twoM2 - 2) = sl2RaiseCoeff s n2 twoM2 := rfl
  rw [h1_sub, h1_add, h2_sub, h2_add, hr1, hr2, hl1, hl2, mul_add, mul_add, mul_add, mul_add]
  have hcross1 :
      s ^ ((twoM2 : ℂ) / 2) * sl2RaiseCoeff s n1 twoM1 *
          (s ^ (-((twoM1 - 2 : ℤ) : ℂ) / 2) * sl2LowerCoeff s n2 twoM2 *
            u (twoM1 - 2, twoM2 + 2)) =
        s ^ (-(twoM1 : ℂ) / 2) * sl2LowerCoeff s n2 twoM2 *
          (s ^ (((twoM2 + 2 : ℤ) : ℂ) / 2) * sl2RaiseCoeff s n1 twoM1 *
            u (twoM1 - 2, twoM2 + 2)) := by
    have hexp : ((twoM2 : ℂ) / 2) + (-((twoM1 - 2 : ℤ) : ℂ) / 2) =
        (-(twoM1 : ℂ) / 2) + (((twoM2 + 2 : ℤ) : ℂ) / 2) := by push_cast; ring
    calc s ^ ((twoM2 : ℂ) / 2) * sl2RaiseCoeff s n1 twoM1 *
            (s ^ (-((twoM1 - 2 : ℤ) : ℂ) / 2) * sl2LowerCoeff s n2 twoM2 *
              u (twoM1 - 2, twoM2 + 2))
        = (s ^ ((twoM2 : ℂ) / 2) * s ^ (-((twoM1 - 2 : ℤ) : ℂ) / 2)) *
            (sl2RaiseCoeff s n1 twoM1 * sl2LowerCoeff s n2 twoM2 *
              u (twoM1 - 2, twoM2 + 2)) := by ring
      _ = (s ^ (-(twoM1 : ℂ) / 2) * s ^ (((twoM2 + 2 : ℤ) : ℂ) / 2)) *
            (sl2RaiseCoeff s n1 twoM1 * sl2LowerCoeff s n2 twoM2 *
              u (twoM1 - 2, twoM2 + 2)) := by
          rw [← Complex.cpow_add _ _ hs0, ← Complex.cpow_add _ _ hs0, hexp]
      _ = _ := by ring
  have hcross2 :
      s ^ (-(twoM1 : ℂ) / 2) * sl2RaiseCoeff s n2 twoM2 *
          (s ^ (((twoM2 - 2 : ℤ) : ℂ) / 2) * sl2LowerCoeff s n1 twoM1 *
            u (twoM1 + 2, twoM2 - 2)) =
        s ^ ((twoM2 : ℂ) / 2) * sl2LowerCoeff s n1 twoM1 *
          (s ^ (-((twoM1 + 2 : ℤ) : ℂ) / 2) * sl2RaiseCoeff s n2 twoM2 *
            u (twoM1 + 2, twoM2 - 2)) := by
    have hexp : (-(twoM1 : ℂ) / 2) + (((twoM2 - 2 : ℤ) : ℂ) / 2) =
        ((twoM2 : ℂ) / 2) + (-((twoM1 + 2 : ℤ) : ℂ) / 2) := by push_cast; ring
    calc s ^ (-(twoM1 : ℂ) / 2) * sl2RaiseCoeff s n2 twoM2 *
            (s ^ (((twoM2 - 2 : ℤ) : ℂ) / 2) * sl2LowerCoeff s n1 twoM1 *
              u (twoM1 + 2, twoM2 - 2))
        = (s ^ (-(twoM1 : ℂ) / 2) * s ^ (((twoM2 - 2 : ℤ) : ℂ) / 2)) *
            (sl2RaiseCoeff s n2 twoM2 * sl2LowerCoeff s n1 twoM1 *
              u (twoM1 + 2, twoM2 - 2)) := by ring
      _ = (s ^ ((twoM2 : ℂ) / 2) * s ^ (-((twoM1 + 2 : ℤ) : ℂ) / 2)) *
            (sl2RaiseCoeff s n2 twoM2 * sl2LowerCoeff s n1 twoM1 *
              u (twoM1 + 2, twoM2 - 2)) := by
          rw [← Complex.cpow_add _ _ hs0, ← Complex.cpow_add _ _ hs0, hexp]
      _ = _ := by ring
  rw [hcross1, hcross2]
  have hsq_y : s ^ ((twoM2 : ℂ) / 2) * s ^ ((twoM2 : ℂ) / 2) = s ^ twoM2 :=
    cpow_half_sq_of_ne_zero hs0 twoM2
  have hsq_x : s ^ (-(twoM1 : ℂ) / 2) * s ^ (-(twoM1 : ℂ) / 2) = s ^ (-twoM1) := by
    have hneg_c : (-(twoM1 : ℂ) / 2) = (((-twoM1 : ℤ) : ℂ) / 2) := by push_cast; ring
    rw [hneg_c, cpow_half_sq_of_ne_zero hs0 (-twoM1)]
  calc ((s ^ ((twoM2 : ℂ) / 2) * sl2RaiseCoeff s n1 twoM1 *
            (s ^ ((twoM2 : ℂ) / 2) * sl2RaiseCoeff s n1 twoM1 * u (twoM1, twoM2)) +
          s ^ (-(twoM1 : ℂ) / 2) * sl2LowerCoeff s n2 twoM2 *
            (s ^ (((twoM2 + 2 : ℤ) : ℂ) / 2) * sl2RaiseCoeff s n1 twoM1 *
              u (twoM1 - 2, twoM2 + 2))) +
        (s ^ ((twoM2 : ℂ) / 2) * sl2LowerCoeff s n1 twoM1 *
            (s ^ (-((twoM1 + 2 : ℤ) : ℂ) / 2) * sl2RaiseCoeff s n2 twoM2 *
              u (twoM1 + 2, twoM2 - 2)) +
          s ^ (-(twoM1 : ℂ) / 2) * sl2RaiseCoeff s n2 twoM2 *
            (s ^ (-(twoM1 : ℂ) / 2) * sl2RaiseCoeff s n2 twoM2 * u (twoM1, twoM2)))) -
      ((s ^ ((twoM2 : ℂ) / 2) * sl2LowerCoeff s n1 twoM1 *
            (s ^ ((twoM2 : ℂ) / 2) * sl2LowerCoeff s n1 twoM1 * u (twoM1, twoM2)) +
          s ^ ((twoM2 : ℂ) / 2) * sl2LowerCoeff s n1 twoM1 *
            (s ^ (-((twoM1 + 2 : ℤ) : ℂ) / 2) * sl2RaiseCoeff s n2 twoM2 *
              u (twoM1 + 2, twoM2 - 2))) +
        (s ^ (-(twoM1 : ℂ) / 2) * sl2LowerCoeff s n2 twoM2 *
            (s ^ (((twoM2 + 2 : ℤ) : ℂ) / 2) * sl2RaiseCoeff s n1 twoM1 *
              u (twoM1 - 2, twoM2 + 2)) +
          s ^ (-(twoM1 : ℂ) / 2) * sl2LowerCoeff s n2 twoM2 *
            (s ^ (-(twoM1 : ℂ) / 2) * sl2LowerCoeff s n2 twoM2 * u (twoM1, twoM2))))
      = ((s ^ ((twoM2 : ℂ) / 2) * s ^ ((twoM2 : ℂ) / 2)) *
            (sl2RaiseCoeff s n1 twoM1 * sl2RaiseCoeff s n1 twoM1 -
              sl2LowerCoeff s n1 twoM1 * sl2LowerCoeff s n1 twoM1) +
          (s ^ (-(twoM1 : ℂ) / 2) * s ^ (-(twoM1 : ℂ) / 2)) *
            (sl2RaiseCoeff s n2 twoM2 * sl2RaiseCoeff s n2 twoM2 -
              sl2LowerCoeff s n2 twoM2 * sl2LowerCoeff s n2 twoM2)) * u (twoM1, twoM2) := by
        ring
    _ = (s ^ twoM2 * qNumber s twoM1 + s ^ (-twoM1) * qNumber s twoM2) *
          u (twoM1, twoM2) := by
        rw [hsq_y, hsq_x, sl2RaiseCoeff_sq_sub_sl2LowerCoeff_sq n1 hs1 twoM1 hm1,
          sl2RaiseCoeff_sq_sub_sl2LowerCoeff_sq n2 hs2 twoM2 hm2]
    _ = qNumber s (twoM1 + twoM2) * u (twoM1, twoM2) := by
        rw [qNumber_coprod_cartan hs0 twoM1 twoM2]


end Papers.arxiv_2304_01738
