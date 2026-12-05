module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. R. Heath-Brown, "Bounds for the quartic
   Weyl sum", arXiv:2312.14531, https://arxiv.org/abs/2312.14531, DOI:
   https://doi.org/10.1016/j.jnt.2024.01.015. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14531.AProcess
public import PaperLib.NumberTheory.ExponentialSum.CubicCompleteSum

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The van der Corput $B$-Process and General Factored Quartic Weyl Sum Bound

This module formalizes Section 3 and Theorem 2 of D. R. Heath-Brown, *Bounds for the Quartic
Weyl Sum* (`arXiv:2312.14531`, Journal of Number Theory, 2024), built under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_14531.reduction_B2`: reduction of the cubic interval sum
  $\Sigma(q_2; 8 a h, 8 a h^3 q_1^2; I)$ modulo $d = \gcd(q_2, 8 h)$ to a primitive modulus
  $r = q_2 / d$ with $\gcd(r, |u|) = 1$.
- `Papers.arxiv_2312_14531.completion_identity`: Fourier completion identity expressing
  $\Sigma(r; u, v; I)$ in terms of complete cubic sums $S(r; u, v + m)$ over $-r/2 < m \le r/2$.
- `Papers.arxiv_2312_14531.lemma2`: Lemma 2, the $B$-process bound
  $|\Sigma(r; u, v; I)| \ll_\varepsilon (r^{1/2} + N r^{-1/3}) r^\varepsilon$ for order-connected
  $I \subseteq (0, N]$.
- `Papers.arxiv_2312_14531.theorem2`: Theorem 2, the general factored
  quartic Weyl sum estimate combining the $A$-process (`lemma1_explicit`) and $B$-process
  (`lemma2`).

## Source correspondence

- `main.tex`:
  - Section 3, `\eqref{B2}` (lines 200–206): `reduction_B2`.
  - Section 3, completion identity (lines 216–220): `completion_identity`.
  - Section 3, Lemma 2 (`\label{L2}`, lines 209–258): `lemma2`.
  - Section 1 & Section 3, Theorem 2 (`\label{genthm}`, lines 109–116, 260–280): `theorem2`.

## Formalization Notes

- Section 3 (`main.tex`, lines 200–206) carries over the misprinted
  factor $4$ from Section 2 (`\Sigma(q_2; 4 a h, 4 a h^3 q_1^2; I)` and $d = (q_2, 4 h)$). The
  repaired reduction `reduction_B2` uses the exact factor $8$ from `diff_pow_four_eq` and
  `lemma1_explicit`.
-/

public section

namespace Papers.arxiv_2312_14531

/-! ### Equation (B2) reduction and Fourier completion identity -/

/-- Exact reduction of the cubic interval sum and its maximum over order-connected sub-intervals
from modulus $q_2$ with coefficients $8 a h$ and $8 a h^3 q_1^2$ to $r = q_2 / \gcd(q_2, 8 h)$
with $\gcd(r, |u|) = 1$. -/
theorem reduction_B2 {a : ℤ} {q₁ q₂ h : ℕ} (hq₂ : 1 ≤ q₂) (hh : 1 ≤ h)
    (hcop : Nat.Coprime a.natAbs (q₁ * q₂)) :
    let d := Nat.gcd q₂ (8 * h)
    let r := q₂ / d
    let u := (8 * a * (h : ℤ)) / (d : ℤ)
    let v := (8 * a * (h : ℤ) ^ 3 * (q₁ : ℤ) ^ 2) / (d : ℤ)
    1 ≤ r ∧ d * r = q₂ ∧ Nat.Coprime r u.natAbs ∧
      (∀ I : Set ℝ,
        cubicIntervalSum q₂ (8 * a * (h : ℤ))
            (8 * a * (h : ℤ) ^ 3 * (q₁ : ℤ) ^ 2) I =
          cubicIntervalSum r u v I) ∧
      (∀ N : ℝ,
        maxCubicIntervalSum q₂ (8 * a * (h : ℤ))
            (8 * a * (h : ℤ) ^ 3 * (q₁ : ℤ) ^ 2) N =
          maxCubicIntervalSum r u v N) := by
  intro d r u v
  have hh_pos : 0 < 8 * h := by omega
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right q₂ hh_pos
  have hd_ne : d ≠ 0 := hd_pos.ne'
  have hdr : d * r = q₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left q₂ (8 * h))
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 ↦ by
    rw [hr0, mul_zero] at hdr
    omega
  set k : ℕ := (8 * h) / d
  have hdk : d * k = 8 * h := Nat.mul_div_cancel' (Nat.gcd_dvd_right q₂ (8 * h))
  have h8h : (8 : ℤ) * (h : ℤ) = (d : ℤ) * (k : ℤ) := by exact_mod_cast hdk.symm
  have hdZ : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd_ne
  have hu_mul : 8 * a * (h : ℤ) = (d : ℤ) * (a * (k : ℤ)) := by
    linear_combination a * h8h
  have hu_eq : u = a * (k : ℤ) := by
    dsimp only [u]
    rw [hu_mul, Int.mul_ediv_cancel_left _ hdZ]
  have hdu : (d : ℤ) * u = 8 * a * (h : ℤ) := by rw [hu_eq, ← hu_mul]
  have hv_mul :
      8 * a * (h : ℤ) ^ 3 * (q₁ : ℤ) ^ 2 =
        (d : ℤ) * ((k : ℤ) * a * (h : ℤ) ^ 2 * (q₁ : ℤ) ^ 2) := by
    linear_combination a * (h : ℤ) ^ 2 * (q₁ : ℤ) ^ 2 * h8h
  have hv_eq : v = (k : ℤ) * a * (h : ℤ) ^ 2 * (q₁ : ℤ) ^ 2 := by
    dsimp only [v]
    rw [hv_mul, Int.mul_ediv_cancel_left _ hdZ]
  have hdv : (d : ℤ) * v = 8 * a * (h : ℤ) ^ 3 * (q₁ : ℤ) ^ 2 := by
    rw [hv_eq, ← hv_mul]
  have hcop_ra : Nat.Coprime r a.natAbs :=
    (hcop.coprime_dvd_right ⟨q₁ * d, by rw [← hdr]; ring⟩).symm
  have hcop_rk : Nat.Coprime r k := by
    simpa only [r, k, d] using Nat.coprime_div_gcd_div_gcd hd_pos
  have hu_abs : u.natAbs = a.natAbs * k := by
    rw [hu_eq, Int.natAbs_mul, Int.natAbs_natCast]
  have hcop_ru : Nat.Coprime r u.natAbs := hu_abs ▸ hcop_ra.mul_right hcop_rk
  refine ⟨hr_pos, hdr, hcop_ru, ?_, ?_⟩
  · intro I
    rw [← hdr, ← hdu, ← hdv]
    exact cubicIntervalSum_mul_left hd_ne r u v I
  · intro N
    rw [← hdr, ← hdu, ← hdv]
    exact maxCubicIntervalSum_mul_left hd_ne r u v N

private lemma two_mul_natAbs_le_of_mem_Ioc_half {r : ℕ} {m : ℤ}
    (hm : m ∈ Finset.Ioc (-((r : ℤ)) / 2) ((r : ℤ) / 2)) :
    2 * m.natAbs ≤ r := by
  rw [Finset.mem_Ioc] at hm
  omega

private lemma sum_Ioc_add_nat_stdExp (A : ℤ) (r : ℕ) (β : ℝ) :
    ∑ m ∈ Finset.Ioc A (A + r), CircleMethod.stdExp (m * β) =
      CircleMethod.stdExp ((A + 1 : ℤ) * β) *
        ∑ j ∈ Finset.range r, CircleMethod.stdExp β ^ j := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hins : Finset.Ioc A (A + ↑(r + 1)) = insert (A + ↑r + 1) (Finset.Ioc A (A + ↑r)) := by
      ext m
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnotmem : A + (r : ℤ) + 1 ∉ Finset.Ioc A (A + ↑r) := by
      simp only [Finset.mem_Ioc]
      omega
    rw [hins, Finset.sum_insert hnotmem, ih, Finset.sum_range_succ, mul_add, add_comm]
    congr 1
    rw [show ((A + (r : ℤ) + 1 : ℤ) : ℝ) * β = ((A + 1 : ℤ) : ℝ) * β + (r : ℝ) * β by
        push_cast
        ring,
      CircleMethod.stdExp_add, CircleMethod.stdExp_nat_mul]

private lemma sum_Ioc_half_stdExp_eq_ite {r : ℕ} (hr : 1 ≤ r) (k : ℤ) :
    ∑ m ∈ Finset.Ioc (-((r : ℤ)) / 2) ((r : ℤ) / 2),
        CircleMethod.stdExp (((m * k : ℤ) : ℝ) / r) =
      if (r : ℤ) ∣ k then (r : ℂ) else 0 := by
  have htop : (r : ℤ) / 2 = -((r : ℤ)) / 2 + (r : ℤ) := by omega
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrew : ∀ m : ℤ,
      CircleMethod.stdExp (((m * k : ℤ) : ℝ) / r) =
        CircleMethod.stdExp ((m : ℝ) * ((k : ℝ) / r)) := fun m ↦ by
    congr 1
    push_cast
    ring
  simp_rw [hrew, htop]
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have hterm : ∀ m ∈ Finset.Ioc (-((r : ℤ)) / 2) (-((r : ℤ)) / 2 + (r : ℤ)),
        CircleMethod.stdExp ((m : ℝ) * (((r : ℤ) * q : ℤ) : ℝ) / r) = 1 := fun m _ ↦ by
      have harg : (m : ℝ) * (((r : ℤ) * q : ℤ) : ℝ) / r = ((m * q : ℤ) : ℝ) := by
        push_cast
        field_simp [hr_ne]
      rw [harg, CircleMethod.stdExp_intCast]
    have hterm' : ∀ m ∈ Finset.Ioc (-((r : ℤ)) / 2) (-((r : ℤ)) / 2 + (r : ℤ)),
        CircleMethod.stdExp ((m : ℝ) * ((((r : ℤ) * q : ℤ) : ℝ) / r)) = 1 := fun m hm ↦ by
      rw [← mul_div_assoc]
      exact hterm m hm
    rw [Finset.sum_congr rfl hterm', Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Ioc,
      add_sub_cancel_left, Int.toNat_natCast]
  · set β : ℝ := (k : ℝ) / r
    have hne1 : CircleMethod.stdExp β ≠ 1 := by
      intro heq
      have h4 := CircleMethod.four_mul_distInt_le_norm_stdExp_sub_one β
      rw [heq, sub_self, norm_zero] at h4
      have hdist0 : Real.distInt β = 0 := le_antisymm (by linarith) (Real.distInt_nonneg β)
      obtain ⟨q, hq⟩ := Real.distInt_eq_zero_iff.mp hdist0
      apply hdvd
      refine ⟨q, ?_⟩
      have hkr : (k : ℝ) = ((r : ℤ) * q : ℤ) := by
        dsimp only [β] at hq
        push_cast
        exact (div_eq_iff hr_ne).mp hq |>.trans (mul_comm _ _)
      exact_mod_cast hkr
    rw [sum_Ioc_add_nat_stdExp (-((r : ℤ)) / 2) r β, geom_sum_eq hne1,
      ← CircleMethod.stdExp_nat_mul]
    have hrβ : (r : ℝ) * β = (k : ℝ) := mul_div_cancel₀ _ hr_ne
    rw [hrβ, CircleMethod.stdExp_intCast, sub_self, zero_div, mul_zero]

private lemma unique_Icc_modEq {r : ℕ} (hr : 1 ≤ r) (n : ℤ) :
    ∃! s ∈ Finset.Icc 1 r, (r : ℤ) ∣ ((s : ℤ) - n) := by
  have hrZ_pos : (0 : ℤ) < r := by exact_mod_cast hr
  let s₀ : ℕ := ((n - 1) % (r : ℤ) + 1).toNat
  have hs₀_int : (s₀ : ℤ) = (n - 1) % (r : ℤ) + 1 := by
    have hnn : 0 ≤ (n - 1) % (r : ℤ) := Int.emod_nonneg _ hrZ_pos.ne'
    exact Int.toNat_of_nonneg (by omega)
  have hs₀_mem : s₀ ∈ Finset.Icc 1 r := by
    rw [Finset.mem_Icc]
    have h1 := Int.emod_nonneg (n - 1) hrZ_pos.ne'
    have h2 := Int.emod_lt_of_pos (n - 1) hrZ_pos
    omega
  have hs₀_dvd : (r : ℤ) ∣ ((s₀ : ℤ) - n) := by
    refine ⟨-((n - 1) / (r : ℤ)), ?_⟩
    have hdiv := Int.mul_ediv_add_emod (n - 1) (r : ℤ)
    rw [hs₀_int, mul_neg]
    linarith
  refine ⟨s₀, ⟨hs₀_mem, hs₀_dvd⟩, fun s ⟨hs_mem, hs_dvd⟩ ↦ ?_⟩
  rw [Finset.mem_Icc] at hs_mem hs₀_mem
  have hdiff : (r : ℤ) ∣ ((s : ℤ) - (s₀ : ℤ)) := by
    have hsub := Int.dvd_sub hs_dvd hs₀_dvd
    simpa [sub_sub_sub_cancel_right] using hsub
  obtain ⟨t, ht⟩ := hdiff
  have ht0 : t = 0 := by nlinarith
  rw [ht0, mul_zero] at ht
  omega

/-- Fourier completion identity expressing `cubicIntervalSum r u v I` for $I \subseteq (0, N]$
with $r \ge 1$ in terms of complete cubic sums over $-r/2 < m \le r/2$. -/
theorem completion_identity {r : ℕ} (hr : 1 ≤ r) (u v : ℤ) {N : ℝ}
    {I : Set ℝ} (hI : I ⊆ Set.Ioc 0 N) :
    cubicIntervalSum r u v I =
      (r : ℂ)⁻¹ *
        ∑ m ∈ Finset.Ioc (-((r : ℤ)) / 2) ((r : ℤ) / 2),
          (∑ n ∈ @Finset.filter ℤ (fun n : ℤ ↦ (n : ℝ) ∈ I)
              (fun n : ℤ ↦ Classical.propDecidable ((n : ℝ) ∈ I))
              (Finset.Ioc (0 : ℤ) ⌊N⌋₊),
            CircleMethod.stdExp (-((m * n : ℤ) : ℝ) / r)) *
          ExponentialSum.cubicCompleteSum r u (v + m) := by
  classical
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrC_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let S_m : Finset ℤ := Finset.Ioc (-((r : ℤ)) / 2) ((r : ℤ) / 2)
  let S_n : Finset ℤ :=
    @Finset.filter ℤ (fun n : ℤ ↦ (n : ℝ) ∈ I)
      (fun n : ℤ ↦ Classical.propDecidable ((n : ℝ) ∈ I))
      (Finset.Ioc (0 : ℤ) (⌊N⌋₊ : ℤ))
  have hinner_eq :
      ∑ m ∈ S_m,
          (∑ n ∈ S_n, CircleMethod.stdExp (-((m * n : ℤ) : ℝ) / r)) *
            ExponentialSum.cubicCompleteSum r u (v + m) =
        ∑ n ∈ S_n,
          ∑ s ∈ Finset.Icc 1 r,
            CircleMethod.stdExp (((u * (s : ℤ) ^ 3 + v * (s : ℤ) : ℤ) : ℝ) / r) *
              ∑ m ∈ S_m, CircleMethod.stdExp (((m * ((s : ℤ) - n) : ℤ) : ℝ) / r) := by
    have hsplit : ∀ m ∈ S_m,
        (∑ n ∈ S_n, CircleMethod.stdExp (-((m * n : ℤ) : ℝ) / r)) *
          ExponentialSum.cubicCompleteSum r u (v + m) =
        ∑ n ∈ S_n, ∑ s ∈ Finset.Icc 1 r,
          CircleMethod.stdExp (((u * (s : ℤ) ^ 3 + v * (s : ℤ) : ℤ) : ℝ) / r) *
            CircleMethod.stdExp (((m * ((s : ℤ) - n) : ℤ) : ℝ) / r) := by
      intro m _
      rw [ExponentialSum.cubicCompleteSum_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← CircleMethod.stdExp_add, ← CircleMethod.stdExp_add]
      congr 1
      push_cast
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.mul_sum]
  have hrhs_eval :
      (∑ n ∈ S_n,
        ∑ s ∈ Finset.Icc 1 r,
          CircleMethod.stdExp (((u * (s : ℤ) ^ 3 + v * (s : ℤ) : ℤ) : ℝ) / r) *
            ∑ m ∈ S_m, CircleMethod.stdExp (((m * ((s : ℤ) - n) : ℤ) : ℝ) / r)) =
      (r : ℂ) * ∑ n ∈ S_n, CircleMethod.stdExp (((u * n ^ 3 + v * n : ℤ) : ℝ) / r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    obtain ⟨s₀, ⟨hs₀_mem, hs₀_dvd⟩, hs₀_uniq⟩ := unique_Icc_modEq hr n
    have hterm_zero : ∀ s ∈ Finset.Icc 1 r, s ≠ s₀ →
        CircleMethod.stdExp (((u * (s : ℤ) ^ 3 + v * (s : ℤ) : ℤ) : ℝ) / r) *
          ∑ m ∈ S_m, CircleMethod.stdExp (((m * ((s : ℤ) - n) : ℤ) : ℝ) / r) = 0 := by
      intro s hs hne
      rw [sum_Ioc_half_stdExp_eq_ite hr]
      have hndvd : ¬ (r : ℤ) ∣ ((s : ℤ) - n) := fun hd ↦ hne (hs₀_uniq s ⟨hs, hd⟩)
      rw [ite_eq_right (fun h ↦ absurd h hndvd), mul_zero]
    rw [Finset.sum_eq_single s₀ hterm_zero (fun h ↦ False.elim (h hs₀_mem)),
      sum_Ioc_half_stdExp_eq_ite hr]
    simp only [hs₀_dvd, ↓reduceIte, mul_comm]
    congr 1
    obtain ⟨q, hq⟩ := hs₀_dvd
    have hs₀_eq : (s₀ : ℤ) = n + (r : ℤ) * q := by linarith
    have hpoly : u * (s₀ : ℤ) ^ 3 + v * (s₀ : ℤ) =
        (u * n ^ 3 + v * n) +
          (r : ℤ) * (u * q * (3 * n ^ 2 + 3 * n * (r : ℤ) * q + (r : ℤ) ^ 2 * q ^ 2) +
            v * q) := by
      rw [hs₀_eq]
      ring
    set K : ℤ := u * q * (3 * n ^ 2 + 3 * n * (r : ℤ) * q + (r : ℤ) ^ 2 * q ^ 2) + v * q
    have harg : (((u * (s₀ : ℤ) ^ 3 + v * (s₀ : ℤ) : ℤ) : ℝ) / r) =
        (((u * n ^ 3 + v * n : ℤ) : ℝ) / r) + (K : ℝ) := by
      have hpolyR := congrArg (Int.cast (R := ℝ)) hpoly
      push_cast at hpolyR ⊢
      rw [hpolyR, add_div, mul_div_cancel_left₀ _ hr_ne]
    rw [harg, CircleMethod.stdExp_add_intCast]
  have hlhs : cubicIntervalSum r u v I =
      ∑ n ∈ S_n, CircleMethod.stdExp (((u * n ^ 3 + v * n : ℤ) : ℝ) / r) := by
    simpa only [S_n] using
      @cubicIntervalSum_eq_sum_filter_Ioc r u v N I
        (fun n : ℤ ↦ Classical.propDecidable ((n : ℝ) ∈ I)) hI
  rw [hlhs]
  change _ = (r : ℂ)⁻¹ *
    ∑ m ∈ S_m,
      (∑ n ∈ S_n, CircleMethod.stdExp (-((m * n : ℤ) : ℝ) / r)) *
        ExponentialSum.cubicCompleteSum r u (v + m)
  rw [hinner_eq, hrhs_eval, ← mul_assoc, inv_mul_cancel₀ hrC_ne, one_mul]

/-! ### Van der Corput $B$-process (Lemma 2) -/

private lemma distInt_eq_abs_of_abs_le_half {β : ℝ} (hβ : |β| ≤ 1 / 2) :
    Real.distInt β = |β| := by
  refine le_antisymm ?_ ?_
  · simpa using Real.distInt_le_abs_sub_int β 0
  · obtain ⟨k, hk⟩ := Real.exists_int_distInt_eq β
    rw [hk]
    have habs := abs_le.mp hβ
    rcases lt_trichotomy k 0 with hk_lt | rfl | hk_gt
    · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_lt
      have hpos : 0 ≤ β - (k : ℝ) := by linarith
      rw [abs_of_nonneg hpos]
      linarith [abs_le.mp hβ]
    · simp
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_gt
      have hneg : β - (k : ℝ) ≤ 0 := by linarith
      rw [abs_of_nonpos hneg]
      linarith [abs_le.mp hβ]

private lemma norm_sum_filter_Ioc_stdExp_le {r : ℕ} (hr : 1 ≤ r) {N : ℝ} (hN : 0 ≤ N)
    {I : Set ℝ} (hconn : I.OrdConnected) {m : ℤ}
    (hm : m ∈ Finset.Ioc (-((r : ℤ)) / 2) ((r : ℤ) / 2)) :
    ‖∑ n ∈ @Finset.filter ℤ (fun n : ℤ ↦ (n : ℝ) ∈ I)
          (fun n : ℤ ↦ Classical.propDecidable ((n : ℝ) ∈ I))
          (Finset.Ioc (0 : ℤ) (⌊N⌋₊ : ℤ)),
        CircleMethod.stdExp (-((m * n : ℤ) : ℝ) / r)‖ ≤
      if m = 0 then N else min N ((r : ℝ) / m.natAbs) := by
  obtain ⟨a, b, ha, hab, hb, hfilter⟩ :=
    @filter_Ioc_eq_Ioc_of_ordConnected N I
      (fun n : ℤ ↦ Classical.propDecidable ((n : ℝ) ∈ I)) hconn
  have hsum_eq :
      (∑ n ∈ @Finset.filter ℤ (fun n : ℤ ↦ (n : ℝ) ∈ I)
            (fun n : ℤ ↦ Classical.propDecidable ((n : ℝ) ∈ I))
            (Finset.Ioc (0 : ℤ) (⌊N⌋₊ : ℤ)),
          CircleMethod.stdExp (-((m * n : ℤ) : ℝ) / r)) =
        ∑ n ∈ Finset.Ioc a b, CircleMethod.stdExp ((n : ℝ) * (-((m : ℝ) / r))) := by
    rw [hfilter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    congr 1
    push_cast
    ring
  rw [hsum_eq]
  have hba_le : ((b - a : ℤ) : ℝ) ≤ N := by
    have h1 : (b - a : ℤ) ≤ ⌊N⌋₊ := by omega
    exact (by exact_mod_cast h1 : ((b - a : ℤ) : ℝ) ≤ (⌊N⌋₊ : ℝ)).trans (Nat.floor_le hN)
  have hcap := (CircleMethod.norm_sum_Ioc_stdExp_le_expSumCap hab (-((m : ℝ) / r))).trans
    ((Real.expSumCap_mono_left hba_le _).trans_eq (Real.expSumCap_neg_right N ((m : ℝ) / r)))
  by_cases hm0 : m = 0
  · subst hm0
    simp only [Int.cast_zero, zero_div, Real.expSumCap_of_distInt_eq_zero Real.distInt_zero,
      ↓reduceIte] at hcap ⊢
    exact hcap
  · rw [ite_eq_right (fun h ↦ absurd h hm0)]
    have h2m : 2 * m.natAbs ≤ r := two_mul_natAbs_le_of_mem_Ioc_half hm
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have hm_pos : (0 : ℝ) < m.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hm0)
    have habs_m : |(m : ℝ)| = (m.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hhalf : |(m : ℝ) / r| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hr_pos, habs_m, div_le_iff₀ hr_pos]
      have h2mR : 2 * (m.natAbs : ℝ) ≤ r := by exact_mod_cast h2m
      linarith
    have hdist : Real.distInt ((m : ℝ) / r) = (m.natAbs : ℝ) / r := by
      rw [distInt_eq_abs_of_abs_le_half hhalf, abs_div, abs_of_pos hr_pos, habs_m]
    have hdist_pos : 0 < Real.distInt ((m : ℝ) / r) := by
      rw [hdist]
      exact div_pos hm_pos hr_pos
    rw [Real.expSumCap_of_distInt_pos hdist_pos, hdist, inv_div] at hcap
    exact hcap

private lemma norm_cubicCompleteSum_le_min {r : ℕ} (hr : 1 ≤ r) {u : ℤ}
    (hu : Nat.Coprime r u.natAbs) (w : ℤ) {δ : ℝ} (hδ : 0 < δ) :
    ‖ExponentialSum.cubicCompleteSum r u w‖ ≤
      Nat.divisorRpowBoundConst (δ / 3) ^ 3 * (r : ℝ) ^ ((1 / 2 : ℝ) + δ) *
        min ((r : ℝ) ^ (1 / 6 : ℝ)) (Nat.gcd r w.natAbs : ℝ) := by
  have hK_nonneg : 0 ≤ Nat.divisorRpowBoundConst (δ / 3) ^ 3 * (r : ℝ) ^ ((1 / 2 : ℝ) + δ) := by
    have := Nat.divisorRpowBoundConst_pos (by linarith : 0 < δ / 3)
    positivity
  rw [mul_min_of_nonneg _ _ hK_nonneg]
  refine le_min ?_ ?_
  · have h40 := ExponentialSum.norm_cubicCompleteSum_hua1940_le hr hu w hδ
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have hpow : (r : ℝ) ^ ((2 / 3 : ℝ) + δ) =
        (r : ℝ) ^ ((1 / 2 : ℝ) + δ) * (r : ℝ) ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hr_pos]
      congr 1
      ring
    rw [mul_assoc, ← hpow]
    exact h40
  · exact ExponentialSum.norm_cubicCompleteSum_hua1957_le hr hu w hδ

private lemma card_filter_Ioc_dvd_le {d : ℕ} (hd : 1 ≤ d) (M₀ : ℤ) (M : ℕ) :
    (((Finset.Ioc M₀ (M₀ + M)).filter (fun t : ℤ ↦ (d : ℤ) ∣ t)).card : ℝ) ≤
      (M : ℝ) / d + 1 := by
  let a : ℤ := M₀ / (d : ℤ)
  let b : ℤ := (M₀ + M) / (d : ℤ)
  have hdZ_pos : (0 : ℤ) < d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hcard_le :
      ((Finset.Ioc M₀ (M₀ + M)).filter (fun t : ℤ ↦ (d : ℤ) ∣ t)).card ≤
        (Finset.Ioc a b).card := by
    refine Finset.card_le_card_of_injOn (· / (d : ℤ)) ?_ ?_
    · intro t ht
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at ht
      rcases ht with ⟨⟨ht_lo, ht_hi⟩, ⟨k, rfl⟩⟩
      rw [Finset.mem_coe, Finset.mem_Ioc]
      dsimp only
      rw [Int.mul_ediv_cancel_left k hdZ_pos.ne']
      refine ⟨?_, Int.le_ediv_of_mul_le hdZ_pos (by linarith)⟩
      by_contra! hka
      have h1 : (d : ℤ) * k ≤ (d : ℤ) * a := Int.mul_le_mul_of_nonneg_left hka hdZ_pos.le
      have h2 : (d : ℤ) * a ≤ M₀ := Int.mul_ediv_self_le hdZ_pos.ne'
      omega
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at ht₁ ht₂
      dsimp only at heq
      rw [← Int.mul_ediv_cancel' ht₁.2, ← Int.mul_ediv_cancel' ht₂.2, heq]
  have hcard_R :
      (((Finset.Ioc M₀ (M₀ + M)).filter (fun t : ℤ ↦ (d : ℤ) ∣ t)).card : ℝ) ≤
        ((Finset.Ioc a b).card : ℝ) := by exact_mod_cast hcard_le
  have hIoc_R : ((Finset.Ioc a b).card : ℝ) ≤ max ((b - a : ℤ) : ℝ) 0 := by
    rw [Int.card_Ioc]
    rcases le_total a b with hab | hba
    · have hnn : 0 ≤ b - a := sub_nonneg.mpr hab
      have hcast : ((b - a).toNat : ℝ) = ((b - a : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      rw [hcast]
      exact le_max_left _ _
    · have hnp : b - a ≤ 0 := sub_nonpos.mpr hba
      rw [Int.toNat_of_nonpos hnp, Nat.cast_zero]
      exact le_max_right _ _
  have hdiff_le : ((b - a : ℤ) : ℝ) ≤ (M : ℝ) / d + 1 := by
    have hmul_b : (d : ℤ) * b ≤ M₀ + M := @Int.mul_ediv_self_le (M₀ + M) (d : ℤ) hdZ_pos.ne'
    have hmul_a : M₀ < (d : ℤ) * a + d := by
      have hdiv : (d : ℤ) * a + M₀ % (d : ℤ) = M₀ := Int.mul_ediv_add_emod M₀ (d : ℤ)
      have hmod := Int.emod_lt_of_pos M₀ hdZ_pos
      omega
    have hmul_diff : ((b - a : ℤ) : ℝ) * (d : ℝ) ≤ (M : ℝ) + d := by
      have hZ : (b - a) * (d : ℤ) ≤ (M : ℤ) + d := by nlinarith
      exact_mod_cast hZ
    rw [← le_div_iff₀ hd_pos] at hmul_diff
    calc ((b - a : ℤ) : ℝ) ≤ ((M : ℝ) + d) / d := hmul_diff
      _ = (M : ℝ) / d + 1 := by rw [add_div, div_self hd_pos.ne']
  have hnonneg : (0 : ℝ) ≤ (M : ℝ) / d + 1 := by positivity
  exact hcard_R.trans (hIoc_R.trans (max_le hdiff_le hnonneg))

private lemma sum_Ioc_min_rpow_gcd_le {r : ℕ} (hr : 1 ≤ r) (M₀ : ℤ) (M : ℕ) :
    ∑ t ∈ Finset.Ioc M₀ (M₀ + M),
        min ((r : ℝ) ^ (1 / 6 : ℝ)) (Nat.gcd r t.natAbs : ℝ) ≤
      (r.divisors.card : ℝ) * ((M : ℝ) + (r : ℝ) ^ (1 / 6 : ℝ)) := by
  have hr_ne : r ≠ 0 := by omega
  have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) ^ (1 / 6 : ℝ) := by positivity
  have hpt : ∀ t : ℤ,
      min ((r : ℝ) ^ (1 / 6 : ℝ)) (Nat.gcd r t.natAbs : ℝ) ≤
        ∑ d ∈ r.divisors,
          if (d : ℤ) ∣ t then min ((r : ℝ) ^ (1 / 6 : ℝ)) (d : ℝ) else 0 := by
    intro t
    set g : ℕ := Nat.gcd r t.natAbs
    have hg_mem : g ∈ r.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hr_ne⟩
    have hg_dvd : (g : ℤ) ∣ t := Int.natCast_dvd.mpr (Nat.gcd_dvd_right r t.natAbs)
    have hterm :
        (if (g : ℤ) ∣ t then min ((r : ℝ) ^ (1 / 6 : ℝ)) (g : ℝ) else 0) =
          min ((r : ℝ) ^ (1 / 6 : ℝ)) (g : ℝ) := by
      simp only [hg_dvd, ↓reduceIte]
    rw [← hterm]
    refine Finset.single_le_sum
      (f := fun d : ℕ ↦ if (d : ℤ) ∣ t then min ((r : ℝ) ^ (1 / 6 : ℝ)) (d : ℝ) else 0)
      (fun d _ ↦ ?_) hg_mem
    split_ifs
    · exact le_min hr_nonneg (Nat.cast_nonneg d)
    · exact le_rfl
  calc ∑ t ∈ Finset.Ioc M₀ (M₀ + M),
          min ((r : ℝ) ^ (1 / 6 : ℝ)) (Nat.gcd r t.natAbs : ℝ)
      ≤ ∑ t ∈ Finset.Ioc M₀ (M₀ + M), ∑ d ∈ r.divisors,
          if (d : ℤ) ∣ t then min ((r : ℝ) ^ (1 / 6 : ℝ)) (d : ℝ) else 0 :=
        Finset.sum_le_sum fun t _ ↦ hpt t
    _ = ∑ d ∈ r.divisors, ∑ t ∈ Finset.Ioc M₀ (M₀ + M),
          if (d : ℤ) ∣ t then min ((r : ℝ) ^ (1 / 6 : ℝ)) (d : ℝ) else 0 :=
        Finset.sum_comm
    _ = ∑ d ∈ r.divisors,
          (((Finset.Ioc M₀ (M₀ + M)).filter (fun t : ℤ ↦ (d : ℤ) ∣ t)).card : ℝ) *
            min ((r : ℝ) ^ (1 / 6 : ℝ)) (d : ℝ) := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ _d ∈ r.divisors, ((M : ℝ) + (r : ℝ) ^ (1 / 6 : ℝ)) := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
        have hd_cast_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
        have hmin_nn : 0 ≤ min ((r : ℝ) ^ (1 / 6 : ℝ)) (d : ℝ) :=
          le_min hr_nonneg hd_cast_pos.le
        have hcard := card_filter_Ioc_dvd_le hd_pos M₀ M
        calc (((Finset.Ioc M₀ (M₀ + M)).filter (fun t : ℤ ↦ (d : ℤ) ∣ t)).card : ℝ) *
                min ((r : ℝ) ^ (1 / 6 : ℝ)) (d : ℝ)
            ≤ ((M : ℝ) / d + 1) * min ((r : ℝ) ^ (1 / 6 : ℝ)) (d : ℝ) :=
              mul_le_mul_of_nonneg_right hcard hmin_nn
          _ = ((M : ℝ) / d) * min ((r : ℝ) ^ (1 / 6 : ℝ)) (d : ℝ) +
                min ((r : ℝ) ^ (1 / 6 : ℝ)) (d : ℝ) := by ring
          _ ≤ ((M : ℝ) / d) * (d : ℝ) + (r : ℝ) ^ (1 / 6 : ℝ) :=
              add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
                (min_le_left _ _)
          _ = (M : ℝ) + (r : ℝ) ^ (1 / 6 : ℝ) := by
              rw [div_mul_cancel₀ _ hd_cast_pos.ne']
    _ = (r.divisors.card : ℝ) * ((M : ℝ) + (r : ℝ) ^ (1 / 6 : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]

private lemma sum_range_natAbs_min_rpow_gcd_le {r : ℕ} (hr : 1 ≤ r) (v : ℤ)
    {A L : ℕ} (hA : 1 ≤ A) {T : Finset ℤ}
    (hT : ∀ m ∈ T, A ≤ m.natAbs ∧ m.natAbs < A + L) :
    ∑ m ∈ T, min ((r : ℝ) ^ (1 / 6 : ℝ)) (Nat.gcd r (v + m).natAbs : ℝ) ≤
      2 * (r.divisors.card : ℝ) * ((L : ℝ) + (r : ℝ) ^ (1 / 6 : ℝ)) := by
  let f : ℤ → ℝ := fun t ↦ min ((r : ℝ) ^ (1 / 6 : ℝ)) (Nat.gcd r t.natAbs : ℝ)
  have hf_nn : ∀ t : ℤ, 0 ≤ f t := fun t ↦ le_min (by positivity) (Nat.cast_nonneg _)
  let I₁ : Finset ℤ := Finset.Ioc (v + (A : ℤ) - 1) (v + (A : ℤ) - 1 + L)
  let I₂ : Finset ℤ := Finset.Ioc (v - (A : ℤ) - (L : ℤ)) (v - (A : ℤ) - (L : ℤ) + L)
  have himg : ∑ m ∈ T, f (v + m) = ∑ t ∈ T.image (v + ·), f t := by
    rw [Finset.sum_image]
    intro x _ y _ hxy
    exact add_left_cancel hxy
  have hsub : T.image (v + ·) ⊆ I₁ ∪ I₂ := by
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨m, hm, rfl⟩ := ht
    obtain ⟨hmA, hmAL⟩ := hT m hm
    have hm_ne : m ≠ 0 := by omega
    rw [Finset.mem_union, Finset.mem_Ioc, Finset.mem_Ioc]
    rcases lt_or_gt_of_ne hm_ne with hm_neg | hm_pos
    · right
      have hm_abs : (m.natAbs : ℤ) = -m := Int.ofNat_natAbs_of_nonpos hm_neg.le
      omega
    · left
      have hm_abs : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm_pos.le
      omega
  have hsum_union : ∑ t ∈ I₁ ∪ I₂, f t ≤ ∑ t ∈ I₁, f t + ∑ t ∈ I₂, f t := by
    have h1 := Finset.sum_union_inter (s₁ := I₁) (s₂ := I₂) (f := f)
    have h2 : 0 ≤ ∑ t ∈ I₁ ∩ I₂, f t := Finset.sum_nonneg fun t _ ↦ hf_nn t
    linarith
  have h1 := sum_Ioc_min_rpow_gcd_le hr (v + (A : ℤ) - 1) L
  have h2 := sum_Ioc_min_rpow_gcd_le hr (v - (A : ℤ) - (L : ℤ)) L
  calc ∑ m ∈ T, f (v + m)
      = ∑ t ∈ T.image (v + ·), f t := himg
    _ ≤ ∑ t ∈ I₁ ∪ I₂, f t :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦ hf_nn t
    _ ≤ ∑ t ∈ I₁, f t + ∑ t ∈ I₂, f t := hsum_union
    _ ≤ 2 * (r.divisors.card : ℝ) * ((L : ℝ) + (r : ℝ) ^ (1 / 6 : ℝ)) := by linarith

private lemma exists_dyadic_block_of_ge {m L₀ r : ℕ} (hm_lo : L₀ ≤ m) (hL₀ : 1 ≤ L₀)
    (hm_hi : m ≤ r) :
    ∃ j ∈ Finset.range (Nat.log 2 r + 1),
      2 ^ j * L₀ ≤ m ∧ m < 2 * (2 ^ j * L₀) := by
  let S : Finset ℕ := (Finset.range (Nat.log 2 r + 1)).filter (fun j ↦ 2 ^ j * L₀ ≤ m)
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos _), by simpa using hm_lo⟩⟩
  let j : ℕ := S.max' hS_ne
  have hj_mem := Finset.mem_filter.mp (S.max'_mem hS_ne)
  have hj_range : j ∈ Finset.range (Nat.log 2 r + 1) := hj_mem.1
  have hj_le : 2 ^ j * L₀ ≤ m := hj_mem.2
  refine ⟨j, hj_range, hj_le, ?_⟩
  by_contra! hge
  have hj1_lt : j + 1 < Nat.log 2 r + 1 := by
    by_contra! hj1_ge
    have hlog_le : Nat.log 2 r + 1 ≤ j + 1 := hj1_ge
    have hr_lt : r < 2 ^ (Nat.log 2 r + 1) := Nat.lt_pow_succ_log_self (by norm_num) r
    have hpow_le : 2 ^ (Nat.log 2 r + 1) ≤ 2 ^ (j + 1) :=
      Nat.pow_le_pow_right (by norm_num) hlog_le
    have hmul : 2 ^ (j + 1) ≤ 2 ^ (j + 1) * L₀ := Nat.le_mul_of_pos_right _ hL₀
    have h2j : 2 ^ (j + 1) * L₀ = 2 * (2 ^ j * L₀) := by rw [pow_succ']; ring
    omega
  have hj1_mem : j + 1 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨hj1_lt, ?_⟩
    rw [pow_succ', mul_assoc]
    exact hge
  have hle_max := Finset.le_max' S (j + 1) hj1_mem
  omega

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hunion := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have hinter : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ ↦ hf x
    linarith

private lemma nat_log_two_add_three_le_rpow {r : ℕ} (hr : 1 ≤ r) {δ : ℝ} (hδ : 0 < δ) :
    ((Nat.log 2 r : ℝ) + 3) ≤ (2 / δ + 3) * (r : ℝ) ^ δ := by
  have hr_ge1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hpow_le : ((2 : ℝ) ^ Nat.log 2 r) ≤ r := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : r ≠ 0)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 r := by positivity
  have hlog_pow : Real.log 2 * (Nat.log 2 r : ℝ) ≤ Real.log (r : ℝ) := by
    rw [mul_comm, ← Real.log_pow]
    exact Real.log_le_log hpow_pos hpow_le
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_rpow := Real.log_natCast_le_rpow_div r hδ
  have hlog_le : (Nat.log 2 r : ℝ) ≤ (2 / δ) * (r : ℝ) ^ δ := by
    have h1 : (1 / 2 : ℝ) * (Nat.log 2 r : ℝ) ≤ (r : ℝ) ^ δ / δ :=
      (mul_le_mul_of_nonneg_right hlog2_ge (Nat.cast_nonneg _)).trans
        (hlog_pow.trans hlog_rpow)
    linarith [show (r : ℝ) ^ δ / δ * 2 = (2 / δ) * (r : ℝ) ^ δ by ring]
  have h1_le_rpow : (1 : ℝ) ≤ (r : ℝ) ^ δ := Real.one_le_rpow hr_ge1 hδ.le
  linarith

private lemma sum_dyadic_block_W_le {r : ℕ} (hr : 1 ≤ r) (v : ℤ) {N : ℝ} (hN1 : 1 ≤ N)
    {L : ℕ} (hL : (r : ℝ) / N < L) (hL_pos : 1 ≤ L) {T : Finset ℤ}
    (hT : ∀ m ∈ T, L ≤ m.natAbs ∧ m.natAbs < 2 * L) :
    ∑ m ∈ T, (if m = 0 then N else min N ((r : ℝ) / m.natAbs)) *
        min ((r : ℝ) ^ (1 / 6 : ℝ)) (Nat.gcd r (v + m).natAbs : ℝ) ≤
      2 * (r.divisors.card : ℝ) * ((r : ℝ) + N * (r : ℝ) ^ (1 / 6 : ℝ)) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hN_pos : 0 < N := by linarith
  have hL_R : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
  have h1 :
      ∑ m ∈ T, (if m = 0 then N else min N ((r : ℝ) / m.natAbs)) *
          min ((r : ℝ) ^ (1 / 6 : ℝ)) (Nat.gcd r (v + m).natAbs : ℝ) ≤
        ((r : ℝ) / L) *
          ∑ m ∈ T, min ((r : ℝ) ^ (1 / 6 : ℝ)) (Nat.gcd r (v + m).natAbs : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    obtain ⟨hlo, _⟩ := hT m hm
    have hm0 : m ≠ 0 := Int.natAbs_pos.mp (by omega)
    have hmin_nn : 0 ≤ min ((r : ℝ) ^ (1 / 6 : ℝ)) (Nat.gcd r (v + m).natAbs : ℝ) :=
      le_min (by positivity) (Nat.cast_nonneg _)
    rw [ite_eq_right (fun h ↦ absurd h hm0)]
    refine mul_le_mul_of_nonneg_right ((min_le_right _ _).trans ?_) hmin_nn
    exact div_le_div_of_nonneg_left hr_pos.le hL_R (by exact_mod_cast hlo)
  have h2 := sum_range_natAbs_min_rpow_gcd_le hr v (A := L) (L := L) (T := T) hL_pos
    (fun m hm ↦ by rcases hT m hm with ⟨hlo, hhi⟩; exact ⟨hlo, by omega⟩)
  have hrL_lt : (r : ℝ) / L < N :=
    (div_lt_iff₀ hL_R).mpr (by rwa [div_lt_iff₀ hN_pos, mul_comm] at hL)
  have hmul_le : ((r : ℝ) / L) * ((L : ℝ) + (r : ℝ) ^ (1 / 6 : ℝ)) ≤
      (r : ℝ) + N * (r : ℝ) ^ (1 / 6 : ℝ) := by
    rw [mul_add, div_mul_cancel₀ _ hL_R.ne']
    have hnn : (0 : ℝ) ≤ (r : ℝ) ^ (1 / 6 : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_right hrL_lt.le hnn
    linarith
  calc ∑ m ∈ T, (if m = 0 then N else min N ((r : ℝ) / m.natAbs)) *
          min ((r : ℝ) ^ (1 / 6 : ℝ)) (Nat.gcd r (v + m).natAbs : ℝ)
      ≤ ((r : ℝ) / L) *
          ∑ m ∈ T, min ((r : ℝ) ^ (1 / 6 : ℝ)) (Nat.gcd r (v + m).natAbs : ℝ) := h1
    _ ≤ ((r : ℝ) / L) * (2 * (r.divisors.card : ℝ) * ((L : ℝ) + (r : ℝ) ^ (1 / 6 : ℝ))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 * (r.divisors.card : ℝ) *
          (((r : ℝ) / L) * ((L : ℝ) + (r : ℝ) ^ (1 / 6 : ℝ))) := by ring
    _ ≤ 2 * (r.divisors.card : ℝ) * ((r : ℝ) + N * (r : ℝ) ^ (1 / 6 : ℝ)) :=
        mul_le_mul_of_nonneg_left hmul_le (by positivity)

private lemma sum_Ioc_half_W_le {r : ℕ} (hr : 1 ≤ r) (v : ℤ) {N : ℝ} (hN1 : 1 ≤ N) :
    let S_m : Finset ℤ := Finset.Ioc (-((r : ℤ)) / 2) ((r : ℤ) / 2)
    let W : ℤ → ℝ := fun m ↦
      (if m = 0 then N else min N ((r : ℝ) / m.natAbs)) *
        min ((r : ℝ) ^ (1 / 6 : ℝ)) (Nat.gcd r (v + m).natAbs : ℝ)
    ∑ m ∈ S_m, W m ≤
      2 * (r.divisors.card : ℝ) * ((Nat.log 2 r : ℝ) + 3) *
        ((r : ℝ) + N * (r : ℝ) ^ (1 / 6 : ℝ)) := by
  intro S_m W
  have hN_pos : 0 < N := by linarith
  have hN : 0 ≤ N := hN_pos.le
  have hW_nn : ∀ m : ℤ, 0 ≤ W m := fun m ↦ by
    dsimp only [W]
    refine mul_nonneg ?_ (le_min (by positivity) (Nat.cast_nonneg _))
    split_ifs
    · exact hN
    · exact le_min hN (by positivity)
  set M₁ : ℕ := ⌊(r : ℝ) / N⌋₊
  set L₀ : ℕ := M₁ + 1
  have hL₀_pos : 1 ≤ L₀ := Nat.le_add_left 1 M₁
  let T₀ : Finset ℤ := {0}
  let T₁ : Finset ℤ := S_m.filter (fun m ↦ 1 ≤ m.natAbs ∧ m.natAbs ≤ M₁)
  let T₂ : ℕ → Finset ℤ := fun j ↦
    S_m.filter (fun m ↦ 2 ^ j * L₀ ≤ m.natAbs ∧ m.natAbs < 2 * (2 ^ j * L₀))
  let J : ℕ := Nat.log 2 r + 1
  have hcov : S_m ⊆ T₀ ∪ T₁ ∪ (Finset.range J).biUnion T₂ := by
    intro m hm
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion]
    by_cases hm0 : m = 0
    · exact Or.inl (Or.inl hm0)
    · have hm_pos : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm0
      by_cases hmM₁ : m.natAbs ≤ M₁
      · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hm, hm_pos, hmM₁⟩))
      · push Not at hmM₁
        have hm_lo : L₀ ≤ m.natAbs := hmM₁
        have h2m : 2 * m.natAbs ≤ r := two_mul_natAbs_le_of_mem_Ioc_half hm
        obtain ⟨j, hj, hlo, hhi⟩ :=
          exists_dyadic_block_of_ge (m := m.natAbs) (L₀ := L₀) (r := r) hm_lo hL₀_pos (by omega)
        exact Or.inr ⟨j, hj, Finset.mem_filter.mpr ⟨hm, hlo, hhi⟩⟩
  have hsplit_W :
      ∑ m ∈ S_m, W m ≤ W 0 + ∑ m ∈ T₁, W m + ∑ j ∈ Finset.range J, ∑ m ∈ T₂ j, W m := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hcov fun m _ _ ↦ hW_nn m
    have h2 : ∑ m ∈ T₀ ∪ T₁ ∪ (Finset.range J).biUnion T₂, W m ≤
        ∑ m ∈ T₀, W m + ∑ m ∈ T₁, W m + ∑ m ∈ (Finset.range J).biUnion T₂, W m := by
      have hA : ∑ m ∈ (T₀ ∪ T₁) ∪ (Finset.range J).biUnion T₂, W m ≤
          ∑ m ∈ T₀ ∪ T₁, W m + ∑ m ∈ (Finset.range J).biUnion T₂, W m := by
        have := Finset.sum_union_inter (s₁ := T₀ ∪ T₁)
          (s₂ := (Finset.range J).biUnion T₂) (f := W)
        have hnn : 0 ≤ ∑ m ∈ (T₀ ∪ T₁) ∩ (Finset.range J).biUnion T₂, W m :=
          Finset.sum_nonneg fun m _ ↦ hW_nn m
        linarith
      have hB : ∑ m ∈ T₀ ∪ T₁, W m ≤ ∑ m ∈ T₀, W m + ∑ m ∈ T₁, W m := by
        have := Finset.sum_union_inter (s₁ := T₀) (s₂ := T₁) (f := W)
        have hnn : 0 ≤ ∑ m ∈ T₀ ∩ T₁, W m := Finset.sum_nonneg fun m _ ↦ hW_nn m
        linarith
      linarith
    have h3 := sum_biUnion_le_of_nonneg (Finset.range J) T₂ W hW_nn
    simpa only [T₀, Finset.sum_singleton] using h1.trans (h2.trans (add_le_add le_rfl h3))
  set B_T : ℝ := (r : ℝ) + N * (r : ℝ) ^ (1 / 6 : ℝ)
  have hB_T_nn : 0 ≤ B_T := by positivity
  have hW0_le : W 0 ≤ B_T := by
    have hW0 : W 0 ≤ N * (r : ℝ) ^ (1 / 6 : ℝ) := by
      dsimp only [W]
      simp only [↓reduceIte]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) hN
    exact hW0.trans (le_add_of_nonneg_left (Nat.cast_nonneg r))
  have hT₁_le : ∑ m ∈ T₁, W m ≤ 2 * (r.divisors.card : ℝ) * B_T := by
    have h1 : ∑ m ∈ T₁, W m ≤
        N * ∑ m ∈ T₁, min ((r : ℝ) ^ (1 / 6 : ℝ)) (Nat.gcd r (v + m).natAbs : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hm0 : m ≠ 0 := by
        have := (Finset.mem_filter.mp hm).2.1
        exact Int.natAbs_pos.mp (by omega)
      dsimp only [W]
      rw [ite_eq_right (fun h ↦ absurd h hm0)]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _)
        (le_min (by positivity) (Nat.cast_nonneg _))
    have h2 := sum_range_natAbs_min_rpow_gcd_le hr v (A := 1) (L := M₁) (T := T₁) le_rfl
      (fun m hm ↦ by
        rw [Finset.mem_filter] at hm
        rcases hm.2 with ⟨hlo, hhi⟩
        exact ⟨hlo, by omega⟩)
    have hM₁_le : (M₁ : ℝ) ≤ (r : ℝ) / N := Nat.floor_le (by positivity)
    have hN_mul : N * ((M₁ : ℝ) + (r : ℝ) ^ (1 / 6 : ℝ)) ≤ B_T := by
      calc N * ((M₁ : ℝ) + (r : ℝ) ^ (1 / 6 : ℝ))
          ≤ N * ((r : ℝ) / N + (r : ℝ) ^ (1 / 6 : ℝ)) := by gcongr
        _ = B_T := by rw [mul_add, mul_div_cancel₀ _ hN_pos.ne']
    calc ∑ m ∈ T₁, W m
        ≤ N * ∑ m ∈ T₁, min ((r : ℝ) ^ (1 / 6 : ℝ)) (Nat.gcd r (v + m).natAbs : ℝ) := h1
      _ ≤ N * (2 * (r.divisors.card : ℝ) * ((M₁ : ℝ) + (r : ℝ) ^ (1 / 6 : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 hN
      _ = 2 * (r.divisors.card : ℝ) * (N * ((M₁ : ℝ) + (r : ℝ) ^ (1 / 6 : ℝ))) := by ring
      _ ≤ 2 * (r.divisors.card : ℝ) * B_T :=
          mul_le_mul_of_nonneg_left hN_mul (by positivity)
  have hT₂_le : ∀ j ∈ Finset.range J,
      ∑ m ∈ T₂ j, W m ≤ 2 * (r.divisors.card : ℝ) * B_T := by
    intro j _
    set L_j : ℕ := 2 ^ j * L₀
    have hLj_pos : 1 ≤ L_j := Nat.mul_pos (pow_pos (by norm_num) j) hL₀_pos
    have hlt : (r : ℝ) / N < L_j := by
      have hlt0 : (r : ℝ) / N < (L₀ : ℝ) := by
        dsimp only [L₀, M₁]
        push_cast
        exact Nat.lt_floor_add_one ((r : ℝ) / N)
      have hL₀_le_Lj : (L₀ : ℝ) ≤ L_j := by
        exact_mod_cast Nat.le_mul_of_pos_left L₀ (pow_pos (by norm_num) j)
      exact hlt0.trans_le hL₀_le_Lj
    exact sum_dyadic_block_W_le hr v hN1 hlt hLj_pos fun m hm ↦
      (Finset.mem_filter.mp hm).2
  have hdiv_ge1 : (1 : ℝ) ≤ r.divisors.card := by
    have : 1 ∈ r.divisors := Nat.one_mem_divisors.mpr (by omega)
    exact_mod_cast Finset.card_pos.mpr ⟨1, this⟩
  have hJ : ∑ j ∈ Finset.range J, ∑ m ∈ T₂ j, W m ≤
      (J : ℝ) * (2 * (r.divisors.card : ℝ) * B_T) := by
    calc ∑ j ∈ Finset.range J, ∑ m ∈ T₂ j, W m
        ≤ ∑ _j ∈ Finset.range J, (2 * (r.divisors.card : ℝ) * B_T) :=
          Finset.sum_le_sum hT₂_le
      _ = (J : ℝ) * (2 * (r.divisors.card : ℝ) * B_T) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hW0' : W 0 ≤ 2 * (r.divisors.card : ℝ) * B_T :=
    hW0_le.trans (le_mul_of_one_le_left hB_T_nn (by linarith))
  have hJ_cast : (J : ℝ) = (Nat.log 2 r : ℝ) + 1 := by
    dsimp only [J]
    push_cast
    ring
  calc ∑ m ∈ S_m, W m
      ≤ W 0 + ∑ m ∈ T₁, W m + ∑ j ∈ Finset.range J, ∑ m ∈ T₂ j, W m := hsplit_W
    _ ≤ 2 * (r.divisors.card : ℝ) * B_T + 2 * (r.divisors.card : ℝ) * B_T +
          (J : ℝ) * (2 * (r.divisors.card : ℝ) * B_T) :=
        add_le_add (add_le_add hW0' hT₁_le) hJ
    _ = 2 * (r.divisors.card : ℝ) * ((Nat.log 2 r : ℝ) + 3) * B_T := by
        rw [hJ_cast]
        ring

/-- Van der Corput $B$-process bound for cubic exponential sums over order-connected
sub-intervals $I \subseteq (0, N]$: uniformly over $r \ge 1$ coprime to $|u|$, $v \in \mathbb{Z}$,
and $N \ge 0$, $|\Sigma(r; u, v; I)| \ll_\varepsilon (r^{1/2} + N r^{-1/3}) r^\varepsilon$. -/
theorem lemma2 {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (u v : ℤ) (N : ℝ) (I : Set ℝ),
      1 ≤ r → Nat.Coprime r u.natAbs → 0 ≤ N →
      I ⊆ Set.Ioc 0 N → I.OrdConnected →
      ‖cubicIntervalSum r u v I‖ ≤
        C * ((r : ℝ) ^ (1 / 2 : ℝ) + N * (r : ℝ) ^ (-(1 / 3 : ℝ))) * (r : ℝ) ^ ε := by
  have hε4 : 0 < ε / 4 := by linarith
  have hε2 : 0 < ε / 2 := by linarith
  set K₁ : ℝ := Nat.divisorRpowBoundConst ((ε / 4) / 3) ^ 3
  set K₂ : ℝ := Nat.divisorRpowBoundConst (ε / 4)
  set K₃ : ℝ := 2 / (ε / 2) + 3
  have hK₁ : 0 < K₁ := pow_pos (Nat.divisorRpowBoundConst_pos (by linarith)) 3
  have hK₂ : 0 < K₂ := Nat.divisorRpowBoundConst_pos hε4
  have hK₃ : 0 < K₃ := by positivity
  refine ⟨2 * K₁ * K₂ * K₃, by positivity, fun r u v N I hr hu hN hI hconn ↦ ?_⟩
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  by_cases hN1 : N < 1
  · classical
    have hfloor0 : ⌊N⌋₊ = 0 := Nat.floor_eq_zero.mpr hN1
    have hsum0 : cubicIntervalSum r u v I = 0 := by
      rw [cubicIntervalSum_eq_sum_filter_Ioc hI, hfloor0, Nat.cast_zero, Finset.Ioc_self,
        Finset.filter_empty, Finset.sum_empty]
    rw [hsum0, norm_zero]
    positivity
  · push Not at hN1
    rw [completion_identity hr u v hI]
    set S_m : Finset ℤ := Finset.Ioc (-((r : ℤ)) / 2) ((r : ℤ) / 2)
    let inner : ℤ → ℂ := fun m ↦
      ∑ n ∈ @Finset.filter ℤ (fun n : ℤ ↦ (n : ℝ) ∈ I)
          (fun n : ℤ ↦ Classical.propDecidable ((n : ℝ) ∈ I))
          (Finset.Ioc (0 : ℤ) (⌊N⌋₊ : ℤ)),
        CircleMethod.stdExp (-((m * n : ℤ) : ℝ) / r)
    let W : ℤ → ℝ := fun m ↦
      (if m = 0 then N else min N ((r : ℝ) / m.natAbs)) *
        min ((r : ℝ) ^ (1 / 6 : ℝ)) (Nat.gcd r (v + m).natAbs : ℝ)
    have htri :
        ‖(r : ℂ)⁻¹ * ∑ m ∈ S_m, inner m * ExponentialSum.cubicCompleteSum r u (v + m)‖ ≤
          (r : ℝ)⁻¹ * (K₁ * (r : ℝ) ^ ((1 / 2 : ℝ) + ε / 4)) * ∑ m ∈ S_m, W m := by
      rw [norm_mul, norm_inv, Complex.norm_natCast, mul_assoc ((r : ℝ)⁻¹)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hr_pos.le)
      calc ‖∑ m ∈ S_m, inner m * ExponentialSum.cubicCompleteSum r u (v + m)‖
          ≤ ∑ m ∈ S_m, ‖inner m‖ * ‖ExponentialSum.cubicCompleteSum r u (v + m)‖ := by
            refine (norm_sum_le _ _).trans ?_
            refine Finset.sum_le_sum fun m _ ↦ ?_
            rw [norm_mul]
        _ ≤ ∑ m ∈ S_m, (K₁ * (r : ℝ) ^ ((1 / 2 : ℝ) + ε / 4)) * W m := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have h1 := norm_sum_filter_Ioc_stdExp_le hr hN hconn hm
            have h2 := norm_cubicCompleteSum_le_min hr hu (v + m) hε4
            have h2_max_nn : 0 ≤ if m = 0 then N else min N ((r : ℝ) / m.natAbs) := by
              split_ifs
              · exact hN
              · exact le_min hN (by positivity)
            have hmul12 := mul_le_mul h1 h2 (norm_nonneg _) h2_max_nn
            linarith [show (if m = 0 then N else min N ((r : ℝ) / m.natAbs)) *
                (K₁ * (r : ℝ) ^ ((1 / 2 : ℝ) + ε / 4) *
                  min ((r : ℝ) ^ (1 / 6 : ℝ)) (Nat.gcd r (v + m).natAbs : ℝ)) =
                (K₁ * (r : ℝ) ^ ((1 / 2 : ℝ) + ε / 4)) * W m by dsimp only [W]; ring]
        _ = (K₁ * (r : ℝ) ^ ((1 / 2 : ℝ) + ε / 4)) * ∑ m ∈ S_m, W m :=
            (Finset.mul_sum _ _ _).symm
    set B_T : ℝ := (r : ℝ) + N * (r : ℝ) ^ (1 / 6 : ℝ)
    have hB_T_nn : 0 ≤ B_T := by positivity
    have hsum_W_le := sum_Ioc_half_W_le hr v hN1
    have hdiv_rpow := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε4 r
    have hlog_rpow := nat_log_two_add_three_le_rpow hr hε2
    have hpref :
        2 * (r.divisors.card : ℝ) * ((Nat.log 2 r : ℝ) + 3) ≤
          2 * K₂ * K₃ * (r : ℝ) ^ (ε / 4 + ε / 2) := by
      calc 2 * (r.divisors.card : ℝ) * ((Nat.log 2 r : ℝ) + 3)
          ≤ 2 * (K₂ * (r : ℝ) ^ (ε / 4)) * (K₃ * (r : ℝ) ^ (ε / 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdiv_rpow (by norm_num)) hlog_rpow
              (by positivity) (by positivity)
        _ = 2 * K₂ * K₃ * ((r : ℝ) ^ (ε / 4) * (r : ℝ) ^ (ε / 2)) := by ring
        _ = 2 * K₂ * K₃ * (r : ℝ) ^ (ε / 4 + ε / 2) := by
            rw [← Real.rpow_add hr_pos]
    have hmain_alg :
        (r : ℝ)⁻¹ * (r : ℝ) ^ ((1 / 2 : ℝ) + ε / 4) * B_T =
          ((r : ℝ) ^ (1 / 2 : ℝ) + N * (r : ℝ) ^ (-(1 / 3 : ℝ))) * (r : ℝ) ^ (ε / 4) := by
      have hr_inv : (r : ℝ)⁻¹ = (r : ℝ) ^ (-(1 : ℝ)) := (Real.rpow_neg_one (r : ℝ)).symm
      have h1 : (r : ℝ)⁻¹ * (r : ℝ) ^ ((1 / 2 : ℝ) + ε / 4) * (r : ℝ) =
          (r : ℝ) ^ (1 / 2 : ℝ) * (r : ℝ) ^ (ε / 4) := by
        rw [mul_assoc, mul_comm ((r : ℝ) ^ ((1 / 2 : ℝ) + ε / 4)) _, ← mul_assoc,
          inv_mul_cancel₀ hr_pos.ne', one_mul, Real.rpow_add hr_pos]
      have h2 : (r : ℝ)⁻¹ * (r : ℝ) ^ ((1 / 2 : ℝ) + ε / 4) * (N * (r : ℝ) ^ (1 / 6 : ℝ)) =
          N * (r : ℝ) ^ (-(1 / 3 : ℝ)) * (r : ℝ) ^ (ε / 4) := by
        rw [hr_inv]
        calc (r : ℝ) ^ (-(1 : ℝ)) * (r : ℝ) ^ ((1 / 2 : ℝ) + ε / 4) * (N * (r : ℝ) ^ (1 / 6 : ℝ))
            = N * ((r : ℝ) ^ (-(1 : ℝ)) * (r : ℝ) ^ ((1 / 2 : ℝ) + ε / 4) *
                (r : ℝ) ^ (1 / 6 : ℝ)) := by ring
          _ = N * (r : ℝ) ^ (-(1 : ℝ) + ((1 / 2 : ℝ) + ε / 4) + (1 / 6 : ℝ)) := by
              rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]
          _ = N * (r : ℝ) ^ (-(1 / 3 : ℝ) + ε / 4) := by
              congr 2; ring
          _ = N * ((r : ℝ) ^ (-(1 / 3 : ℝ)) * (r : ℝ) ^ (ε / 4)) := by
              rw [Real.rpow_add hr_pos]
          _ = N * (r : ℝ) ^ (-(1 / 3 : ℝ)) * (r : ℝ) ^ (ε / 4) := by ring
      dsimp only [B_T]
      rw [mul_add, h1, h2, add_mul]
    calc ‖(r : ℂ)⁻¹ * ∑ m ∈ S_m, inner m * ExponentialSum.cubicCompleteSum r u (v + m)‖
        ≤ (r : ℝ)⁻¹ * (K₁ * (r : ℝ) ^ ((1 / 2 : ℝ) + ε / 4)) * ∑ m ∈ S_m, W m := htri
      _ ≤ (r : ℝ)⁻¹ * (K₁ * (r : ℝ) ^ ((1 / 2 : ℝ) + ε / 4)) *
            (2 * (r.divisors.card : ℝ) * ((Nat.log 2 r : ℝ) + 3) * B_T) :=
          mul_le_mul_of_nonneg_left hsum_W_le (by positivity)
      _ ≤ (r : ℝ)⁻¹ * (K₁ * (r : ℝ) ^ ((1 / 2 : ℝ) + ε / 4)) *
            (2 * K₂ * K₃ * (r : ℝ) ^ (ε / 4 + ε / 2) * B_T) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right hpref hB_T_nn
      _ = (2 * K₁ * K₂ * K₃) * ((r : ℝ)⁻¹ * (r : ℝ) ^ ((1 / 2 : ℝ) + ε / 4) * B_T) *
            (r : ℝ) ^ (ε / 4 + ε / 2) := by ring
      _ = (2 * K₁ * K₂ * K₃) * ((r : ℝ) ^ (1 / 2 : ℝ) + N * (r : ℝ) ^ (-(1 / 3 : ℝ))) *
            ((r : ℝ) ^ (ε / 4) * (r : ℝ) ^ (ε / 4 + ε / 2)) := by
          rw [hmain_alg]; ring
      _ = (2 * K₁ * K₂ * K₃) * ((r : ℝ) ^ (1 / 2 : ℝ) + N * (r : ℝ) ^ (-(1 / 3 : ℝ))) *
            (r : ℝ) ^ ε := by
          rw [← Real.rpow_add hr_pos]
          congr 2
          ring

/-! ### General factored quartic Weyl sum bound (Theorem 2) -/

private lemma sum_Icc_gcd_rpow_third_le {q₂ H : ℕ} (hq₂ : 1 ≤ q₂) :
    ∑ h ∈ Finset.Icc 1 H, (Nat.gcd q₂ h : ℝ) ^ (1 / 3 : ℝ) ≤
      (q₂.divisors.card : ℝ) * (H : ℝ) := by
  have hq₂_ne : q₂ ≠ 0 := by omega
  have hpt : ∀ h : ℕ, (Nat.gcd q₂ h : ℝ) ^ (1 / 3 : ℝ) ≤
      ∑ d ∈ q₂.divisors, if d ∣ h then (d : ℝ) ^ (1 / 3 : ℝ) else 0 := by
    intro h
    set g : ℕ := Nat.gcd q₂ h
    have hg_mem : g ∈ q₂.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hq₂_ne⟩
    have hg_dvd : g ∣ h := Nat.gcd_dvd_right q₂ h
    have hterm :
        (if g ∣ h then (g : ℝ) ^ (1 / 3 : ℝ) else 0) = (g : ℝ) ^ (1 / 3 : ℝ) := by
      simp only [hg_dvd, ↓reduceIte]
    rw [← hterm]
    exact Finset.single_le_sum (f := fun d : ℕ ↦ if d ∣ h then (d : ℝ) ^ (1 / 3 : ℝ) else 0)
      (fun d _ ↦ by split_ifs <;> positivity) hg_mem
  calc ∑ h ∈ Finset.Icc 1 H, (Nat.gcd q₂ h : ℝ) ^ (1 / 3 : ℝ)
      ≤ ∑ h ∈ Finset.Icc 1 H, ∑ d ∈ q₂.divisors,
          if d ∣ h then (d : ℝ) ^ (1 / 3 : ℝ) else 0 :=
        Finset.sum_le_sum fun h _ ↦ hpt h
    _ = ∑ d ∈ q₂.divisors, ∑ h ∈ Finset.Icc 1 H,
          if d ∣ h then (d : ℝ) ^ (1 / 3 : ℝ) else 0 := Finset.sum_comm
    _ = ∑ d ∈ q₂.divisors,
          (((Finset.Icc 1 H).filter (d ∣ ·)).card : ℝ) * (d : ℝ) ^ (1 / 3 : ℝ) := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ _d ∈ q₂.divisors, (H : ℝ) := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
        have hd_cast_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
        have hsub : (Finset.Icc 1 H).filter (d ∣ ·) ⊆ (Finset.Icc 1 (H / d)).image (d * ·) := by
          intro h hh
          rw [Finset.mem_filter, Finset.mem_Icc] at hh
          rcases hh with ⟨⟨hh1, hhH⟩, ⟨k, rfl⟩⟩
          rw [Finset.mem_image]
          have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by rw [hk0, mul_zero] at hh1; omega
          exact ⟨k, Finset.mem_Icc.mpr ⟨hk1, (Nat.le_div_iff_mul_le hd_pos).mpr
            (mul_comm d k ▸ hhH)⟩, rfl⟩
        have hcard : (((Finset.Icc 1 H).filter (d ∣ ·)).card : ℝ) ≤ (H : ℝ) / d := by
          have hcard_nat : ((Finset.Icc 1 H).filter (d ∣ ·)).card ≤ H / d := by
            calc ((Finset.Icc 1 H).filter (d ∣ ·)).card
                ≤ ((Finset.Icc 1 (H / d)).image (d * ·)).card := Finset.card_le_card hsub
              _ ≤ (Finset.Icc 1 (H / d)).card := Finset.card_image_le
              _ = H / d := by rw [Nat.card_Icc, Nat.add_sub_cancel]
          have hmul : (H / d : ℕ) * d ≤ H := Nat.div_mul_le_self H d
          have hmul_R : ((H / d : ℕ) : ℝ) * (d : ℝ) ≤ H := by exact_mod_cast hmul
          exact (by exact_mod_cast hcard_nat :
              (((Finset.Icc 1 H).filter (d ∣ ·)).card : ℝ) ≤ ((H / d : ℕ) : ℝ)).trans
            ((le_div_iff₀ hd_cast_pos).mpr hmul_R)
        have hdrpow : (d : ℝ) ^ (1 / 3 : ℝ) ≤ d := by
          have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
          simpa using Real.rpow_le_rpow_of_exponent_le hd_ge1 (by norm_num : (1 / 3 : ℝ) ≤ 1)
        calc (((Finset.Icc 1 H).filter (d ∣ ·)).card : ℝ) * (d : ℝ) ^ (1 / 3 : ℝ)
            ≤ ((H : ℝ) / d) * (d : ℝ) :=
              mul_le_mul hcard hdrpow (by positivity) (by positivity)
          _ = (H : ℝ) := div_mul_cancel₀ _ hd_cast_pos.ne'
    _ = (q₂.divisors.card : ℝ) * (H : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]

private lemma sqrt_add_three_le {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Real.sqrt (x + y + z) ≤ Real.sqrt x + Real.sqrt y + Real.sqrt z := by
  have h1 : Real.sqrt (x + y + z) ≤ Real.sqrt (x + y) + Real.sqrt z := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [add_pow_two, Real.sq_sqrt (add_nonneg hx hy), Real.sq_sqrt hz]
    linarith [mul_nonneg (Real.sqrt_nonneg (x + y)) (Real.sqrt_nonneg z)]
  have h2 : Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [add_pow_two, Real.sq_sqrt hx, Real.sq_sqrt hy]
    linarith [mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]
  linarith

private lemma theorem2_inner_term_le {ε C₂ : ℝ} (hε : 0 < ε) (hC₂_pos : 0 < C₂)
    (hlem2 : ∀ (r : ℕ) (u v : ℤ) (N : ℝ) (I : Set ℝ),
      1 ≤ r → Nat.Coprime r u.natAbs → 0 ≤ N →
      I ⊆ Set.Ioc 0 N → I.OrdConnected →
      ‖cubicIntervalSum r u v I‖ ≤
        C₂ * ((r : ℝ) ^ (1 / 2 : ℝ) + N * (r : ℝ) ^ (-(1 / 3 : ℝ))) * (r : ℝ) ^ ε)
    {a : ℤ} {q₁ q₂ h : ℕ} {N : ℝ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hh1 : 1 ≤ h)
    (hcop : Nat.Coprime a.natAbs (q₁ * q₂)) (hN_nonneg : 0 ≤ N) :
    maxCubicIntervalSum q₂ (8 * a * (h : ℤ))
        (8 * a * (h : ℤ) ^ 3 * (q₁ : ℤ) ^ 2) N ≤
      C₂ * ((q₁ * q₂ : ℕ) : ℝ) ^ ε *
        ((q₂ : ℝ) ^ (1 / 2 : ℝ) +
          2 * N * (q₂ : ℝ) ^ (-(1 / 3 : ℝ)) * (Nat.gcd q₂ h : ℝ) ^ (1 / 3 : ℝ)) := by
  have hq₁_ge1 : (1 : ℝ) ≤ q₁ := by exact_mod_cast hq₁
  have hq₂_pos : (0 : ℝ) < q₂ := Nat.cast_pos.mpr hq₂
  have hq₂_le_q : (q₂ : ℝ) ≤ ((q₁ * q₂ : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact le_mul_of_one_le_left hq₂_pos.le hq₁_ge1
  obtain ⟨hr_pos, hdr, hcop_ru, _, hmax_eq⟩ := reduction_B2 hq₂ hh1 hcop
  set d : ℕ := Nat.gcd q₂ (8 * h)
  set r : ℕ := q₂ / d
  set u : ℤ := (8 * a * (h : ℤ)) / (d : ℤ)
  set v : ℤ := (8 * a * (h : ℤ) ^ 3 * (q₁ : ℤ) ^ 2) / (d : ℤ)
  rw [hmax_eq N]
  obtain ⟨I, hI_sub, hI_conn, hI_eq⟩ := exists_interval_eq_maxCubicIntervalSum r u v N
  rw [← hI_eq]
  have hL2 := hlem2 r u v N I hr_pos hcop_ru hN_nonneg hI_sub hI_conn
  have hr_pos_R : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left (8 * h) hq₂
  have hd_pos_R : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hr_le_q₂ : (r : ℝ) ≤ q₂ := by
    exact_mod_cast (hdr ▸ Nat.le_mul_of_pos_left r hd_pos)
  have hr_half : (r : ℝ) ^ (1 / 2 : ℝ) ≤ (q₂ : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hr_pos_R.le hr_le_q₂ (by norm_num)
  have hr_eps : (r : ℝ) ^ ε ≤ ((q₁ * q₂ : ℕ) : ℝ) ^ ε :=
    Real.rpow_le_rpow hr_pos_R.le (hr_le_q₂.trans hq₂_le_q) hε.le
  have hd_dvd : d ∣ 8 * Nat.gcd q₂ h := by
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (dvd_mul_left q₂ 8))
      (Nat.gcd_dvd_right _ _)
  have hd_le : (d : ℝ) ≤ 8 * (Nat.gcd q₂ h : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (by norm_num)
      (Nat.gcd_pos_of_pos_left h hq₂)) hd_dvd
  have hd_rpow : (d : ℝ) ^ (1 / 3 : ℝ) ≤ 2 * (Nat.gcd q₂ h : ℝ) ^ (1 / 3 : ℝ) := by
    calc (d : ℝ) ^ (1 / 3 : ℝ)
        ≤ (8 * (Nat.gcd q₂ h : ℝ)) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow hd_pos_R.le hd_le (by norm_num)
      _ = (8 : ℝ) ^ (1 / 3 : ℝ) * (Nat.gcd q₂ h : ℝ) ^ (1 / 3 : ℝ) :=
          Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
      _ = 2 * (Nat.gcd q₂ h : ℝ) ^ (1 / 3 : ℝ) := by
          congr 1
          rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 3,
            ← Real.rpow_mul (by norm_num)]
          norm_num
  have hr_neg_third : (r : ℝ) ^ (-(1 / 3 : ℝ)) ≤
      2 * (q₂ : ℝ) ^ (-(1 / 3 : ℝ)) * (Nat.gcd q₂ h : ℝ) ^ (1 / 3 : ℝ) := by
    have hr_eq : (r : ℝ) = (q₂ : ℝ) * (d : ℝ)⁻¹ := by
      have hdr_R : (d : ℝ) * r = q₂ := by exact_mod_cast hdr
      rw [← hdr_R, mul_comm, inv_mul_cancel_left₀ hd_pos_R.ne']
    rw [hr_eq, Real.mul_rpow hq₂_pos.le (inv_nonneg.mpr hd_pos_R.le),
      Real.inv_rpow hd_pos_R.le, Real.rpow_neg hd_pos_R.le, inv_inv]
    calc (q₂ : ℝ) ^ (-(1 / 3 : ℝ)) * (d : ℝ) ^ (1 / 3 : ℝ)
        ≤ (q₂ : ℝ) ^ (-(1 / 3 : ℝ)) * (2 * (Nat.gcd q₂ h : ℝ) ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hd_rpow (by positivity)
      _ = 2 * (q₂ : ℝ) ^ (-(1 / 3 : ℝ)) * (Nat.gcd q₂ h : ℝ) ^ (1 / 3 : ℝ) := by ring
  calc ‖cubicIntervalSum r u v I‖
      ≤ C₂ * ((r : ℝ) ^ (1 / 2 : ℝ) + N * (r : ℝ) ^ (-(1 / 3 : ℝ))) * (r : ℝ) ^ ε := hL2
    _ ≤ C₂ * ((q₂ : ℝ) ^ (1 / 2 : ℝ) +
          N * (2 * (q₂ : ℝ) ^ (-(1 / 3 : ℝ)) * (Nat.gcd q₂ h : ℝ) ^ (1 / 3 : ℝ))) *
          ((q₁ * q₂ : ℕ) : ℝ) ^ ε := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left
          (add_le_add hr_half (mul_le_mul_of_nonneg_left hr_neg_third hN_nonneg)) hC₂_pos.le)
          hr_eps (by positivity) (by positivity)
    _ = C₂ * ((q₁ * q₂ : ℕ) : ℝ) ^ ε *
          ((q₂ : ℝ) ^ (1 / 2 : ℝ) +
            2 * N * (q₂ : ℝ) ^ (-(1 / 3 : ℝ)) * (Nat.gcd q₂ h : ℝ) ^ (1 / 3 : ℝ)) := by ring

private lemma theorem2_sum_le {ε C₂ : ℝ} (hε : 0 < ε) (hC₂_pos : 0 < C₂)
    (hlem2 : ∀ (r : ℕ) (u v : ℤ) (N : ℝ) (I : Set ℝ),
      1 ≤ r → Nat.Coprime r u.natAbs → 0 ≤ N →
      I ⊆ Set.Ioc 0 N → I.OrdConnected →
      ‖cubicIntervalSum r u v I‖ ≤
        C₂ * ((r : ℝ) ^ (1 / 2 : ℝ) + N * (r : ℝ) ^ (-(1 / 3 : ℝ))) * (r : ℝ) ^ ε)
    {a : ℤ} {q₁ q₂ : ℕ} {N : ℝ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hcop : Nat.Coprime a.natAbs (q₁ * q₂)) (hN_nonneg : 0 ≤ N) :
    ∑ h ∈ Finset.Icc 1 ⌊N / (2 * (q₁ : ℝ))⌋₊,
        maxCubicIntervalSum q₂ (8 * a * (h : ℤ))
          (8 * a * (h : ℤ) ^ 3 * (q₁ : ℤ) ^ 2) N ≤
      C₂ * ((q₁ * q₂ : ℕ) : ℝ) ^ (2 * ε) *
        (N * (q₁ : ℝ)⁻¹ * (q₂ : ℝ) ^ (1 / 2 : ℝ) +
          2 * Nat.divisorRpowBoundConst ε * N ^ 2 * (q₁ : ℝ)⁻¹ * (q₂ : ℝ) ^ (-(1 / 3 : ℝ))) := by
  set K_div : ℝ := Nat.divisorRpowBoundConst ε
  have hK_div_pos : 0 < K_div := Nat.divisorRpowBoundConst_pos hε
  have hq₁_pos : (0 : ℝ) < q₁ := Nat.cast_pos.mpr hq₁
  have hq₂_pos : (0 : ℝ) < q₂ := Nat.cast_pos.mpr hq₂
  have hq₁_ge1 : (1 : ℝ) ≤ q₁ := by exact_mod_cast hq₁
  have hq_ge1 : (1 : ℝ) ≤ ((q₁ * q₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hq₁ hq₂
  have hq₂_le_q : (q₂ : ℝ) ≤ ((q₁ * q₂ : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact le_mul_of_one_le_left hq₂_pos.le hq₁_ge1
  set H : ℕ := ⌊N / (2 * (q₁ : ℝ))⌋₊
  have hH_le : (H : ℝ) ≤ N / (2 * (q₁ : ℝ)) := Nat.floor_le (by positivity)
  have h1 : ∑ h ∈ Finset.Icc 1 H,
        maxCubicIntervalSum q₂ (8 * a * (h : ℤ))
          (8 * a * (h : ℤ) ^ 3 * (q₁ : ℤ) ^ 2) N ≤
      ∑ h ∈ Finset.Icc 1 H, C₂ * ((q₁ * q₂ : ℕ) : ℝ) ^ ε *
        ((q₂ : ℝ) ^ (1 / 2 : ℝ) +
          2 * N * (q₂ : ℝ) ^ (-(1 / 3 : ℝ)) * (Nat.gcd q₂ h : ℝ) ^ (1 / 3 : ℝ)) :=
    Finset.sum_le_sum fun h hh ↦
      theorem2_inner_term_le hε hC₂_pos hlem2 hq₁ hq₂ (Finset.mem_Icc.mp hh).1 hcop hN_nonneg
  have h2 : ∑ h ∈ Finset.Icc 1 H,
        C₂ * ((q₁ * q₂ : ℕ) : ℝ) ^ ε *
          ((q₂ : ℝ) ^ (1 / 2 : ℝ) +
            2 * N * (q₂ : ℝ) ^ (-(1 / 3 : ℝ)) * (Nat.gcd q₂ h : ℝ) ^ (1 / 3 : ℝ)) =
      C₂ * ((q₁ * q₂ : ℕ) : ℝ) ^ ε *
        ((H : ℝ) * (q₂ : ℝ) ^ (1 / 2 : ℝ) +
          2 * N * (q₂ : ℝ) ^ (-(1 / 3 : ℝ)) *
            ∑ h ∈ Finset.Icc 1 H, (Nat.gcd q₂ h : ℝ) ^ (1 / 3 : ℝ)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul, ← Finset.mul_sum]
  have hdiv := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε q₂
  have hgcd_sum :
      ∑ h ∈ Finset.Icc 1 H, (Nat.gcd q₂ h : ℝ) ^ (1 / 3 : ℝ) ≤
        K_div * ((q₁ * q₂ : ℕ) : ℝ) ^ ε * (N / (2 * (q₁ : ℝ))) := by
    have hdiv' : (q₂.divisors.card : ℝ) ≤ K_div * ((q₁ * q₂ : ℕ) : ℝ) ^ ε :=
      hdiv.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hq₂_pos.le hq₂_le_q hε.le) hK_div_pos.le)
    calc ∑ h ∈ Finset.Icc 1 H, (Nat.gcd q₂ h : ℝ) ^ (1 / 3 : ℝ)
        ≤ (q₂.divisors.card : ℝ) * (H : ℝ) := sum_Icc_gcd_rpow_third_le hq₂
      _ ≤ (K_div * ((q₁ * q₂ : ℕ) : ℝ) ^ ε) * (N / (2 * (q₁ : ℝ))) :=
          mul_le_mul hdiv' hH_le (Nat.cast_nonneg H) (by positivity)
  have hH_le_inv : (H : ℝ) ≤ N * (q₁ : ℝ)⁻¹ := by
    refine hH_le.trans ?_
    rw [div_eq_mul_inv, mul_inv]
    have hhalf : (2 : ℝ)⁻¹ * (q₁ : ℝ)⁻¹ ≤ (q₁ : ℝ)⁻¹ := by
      nlinarith [inv_pos.mpr hq₁_pos]
    exact mul_le_mul_of_nonneg_left (by linarith) hN_nonneg
  have hterm1 : ((q₁ * q₂ : ℕ) : ℝ) ^ ε * ((H : ℝ) * (q₂ : ℝ) ^ (1 / 2 : ℝ)) ≤
      ((q₁ * q₂ : ℕ) : ℝ) ^ (2 * ε) * (N * (q₁ : ℝ)⁻¹ * (q₂ : ℝ) ^ (1 / 2 : ℝ)) := by
    have hpow : ((q₁ * q₂ : ℕ) : ℝ) ^ ε ≤ ((q₁ * q₂ : ℕ) : ℝ) ^ (2 * ε) :=
      Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith)
    exact mul_le_mul hpow (mul_le_mul_of_nonneg_right hH_le_inv (by positivity))
      (by positivity) (by positivity)
  have hterm2 :
      ((q₁ * q₂ : ℕ) : ℝ) ^ ε *
          (2 * N * (q₂ : ℝ) ^ (-(1 / 3 : ℝ)) *
            ∑ h ∈ Finset.Icc 1 H, (Nat.gcd q₂ h : ℝ) ^ (1 / 3 : ℝ)) ≤
        ((q₁ * q₂ : ℕ) : ℝ) ^ (2 * ε) *
          (2 * K_div * N ^ 2 * (q₁ : ℝ)⁻¹ * (q₂ : ℝ) ^ (-(1 / 3 : ℝ))) := by
    have hpow2 : ((q₁ * q₂ : ℕ) : ℝ) ^ ε * ((q₁ * q₂ : ℕ) : ℝ) ^ ε =
        ((q₁ * q₂ : ℕ) : ℝ) ^ (2 * ε) := by
      rw [← Real.rpow_add (by linarith : (0 : ℝ) < ((q₁ * q₂ : ℕ) : ℝ))]
      congr 1
      ring
    calc ((q₁ * q₂ : ℕ) : ℝ) ^ ε *
            (2 * N * (q₂ : ℝ) ^ (-(1 / 3 : ℝ)) *
              ∑ h ∈ Finset.Icc 1 H, (Nat.gcd q₂ h : ℝ) ^ (1 / 3 : ℝ))
        ≤ ((q₁ * q₂ : ℕ) : ℝ) ^ ε *
            (2 * N * (q₂ : ℝ) ^ (-(1 / 3 : ℝ)) *
              (K_div * ((q₁ * q₂ : ℕ) : ℝ) ^ ε * (N / (2 * (q₁ : ℝ))))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgcd_sum (by positivity))
            (by positivity)
      _ = ((q₁ * q₂ : ℕ) : ℝ) ^ ε * ((q₁ * q₂ : ℕ) : ℝ) ^ ε *
            (K_div * N ^ 2 * (q₁ : ℝ)⁻¹ * (q₂ : ℝ) ^ (-(1 / 3 : ℝ))) := by
          field_simp [hq₁_pos.ne']
      _ ≤ ((q₁ * q₂ : ℕ) : ℝ) ^ (2 * ε) *
            (2 * K_div * N ^ 2 * (q₁ : ℝ)⁻¹ * (q₂ : ℝ) ^ (-(1 / 3 : ℝ))) := by
          rw [hpow2]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hnn : 0 ≤ K_div * N ^ 2 * (q₁ : ℝ)⁻¹ * (q₂ : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
          linarith
  calc ∑ h ∈ Finset.Icc 1 H,
          maxCubicIntervalSum q₂ (8 * a * (h : ℤ))
            (8 * a * (h : ℤ) ^ 3 * (q₁ : ℤ) ^ 2) N
      ≤ C₂ * ((q₁ * q₂ : ℕ) : ℝ) ^ ε *
          ((H : ℝ) * (q₂ : ℝ) ^ (1 / 2 : ℝ) +
            2 * N * (q₂ : ℝ) ^ (-(1 / 3 : ℝ)) *
              ∑ h ∈ Finset.Icc 1 H, (Nat.gcd q₂ h : ℝ) ^ (1 / 3 : ℝ)) := h1.trans_eq h2
    _ = C₂ * (((q₁ * q₂ : ℕ) : ℝ) ^ ε * ((H : ℝ) * (q₂ : ℝ) ^ (1 / 2 : ℝ)) +
          ((q₁ * q₂ : ℕ) : ℝ) ^ ε *
            (2 * N * (q₂ : ℝ) ^ (-(1 / 3 : ℝ)) *
              ∑ h ∈ Finset.Icc 1 H, (Nat.gcd q₂ h : ℝ) ^ (1 / 3 : ℝ))) := by ring
    _ ≤ C₂ * (((q₁ * q₂ : ℕ) : ℝ) ^ (2 * ε) * (N * (q₁ : ℝ)⁻¹ * (q₂ : ℝ) ^ (1 / 2 : ℝ)) +
          ((q₁ * q₂ : ℕ) : ℝ) ^ (2 * ε) *
            (2 * K_div * N ^ 2 * (q₁ : ℝ)⁻¹ * (q₂ : ℝ) ^ (-(1 / 3 : ℝ)))) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hC₂_pos.le
    _ = C₂ * ((q₁ * q₂ : ℕ) : ℝ) ^ (2 * ε) *
          (N * (q₁ : ℝ)⁻¹ * (q₂ : ℝ) ^ (1 / 2 : ℝ) +
            2 * K_div * N ^ 2 * (q₁ : ℝ)⁻¹ * (q₂ : ℝ) ^ (-(1 / 3 : ℝ))) := by ring

/-- General factored quartic Weyl sum bound: for $\alpha \in \mathbb{R}$,
$\gcd(|a|, q_1 q_2) = 1$, $q_1, q_2 \ge 1$, $N \ge 2 q_1$, and $\varepsilon > 0$,
$$
  |S_4(\alpha, \lfloor N \rfloor)| \ll_\varepsilon
    (1 + N^4 |\alpha - a / (q_1 q_2)|)
    (N^{1/2} q_1^{1/2} + N^{1/2} q_2^{1/4} + N q_2^{-1/6}) (q_1 q_2)^\varepsilon.
$$ -/
theorem theorem2 {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (a : ℤ) (q₁ q₂ : ℕ) (N : ℝ),
      1 ≤ q₁ → 1 ≤ q₂ → Nat.Coprime a.natAbs (q₁ * q₂) → 2 * (q₁ : ℝ) ≤ N →
      ‖CircleMethod.weylSum 4 ⌊N⌋₊ α‖ ≤
        C * (1 + N ^ 4 * |α - (a : ℝ) / ((q₁ * q₂ : ℕ) : ℝ)|) *
          (N ^ (1 / 2 : ℝ) * (q₁ : ℝ) ^ (1 / 2 : ℝ) +
            N ^ (1 / 2 : ℝ) * (q₂ : ℝ) ^ (1 / 4 : ℝ) +
            N * (q₂ : ℝ) ^ (-(1 / 6 : ℝ))) * ((q₁ * q₂ : ℕ) : ℝ) ^ ε := by
  obtain ⟨C₂, hC₂_pos, hlem2⟩ := lemma2 hε
  set K_div : ℝ := Nat.divisorRpowBoundConst ε
  set K_out : ℝ := max 1 (C₂ * max 1 (2 * K_div))
  have hK_out_pos : 0 < K_out := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  set C : ℝ := 8 * Real.pi * Real.sqrt K_out
  refine ⟨C, by positivity, fun α a q₁ q₂ N hq₁ hq₂ hcop hN ↦ ?_⟩
  have hq₁_pos : (0 : ℝ) < q₁ := Nat.cast_pos.mpr hq₁
  have hq₂_pos : (0 : ℝ) < q₂ := Nat.cast_pos.mpr hq₂
  have hN_nonneg : 0 ≤ N := by linarith
  have hq_ge1 : (1 : ℝ) ≤ ((q₁ * q₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hq₁ hq₂
  set δ : ℝ := α - (a : ℝ) / ((q₁ * q₂ : ℕ) : ℝ)
  have hA := lemma1_explicit (α := α) (δ := δ) hq₁ hq₂ (by dsimp only [δ]; ring) hN
  set H : ℕ := ⌊N / (2 * (q₁ : ℝ))⌋₊
  have hsum_le := theorem2_sum_le hε hC₂_pos hlem2 hq₁ hq₂ hcop hN_nonneg
  have hq_rpow2_ge1 : (1 : ℝ) ≤ ((q₁ * q₂ : ℕ) : ℝ) ^ (2 * ε) :=
    Real.one_le_rpow hq_ge1 (by linarith)
  have hC₂_le : C₂ ≤ K_out :=
    (le_mul_of_one_le_right hC₂_pos.le (le_max_left 1 _)).trans (le_max_right 1 _)
  have hC₂K_le : C₂ * (2 * K_div) ≤ K_out :=
    (mul_le_mul_of_nonneg_left (le_max_right 1 _) hC₂_pos.le).trans (le_max_right 1 _)
  have hbracket :
      (q₁ : ℝ) * (N + ∑ h ∈ Finset.Icc 1 H,
          maxCubicIntervalSum q₂ (8 * a * (h : ℤ))
            (8 * a * (h : ℤ) ^ 3 * (q₁ : ℤ) ^ 2) N) ≤
        K_out * ((q₁ * q₂ : ℕ) : ℝ) ^ (2 * ε) *
          (N * (q₁ : ℝ) + N * (q₂ : ℝ) ^ (1 / 2 : ℝ) +
            N ^ 2 * (q₂ : ℝ) ^ (-(1 / 3 : ℝ))) := by
    have hadd :
        N + ∑ h ∈ Finset.Icc 1 H,
            maxCubicIntervalSum q₂ (8 * a * (h : ℤ))
              (8 * a * (h : ℤ) ^ 3 * (q₁ : ℤ) ^ 2) N ≤
          K_out * ((q₁ * q₂ : ℕ) : ℝ) ^ (2 * ε) *
            (N + N * (q₁ : ℝ)⁻¹ * (q₂ : ℝ) ^ (1 / 2 : ℝ) +
              N ^ 2 * (q₁ : ℝ)⁻¹ * (q₂ : ℝ) ^ (-(1 / 3 : ℝ))) := by
      have hN_le : N ≤ K_out * ((q₁ * q₂ : ℕ) : ℝ) ^ (2 * ε) * N := by
        calc N = 1 * 1 * N := by ring
          _ ≤ K_out * ((q₁ * q₂ : ℕ) : ℝ) ^ (2 * ε) * N :=
            mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left 1 _) hq_rpow2_ge1 zero_le_one
              hK_out_pos.le) hN_nonneg
      have hsum_le' :
          C₂ * ((q₁ * q₂ : ℕ) : ℝ) ^ (2 * ε) *
              (N * (q₁ : ℝ)⁻¹ * (q₂ : ℝ) ^ (1 / 2 : ℝ) +
                2 * K_div * N ^ 2 * (q₁ : ℝ)⁻¹ * (q₂ : ℝ) ^ (-(1 / 3 : ℝ))) ≤
            K_out * ((q₁ * q₂ : ℕ) : ℝ) ^ (2 * ε) *
              (N * (q₁ : ℝ)⁻¹ * (q₂ : ℝ) ^ (1 / 2 : ℝ) +
                N ^ 2 * (q₁ : ℝ)⁻¹ * (q₂ : ℝ) ^ (-(1 / 3 : ℝ))) := by
        rw [mul_add, mul_add]
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC₂_le (by positivity)) (by positivity)
        · have hre1 : C₂ * ((q₁ * q₂ : ℕ) : ℝ) ^ (2 * ε) *
              (2 * K_div * N ^ 2 * (q₁ : ℝ)⁻¹ * (q₂ : ℝ) ^ (-(1 / 3 : ℝ))) =
              (C₂ * (2 * K_div)) * (((q₁ * q₂ : ℕ) : ℝ) ^ (2 * ε) *
                (N ^ 2 * (q₁ : ℝ)⁻¹ * (q₂ : ℝ) ^ (-(1 / 3 : ℝ)))) := by ring
          have hre2 : K_out * ((q₁ * q₂ : ℕ) : ℝ) ^ (2 * ε) *
              (N ^ 2 * (q₁ : ℝ)⁻¹ * (q₂ : ℝ) ^ (-(1 / 3 : ℝ))) =
              K_out * (((q₁ * q₂ : ℕ) : ℝ) ^ (2 * ε) *
                (N ^ 2 * (q₁ : ℝ)⁻¹ * (q₂ : ℝ) ^ (-(1 / 3 : ℝ)))) := by ring
          rw [hre1, hre2]
          exact mul_le_mul_of_nonneg_right hC₂K_le (by positivity)
      linarith [hN_le, hsum_le.trans hsum_le']
    calc (q₁ : ℝ) * (N + ∑ h ∈ Finset.Icc 1 H,
            maxCubicIntervalSum q₂ (8 * a * (h : ℤ))
              (8 * a * (h : ℤ) ^ 3 * (q₁ : ℤ) ^ 2) N)
        ≤ (q₁ : ℝ) * (K_out * ((q₁ * q₂ : ℕ) : ℝ) ^ (2 * ε) *
            (N + N * (q₁ : ℝ)⁻¹ * (q₂ : ℝ) ^ (1 / 2 : ℝ) +
              N ^ 2 * (q₁ : ℝ)⁻¹ * (q₂ : ℝ) ^ (-(1 / 3 : ℝ)))) :=
          mul_le_mul_of_nonneg_left hadd hq₁_pos.le
      _ = K_out * ((q₁ * q₂ : ℕ) : ℝ) ^ (2 * ε) *
            (N * (q₁ : ℝ) + N * (q₂ : ℝ) ^ (1 / 2 : ℝ) +
              N ^ 2 * (q₂ : ℝ) ^ (-(1 / 3 : ℝ))) := by
          field_simp [hq₁_pos.ne']
  have hsq :
      ‖CircleMethod.weylSum 4 ⌊N⌋₊ α‖ ^ 2 ≤
        (C * (1 + N ^ 4 * |δ|) * ((q₁ * q₂ : ℕ) : ℝ) ^ ε) ^ 2 *
          (N * (q₁ : ℝ) + N * (q₂ : ℝ) ^ (1 / 2 : ℝ) +
            N ^ 2 * (q₂ : ℝ) ^ (-(1 / 3 : ℝ))) := by
    have hC_sq : C ^ 2 = (64 * Real.pi ^ 2) * K_out := by
      dsimp only [C]
      rw [mul_pow, mul_pow, Real.sq_sqrt hK_out_pos.le]
      ring
    have hq_sq : (((q₁ * q₂ : ℕ) : ℝ) ^ ε) ^ 2 = ((q₁ * q₂ : ℕ) : ℝ) ^ (2 * ε) := by
      rw [← Real.rpow_natCast (((q₁ * q₂ : ℕ) : ℝ) ^ ε) 2, ← Real.rpow_mul (by linarith)]
      congr 1
      push_cast
      ring
    rw [mul_assoc ((64 * Real.pi ^ 2) * (1 + |δ| * N ^ 4) ^ 2)] at hA
    have hcomb := hA.trans (mul_le_mul_of_nonneg_left hbracket (by positivity))
    exact hcomb.trans_eq (by rw [mul_pow, mul_pow, hC_sq, hq_sq]; ring)
  have hnorm_le_sqrt :
      ‖CircleMethod.weylSum 4 ⌊N⌋₊ α‖ ≤
        C * (1 + N ^ 4 * |δ|) * ((q₁ * q₂ : ℕ) : ℝ) ^ ε *
          Real.sqrt (N * (q₁ : ℝ) + N * (q₂ : ℝ) ^ (1 / 2 : ℝ) +
            N ^ 2 * (q₂ : ℝ) ^ (-(1 / 3 : ℝ))) := by
    have hrhs_nn : 0 ≤ C * (1 + N ^ 4 * |δ|) * ((q₁ * q₂ : ℕ) : ℝ) ^ ε := by positivity
    calc ‖CircleMethod.weylSum 4 ⌊N⌋₊ α‖
        = Real.sqrt (‖CircleMethod.weylSum 4 ⌊N⌋₊ α‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((C * (1 + N ^ 4 * |δ|) * ((q₁ * q₂ : ℕ) : ℝ) ^ ε) ^ 2 *
            (N * (q₁ : ℝ) + N * (q₂ : ℝ) ^ (1 / 2 : ℝ) +
              N ^ 2 * (q₂ : ℝ) ^ (-(1 / 3 : ℝ)))) := Real.sqrt_le_sqrt hsq
      _ = C * (1 + N ^ 4 * |δ|) * ((q₁ * q₂ : ℕ) : ℝ) ^ ε *
            Real.sqrt (N * (q₁ : ℝ) + N * (q₂ : ℝ) ^ (1 / 2 : ℝ) +
              N ^ 2 * (q₂ : ℝ) ^ (-(1 / 3 : ℝ))) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hrhs_nn]
  have hsqrt1 : Real.sqrt (N * (q₁ : ℝ)) = N ^ (1 / 2 : ℝ) * (q₁ : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_mul hN_nonneg, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  have hsqrt2 : Real.sqrt (N * (q₂ : ℝ) ^ (1 / 2 : ℝ)) =
      N ^ (1 / 2 : ℝ) * (q₂ : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_mul hN_nonneg, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hq₂_pos.le]
    norm_num
  have hsqrt3 : Real.sqrt (N ^ 2 * (q₂ : ℝ) ^ (-(1 / 3 : ℝ))) =
      N * (q₂ : ℝ) ^ (-(1 / 6 : ℝ)) := by
    rw [Real.sqrt_mul (sq_nonneg N), Real.sqrt_sq hN_nonneg, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hq₂_pos.le]
    norm_num
  have hsqrt_le := sqrt_add_three_le
    (by positivity : 0 ≤ N * (q₁ : ℝ))
    (by positivity : 0 ≤ N * (q₂ : ℝ) ^ (1 / 2 : ℝ))
    (by positivity : 0 ≤ N ^ 2 * (q₂ : ℝ) ^ (-(1 / 3 : ℝ)))
  rw [hsqrt1, hsqrt2, hsqrt3] at hsqrt_le
  calc ‖CircleMethod.weylSum 4 ⌊N⌋₊ α‖
      ≤ C * (1 + N ^ 4 * |δ|) * ((q₁ * q₂ : ℕ) : ℝ) ^ ε *
          Real.sqrt (N * (q₁ : ℝ) + N * (q₂ : ℝ) ^ (1 / 2 : ℝ) +
            N ^ 2 * (q₂ : ℝ) ^ (-(1 / 3 : ℝ))) := hnorm_le_sqrt
    _ ≤ C * (1 + N ^ 4 * |δ|) * ((q₁ * q₂ : ℕ) : ℝ) ^ ε *
          (N ^ (1 / 2 : ℝ) * (q₁ : ℝ) ^ (1 / 2 : ℝ) +
            N ^ (1 / 2 : ℝ) * (q₂ : ℝ) ^ (1 / 4 : ℝ) +
            N * (q₂ : ℝ) ^ (-(1 / 6 : ℝ))) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    _ = C * (1 + N ^ 4 * |α - (a : ℝ) / ((q₁ * q₂ : ℕ) : ℝ)|) *
          (N ^ (1 / 2 : ℝ) * (q₁ : ℝ) ^ (1 / 2 : ℝ) +
            N ^ (1 / 2 : ℝ) * (q₂ : ℝ) ^ (1 / 4 : ℝ) +
            N * (q₂ : ℝ) ^ (-(1 / 6 : ℝ))) * ((q₁ * q₂ : ℕ) : ℝ) ^ ε := by
        dsimp only [δ]
        ring

end Papers.arxiv_2312_14531
