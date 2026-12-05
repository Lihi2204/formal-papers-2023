module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bedert, "On the zeros of
   reciprocal Littlewood polynomials", arXiv:2312.04454, https://arxiv.org/abs/2312.04454v1, DOI:
   https://doi.org/10.4064/aa231207-20-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2312_04454.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Basic.Real.Basic

/-!
# Base and Shifted Sine Polynomials for Proposition 2 (Lemma 5)

Base sine polynomial `prop2BaseSine`, shifted sine-difference sums `prop2ShiftSine`, maximum shift
`prop2PMax`, discrete sine-orthogonality and Parseval non-vanishing on `{2πr / D : 0 ≤ r < D}`,
and Lemma 5 (`s_jsmallneargamma`, `main.tex:612-624`) of Benjamin Bedert, *"On the zeros of
reciprocal Littlewood polynomials"* (`arXiv:2312.04454v1`), proved under standard Lean axioms.

## Main declarations

- `prop2BaseSine`: base sine polynomial `a(t) = 2 ∑_{m=1}^{D/2} ε_m sin(m t)` with periodicity,
  continuity, supremum bound, discrete Parseval identity (`prop2BaseSine_sum_sq_eq`), and
  non-vanishing (`exists_prop2BaseSine_ne_zero`).
- `prop2ShiftSine`, `prop2PMax`: shifted sine-difference sum and maximal shift parameter `p(N)`.
- `sum_eps_sin_orthog`: discrete orthogonality against `ε`-weighted sine sums modulo `D`.
- `s_jsmallneargamma`: Lemma 5 (`main.tex:612-624`) giving uniform smallness and `o(1)` heavy-set
  truncation on `(γ_r - c / pMax(N), γ_r + c / pMax(N))`.
-/

namespace Papers.arxiv_2312_04454

open scoped BigOperators
open Complex Real Set Finset Filter

private lemma abs_sin_sub_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
  have hs : |Real.sin ((x - y) / 2)| ≤ |x - y| / 2 := by
    simpa [abs_div] using Real.abs_sin_le_abs (x := (x - y) / 2)
  nlinarith [abs_nonneg (Real.sin ((x - y) / 2)), Real.abs_cos_le_one ((x + y) / 2)]

private lemma int_not_dvd_of_lt_abs {d x : ℤ} (hx : x ≠ 0) (h1 : -d < x) (h2 : x < d) :
    ¬ (d ∣ x) := fun ⟨q, hq⟩ ↦ by
  have hq0 : q ≠ 0 := fun h ↦ hx (by simp [hq, h])
  rcases lt_or_gt_of_ne hq0 with h | h <;> nlinarith [show q ≤ -1 ∨ 1 ≤ q by omega]

private lemma sum_cos_two_pi_mul_div (D : ℕ) (hD : 0 < D) (a : ℤ) :
    ∑ r ∈ Finset.range D, Real.cos (2 * Real.pi * (a : ℝ) * (r : ℝ) / (D : ℝ)) =
      if (D : ℤ) ∣ a then (D : ℝ) else 0 := by
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hDc : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  split_ifs with hdvd
  · rcases hdvd with ⟨q, rfl⟩
    have ht : ∀ r ∈ Finset.range D, Real.cos (2 * Real.pi * (((D : ℤ) * q : ℤ) : ℝ) *
        (r : ℝ) / (D : ℝ)) = 1 := fun r _ ↦ by
      rw [show 2 * Real.pi * (((D : ℤ) * q : ℤ) : ℝ) * (r : ℝ) / (D : ℝ) = 0 +
        ((q * (r : ℤ) : ℤ) : ℝ) * (2 * Real.pi) by push_cast; field_simp [hD_ne]; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_zero]
    rw [Finset.sum_congr rfl fun r hr ↦ by push_cast; exact_mod_cast ht r hr,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · set ζ : ℂ := Complex.exp (((2 * Real.pi * (a : ℝ) / (D : ℝ) : ℝ) : ℂ) * Complex.I)
    have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
      rcases Complex.exp_eq_one_iff.mp h1 with ⟨n, hn⟩
      have him := congrArg Complex.im hn
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero, Complex.intCast_im, Complex.intCast_re] at him
      rw [show (2 * (Real.pi : ℂ)).re = 2 * Real.pi by norm_num] at him
      have hmul : (2 * Real.pi) * ((a : ℝ) - (D : ℝ) * (n : ℝ)) = 0 := by
        field_simp [hD_ne] at him; linarith
      exact hdvd ⟨n, by exact_mod_cast ((mul_eq_zero.mp hmul).elim
        (fun h ↦ absurd h (by linarith [Real.pi_pos])) fun h ↦ by linarith :
          (a : ℝ) = (D : ℝ) * (n : ℝ))⟩
    have hζ_pow : ζ ^ D = 1 := by
      dsimp [ζ]; rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      exact ⟨a, by push_cast; field_simp [hDc]⟩
    have hsum0 : ∑ r ∈ Finset.range D, ζ ^ r = 0 :=
      (mul_eq_zero.mp (by rw [mul_geom_sum, hζ_pow, sub_self])).resolve_left
        (sub_ne_zero.mpr hζ_ne)
    have hre := congrArg Complex.re hsum0; rw [Complex.zero_re, Complex.re_sum] at hre; rw [← hre]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp [ζ]; rw [← Complex.exp_nat_mul, show (r : ℂ) * (((2 * Real.pi * (a : ℝ) /
      (D : ℝ) : ℝ) : ℂ) * Complex.I) = ((2 * Real.pi * (a : ℝ) * (r : ℝ) / (D : ℝ) : ℝ) : ℂ) *
      Complex.I by push_cast; ring]
    exact (Complex.exp_ofReal_mul_I_re _).symm

private lemma sum_sin_mul_sin_two_pi_div {D : ℕ} (hEven : Even D) (hD : 2 ≤ D)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 (D / 2)) (m : ℕ) :
    ∑ r ∈ Finset.range D, Real.sin ((k : ℝ) * (2 * Real.pi * (r : ℝ) / (D : ℝ))) *
        Real.sin ((m : ℝ) * (2 * Real.pi * (r : ℝ) / (D : ℝ))) =
      if m % D = 0 ∨ m % D = D / 2 then 0
      else if k = m % D then (D : ℝ) / 2 else if k = D - m % D then -(D : ℝ) / 2 else 0 := by
  rcases hEven with ⟨M, hDM⟩; have hD2 : D / 2 = M := by omega
  rw [hD2] at hk ⊢; rcases Finset.mem_Icc.mp hk with ⟨hk1, hkM⟩
  have hprod : ∀ r : ℕ, Real.sin ((k : ℝ) * (2 * Real.pi * (r : ℝ) / (D : ℝ))) *
        Real.sin ((m : ℝ) * (2 * Real.pi * (r : ℝ) / (D : ℝ))) =
      (Real.cos (2 * Real.pi * (((k : ℤ) - (m : ℤ) : ℤ) : ℝ) * (r : ℝ) / (D : ℝ)) -
        Real.cos (2 * Real.pi * (((k : ℤ) + (m : ℤ) : ℤ) : ℝ) * (r : ℝ) / (D : ℝ))) / 2 :=
    fun r ↦ by
      rw [show 2 * Real.pi * (((k : ℤ) - (m : ℤ) : ℤ) : ℝ) * (r : ℝ) / (D : ℝ) = (k : ℝ) *
        (2 * Real.pi * (r : ℝ) / (D : ℝ)) - (m : ℝ) * (2 * Real.pi * (r : ℝ) / (D : ℝ)) by
        push_cast; ring, show 2 * Real.pi * (((k : ℤ) + (m : ℤ) : ℤ) : ℝ) * (r : ℝ) / (D : ℝ) =
        (k : ℝ) * (2 * Real.pi * (r : ℝ) / (D : ℝ)) + (m : ℝ) * (2 * Real.pi * (r : ℝ) / (D : ℝ))
        by push_cast; ring, Real.cos_sub, Real.cos_add]; ring
  simp_rw [hprod, ← Finset.sum_div, Finset.sum_sub_distrib, sum_cos_two_pi_mul_div D (by omega)]
  set s := m % D; have hs_lt : s < D := Nat.mod_lt m (by omega)
  have hm_eq : (m : ℤ) = (D : ℤ) * ((m / D : ℕ) : ℤ) + (s : ℤ) := by
    exact_mod_cast (Nat.div_add_mod m D).symm
  have hd_sub : ((D : ℤ) ∣ (k : ℤ) - (m : ℤ)) ↔ k = s := by
    rw [hm_eq, show (k : ℤ) - ((D : ℤ) * ((m / D : ℕ) : ℤ) + (s : ℤ)) =
      ((k : ℤ) - (s : ℤ)) - (D : ℤ) * ((m / D : ℕ) : ℤ) by ring, dvd_sub_left (dvd_mul_right _ _)]
    exact ⟨fun hd ↦ by_contra fun _ ↦
      int_not_dvd_of_lt_abs (by omega) (by omega) (by omega) hd, fun h ↦ by simp [h]⟩
  have hd_add : ((D : ℤ) ∣ (k : ℤ) + (m : ℤ)) ↔ k + s = D := by
    rw [hm_eq, show (k : ℤ) + ((D : ℤ) * ((m / D : ℕ) : ℤ) + (s : ℤ)) =
      ((k : ℤ) + (s : ℤ)) + (D : ℤ) * ((m / D : ℕ) : ℤ) by ring, dvd_add_left (dvd_mul_right _ _)]
    exact ⟨fun hd ↦ by_contra fun _ ↦ int_not_dvd_of_lt_abs (d := D)
      (x := (k : ℤ) + (s : ℤ) - (D : ℤ)) (by omega) (by omega) (by omega)
      (dvd_sub_self_right.mpr hd), fun h ↦ ⟨1, by omega⟩⟩
  rw [if_congr hd_sub rfl rfl, if_congr hd_add rfl rfl]
  split_ifs <;> first | (exfalso; omega) | ring

private lemma cont_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma cont_sin (ω : ℝ) : Continuous (fun t : ℝ ↦ Real.sin (ω * t)) :=
  Real.continuous_sin.comp (continuous_const.mul continuous_id)

public section

/-- Base sine polynomial `a(t) = 2 ∑_{m=1}^{D/2} ε_m sin(m t)` in Proposition 2. -/
noncomputable def prop2BaseSine (D : ℕ) (ε : ℕ → ℤ) (t : ℝ) : ℝ :=
  2 * ∑ m ∈ Finset.Icc 1 (D / 2), (ε m : ℝ) * Real.sin (m * t)

theorem prop2BaseSine_def (D : ℕ) (ε : ℕ → ℤ) :
    prop2BaseSine D ε = fun t ↦ 2 * ∑ m ∈ Finset.Icc 1 (D / 2), (ε m : ℝ) * Real.sin (m * t) := by
  rfl

@[simp]
theorem prop2BaseSine_apply (D : ℕ) (ε : ℕ → ℤ) (t : ℝ) :
    prop2BaseSine D ε t = 2 * ∑ m ∈ Finset.Icc 1 (D / 2), (ε m : ℝ) * Real.sin (m * t) := by
  rfl

/-- `prop2BaseSine D ε` is `2π`-periodic. -/
theorem prop2BaseSine_two_pi_periodic (D : ℕ) (ε : ℕ → ℤ) :
    Function.Periodic (prop2BaseSine D ε) (2 * Real.pi) := fun t ↦ by
  simp only [prop2BaseSine_apply]; congr 1; exact Finset.sum_congr rfl fun m _ ↦ by
    rw [show (m : ℝ) * (t + 2 * Real.pi) = (m : ℝ) * t + (m : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi]

/-- At grid angles `γ_r = 2πr / D`, `prop2BaseSine D ε (2πr / D)` depends only on `r mod D`. -/
theorem prop2BaseSine_periodic (D : ℕ) (ε : ℕ → ℤ) (r : ℕ) :
    prop2BaseSine D ε (2 * Real.pi * r / D) =
      prop2BaseSine D ε (2 * Real.pi * (r % D : ℕ) / D) := by
  by_cases hD : D = 0
  · subst hD; simp
  · have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD
    have hr : (r : ℝ) = (D : ℝ) * ((r / D : ℕ) : ℝ) + ((r % D : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod r D).symm
    simp only [prop2BaseSine_apply]; congr 1; refine Finset.sum_congr rfl fun m _ ↦ congrArg _ ?_
    rw [show (m : ℝ) * (2 * Real.pi * (r : ℝ) / (D : ℝ)) = (m : ℝ) * (2 * Real.pi *
      ((r % D : ℕ) : ℝ) / (D : ℝ)) + ((m * (r / D) : ℕ) : ℝ) * (2 * Real.pi) by
        rw [hr]; push_cast; field_simp [hD_ne]; ring, Real.sin_add_nat_mul_two_pi]

/-- `prop2BaseSine D ε` is continuous on `ℝ`. -/
theorem prop2BaseSine_continuous (D : ℕ) (ε : ℕ → ℤ) : Continuous (prop2BaseSine D ε) := by
  rw [prop2BaseSine_def]
  exact continuous_const.mul (cont_sum _ _ fun _ _ ↦ continuous_const.mul (cont_sin _))

/-- Uniform supremum bound `|prop2BaseSine D ε t| ≤ D` when `ε_m ∈ {-1, 0, 1}`. -/
theorem prop2BaseSine_abs_le {D : ℕ} {ε : ℕ → ℤ}
    (hmem : ∀ m ∈ Finset.Icc 1 (D / 2), ε m ∈ ({-1, 0, 1} : Set ℤ)) (t : ℝ) :
    |prop2BaseSine D ε t| ≤ D := by
  rw [prop2BaseSine_apply, abs_mul, abs_of_nonneg (by norm_num)]
  have hsum : |∑ m ∈ Finset.Icc 1 (D / 2), (ε m : ℝ) * Real.sin (m * t)| ≤ ((D / 2 : ℕ) : ℝ) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _)
      (le_trans (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun m hm ↦ ?_) (by simp))
    have hm' := hmem m hm; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm'
    have hε : |(ε m : ℝ)| ≤ 1 := by rcases hm' with h | h | h <;> simp [h]
    rw [abs_mul]
    nlinarith [abs_nonneg (Real.sin ((m : ℝ) * t)), Real.abs_sin_le_one ((m : ℝ) * t)]
  exact le_trans (mul_le_mul_of_nonneg_left hsum (by norm_num))
    (by exact_mod_cast Nat.mul_div_le D 2)

/-- Discrete orthogonality of `∑_{k=1}^{D/2} ε_k sin(k γ_r)` against `sin(m γ_r)` over `r < D`
when `D` is even and `ε_m = -ε_{D-m}`. -/
theorem sum_eps_sin_orthog {D : ℕ} {ε : ℕ → ℤ} (hEven : Even D) (hD : 2 ≤ D)
    (hsymm : ∀ m ∈ Finset.Icc 1 (D / 2), ε m = -ε (D - m)) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 (D / 2), (ε k : ℝ) * ∑ r ∈ Finset.range D,
        Real.sin ((k : ℝ) * (2 * Real.pi * r / D)) * Real.sin ((m : ℝ) * (2 * Real.pi * r / D)) =
      if m % D = 0 then 0 else (ε (m % D) : ℝ) * ((D : ℝ) / 2) := by
  have hhalf : ε (D / 2) = 0 := by
    rcases hEven with ⟨M, hDM⟩; have h1 : D / 2 = M := by omega
    have hs := hsymm M (by rw [h1]; exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    rw [show D - M = M by omega] at hs; rw [h1]; omega
  set s := m % D; have hs_lt : s < D := Nat.mod_lt m (by omega)
  by_cases hs0 : s = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs0 h)]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [sum_sin_mul_sin_two_pi_div hEven hD hk m]; simp [s, hs0]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs0)]
    by_cases hs_half : s = D / 2
    · rw [hs_half, hhalf, Int.cast_zero, zero_mul]
      exact Finset.sum_eq_zero fun k hk ↦ by
        rw [sum_sin_mul_sin_two_pi_div hEven hD hk m]; simp [s, hs_half]
    · rcases lt_or_gt_of_ne hs_half with hlt | hgt
      · have hm : s ∈ Finset.Icc 1 (D / 2) := Finset.mem_Icc.mpr ⟨by omega, hlt.le⟩
        rw [Finset.sum_eq_single s]
        · rw [sum_sin_mul_sin_two_pi_div hEven hD hm m]; simp [s, hs0, hs_half]
        · intro k hk hks; rw [sum_sin_mul_sin_two_pi_div hEven hD hk m]
          rcases Finset.mem_Icc.mp hk with ⟨_, hk2⟩
          have : k ≠ D - s := by rcases hEven with ⟨M, hDM⟩; omega
          simp [s, hs0, hs_half, hks, this]
        · exact fun h ↦ absurd hm h
      · have hDm : D - s ∈ Finset.Icc 1 (D / 2) := by
          rcases hEven with ⟨M, hDM⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [Finset.sum_eq_single (D - s)]
        · rw [sum_sin_mul_sin_two_pi_div hEven hD hDm m]
          have hne : D - s ≠ s := by rcases hEven with ⟨M, hDM⟩; omega
          have hs' := hsymm (D - s) hDm; rw [show D - (D - s) = s by omega] at hs'
          have hcast : (ε (D - s) : ℝ) = -(ε s : ℝ) := by exact_mod_cast hs'
          simp [s, hs0, hs_half, hne, hcast]; ring
        · intro k hk hkD; rw [sum_sin_mul_sin_two_pi_div hEven hD hk m]
          rcases Finset.mem_Icc.mp hk with ⟨_, hk2⟩
          simp [s, hs0, hs_half, show k ≠ s by omega, hkD]
        · exact fun h ↦ absurd hDm h

/-- Discrete Parseval identity for `prop2BaseSine D ε` on `{2πr / D : 0 ≤ r < D}`. -/
theorem prop2BaseSine_sum_sq_eq {D : ℕ} {ε : ℕ → ℤ} (hEven : Even D) (hD : 2 ≤ D)
    (hsymm : ∀ m ∈ Finset.Icc 1 (D / 2), ε m = -ε (D - m)) :
    ∑ r ∈ Finset.range D, (prop2BaseSine D ε (2 * Real.pi * r / D)) ^ 2 =
      2 * (D : ℝ) * ∑ m ∈ Finset.Icc 1 (D / 2), (ε m : ℝ) ^ 2 := by
  have hexp : ∀ r : ℕ, (prop2BaseSine D ε (2 * Real.pi * r / D)) ^ 2 =
      4 * ∑ m ∈ Finset.Icc 1 (D / 2), (ε m : ℝ) * ∑ k ∈ Finset.Icc 1 (D / 2), (ε k : ℝ) *
        (Real.sin ((k : ℝ) * (2 * Real.pi * r / D)) *
          Real.sin ((m : ℝ) * (2 * Real.pi * r / D))) := fun r ↦ by
    rw [prop2BaseSine_apply, mul_pow, sq (∑ _ ∈ _, _), Finset.sum_mul_sum,
      show (2 : ℝ) ^ 2 = 4 by norm_num]; congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hexp, ← Finset.mul_sum]; rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_eps_sin_orthog hEven hD hsymm m]
  rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
  simp [Nat.mod_eq_of_lt (by omega : m < D), show m ≠ 0 by omega]; ring

/-- Non-vanishing of `prop2BaseSine D ε` at some grid point `γ_r = 2πr / D` (`r < D`). -/
theorem exists_prop2BaseSine_ne_zero {D : ℕ} {ε : ℕ → ℤ} (hEven : Even D) (hD : 2 ≤ D)
    (hne : ∃ m ∈ Finset.Icc 1 (D / 2), ε m ≠ 0)
    (hmem : ∀ m ∈ Finset.Icc 1 (D / 2), ε m ∈ ({-1, 0, 1} : Set ℤ))
    (hsymm : ∀ m ∈ Finset.Icc 1 (D / 2), ε m = -ε (D - m)) :
    ∃ r < D, prop2BaseSine D ε (2 * Real.pi * r / D) ≠ 0 ∧
      Real.sqrt 2 ≤ |prop2BaseSine D ε (2 * Real.pi * r / D)| ∧
      |prop2BaseSine D ε (2 * Real.pi * r / D)| ≤ D := by
  rcases hne with ⟨m₀, hm₀, hε₀⟩; have hm' := hmem m₀ hm₀
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm'
  have hsq1 : (ε m₀ : ℝ) ^ 2 = 1 := by
    rcases hm' with h | h | h <;> [simp [h]; exact absurd h hε₀; simp [h]]
  have hsum_ge : 2 * (D : ℝ) ≤
      ∑ r ∈ Finset.range D, (prop2BaseSine D ε (2 * Real.pi * r / D)) ^ 2 := by
    rw [prop2BaseSine_sum_sq_eq hEven hD hsymm]
    have h1 : (1 : ℝ) ≤ ∑ m ∈ Finset.Icc 1 (D / 2), (ε m : ℝ) ^ 2 :=
      hsq1 ▸ Finset.single_le_sum (f := fun m ↦ (ε m : ℝ) ^ 2) (fun _ _ ↦ sq_nonneg _) hm₀
    nlinarith [show (0 : ℝ) ≤ 2 * (D : ℝ) by positivity]
  have hex : ∃ r ∈ Finset.range D, 2 ≤ (prop2BaseSine D ε (2 * Real.pi * r / D)) ^ 2 := by
    by_contra h; push Not at h
    have hlt := Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩ h
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt; linarith
  rcases hex with ⟨r, hr, hr2⟩
  refine ⟨r, Finset.mem_range.mp hr, fun hz ↦ by rw [hz] at hr2; norm_num at hr2, ?_,
    prop2BaseSine_abs_le hmem _⟩
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hr2

/-- Shifted sine-difference polynomial
`s(t) = ∑_{m ∈ Λ} (-2 ε_{m mod D}) (sin(m t) - sin((m - p_m D) t))` in Proposition 2. -/
noncomputable def prop2ShiftSine (D : ℕ) (ε : ℕ → ℤ) (Λ : Finset ℕ) (pShift : ℕ → ℕ)
    (t : ℝ) : ℝ :=
  ∑ m ∈ Λ, ((-2 * ε (m % D) : ℤ) : ℝ) *
    (Real.sin (m * t) - Real.sin (((m : ℤ) - (pShift m : ℤ) * D) * t))

theorem prop2ShiftSine_def (D : ℕ) (ε : ℕ → ℤ) (Λ : Finset ℕ) (pShift : ℕ → ℕ) :
    prop2ShiftSine D ε Λ pShift = fun t ↦ ∑ m ∈ Λ, ((-2 * ε (m % D) : ℤ) : ℝ) *
      (Real.sin (m * t) - Real.sin (((m : ℤ) - (pShift m : ℤ) * D) * t)) := by
  rfl

@[simp]
theorem prop2ShiftSine_apply (D : ℕ) (ε : ℕ → ℤ) (Λ : Finset ℕ) (pShift : ℕ → ℕ) (t : ℝ) :
    prop2ShiftSine D ε Λ pShift t = ∑ m ∈ Λ, ((-2 * ε (m % D) : ℤ) : ℝ) *
      (Real.sin (m * t) - Real.sin (((m : ℤ) - (pShift m : ℤ) * D) * t)) := by
  rfl

/-- Maximum shift `p(N) = max(sup_{m ∈ Λ₁(N)} p₁(N, m), sup_{m ∈ Λ₂(N)} p₂(N, m))`. -/
def prop2PMax (Λ₁ Λ₂ : ℕ → Finset ℕ) (p₁ p₂ : ℕ → ℕ → ℕ) (N : ℕ) : ℕ :=
  max ((Λ₁ N).sup (p₁ N)) ((Λ₂ N).sup (p₂ N))

theorem prop2PMax_def (Λ₁ Λ₂ : ℕ → Finset ℕ) (p₁ p₂ : ℕ → ℕ → ℕ) :
    prop2PMax Λ₁ Λ₂ p₁ p₂ = fun N ↦ max ((Λ₁ N).sup (p₁ N)) ((Λ₂ N).sup (p₂ N)) := by
  rfl

@[simp]
theorem prop2PMax_apply (Λ₁ Λ₂ : ℕ → Finset ℕ) (p₁ p₂ : ℕ → ℕ → ℕ) (N : ℕ) :
    prop2PMax Λ₁ Λ₂ p₁ p₂ N = max ((Λ₁ N).sup (p₁ N)) ((Λ₂ N).sup (p₂ N)) := by
  rfl

private lemma shift_bd {D C r : ℕ} (hD : 2 ≤ D) (ε : ℕ → ℤ) {S : Finset ℕ} (hcard : S.card ≤ C)
    (pS : ℕ → ℕ) {c P t : ℝ} (hc : 0 < c) (hP : 0 < P)
    (ht : t ∈ Set.Ioo (2 * Real.pi * r / D - c / P) (2 * Real.pi * r / D + c / P)) :
    |prop2ShiftSine D ε S pS t| ≤ 2 * (∑ k ∈ Finset.range D, |(ε k : ℝ)|) * (C : ℝ) *
      (D : ℝ) * c * (((S.sup pS : ℕ) : ℝ) / P) := by
  let Mε : ℝ := ∑ k ∈ Finset.range D, |(ε k : ℝ)|
  have hMε0 : 0 ≤ Mε := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hD_ne : (D : ℝ) ≠ 0 := by positivity
  let γ : ℝ := 2 * Real.pi * (r : ℝ) / (D : ℝ)
  have hut : |t - γ| ≤ c / P := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let supP : ℝ := ((S.sup pS : ℕ) : ℝ)
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum
      (g := fun _ ↦ 2 * Mε * (D : ℝ) * c * (supP / P)) fun m hm ↦ ?_) ?_)
  · have hε_le : |(ε (m % D) : ℝ)| ≤ Mε := Finset.single_le_sum (f := fun k ↦ |(ε k : ℝ)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr (Nat.mod_lt m (by omega)))
    have hcoef : |((-2 * ε (m % D) : ℤ) : ℝ)| ≤ 2 * Mε := by
      push_cast; rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num)]; linarith
    have hang : (m : ℝ) * t = (((m : ℤ) - (pS m : ℤ) * D) * t +
        (pS m : ℝ) * (D : ℝ) * (t - γ)) + ((pS m * r : ℕ) : ℝ) * (2 * Real.pi) := by
      dsimp [γ]; push_cast; field_simp [hD_ne]; ring
    have hsin : |Real.sin ((m : ℝ) * t) - Real.sin (((m : ℤ) - (pS m : ℤ) * D) * t)| ≤
        (D : ℝ) * c * (supP / P) := by
      rw [hang, Real.sin_add_nat_mul_two_pi]; refine le_trans (abs_sin_sub_le _ _) ?_
      rw [show (((m : ℤ) - (pS m : ℤ) * D) * t + (pS m : ℝ) * (D : ℝ) * (t - γ)) -
        ((m : ℤ) - (pS m : ℤ) * D) * t = (pS m : ℝ) * (D : ℝ) * (t - γ) by ring,
        abs_mul, abs_of_nonneg (by positivity)]
      have hp_le : (pS m : ℝ) ≤ supP := Nat.cast_le.mpr (Finset.le_sup (f := pS) hm)
      calc _ ≤ supP * (D : ℝ) * (c / P) := by gcongr
        _ = (D : ℝ) * c * (supP / P) := by ring
    rw [abs_mul]; exact le_trans (mul_le_mul hcoef hsin (abs_nonneg _) (by positivity))
      (le_of_eq (by ring))
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity))
      (le_of_eq (by ring))

/-- Lemma 5 (`main.tex:612-624`): uniform smallness of `prop2ShiftSine` on shrinking intervals
`(γ_r - c / pMax(N), γ_r + c / pMax(N))` around `γ_r = 2πr / D`, and uniform `o(1)` truncation to
the heavy subsets `Λ₁Heavy(N) ⊆ Λ₁(N)` and `Λ₂Heavy(N) ⊆ Λ₂(N)`. -/
theorem s_jsmallneargamma {𝓝₁ : Set ℕ} {D C r : ℕ} (hD : 2 ≤ D) (ε : ℕ → ℤ)
    {Λ₁ Λ₂ Λ₁Heavy Λ₂Heavy : ℕ → Finset ℕ} {p₁ p₂ : ℕ → ℕ → ℕ}
    (hcard₁ : ∀ N ∈ 𝓝₁, (Λ₁ N).card ≤ C) (hcard₂ : ∀ N ∈ 𝓝₁, (Λ₂ N).card ≤ C)
    (hpMax : ∀ N ∈ 𝓝₁, 1 ≤ prop2PMax Λ₁ Λ₂ p₁ p₂ N)
    (hsub₁ : ∀ N ∈ 𝓝₁, Λ₁Heavy N ⊆ Λ₁ N) (hsub₂ : ∀ N ∈ 𝓝₁, Λ₂Heavy N ⊆ Λ₂ N)
    (hlight₁ : Filter.Tendsto
      (fun N ↦ (((Λ₁ N \ Λ₁Heavy N).sup (p₁ N) : ℕ) : ℝ) / (prop2PMax Λ₁ Λ₂ p₁ p₂ N : ℝ))
      (Filter.atTop ⊓ Filter.principal 𝓝₁) (nhds 0))
    (hlight₂ : Filter.Tendsto
      (fun N ↦ (((Λ₂ N \ Λ₂Heavy N).sup (p₂ N) : ℕ) : ℝ) / (prop2PMax Λ₁ Λ₂ p₁ p₂ N : ℝ))
      (Filter.atTop ⊓ Filter.principal 𝓝₁) (nhds 0)) :
    (∀ ρ > 0, ∃ c > 0, ∀ N ∈ 𝓝₁,
      ∀ t ∈ Set.Ioo (2 * Real.pi * r / D - c / prop2PMax Λ₁ Λ₂ p₁ p₂ N)
          (2 * Real.pi * r / D + c / prop2PMax Λ₁ Λ₂ p₁ p₂ N),
        |prop2ShiftSine D ε (Λ₁ N) (p₁ N) t| < ρ ∧
          |prop2ShiftSine D ε (Λ₂ N) (p₂ N) t| < ρ) ∧
    (∀ c > 0,
      Filter.Tendsto
        (fun N ↦ sSup {|prop2ShiftSine D ε (Λ₁ N) (p₁ N) t -
            prop2ShiftSine D ε (Λ₁Heavy N) (p₁ N) t| |
          t ∈ Set.Ioo (2 * Real.pi * r / D - c / prop2PMax Λ₁ Λ₂ p₁ p₂ N)
            (2 * Real.pi * r / D + c / prop2PMax Λ₁ Λ₂ p₁ p₂ N)})
        (Filter.atTop ⊓ Filter.principal 𝓝₁) (nhds 0) ∧
      Filter.Tendsto
        (fun N ↦ sSup {|prop2ShiftSine D ε (Λ₂ N) (p₂ N) t -
            prop2ShiftSine D ε (Λ₂Heavy N) (p₂ N) t| |
          t ∈ Set.Ioo (2 * Real.pi * r / D - c / prop2PMax Λ₁ Λ₂ p₁ p₂ N)
            (2 * Real.pi * r / D + c / prop2PMax Λ₁ Λ₂ p₁ p₂ N)})
        (Filter.atTop ⊓ Filter.principal 𝓝₁) (nhds 0)) := by
  let γ : ℝ := 2 * Real.pi * r / D; let pm := prop2PMax Λ₁ Λ₂ p₁ p₂
  let Mε : ℝ := ∑ k ∈ Finset.range D, |(ε k : ℝ)|
  have hMε0 : 0 ≤ Mε := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let K : ℝ := 2 * Mε * (C : ℝ) * (D : ℝ); have hK0 : 0 ≤ K := by positivity
  constructor
  · intro ρ hρ; refine ⟨ρ / (2 * (K + 1)), by positivity, fun N hN t ht ↦ ?_⟩
    have hP : (0 : ℝ) < pm N := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hpMax N hN))
    have hKc : K * (ρ / (2 * (K + 1))) < ρ := by
      have : K * (ρ / (2 * (K + 1))) ≤ ρ / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    have hb1 : (((Λ₁ N).sup (p₁ N) : ℕ) : ℝ) / pm N ≤ 1 :=
      (div_le_one hP).mpr (Nat.cast_le.mpr (le_max_left _ _))
    have hb2 : (((Λ₂ N).sup (p₂ N) : ℕ) : ℝ) / pm N ≤ 1 :=
      (div_le_one hP).mpr (Nat.cast_le.mpr (le_max_right _ _))
    have hcK : 0 ≤ K * (ρ / (2 * (K + 1))) := by positivity
    exact ⟨lt_of_le_of_lt (le_trans (shift_bd hD ε (hcard₁ N hN) (p₁ N) (by positivity) hP ht)
        (by nlinarith [mul_le_mul_of_nonneg_left hb1 hcK])) hKc,
      lt_of_le_of_lt (le_trans (shift_bd hD ε (hcard₂ N hN) (p₂ N) (by positivity) hP ht)
        (by nlinarith [mul_le_mul_of_nonneg_left hb2 hcK])) hKc⟩
  · intro c hc
    have hsq : ∀ (Λ ΛH : ℕ → Finset ℕ) (pS : ℕ → ℕ → ℕ),
        (∀ N ∈ 𝓝₁, (Λ N).card ≤ C) → (∀ N ∈ 𝓝₁, ΛH N ⊆ Λ N) →
        Filter.Tendsto (fun N ↦ (((Λ N \ ΛH N).sup (pS N) : ℕ) : ℝ) / (pm N : ℝ))
          (Filter.atTop ⊓ Filter.principal 𝓝₁) (nhds 0) →
        Filter.Tendsto (fun N ↦ sSup {|prop2ShiftSine D ε (Λ N) (pS N) t -
            prop2ShiftSine D ε (ΛH N) (pS N) t| | t ∈ Set.Ioo (γ - c / pm N) (γ + c / pm N)})
          (Filter.atTop ⊓ Filter.principal 𝓝₁) (nhds 0) := fun Λ ΛH pS hcard hsub hlight ↦ by
      have hcell : ∀ N ∈ 𝓝₁, 0 ≤ sSup {|prop2ShiftSine D ε (Λ N) (pS N) t -
            prop2ShiftSine D ε (ΛH N) (pS N) t| | t ∈ Set.Ioo (γ - c / pm N) (γ + c / pm N)} ∧
          sSup {|prop2ShiftSine D ε (Λ N) (pS N) t - prop2ShiftSine D ε (ΛH N) (pS N) t| |
            t ∈ Set.Ioo (γ - c / pm N) (γ + c / pm N)} ≤
          (K * c) * ((((Λ N \ ΛH N).sup (pS N) : ℕ) : ℝ) / (pm N : ℝ)) := fun N hN ↦ by
        have hP : (0 : ℝ) < pm N := by have := hpMax N hN; positivity
        have hγ : γ ∈ Set.Ioo (γ - c / pm N) (γ + c / pm N) := by
          have := div_pos hc hP; exact ⟨by linarith, by linarith⟩
        have hbnd : ∀ x ∈ {|prop2ShiftSine D ε (Λ N) (pS N) t -
            prop2ShiftSine D ε (ΛH N) (pS N) t| | t ∈ Set.Ioo (γ - c / pm N) (γ + c / pm N)},
            x ≤ (K * c) * ((((Λ N \ ΛH N).sup (pS N) : ℕ) : ℝ) / (pm N : ℝ)) := by
          rintro _ ⟨t, ht, rfl⟩
          rw [show prop2ShiftSine D ε (Λ N) (pS N) t - prop2ShiftSine D ε (ΛH N) (pS N) t =
            prop2ShiftSine D ε (Λ N \ ΛH N) (pS N) t from
              (Finset.sum_sdiff_eq_sub (hsub N hN)).symm]
          exact shift_bd hD ε (le_trans (Finset.card_le_card sdiff_subset) (hcard N hN))
            (pS N) hc hP ht
        exact ⟨le_trans (abs_nonneg _) (le_csSup ⟨_, hbnd⟩ ⟨_, hγ, rfl⟩),
          csSup_le ⟨_, ⟨_, hγ, rfl⟩⟩ hbnd⟩
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using hlight.const_mul (K * c))
        (Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun N hN ↦
          (hcell N hN).1))
        (Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun N hN ↦
          (hcell N hN).2))
    exact ⟨hsq Λ₁ Λ₁Heavy p₁ hcard₁ hsub₁ hlight₁, hsq Λ₂ Λ₂Heavy p₂ hcard₂ hsub₂ hlight₂⟩

end

end Papers.arxiv_2312_04454
