module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger,
   "Explicit Expressions for Moments of the Duration of a 3-Player Gambler's Ruin",
   arXiv:2309.08762 (arXiv:2309.08762v1), https://arxiv.org/abs/2309.08762. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2309_08762.ThreePlayerLeadPoly
public import Papers.arxiv_2309_08762.TwoPlayerAsymptotics

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.NormNum.NatFactorial

/-!
# Equal-Capital Asymptotics of Three-Player Gambler's Ruin Moments

This module establishes the equal-capital (`A = B = C = a → ∞`) asymptotic limits of the binomial,
raw, central, and scaled central moments of the fair three-player gambler's ruin duration
`D(a, a, a)` from `arXiv:2309.08762v1` up to order `15`, together with exact closed-form limits,
half-ULP decimal verifications for `r = 3..15`, and strict comparisons of the three-player
limiting skewness and kurtosis against the two-player counterparts.

Combining the continuous `(e₂, e₃)` Poisson polynomial certificates `H_i` (`0 ≤ i ≤ 15`) and the
universal six-neighbor discrete Laplacian and averaging defect bounds from `ThreePlayerLeadPoly`
with the discrete Poisson comparison principle (`threePlayer_poisson_comparison`), we prove by
induction on `i ≤ 15` that `threePlayerBinomMoment A B C i` agrees with its homogeneous leading
approximation `(A + B + C)^(2i) * H_i(normE2 A B C, normE3 A B C)` up to
`O((A + B + C)^(2i - 2))`. Specializing to the equal-capital diagonal `A = B = C = a` yields the
limits of all binomial, raw, central, and scaled central moments for `0 ≤ i ≤ 15` under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2309_08762.threePlayerScaledCentralMoment`: scaled `i`-th central moment
  `m_i / m_2^(i / 2)` for three players.
* `Papers.arxiv_2309_08762.threePlayerLeadApprox`,
  `Papers.arxiv_2309_08762.threePlayerBinomMoment_approx`: continuous homogeneous leading
  approximation and uniform `O((A + B + C)^(2i - 2))` discrete-to-continuous error bound for
  `i ≤ 15`.
* `Papers.arxiv_2309_08762.threePlayerRawLimitQ`,
  `Papers.arxiv_2309_08762.threePlayerCentralLimitQ`,
  `Papers.arxiv_2309_08762.threePlayerScaledLimit`: exact limiting moment constants.
* `Papers.arxiv_2309_08762.tendsto_threePlayerBinomMoment_diag_div`,
  `Papers.arxiv_2309_08762.tendsto_threePlayerRawMoment_diag_div`,
  `Papers.arxiv_2309_08762.tendsto_threePlayerCentralMoment_diag_div`,
  `Papers.arxiv_2309_08762.tendsto_threePlayerScaledCentralMoment_diag`: equal-capital limit
  theorems for `0 ≤ i ≤ 15`.
* `Papers.arxiv_2309_08762.threePlayerScaledLimit_three` through
  `Papers.arxiv_2309_08762.threePlayerScaledLimit_fifteen`, matching `*_approx` half-ULP decimal
  bounds, and `Papers.arxiv_2309_08762.threePlayerScaledLimit_three_lt_twoPlayer`,
  `Papers.arxiv_2309_08762.threePlayerScaledLimit_four_lt_twoPlayer`.

## Source correspondence

* `main.tex` lines 388–413 (equal-capital mean and variance,
  limiting scaled central moments for `r = 3..15`, limiting skewness and kurtosis, and comparison
  with the two-player case).
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2309_08762

section ScaledCentralMoment

/-- Scaled `i`-th central moment `m_i(D(A, B, C)) / m_2(D(A, B, C))^(i / 2)` for the three-player
fair gambler's ruin duration. -/
noncomputable def threePlayerScaledCentralMoment (A B C i : ℕ) : ℝ :=
  threePlayerCentralMoment A B C i / (threePlayerCentralMoment A B C 2) ^ ((i : ℝ) / 2)

/-- Definitional unfolding of `threePlayerScaledCentralMoment`. -/
theorem threePlayerScaledCentralMoment_def (A B C i : ℕ) :
    threePlayerScaledCentralMoment A B C i =
      threePlayerCentralMoment A B C i / (threePlayerCentralMoment A B C 2) ^ ((i : ℝ) / 2) :=
  (rfl)

private lemma threePlayerBinomMoment_one_eq (A B C : ℕ) :
    threePlayerBinomMoment A B C 1 =
      if A + B + C = 0 then 0 else (3 * (A : ℝ) * B * C) / ((A : ℝ) + B + C) := by
  symm
  refine threePlayerBinomMoment_unique (i := 1) one_pos
    (g := fun a b c ↦
      if a + b + c = 0 then 0 else (3 * (a : ℝ) * b * c) / ((a : ℝ) + b + c)) ?_ ?_ A B C
  · intro a b c h; rcases h with rfl | rfl | rfl <;> simp
  · intro a b c ha hb hc
    simp only [Nat.sub_self, threePlayerBinomMoment_zero]
    have h0 : a + b + c ≠ 0 := by omega
    have h1 : (a + 1) + (b - 1) + c ≠ 0 := by omega
    have h2 : (a - 1) + (b + 1) + c ≠ 0 := by omega
    have h3 : (a + 1) + b + (c - 1) ≠ 0 := by omega
    have h4 : (a - 1) + b + (c + 1) ≠ 0 := by omega
    have h5 : a + (b + 1) + (c - 1) ≠ 0 := by omega
    have h6 : a + (b - 1) + (c + 1) ≠ 0 := by omega
    simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte]
    rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_sub (by omega : 1 ≤ b),
      Nat.cast_sub (by omega : 1 ≤ c)]
    push_cast
    set M : ℝ := (a : ℝ) + b + c
    have hM : M ≠ 0 := by positivity
    rw [show (a : ℝ) + 1 + ((b : ℝ) - 1) + c = M by dsimp only [M]; ring,
      show (a : ℝ) - 1 + ((b : ℝ) + 1) + c = M by dsimp only [M]; ring,
      show (a : ℝ) + 1 + b + ((c : ℝ) - 1) = M by dsimp only [M]; ring,
      show (a : ℝ) - 1 + b + ((c : ℝ) + 1) = M by dsimp only [M]; ring,
      show (a : ℝ) + ((b : ℝ) + 1) + ((c : ℝ) - 1) = M by dsimp only [M]; ring,
      show (a : ℝ) + ((b : ℝ) - 1) + ((c : ℝ) + 1) = M by dsimp only [M]; ring]
    field_simp [hM]; dsimp only [M]; ring

private lemma threePlayerRawMoment_one_diag_eq (a : ℕ) :
    threePlayerRawMoment a a a 1 = (a : ℝ) ^ 2 := by
  rw [threePlayerRawMoment_eq_stirling, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.stirlingSecond_self, Nat.factorial_one, Nat.cast_one, mul_one, one_mul,
    threePlayerBinomMoment_one_eq]
  have hs0 : Nat.stirlingSecond 1 0 = 0 := rfl
  rw [hs0]; simp only [Nat.cast_zero, zero_mul, zero_add]
  rcases a with _ | n
  · simp
  · have hn0 : n + 1 + (n + 1) + (n + 1) ≠ 0 := by omega
    have hpos : (((n + 1 : ℕ) : ℝ) + (n + 1 : ℕ) + (n + 1 : ℕ)) ≠ 0 := by positivity
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn0]; field_simp [hpos]; ring

private lemma threePlayerBinomMoment_one_le_sum_sq (A B C : ℕ) :
    threePlayerBinomMoment A B C 1 ≤ ((A : ℝ) + B + C) ^ 2 := by
  rw [threePlayerBinomMoment_one_eq]
  split_ifs with h0
  · positivity
  · have hMpos : (0 : ℝ) < (A : ℝ) + B + C := by exact_mod_cast Nat.pos_of_ne_zero h0
    rw [div_le_iff₀ hMpos]
    nlinarith [Nat.cast_nonneg (α := ℝ) A, Nat.cast_nonneg (α := ℝ) B, Nat.cast_nonneg (α := ℝ) C,
      sq_nonneg ((A : ℝ) - B), sq_nonneg ((B : ℝ) - C), sq_nonneg ((C : ℝ) - A)]

end ScaledCentralMoment

section DiscreteApproximation

/-- Leading homogeneous continuous approximation `(A + B + C)^(2i) * H_i(normE2, normE3)` to the
`i`-th three-player binomial moment `f_i(A, B, C)`. -/
noncomputable def threePlayerLeadApprox (i : ℕ) (A B C : ℕ) : ℝ :=
  (((A : ℝ) + B + C) ^ (2 * i)) * evalE23 (threePlayerLeadPoly i) (normE2 A B C) (normE3 A B C)

/-- Definitional unfolding of `threePlayerLeadApprox`. -/
theorem threePlayerLeadApprox_def (i : ℕ) (A B C : ℕ) :
    threePlayerLeadApprox i A B C =
      (((A : ℝ) + B + C) ^ (2 * i)) *
        evalE23 (threePlayerLeadPoly i) (normE2 A B C) (normE3 A B C) := (rfl)

private lemma threePlayerLeadApprox_zero (A B C : ℕ) :
    threePlayerLeadApprox 0 A B C = 1 := by
  simp [threePlayerLeadApprox_def, threePlayerLeadPoly_zero]

private lemma threePlayerLeadApprox_of_boundary {i A B C : ℕ} (h1 : 1 ≤ i) (h15 : i ≤ 15)
    (h : A = 0 ∨ B = 0 ∨ C = 0) : threePlayerLeadApprox i A B C = 0 := by
  rw [threePlayerLeadApprox_def, normE3_eq_zero_of_boundary h,
    evalE23_zero_right_of_divE3 (threePlayerLeadPoly_divE3 h1 h15), mul_zero]

private lemma threePlayerLeadApprox_diag (i : ℕ) {a : ℕ} (ha : 0 < a) :
    threePlayerLeadApprox i a a a = (threePlayerLeadDiagQ i : ℝ) * (a : ℝ) ^ (2 * i) := by
  rw [threePlayerLeadApprox_def, evalE23_threePlayerLeadPoly_diag i ha]

private noncomputable def sixAvg (g : ℕ → ℕ → ℕ → ℝ) (a b c : ℕ) : ℝ :=
  (1 / 6 : ℝ) * (g (a + 1) (b - 1) c + g (a - 1) (b + 1) c +
    g (a + 1) b (c - 1) + g (a - 1) b (c + 1) +
    g a (b + 1) (c - 1) + g a (b - 1) (c + 1))

private lemma abs_sixAvg_le {g : ℕ → ℕ → ℕ → ℝ} {a b c : ℕ} {B : ℝ}
    (h1 : |g (a + 1) (b - 1) c| ≤ B) (h2 : |g (a - 1) (b + 1) c| ≤ B)
    (h3 : |g (a + 1) b (c - 1)| ≤ B) (h4 : |g (a - 1) b (c + 1)| ≤ B)
    (h5 : |g a (b + 1) (c - 1)| ≤ B) (h6 : |g a (b - 1) (c + 1)| ≤ B) :
    |sixAvg g a b c| ≤ B := by
  dsimp only [sixAvg]
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
  linarith [abs_add_le (g (a + 1) (b - 1) c + g (a - 1) (b + 1) c + g (a + 1) b (c - 1) +
      g (a - 1) b (c + 1) + g a (b + 1) (c - 1)) (g a (b - 1) (c + 1)),
    abs_add_le (g (a + 1) (b - 1) c + g (a - 1) (b + 1) c + g (a + 1) b (c - 1) +
      g (a - 1) b (c + 1)) (g a (b + 1) (c - 1)),
    abs_add_le (g (a + 1) (b - 1) c + g (a - 1) (b + 1) c + g (a + 1) b (c - 1))
      (g (a - 1) b (c + 1)),
    abs_add_le (g (a + 1) (b - 1) c + g (a - 1) (b + 1) c) (g (a + 1) b (c - 1)),
    abs_add_le (g (a + 1) (b - 1) c) (g (a - 1) (b + 1) c)]

private lemma threePlayerLeadApprox_sixAvg_eq (k : ℕ) {M a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a + b + c = M) :
    sixAvg (threePlayerLeadApprox k) a b c =
      (M : ℝ) ^ (2 * k) *
        sixAvg (fun x y z ↦ evalE23 (threePlayerLeadPoly k) (normE2 x y z) (normE3 x y z))
          a b c := by
  have h1 : ((a + 1 : ℕ) : ℝ) + ((b - 1 : ℕ) : ℝ) + c = (M : ℝ) := by exact_mod_cast (by omega)
  have h2 : ((a - 1 : ℕ) : ℝ) + ((b + 1 : ℕ) : ℝ) + c = (M : ℝ) := by exact_mod_cast (by omega)
  have h3 : ((a + 1 : ℕ) : ℝ) + b + ((c - 1 : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast (by omega)
  have h4 : ((a - 1 : ℕ) : ℝ) + b + ((c + 1 : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast (by omega)
  have h5 : (a : ℝ) + ((b + 1 : ℕ) : ℝ) + ((c - 1 : ℕ) : ℝ) = (M : ℝ) := by
    exact_mod_cast (by omega)
  have h6 : (a : ℝ) + ((b - 1 : ℕ) : ℝ) + ((c + 1 : ℕ) : ℝ) = (M : ℝ) := by
    exact_mod_cast (by omega)
  simp only [sixAvg, threePlayerLeadApprox_def, h1, h2, h3, h4, h5, h6]; ring

/-- **Uniform discrete-to-continuous approximation theorem** for `i ≤ 15`: the three-player
binomial moment `f_i(A, B, C)` agrees with `(A + B + C)^(2i) * H_i(normE2 A B C, normE3 A B C)`
up to `O((A + B + C)^(2i - 2))` uniformly over all `A, B, C : ℕ`. -/
theorem threePlayerBinomMoment_approx {i : ℕ} (hi : i ≤ 15) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ A B C : ℕ,
      |threePlayerBinomMoment A B C i - threePlayerLeadApprox i A B C| ≤
        K * (((A : ℝ) + B + C) ^ (2 * i - 2)) := by
  induction i with
  | zero => exact ⟨0, le_rfl, fun A B C ↦ by simp [threePlayerLeadApprox_zero]⟩
  | succ j ih =>
      obtain ⟨K_ih, hK_ih, h_ih⟩ := ih (by omega)
      obtain ⟨K₁, hK₁, h_lap⟩ := evalE23_discrete_laplacian_bound (threePlayerLeadPoly (j + 1))
      obtain ⟨K₂, hK₂, h_avg⟩ := evalE23_discrete_avg_sub_bound (threePlayerLeadPoly j)
      refine ⟨K_ih + K₂ + K₁, by positivity, fun A B C ↦ ?_⟩
      set M : ℕ := A + B + C
      let e : ℕ → ℕ → ℕ → ℝ := fun a b c ↦
        threePlayerBinomMoment a b c (j + 1) - threePlayerLeadApprox (j + 1) a b c
      have hbdry : ∀ a b c : ℕ, a = 0 ∨ b = 0 ∨ c = 0 → e a b c = 0 := fun a b c habc ↦ by
        dsimp only [e]
        rw [threePlayerBinomMoment_of_boundary habc (by omega),
          threePlayerLeadApprox_of_boundary (by omega) hi habc, sub_zero]
      by_cases hbdry_top : A = 0 ∨ B = 0 ∨ C = 0
      · change |e A B C| ≤ _; rw [hbdry A B C hbdry_top, abs_zero]; positivity
      have hM_pos_nat : 0 < M := by dsimp only [M]; omega
      have hM_ne_R : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM_pos_nat).ne'
      have hstep : ∀ a b c : ℕ, a + b + c = M → 0 < a → 0 < b → 0 < c →
          |e a b c - (1 / 6 : ℝ) * (e (a + 1) (b - 1) c + e (a - 1) (b + 1) c +
              e (a + 1) b (c - 1) + e (a - 1) b (c + 1) +
              e a (b + 1) (c - 1) + e a (b - 1) (c + 1))| ≤
            (K_ih + K₂ + K₁) * ((M : ℝ) ^ (2 * j) / (M : ℝ) ^ 2) := fun a b c habc ha hb hc ↦ by
        have hsum0 : (a : ℝ) + b + c = (M : ℝ) := by exact_mod_cast habc
        set tA : ℝ := sixAvg (fun x y z ↦
          threePlayerBinomMoment x y z j - threePlayerLeadApprox j x y z) a b c
        set tB : ℝ := sixAvg (threePlayerLeadApprox j) a b c - threePlayerLeadApprox j a b c
        set tC : ℝ := (threePlayerLeadApprox (j + 1) a b c -
          sixAvg (threePlayerLeadApprox (j + 1)) a b c) - threePlayerLeadApprox j a b c
        have hdecomp : e a b c - sixAvg e a b c = tA + tB - tC := by
          have hf := threePlayerBinomMoment_step (i := j + 1) ha hb hc (by omega)
          rw [Nat.add_sub_cancel] at hf; dsimp only [e, tA, tB, tC, sixAvg]; linarith
        have hA : |tA| ≤ K_ih * ((M : ℝ) ^ (2 * j) / (M : ℝ) ^ 2) := by
          rcases j with _ | m
          · dsimp only [tA, sixAvg]
            simp only [threePlayerBinomMoment_zero, threePlayerLeadApprox_zero, sub_self,
              add_zero, mul_zero, abs_zero]
            positivity
          · have hnbr : ∀ x y z : ℕ, x + y + z = M →
                |threePlayerBinomMoment x y z (m + 1) - threePlayerLeadApprox (m + 1) x y z| ≤
                  K_ih * ((M : ℝ) ^ (2 * (m + 1)) / (M : ℝ) ^ 2) := fun x y z hxyz ↦ by
              have hb := h_ih x y z
              rw [show 2 * (m + 1) - 2 = 2 * m by omega,
                (by exact_mod_cast hxyz : (x : ℝ) + y + z = (M : ℝ)),
                show (M : ℝ) ^ (2 * m) = (M : ℝ) ^ (2 * (m + 1)) / (M : ℝ) ^ 2 by
                  rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; field_simp [hM_ne_R]] at hb
              exact hb
            exact abs_sixAvg_le (hnbr _ _ _ (by omega)) (hnbr _ _ _ (by omega))
              (hnbr _ _ _ (by omega)) (hnbr _ _ _ (by omega))
              (hnbr _ _ _ (by omega)) (hnbr _ _ _ (by omega))
        have hB : |tB| ≤ K₂ * ((M : ℝ) ^ (2 * j) / (M : ℝ) ^ 2) := by
          have hbavg := h_avg a b c ha hb hc; rw [hsum0] at hbavg
          dsimp only [tB]
          rw [threePlayerLeadApprox_sixAvg_eq j ha hb hc habc, threePlayerLeadApprox_def, hsum0,
            ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
          calc
            _ ≤ (M : ℝ) ^ (2 * j) * (K₂ / (M : ℝ) ^ 2) :=
                  mul_le_mul_of_nonneg_left hbavg (by positivity)
            _ = K₂ * ((M : ℝ) ^ (2 * j) / (M : ℝ) ^ 2) := by ring
        have hC : |tC| ≤ K₁ * ((M : ℝ) ^ (2 * j) / (M : ℝ) ^ 2) := by
          have hblap := h_lap a b c ha hb hc
          rw [hsum0, threePlayerLeadPoly_lap_eq (by omega) hi, Nat.add_sub_cancel] at hblap
          have hpow2 : (M : ℝ) ^ (2 * (j + 1)) / (M : ℝ) ^ 2 = (M : ℝ) ^ (2 * j) := by
            rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add]; field_simp [hM_ne_R]
          dsimp only [tC]
          rw [threePlayerLeadApprox_sixAvg_eq (j + 1) ha hb hc habc,
            threePlayerLeadApprox_def, threePlayerLeadApprox_def, hsum0,
            show (M : ℝ) ^ (2 * (j + 1)) *
                  evalE23 (threePlayerLeadPoly (j + 1)) (normE2 a b c) (normE3 a b c) -
                (M : ℝ) ^ (2 * (j + 1)) *
                  sixAvg (fun x y z ↦ evalE23 (threePlayerLeadPoly (j + 1))
                    (normE2 x y z) (normE3 x y z)) a b c -
                (M : ℝ) ^ (2 * j) *
                  evalE23 (threePlayerLeadPoly j) (normE2 a b c) (normE3 a b c) =
              (M : ℝ) ^ (2 * (j + 1)) *
                ((evalE23 (threePlayerLeadPoly (j + 1)) (normE2 a b c) (normE3 a b c) -
                  sixAvg (fun x y z ↦ evalE23 (threePlayerLeadPoly (j + 1))
                    (normE2 x y z) (normE3 x y z)) a b c) -
                evalE23 (threePlayerLeadPoly j) (normE2 a b c) (normE3 a b c) / (M : ℝ) ^ 2) by
              rw [← hpow2]; ring,
            abs_mul, abs_of_nonneg (by positivity)]
          calc
            _ ≤ (M : ℝ) ^ (2 * (j + 1)) * (K₁ / (M : ℝ) ^ 4) :=
                  mul_le_mul_of_nonneg_left hblap (by positivity)
            _ = K₁ * ((M : ℝ) ^ (2 * j) / (M : ℝ) ^ 2) := by
                  rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add]; field_simp [hM_ne_R]
        change |e a b c - sixAvg e a b c| ≤ _
        rw [hdecomp]; linarith [abs_sub (tA + tB) tC, abs_add_le tA tB]
      have hcmp := threePlayer_poisson_comparison hbdry hstep (A := A) (B := B) (C := C) rfl
      have hMcast : (M : ℝ) = (A : ℝ) + B + C := by exact_mod_cast (rfl : M = A + B + C)
      have hABle : threePlayerBinomMoment A B C 1 ≤ (M : ℝ) ^ 2 := by
        rw [hMcast]; exact threePlayerBinomMoment_one_le_sum_sq A B C
      rw [show 2 * (j + 1) - 2 = 2 * j by omega, ← hMcast]
      calc
        |e A B C| ≤ (K_ih + K₂ + K₁) * ((M : ℝ) ^ (2 * j) / (M : ℝ) ^ 2) *
            threePlayerBinomMoment A B C 1 := hcmp
        _ ≤ (K_ih + K₂ + K₁) * ((M : ℝ) ^ (2 * j) / (M : ℝ) ^ 2) * (M : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hABle (by positivity)
        _ = (K_ih + K₂ + K₁) * (M : ℝ) ^ (2 * j) := by field_simp [hM_ne_R]

end DiscreteApproximation

section EqualCapitalLimits

/-- Limiting normalized raw moment `lim_{a → ∞} E[D(a, a, a)^i] / a^(2i)` for `0 ≤ i ≤ 15`. -/
def threePlayerRawLimitQ (i : ℕ) : ℚ := (i.factorial : ℚ) * threePlayerLeadDiagQ i

/-- Definitional unfolding of `threePlayerRawLimitQ`. -/
theorem threePlayerRawLimitQ_def (i : ℕ) :
    threePlayerRawLimitQ i = (i.factorial : ℚ) * threePlayerLeadDiagQ i := (rfl)

/-- Limiting normalized central moment `lim_{a → ∞} m_i(D(a, a, a)) / a^(2i)` for `0 ≤ i ≤ 15`. -/
def threePlayerCentralLimitQ (i : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (i + 1),
    (i.choose j : ℚ) * (-1 : ℚ) ^ (i - j) * threePlayerRawLimitQ j

/-- Definitional unfolding of `threePlayerCentralLimitQ`. -/
theorem threePlayerCentralLimitQ_def (i : ℕ) :
    threePlayerCentralLimitQ i =
      ∑ j ∈ Finset.range (i + 1),
        (i.choose j : ℚ) * (-1 : ℚ) ^ (i - j) * threePlayerRawLimitQ j := (rfl)

/-- Limiting scaled central moment `lim_{a → ∞} m_i(D(a, a, a)) / m_2(D(a, a, a))^(i / 2)` for
`0 ≤ i ≤ 15`. -/
noncomputable def threePlayerScaledLimit (i : ℕ) : ℝ :=
  (threePlayerCentralLimitQ i : ℝ) / ((1 / 2 : ℝ) ^ ((i : ℝ) / 2))

/-- Definitional unfolding of `threePlayerScaledLimit`. -/
theorem threePlayerScaledLimit_def (i : ℕ) :
    threePlayerScaledLimit i =
      (threePlayerCentralLimitQ i : ℝ) / ((1 / 2 : ℝ) ^ ((i : ℝ) / 2)) := (rfl)

private lemma tendsto_sum_range_three {n : ℕ} {f : ℕ → ℕ → ℝ} {L : ℕ → ℝ}
    (hf : ∀ j < n, Tendsto (f j) atTop (𝓝 (L j))) :
    Tendsto (fun a ↦ ∑ j ∈ Finset.range n, f j a) atTop (𝓝 (∑ j ∈ Finset.range n, L j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [Finset.sum_range_succ]
      exact (ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)).add (hf n (Nat.lt_succ_self n))

private lemma tendsto_const_div_nat_pow_pos_three (c : ℝ) {k : ℕ} (hk : 0 < k) :
    Tendsto (fun a : ℕ ↦ c / (a : ℝ) ^ k) atTop (𝓝 0) := by
  have hpow : Tendsto (fun a : ℕ ↦ (a : ℝ) ^ k) atTop atTop :=
    (tendsto_pow_atTop hk.ne').comp tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun a : ℕ ↦ c * ((a : ℝ) ^ k)⁻¹) atTop (𝓝 (c * 0)) :=
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hpow)
  simpa only [div_eq_mul_inv, mul_zero] using hmul

/-- **Equal-capital binomial moment limit**: for every `i ≤ 15`,
`f_i(a, a, a) / a^(2i) → threePlayerLeadDiagQ i` as `a → ∞`. -/
theorem tendsto_threePlayerBinomMoment_diag_div {i : ℕ} (hi : i ≤ 15) :
    Tendsto (fun a : ℕ ↦ threePlayerBinomMoment a a a i / (a : ℝ) ^ (2 * i))
      atTop (𝓝 (threePlayerLeadDiagQ i : ℝ)) := by
  cases i with
  | zero => simp [threePlayerLeadDiagQ_0]
  | succ j =>
      obtain ⟨K, hK, hbound⟩ := threePlayerBinomMoment_approx hi
      rw [Metric.tendsto_atTop]
      have hzero := Metric.tendsto_atTop.mp
        (tendsto_const_div_nat_pow_pos_three (K * (3 : ℝ) ^ (2 * j)) (k := 2) (by norm_num))
      intro ε hε
      obtain ⟨N, hN⟩ := hzero ε hε
      refine ⟨max N 1, fun a ha ↦ ?_⟩
      have ha1 : 1 ≤ a := le_of_max_le_right ha
      have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
      have hpow_pos : (0 : ℝ) < (a : ℝ) ^ (2 * (j + 1)) := by positivity
      rw [Real.dist_eq, show threePlayerBinomMoment a a a (j + 1) / (a : ℝ) ^ (2 * (j + 1)) -
          (threePlayerLeadDiagQ (j + 1) : ℝ) =
          (threePlayerBinomMoment a a a (j + 1) - threePlayerLeadApprox (j + 1) a a a) /
            (a : ℝ) ^ (2 * (j + 1)) by
              rw [threePlayerLeadApprox_diag (j + 1) (by omega : 0 < a)]; field_simp,
        abs_div, abs_of_pos hpow_pos]
      have hb := hbound a a a
      rw [show 2 * (j + 1) - 2 = 2 * j by omega,
        show (a : ℝ) + a + a = 3 * (a : ℝ) by ring, mul_pow] at hb
      have hdiv : |threePlayerBinomMoment a a a (j + 1) - threePlayerLeadApprox (j + 1) a a a| /
          (a : ℝ) ^ (2 * (j + 1)) ≤ K * (3 : ℝ) ^ (2 * j) / (a : ℝ) ^ 2 := by
        calc
          _ ≤ (K * ((3 : ℝ) ^ (2 * j) * (a : ℝ) ^ (2 * j))) / (a : ℝ) ^ (2 * (j + 1)) :=
                div_le_div_of_nonneg_right hb hpow_pos.le
          _ = K * (3 : ℝ) ^ (2 * j) / (a : ℝ) ^ 2 := by
                rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add]; field_simp
      have hlt := hN a (le_of_max_le_left ha)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      exact lt_of_le_of_lt hdiv hlt

/-- **Equal-capital raw moment limit**: for every `i ≤ 15`,
`E[D(a, a, a)^i] / a^(2i) → threePlayerRawLimitQ i` as `a → ∞`. -/
theorem tendsto_threePlayerRawMoment_diag_div {i : ℕ} (hi : i ≤ 15) :
    Tendsto (fun a : ℕ ↦ threePlayerRawMoment a a a i / (a : ℝ) ^ (2 * i))
      atTop (𝓝 (threePlayerRawLimitQ i : ℝ)) := by
  have hev : ∀ᶠ a : ℕ in atTop,
      threePlayerRawMoment a a a i / (a : ℝ) ^ (2 * i) =
        (∑ j ∈ Finset.range i,
          (Nat.stirlingSecond i j : ℝ) * (j.factorial : ℝ) *
            (threePlayerBinomMoment a a a j / (a : ℝ) ^ (2 * j)) *
            ((1 : ℝ) / (a : ℝ) ^ (2 * (i - j)))) +
        (i.factorial : ℝ) * (threePlayerBinomMoment a a a i / (a : ℝ) ^ (2 * i)) := by
    filter_upwards [eventually_ge_atTop 1] with a ha
    have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
    rw [threePlayerRawMoment_eq_stirling, Finset.sum_range_succ, add_div, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≤ i := le_of_lt (Finset.mem_range.mp hj)
      rw [show (a : ℝ) ^ (2 * i) = (a : ℝ) ^ (2 * j) * (a : ℝ) ^ (2 * (i - j)) by
        rw [← pow_add]; congr 1; omega]
      field_simp
    · rw [Nat.stirlingSecond_self]; push_cast; ring
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  have hrest : Tendsto (fun a : ℕ ↦
      ∑ j ∈ Finset.range i,
        (Nat.stirlingSecond i j : ℝ) * (j.factorial : ℝ) *
          (threePlayerBinomMoment a a a j / (a : ℝ) ^ (2 * j)) *
          ((1 : ℝ) / (a : ℝ) ^ (2 * (i - j)))) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _j ∈ Finset.range i, (0 : ℝ) by simp]
    refine tendsto_sum_range_three fun j hj ↦ ?_
    have ht1 := (tendsto_const_nhds (x := (Nat.stirlingSecond i j : ℝ) * (j.factorial : ℝ))).mul
      (tendsto_threePlayerBinomMoment_diag_div (i := j) (by omega))
    simpa only [mul_zero] using ht1.mul (tendsto_const_div_nat_pow_pos_three 1 (k := 2 * (i - j))
      (by omega))
  have hlead : Tendsto (fun a : ℕ ↦
      (i.factorial : ℝ) * (threePlayerBinomMoment a a a i / (a : ℝ) ^ (2 * i)))
      atTop (𝓝 (threePlayerRawLimitQ i : ℝ)) := by
    rw [threePlayerRawLimitQ_def]; push_cast
    exact tendsto_const_nhds.mul (tendsto_threePlayerBinomMoment_diag_div hi)
  simpa only [zero_add] using hrest.add hlead

/-- **Equal-capital central moment limit**: for every `i ≤ 15`,
`m_i(D(a, a, a)) / a^(2i) → threePlayerCentralLimitQ i` as `a → ∞`. -/
theorem tendsto_threePlayerCentralMoment_diag_div {i : ℕ} (hi : i ≤ 15) :
    Tendsto (fun a : ℕ ↦ threePlayerCentralMoment a a a i / (a : ℝ) ^ (2 * i))
      atTop (𝓝 (threePlayerCentralLimitQ i : ℝ)) := by
  have hev : ∀ᶠ a : ℕ in atTop,
      threePlayerCentralMoment a a a i / (a : ℝ) ^ (2 * i) =
        ∑ j ∈ Finset.range (i + 1),
          (i.choose j : ℝ) * (-1 : ℝ) ^ (i - j) *
            (threePlayerRawMoment a a a j / (a : ℝ) ^ (2 * j)) := by
    filter_upwards [eventually_ge_atTop 1] with a ha
    have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
    rw [threePlayerCentralMoment_eq_sum_rawMoment, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [threePlayerRawMoment_one_diag_eq, show -((a : ℝ) ^ 2) = (-1 : ℝ) * (a : ℝ) ^ 2 by ring,
      mul_pow, ← pow_mul, show (a : ℝ) ^ (2 * i) = (a : ℝ) ^ (2 * (i - j)) * (a : ℝ) ^ (2 * j) by
        rw [← pow_add]; congr 1; omega]
    field_simp
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  rw [threePlayerCentralLimitQ_def]; push_cast
  exact tendsto_sum_range_three fun j hj ↦
    tendsto_const_nhds.mul (tendsto_threePlayerRawMoment_diag_div (i := j) (by omega))

private def diagVal : ℕ → ℚ
  | 0 => 1
  | 1 => 1
  | 2 => 3 / 4
  | 3 => 21 / 40
  | 4 => 809 / 2240
  | 5 => 5541 / 22400
  | 6 => 23829 / 140800
  | 7 => 20764383 / 179379200
  | 8 => 1136116809 / 14350336000
  | 9 => 3774073683 / 69701632000
  | 10 => 6865887138009 / 185406341120000
  | 11 => 723138632749503 / 28552576532480000
  | 12 => 1000004745033099 / 57732682219520000
  | 13 => 40453941942593304589 / 3414888153284608000000
  | 14 => 774681006366419115603 / 95616868291969024000000
  | 15 => 21949614340503106664163 / 3961270257810145280000000
  | _ => 0

private lemma threePlayerLeadDiagQ_eq_diagVal {j : ℕ} (hj : j ≤ 15) :
    threePlayerLeadDiagQ j = diagVal j := by
  interval_cases j <;>
    [exact threePlayerLeadDiagQ_0; exact threePlayerLeadDiagQ_1; exact threePlayerLeadDiagQ_2;
     exact threePlayerLeadDiagQ_3; exact threePlayerLeadDiagQ_4; exact threePlayerLeadDiagQ_5;
     exact threePlayerLeadDiagQ_6; exact threePlayerLeadDiagQ_7; exact threePlayerLeadDiagQ_8;
     exact threePlayerLeadDiagQ_9; exact threePlayerLeadDiagQ_10; exact threePlayerLeadDiagQ_11;
     exact threePlayerLeadDiagQ_12; exact threePlayerLeadDiagQ_13; exact threePlayerLeadDiagQ_14;
     exact threePlayerLeadDiagQ_15]

private lemma threePlayerCentralLimitQ_eq_diagVal {i : ℕ} (hi : i ≤ 15) :
    threePlayerCentralLimitQ i =
      ∑ j ∈ Finset.range (i + 1),
        ((i.factorial : ℚ) / ((i - j).factorial : ℚ)) * (-1 : ℚ) ^ (i - j) * diagVal j := by
  rw [threePlayerCentralLimitQ_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hfac : ((i.choose j : ℚ) * (j.factorial : ℚ)) * ((i - j).factorial : ℚ) =
      (i.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hji
  have hne : ((i - j).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (i - j)
  have hquot := eq_div_of_mul_eq hne hfac
  rw [threePlayerRawLimitQ_def, threePlayerLeadDiagQ_eq_diagVal (by omega)]
  calc
    (i.choose j : ℚ) * (-1 : ℚ) ^ (i - j) * ((j.factorial : ℚ) * diagVal j)
        = ((i.choose j : ℚ) * (j.factorial : ℚ)) * (-1 : ℚ) ^ (i - j) * diagVal j := by ring
    _ = ((i.factorial : ℚ) / ((i - j).factorial : ℚ)) * (-1 : ℚ) ^ (i - j) * diagVal j := by
        rw [hquot]

private lemma threePlayerCentralLimitQ_two : threePlayerCentralLimitQ 2 = 1 / 2 := by
  rw [threePlayerCentralLimitQ_eq_diagVal (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, diagVal]; norm_num

/-- **Equal-capital scaled central moment limit**: for every `i ≤ 15`,
`m_i(D(a, a, a)) / m_2(D(a, a, a))^(i / 2) → threePlayerScaledLimit i` as `a → ∞`. -/
theorem tendsto_threePlayerScaledCentralMoment_diag {i : ℕ} (hi : i ≤ 15) :
    Tendsto (fun a : ℕ ↦ threePlayerScaledCentralMoment a a a i)
      atTop (𝓝 (threePlayerScaledLimit i)) := by
  have hm2 : Tendsto (fun a : ℕ ↦ threePlayerCentralMoment a a a 2 / (a : ℝ) ^ 4)
      atTop (𝓝 (1 / 2 : ℝ)) := by
    have h := tendsto_threePlayerCentralMoment_diag_div (i := 2) (by omega)
    rw [threePlayerCentralLimitQ_two] at h
    simpa using h
  have hpos : ∀ᶠ a : ℕ in atTop, 0 < threePlayerCentralMoment a a a 2 / (a : ℝ) ^ 4 :=
    hm2.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hev : ∀ᶠ a : ℕ in atTop,
      threePlayerScaledCentralMoment a a a i =
        (threePlayerCentralMoment a a a i / (a : ℝ) ^ (2 * i)) /
          (threePlayerCentralMoment a a a 2 / (a : ℝ) ^ 4) ^ ((i : ℝ) / 2) := by
    filter_upwards [eventually_ge_atTop 1, hpos] with a ha hm2pos
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have hm2_nonneg : 0 ≤ threePlayerCentralMoment a a a 2 := by
      have := mul_pos hm2pos (pow_pos ha_pos 4)
      rw [div_mul_cancel₀ _ (pow_pos ha_pos 4).ne'] at this
      exact this.le
    rw [threePlayerScaledCentralMoment_def, Real.div_rpow hm2_nonneg (pow_nonneg ha_pos.le 4)]
    have hpow : ((a : ℝ) ^ (4 : ℕ)) ^ ((i : ℝ) / 2) = (a : ℝ) ^ (2 * i) := by
      rw [← Real.rpow_natCast (a : ℝ) 4, ← Real.rpow_mul ha_pos.le,
        show ((4 : ℕ) : ℝ) * ((i : ℝ) / 2) = ((2 * i : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    rw [hpow, div_div_div_cancel_right₀ (pow_pos ha_pos (2 * i)).ne']
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  rw [threePlayerScaledLimit_def]
  exact (tendsto_threePlayerCentralMoment_diag_div hi).div
    (hm2.rpow_const (Or.inl (by norm_num)))
    (Real.rpow_pos_of_pos (by norm_num) _).ne'

end EqualCapitalLimits

section ClosedFormsAndDecimals

/-- Even-order three-player limiting scaled central moment expressed as a rational number. -/
theorem threePlayerScaledLimit_even (k : ℕ) :
    threePlayerScaledLimit (2 * k) =
      ((threePlayerCentralLimitQ (2 * k) * (2 : ℚ) ^ k : ℚ) : ℝ) := by
  rw [threePlayerScaledLimit_def, show ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) by push_cast; ring,
    Real.rpow_natCast]
  push_cast; rw [div_eq_mul_inv, ← inv_pow]; norm_num

/-- Odd-order three-player limiting scaled central moment expressed as a rational multiple of
`√2`. -/
theorem threePlayerScaledLimit_odd (k : ℕ) :
    threePlayerScaledLimit (2 * k + 1) =
      ((threePlayerCentralLimitQ (2 * k + 1) * (2 : ℚ) ^ k : ℚ) : ℝ) * Real.sqrt 2 := by
  rw [threePlayerScaledLimit_def,
    show ((2 * k + 1 : ℕ) : ℝ) / 2 = (k : ℝ) + 1 / 2 by push_cast; ring,
    Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  have hsqrt : (Real.sqrt (1 / 2))⁻¹ = Real.sqrt 2 := by
    have hmul : Real.sqrt 2 * Real.sqrt (1 / 2) = 1 := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
        Real.sqrt_one]
    exact (eq_inv_of_mul_eq_one_left hmul).symm
  push_cast; rw [div_eq_mul_inv, mul_inv, ← inv_pow, hsqrt]; norm_num; ring

/-- Exact limiting third scaled central moment (skewness) for three players: `(13 / 10) * √2`. -/
theorem threePlayerScaledLimit_three :
    threePlayerScaledLimit 3 = (13 / 10 : ℝ) * Real.sqrt 2 := by
  rw [threePlayerScaledLimit_odd 1, show 2 * 1 + 1 = 3 from rfl,
    threePlayerCentralLimitQ_eq_diagVal (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, diagVal]; norm_num

/-- Exact limiting fourth scaled central moment (kurtosis) for three players: `579 / 70`. -/
theorem threePlayerScaledLimit_four :
    threePlayerScaledLimit 4 = (579 / 70 : ℝ) := by
  rw [threePlayerScaledLimit_even 2, show 2 * 2 = 4 from rfl,
    threePlayerCentralLimitQ_eq_diagVal (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, diagVal]; norm_num

/-- Exact limiting fifth scaled central moment for three players: `(3833 / 140) * √2`. -/
theorem threePlayerScaledLimit_five :
    threePlayerScaledLimit 5 = (3833 / 140 : ℝ) * Real.sqrt 2 := by
  rw [threePlayerScaledLimit_odd 2, show 2 * 2 + 1 = 5 from rfl,
    threePlayerCentralLimitQ_eq_diagVal (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, diagVal]; norm_num

/-- Exact limiting sixth scaled central moment for three players: `348251 / 1540`. -/
theorem threePlayerScaledLimit_six :
    threePlayerScaledLimit 6 = (348251 / 1540 : ℝ) := by
  rw [threePlayerScaledLimit_even 3, show 2 * 3 = 6 from rfl,
    threePlayerCentralLimitQ_eq_diagVal (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, diagVal]; norm_num

/-- Exact limiting seventh scaled central moment for three players: `(43301649 / 40040) * √2`. -/
theorem threePlayerScaledLimit_seven :
    threePlayerScaledLimit 7 = (43301649 / 40040 : ℝ) * Real.sqrt 2 := by
  rw [threePlayerScaledLimit_odd 3, show 2 * 3 + 1 = 7 from rfl,
    threePlayerCentralLimitQ_eq_diagVal (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, diagVal]; norm_num

/-- Exact limiting eighth scaled central moment for three players: `338508263 / 28600`. -/
theorem threePlayerScaledLimit_eight :
    threePlayerScaledLimit 8 = (338508263 / 28600 : ℝ) := by
  rw [threePlayerScaledLimit_even 4, show 2 * 4 = 8 from rfl,
    threePlayerCentralLimitQ_eq_diagVal (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, diagVal]; norm_num

/-- Exact limiting ninth scaled central moment for three players:
`(99177617047 / 1361360) * √2`. -/
theorem threePlayerScaledLimit_nine :
    threePlayerScaledLimit 9 = (99177617047 / 1361360 : ℝ) * Real.sqrt 2 := by
  rw [threePlayerScaledLimit_odd 4, show 2 * 4 + 1 = 9 from rfl,
    threePlayerCentralLimitQ_eq_diagVal (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, diagVal]; norm_num

/-- Exact limiting tenth scaled central moment for three players:
`128876105496249 / 129329200`. -/
theorem threePlayerScaledLimit_ten :
    threePlayerScaledLimit 10 = (128876105496249 / 129329200 : ℝ) := by
  rw [threePlayerScaledLimit_even 5, show 2 * 5 = 10 from rfl,
    threePlayerCentralLimitQ_eq_diagVal (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, diagVal]; norm_num

/-- Exact limiting eleventh scaled central moment for three players:
`(13573662074749657 / 1810608800) * √2`. -/
theorem threePlayerScaledLimit_eleven :
    threePlayerScaledLimit 11 = (13573662074749657 / 1810608800 : ℝ) * Real.sqrt 2 := by
  rw [threePlayerScaledLimit_odd 5, show 2 * 5 + 1 = 11 from rfl,
    threePlayerCentralLimitQ_eq_diagVal (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, diagVal]; norm_num

/-- Exact limiting twelfth scaled central moment for three players:
`5124366116551459147 / 41644002400`. -/
theorem threePlayerScaledLimit_twelve :
    threePlayerScaledLimit 12 = (5124366116551459147 / 41644002400 : ℝ) := by
  rw [threePlayerScaledLimit_even 6, show 2 * 6 = 12 from rfl,
    threePlayerCentralLimitQ_eq_diagVal (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, diagVal]; norm_num

/-- Exact limiting thirteenth scaled central moment for three players:
`(2278020006582998982177 / 2082200120000) * √2`. -/
theorem threePlayerScaledLimit_thirteen :
    threePlayerScaledLimit 13 = (2278020006582998982177 / 2082200120000 : ℝ) * Real.sqrt 2 := by
  rw [threePlayerScaledLimit_odd 6, show 2 * 6 + 1 = 13 from rfl,
    threePlayerCentralLimitQ_eq_diagVal (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, diagVal]; norm_num

/-- Exact limiting fourteenth scaled central moment for three players:
`1896669920918314042351 / 90530440000`. -/
theorem threePlayerScaledLimit_fourteen :
    threePlayerScaledLimit 14 = (1896669920918314042351 / 90530440000 : ℝ) := by
  rw [threePlayerScaledLimit_even 7, show 2 * 7 = 14 from rfl,
    threePlayerCentralLimitQ_eq_diagVal (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, diagVal]; norm_num

/-- Exact limiting fifteenth scaled central moment for three players:
`(1526841485364020317775707 / 7103976880000) * √2`. -/
theorem threePlayerScaledLimit_fifteen :
    threePlayerScaledLimit 15 =
      (1526841485364020317775707 / 7103976880000 : ℝ) * Real.sqrt 2 := by
  rw [threePlayerScaledLimit_odd 7, show 2 * 7 + 1 = 15 from rfl,
    threePlayerCentralLimitQ_eq_diagVal (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, diagVal]; norm_num

/-- **Limiting skewness for equal-capital three-player gambler's ruin**:
`m_3(D(a, a, a)) / m_2(D(a, a, a))^(3 / 2) → (13 / 10) * √2` as `a → ∞`. -/
theorem tendsto_threePlayerScaledCentralMoment_diag_three :
    Tendsto (fun a : ℕ ↦ threePlayerScaledCentralMoment a a a 3)
      atTop (𝓝 ((13 / 10 : ℝ) * Real.sqrt 2)) :=
  threePlayerScaledLimit_three ▸ tendsto_threePlayerScaledCentralMoment_diag (i := 3) (by omega)

/-- **Limiting kurtosis for equal-capital three-player gambler's ruin**:
`m_4(D(a, a, a)) / m_2(D(a, a, a))^2 → 579 / 70` as `a → ∞`. -/
theorem tendsto_threePlayerScaledCentralMoment_diag_four :
    Tendsto (fun a : ℕ ↦ threePlayerScaledCentralMoment a a a 4)
      atTop (𝓝 (579 / 70 : ℝ)) :=
  threePlayerScaledLimit_four ▸ tendsto_threePlayerScaledCentralMoment_diag (i := 4) (by omega)

private lemma sqrt_two_gt : ((14142135623730950488016 : ℝ) / 10 ^ 22) < Real.sqrt 2 :=
  (Real.lt_sqrt (by norm_num)).mpr (by norm_num)

private lemma sqrt_two_lt : Real.sqrt 2 < ((14142135623730950488017 : ℝ) / 10 ^ 22) :=
  (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

private lemma abs_mul_sqrt_two_sub_lt {q d ε : ℝ} (hq : 0 ≤ q)
    (hlo : d - ε < q * ((14142135623730950488016 : ℝ) / 10 ^ 22))
    (hhi : q * ((14142135623730950488017 : ℝ) / 10 ^ 22) < d + ε) :
    |q * Real.sqrt 2 - d| < ε := by
  rw [abs_sub_lt_iff]
  have h1 := mul_le_mul_of_nonneg_left sqrt_two_gt.le hq
  have h2 := mul_le_mul_of_nonneg_left sqrt_two_lt.le hq
  constructor <;> linarith

/-- Half-ULP decimal verification of the three-player limiting skewness (`r = 3`). -/
theorem threePlayerScaledLimit_three_approx :
    |threePlayerScaledLimit 3 - 1.8384776310850235634| < 5 / 10 ^ 20 := by
  rw [threePlayerScaledLimit_three]
  exact abs_mul_sqrt_two_sub_lt (by norm_num) (by norm_num) (by norm_num)

/-- Half-ULP decimal verification of the three-player limiting kurtosis (`r = 4`). -/
theorem threePlayerScaledLimit_four_approx :
    |threePlayerScaledLimit 4 - 8.2714285714285714286| < 5 / 10 ^ 20 := by
  rw [threePlayerScaledLimit_four]; norm_num

/-- Half-ULP decimal verification of the three-player limiting fifth scaled central moment. -/
theorem threePlayerScaledLimit_five_approx :
    |threePlayerScaledLimit 5 - 38.719147032686238015| < 5 / 10 ^ 19 := by
  rw [threePlayerScaledLimit_five]
  exact abs_mul_sqrt_two_sub_lt (by norm_num) (by norm_num) (by norm_num)

/-- Half-ULP decimal verification of the three-player limiting sixth scaled central moment. -/
theorem threePlayerScaledLimit_six_approx :
    |threePlayerScaledLimit 6 - 226.13701298701298701| < 5 / 10 ^ 18 := by
  rw [threePlayerScaledLimit_six]; norm_num

/-- Half-ULP decimal verification of the three-player limiting seventh scaled central moment. -/
theorem threePlayerScaledLimit_seven_approx :
    |threePlayerScaledLimit 7 - 1529.4150671558283928| < 5 / 10 ^ 17 := by
  rw [threePlayerScaledLimit_seven]
  exact abs_mul_sqrt_two_sub_lt (by norm_num) (by norm_num) (by norm_num)

/-- Half-ULP decimal verification of the three-player limiting eighth scaled central moment. -/
theorem threePlayerScaledLimit_eight_approx :
    |threePlayerScaledLimit 8 - 11835.953251748251748| < 5 / 10 ^ 16 := by
  rw [threePlayerScaledLimit_eight]; norm_num

/-- Half-ULP decimal verification of the three-player limiting ninth scaled central moment. -/
theorem threePlayerScaledLimit_nine_approx :
    |threePlayerScaledLimit 9 - 103028.09771971592326| < 5 / 10 ^ 15 := by
  rw [threePlayerScaledLimit_nine]
  exact abs_mul_sqrt_two_sub_lt (by norm_num) (by norm_num) (by norm_num)

/-- Half-ULP decimal verification of the three-player limiting tenth scaled central moment. -/
theorem threePlayerScaledLimit_ten_approx :
    |threePlayerScaledLimit 10 - 996496.58001633815101| < 5 / 10 ^ 15 := by
  rw [threePlayerScaledLimit_ten]; norm_num

/-- Half-ULP decimal verification of the three-player limiting eleventh scaled central moment. -/
theorem threePlayerScaledLimit_eleven_approx :
    |threePlayerScaledLimit 11 - 10601990.334510850051| < 5 / 10 ^ 13 := by
  rw [threePlayerScaledLimit_eleven]
  exact abs_mul_sqrt_two_sub_lt (by norm_num) (by norm_num) (by norm_num)

/-- Half-ULP decimal verification of the three-player limiting twelfth scaled central moment. -/
theorem threePlayerScaledLimit_twelve_approx :
    |threePlayerScaledLimit 12 - 123051719.84505166456| < 5 / 10 ^ 12 := by
  rw [threePlayerScaledLimit_twelve]; norm_num

/-- Half-ULP decimal verification of the three-player limiting 13th scaled central moment. -/
theorem threePlayerScaledLimit_thirteen_approx :
    |threePlayerScaledLimit 13 - 1547212853.2328220329| < 5 / 10 ^ 11 := by
  rw [threePlayerScaledLimit_thirteen]
  exact abs_mul_sqrt_two_sub_lt (by norm_num) (by norm_num) (by norm_num)

/-- Half-ULP decimal verification of the three-player limiting 14th scaled central moment. -/
theorem threePlayerScaledLimit_fourteen_approx :
    |threePlayerScaledLimit 14 - 20950631863.915761840| < 5 / 10 ^ 10 := by
  rw [threePlayerScaledLimit_fourteen]; norm_num

/-- Half-ULP decimal verification of the three-player limiting 15th scaled central moment. -/
theorem threePlayerScaledLimit_fifteen_approx :
    |threePlayerScaledLimit 15 - 303953682939.86889196| < 5 / 10 ^ 9 := by
  rw [threePlayerScaledLimit_fifteen]
  exact abs_mul_sqrt_two_sub_lt (by norm_num) (by norm_num) (by norm_num)

/-- The equal-capital three-player limiting skewness `(13 / 10) * √2` is strictly less than the
two-player limiting skewness `(4 / 5) * √6`. -/
theorem threePlayerScaledLimit_three_lt_twoPlayer :
    threePlayerScaledLimit 3 < twoPlayerScaledLimit 3 := by
  rw [threePlayerScaledLimit_three, twoPlayerScaledLimit_three]
  have hsq : ((13 / 10 : ℝ) * Real.sqrt 2) ^ 2 < ((4 / 5 : ℝ) * Real.sqrt 6) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

/-- The equal-capital three-player limiting kurtosis `579 / 70` is strictly less than the
two-player limiting kurtosis `309 / 35`. -/
theorem threePlayerScaledLimit_four_lt_twoPlayer :
    threePlayerScaledLimit 4 < twoPlayerScaledLimit 4 := by
  rw [threePlayerScaledLimit_four, twoPlayerScaledLimit_four]
  norm_num

end ClosedFormsAndDecimals

end Papers.arxiv_2309_08762

end
