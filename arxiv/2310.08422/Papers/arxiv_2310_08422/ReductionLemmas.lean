module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilizimbeye Edjeou, Bernadette Faye, "Pell
   and Pell-Lucas numbers as difference of two repdigits", arXiv:2310.08422,
   https://arxiv.org/abs/2310.08422v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_08422/README.md.
-/

public import Papers.arxiv_2310_08422.Defs
public import PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent
public import Mathlib.NumberTheory.DiophantineApproximation.Basic

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Section 2 Analytic, Matveev, Dujella–Pethő, and de Weger Lemmas (`arXiv:2310.08422`)

This module formalizes the remaining Section 2 preliminaries of Bilizimbéyé Edjeou and Bernadette
Faye, *"Pell and Pell-Lucas Numbers as difference of two repdigits"* (`arXiv:2310.08422v1`),
together with the de Weger transition inequalities used in Sections 3–4:

* **Matveev lower bounds**: `matveev11_of_paper` and the three-term
  `pellField` elimination bound `pellField_matveev_three`, grounded in
  `PaperLib.Real.matveev_linearForm_log`.
* **Dujella–Pethő reduction and homogeneous coprime bound**:
  `distInt`, `dujellaPetho_of_pos`, `dujellaPetho_of_paper`, `dujellaPetho_lt_of_eps_le`,
  and `abs_mul_sub_ge_of_coprime_approx`.
* **de Weger transition inequalities**: repaired strict inequalities
  `weber_repaired` (with `x ≠ 0`), non-strict bounds `weber_nonstrict` (for all `|x| < a`), and
  explicit `x = 0` counterexample `weber_counterexample_zero`.

## Main declarations

* `Papers.arxiv_2310_08422.matveev11_of_paper`,
  `Papers.arxiv_2310_08422.pellField_matveev_three`: Matveev linear-form bounds.
* `Papers.arxiv_2310_08422.distInt`, `Papers.arxiv_2310_08422.exists_int_distInt_eq`,
  `Papers.arxiv_2310_08422.distInt_le_abs_sub_int`,
  `Papers.arxiv_2310_08422.dujellaPetho_of_pos`,
  `Papers.arxiv_2310_08422.dujellaPetho_of_paper`,
  `Papers.arxiv_2310_08422.dujellaPetho_lt_of_eps_le`,
  `Papers.arxiv_2310_08422.abs_mul_sub_ge_of_coprime_approx`: Diophantine reduction bounds.
* `Papers.arxiv_2310_08422.abs_log_add_one_lt`,
  `Papers.arxiv_2310_08422.abs_log_add_one_le`,
  `Papers.arxiv_2310_08422.abs_lt_mul_abs_exp_sub_one`,
  `Papers.arxiv_2310_08422.abs_le_mul_abs_exp_sub_one`,
  `Papers.arxiv_2310_08422.abs_lt_mul_abs_exp_sub_one_of_lt`,
  `Papers.arxiv_2310_08422.abs_le_mul_abs_exp_sub_one_of_lt`,
  `Papers.arxiv_2310_08422.weber_repaired`,
  `Papers.arxiv_2310_08422.weber_nonstrict`,
  `Papers.arxiv_2310_08422.weber_counterexample_zero`: de Weger inequalities and counterexample.

## Source correspondence

* `main.tex`, Section 2:
  `\label{Matveev11}` (`Papers.arxiv_2310_08422.matveev11_of_paper`,
  `Papers.arxiv_2310_08422.pellField_matveev_three`);
  `\label{Dujjella}` (`Papers.arxiv_2310_08422.dujellaPetho_of_pos`,
  `Papers.arxiv_2310_08422.dujellaPetho_of_paper`,
  `Papers.arxiv_2310_08422.dujellaPetho_lt_of_eps_le`);
  `\label{weber}` (`Papers.arxiv_2310_08422.weber_repaired`,
  `Papers.arxiv_2310_08422.weber_nonstrict`,
  `Papers.arxiv_2310_08422.weber_counterexample_zero`).

## Formalization Notes

* Lemma `\label{weber}` (`main.tex:415-422`, `arXiv:2310.08422v1`) states strict inequalities
  for all `0 < a < 1` and `|x| < a`; both fail at `x = 0` (`weber_counterexample_zero`) and
  hold with `x ≠ 0` (`weber_repaired`) or `≤` (`weber_nonstrict`).
-/

public section

namespace Papers.arxiv_2310_08422

/-! ### Matveev Lower Bounds -/

/-- **Matveev's lower bound for linear forms in logarithms**: for positive
elements `γ_1, …, γ_t` of a real number field `K ⊆ ℝ` of degree `D = [K : ℚ]` and nonzero
integer exponents `b_1, …, b_t` with `Λ = ∏_i γ_i^{b_i} - 1 ≠ 0`, `|b_i| ≤ B`, and
`max(D h(γ_i), |log γ_i|, 0.16) ≤ A_i`,
`log |Λ| > -1.4 · 30^{t + 3} · t^{4.5} · D^2 (1 + log D)(1 + log B) ∏_i A_i`. -/
theorem matveev11_of_paper {t : ℕ} (K : IntermediateField ℚ ℝ)
    [FiniteDimensional ℚ K] (γ : Fin t → K) (b : Fin t → ℤ) (B : ℝ) (A : Fin t → ℝ)
    (hγ_pos : ∀ i : Fin t, 0 < (γ i : ℝ))
    (hb_ne : ∀ i : Fin t, b i ≠ 0)
    (hΛ : PaperLib.Real.mulLinearFormSubOne b (fun i ↦ (γ i : ℝ)) ≠ 0)
    (hB : ∀ i : Fin t, |(b i : ℝ)| ≤ B)
    (hA : ∀ i : Fin t,
      max ((Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ (γ i : ℝ))
        (max |Real.log (γ i : ℝ)| 0.16) ≤ A i) :
    -PaperLib.Real.matveevLowerBoundRHS t (Module.finrank ℚ K) B A <
      Real.log |PaperLib.Real.mulLinearFormSubOne b (fun i ↦ (γ i : ℝ))| := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exfalso; apply hΛ; simp [PaperLib.Real.mulLinearFormSubOne_def]
  · exact PaperLib.Real.matveev_linearForm_log ht K γ b B A hγ_pos hb_ne hΛ hB hA

/-- **Three-term Matveev elimination bound over `pellField` (`D = 2`, `t = 3`)**: if
`γ₁, γ₂, γ₃ ∈ pellField` are positive, `Λ = γ₁^{b₁} γ₂^{b₂} γ₃^{b₃} - 1 ≠ 0`, and
`|Λ| ≤ C * ρ ^ (-x)` with `C > 0` and `ρ > 0`, then
`x * log ρ - log C < 1.4 * 30^6 * 3^4.5 * 4 * (1 + log 2) * (1 + log B) * (A₁ * A₂ * A₃)`. -/
theorem pellField_matveev_three {γ₁ γ₂ γ₃ : ℝ}
    (hγ₁_mem : γ₁ ∈ pellField) (hγ₂_mem : γ₂ ∈ pellField) (hγ₃_mem : γ₃ ∈ pellField)
    (hγ₁_pos : 0 < γ₁) (hγ₂_pos : 0 < γ₂) (hγ₃_pos : 0 < γ₃)
    {b₁ b₂ b₃ : ℤ} {B A₁ A₂ A₃ C ρ x : ℝ}
    (hΛ : γ₁ ^ b₁ * γ₂ ^ b₂ * γ₃ ^ b₃ - 1 ≠ 0)
    (hb₁ : |(b₁ : ℝ)| ≤ B) (hb₂ : |(b₂ : ℝ)| ≤ B) (hb₃ : |(b₃ : ℝ)| ≤ B)
    (hA₁ : max (2 * NumberField.absLogHeight₁ γ₁) (max |Real.log γ₁| 0.16) ≤ A₁)
    (hA₂ : max (2 * NumberField.absLogHeight₁ γ₂) (max |Real.log γ₂| 0.16) ≤ A₂)
    (hA₃ : max (2 * NumberField.absLogHeight₁ γ₃) (max |Real.log γ₃| 0.16) ≤ A₃)
    (hC : 0 < C) (hρ : 0 < ρ)
    (hub : |γ₁ ^ b₁ * γ₂ ^ b₂ * γ₃ ^ b₃ - 1| ≤ C * ρ ^ (-x)) :
    x * Real.log ρ - Real.log C <
      1.4 * 30 ^ 6 * (3 : ℝ) ^ (4.5 : ℝ) * 4 * (1 + Real.log 2) * (1 + Real.log B) *
        (A₁ * A₂ * A₃) := by
  let γ : Fin 3 → pellField := ![⟨γ₁, hγ₁_mem⟩, ⟨γ₂, hγ₂_mem⟩, ⟨γ₃, hγ₃_mem⟩]
  let b : Fin 3 → ℤ := ![b₁, b₂, b₃]
  let A : Fin 3 → ℝ := ![A₁, A₂, A₃]
  have hform : PaperLib.Real.mulLinearFormSubOne b (fun i ↦ (γ i : ℝ)) =
      γ₁ ^ b₁ * γ₂ ^ b₂ * γ₃ ^ b₃ - 1 := by
    rw [PaperLib.Real.mulLinearFormSubOne_def, Fin.prod_univ_three]; rfl
  have hA_prod : ∏ i : Fin 3, A i = A₁ * A₂ * A₃ := Fin.prod_univ_three A
  have hres := PaperLib.Real.mul_log_sub_log_lt_of_matveev pellField (γ := γ) (b := b) (B := B)
    (A := A) (fun i ↦ by fin_cases i <;> assumption)
    (by rwa [hform])
    (fun i ↦ by fin_cases i <;> assumption)
    (fun i ↦ by rw [finrank_pellField, Nat.cast_ofNat]; fin_cases i <;> assumption)
    hC hρ (by rwa [hform])
  rw [finrank_pellField, PaperLib.Real.matveevLowerBoundRHS_def, hA_prod] at hres
  convert hres using 2
  norm_num

/-! ### Nearest-Integer Distance and Dujella–Pethő Reduction -/

/-- Distance from a real number `x` to the nearest integer: `‖x‖_ℤ = |x - round x|`. -/
noncomputable def distInt (x : ℝ) : ℝ := |x - round x|

/-- `distInt x` is attained at an integer `n` (`round x`). -/
theorem exists_int_distInt_eq (x : ℝ) : ∃ n : ℤ, distInt x = |x - n| :=
  ⟨round x, rfl⟩

/-- `distInt x` is nonnegative. -/
theorem distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

/-- `distInt x` is at most `|x - n|` for every integer `n`. -/
theorem distInt_le_abs_sub_int (x : ℝ) (n : ℤ) : distInt x ≤ |x - n| := by
  rw [distInt, abs_sub_round_eq_min]
  rcases le_or_gt n ⌊x⌋ with hle | hgt
  · have hleR : (n : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast hle
    have hfr : Int.fract x ≤ x - n := by rw [Int.fract]; linarith
    exact (min_le_left _ _).trans (hfr.trans (le_abs_self _))
  · have hge : (⌊x⌋ : ℤ) + 1 ≤ n := hgt
    have hgeR : (⌊x⌋ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hge
    have hfr : 1 - Int.fract x ≤ -(x - n) := by rw [Int.fract]; linarith
    exact (min_le_right _ _).trans (hfr.trans (neg_le_abs _))

/-- **Dujella–Pethő reduction lemma (nonnegative `u ≤ M` bound)**: for `q ≥ 1`, `A > 0`, `B > 1`,
`0 ≤ u ≤ M`, and `ε := ‖μ q‖_ℤ - M ‖τ q‖_ℤ > 0`, any integer pair `(u, v)` with
`|u τ - v + μ| < A B^{-w}` forces `w < log(A q / ε) / log B`. -/
theorem dujellaPetho_of_pos {M q : ℕ} (hq : 1 ≤ q) {τ μ A B : ℝ}
    (_hA : 0 < A) (hB : 1 < B) {u : ℤ} (hu0 : 0 ≤ u) (huM : (u : ℝ) ≤ (M : ℝ)) (v : ℤ)
    {w : ℝ} (hε : 0 < distInt (μ * q) - (M : ℝ) * distInt (τ * q))
    (hineq : |(u : ℝ) * τ - v + μ| < A * B ^ (-w)) :
    w < Real.log (A * q / (distInt (μ * q) - (M : ℝ) * distInt (τ * q))) /
      Real.log B := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have huR : (0 : ℝ) ≤ u := by exact_mod_cast hu0
  set ε : ℝ := distInt (μ * q) - (M : ℝ) * distInt (τ * q)
  obtain ⟨p, hp⟩ := exists_int_distInt_eq (τ * q)
  have hdist_le : distInt (μ * q) ≤
      q * |(u : ℝ) * τ - v + μ| + (M : ℝ) * distInt (τ * q) := by
    calc distInt (μ * q)
        ≤ |μ * q - ((v * (q : ℤ) - u * p : ℤ) : ℝ)| := distInt_le_abs_sub_int _ _
      _ = |(((u : ℝ) * τ - v + μ) * q) + (-(u : ℝ)) * (τ * q - p)| := by push_cast; ring_nf
      _ ≤ |((u : ℝ) * τ - v + μ) * q| + |(-(u : ℝ)) * (τ * q - p)| := abs_add_le _ _
      _ = q * |(u : ℝ) * τ - v + μ| + (u : ℝ) * distInt (τ * q) := by
          rw [abs_mul, abs_of_pos hqR, mul_comm _ (q : ℝ), abs_mul, abs_neg,
            abs_of_nonneg huR, ← hp]
      _ ≤ q * |(u : ℝ) * τ - v + μ| + (M : ℝ) * distInt (τ * q) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right huM (distInt_nonneg _))
  have hε_lt : ε < A * q * B ^ (-w) := by
    have hmul : q * |(u : ℝ) * τ - v + μ| < q * (A * B ^ (-w)) :=
      mul_lt_mul_of_pos_left hineq hqR
    linarith
  have hB_pos : 0 < B := zero_lt_one.trans hB
  have hBw_pos : 0 < B ^ w := Real.rpow_pos_of_pos hB_pos w
  have hBw_lt : B ^ w < A * q / ε := by
    rw [lt_div_iff₀ hε]
    have h1 : B ^ w * ε < B ^ w * (A * q * B ^ (-w)) := mul_lt_mul_of_pos_left hε_lt hBw_pos
    have h2 : B ^ w * (A * q * B ^ (-w)) = A * q := by
      calc B ^ w * (A * q * B ^ (-w)) = A * q * (B ^ w * B ^ (-w)) := by ring
        _ = A * q * B ^ (w + -w) := by rw [← Real.rpow_add hB_pos]
        _ = A * q := by simp
    linarith
  have hlog_lt : Real.log (B ^ w) < Real.log (A * q / ε) :=
    Real.log_lt_log hBw_pos hBw_lt
  rw [Real.log_rpow hB_pos] at hlog_lt
  exact (lt_div_iff₀ (Real.log_pos hB)).mpr hlog_lt

/-- **Dujella–Pethő reduction lemma**: for a continued-fraction convergent
denominator `q = (τ.convergent k).den` with `A > 0`, `B > 1`, and
`ε := ‖μ q‖_ℤ - M ‖τ q‖_ℤ > 0`, there is no solution in natural numbers `u, v, w` with `u ≤ M` and
`w ≥ log(A q / ε) / log B` to `0 < |u τ - v + μ| < A B^{-w}`. -/
theorem dujellaPetho_of_paper {M : ℕ} {τ : ℝ} {k : ℕ} {A B μ : ℝ}
    (hA : 0 < A) (hB : 1 < B)
    (hε : 0 < distInt (μ * (τ.convergent k).den) -
      (M : ℝ) * distInt (τ * (τ.convergent k).den))
    {u v w : ℕ} (huM : u ≤ M)
    (hw : Real.log (A * (τ.convergent k).den /
        (distInt (μ * (τ.convergent k).den) -
          (M : ℝ) * distInt (τ * (τ.convergent k).den))) / Real.log B ≤ (w : ℝ)) :
    ¬ (0 < |(u : ℝ) * τ - v + μ| ∧ |(u : ℝ) * τ - v + μ| < A * B ^ (-(w : ℝ))) := by
  rintro ⟨-, hlt⟩
  have hlt' : |((u : ℤ) : ℝ) * τ - (v : ℤ) + μ| < A * B ^ (-(w : ℝ)) := by simpa using hlt
  have hw_lt := dujellaPetho_of_pos (τ.convergent k).pos hA hB (Nat.cast_nonneg u)
    (by exact_mod_cast huM) (v : ℤ) hε hlt'
  exact hw_lt.not_ge hw

/-- **Upper-bound form of Dujella–Pethő with explicit gap lower bound `ε₀`**: if `0 < ε₀`,
`ε₀ ≤ ‖μ q_k‖_ℤ - M ‖τ q_k‖_ℤ`, `A > 0`, `B > 1`, `u ≤ M`, and `|u τ - v + μ| < A B^{-w}`,
then `w < log(A q_k / ε₀) / log B`. -/
theorem dujellaPetho_lt_of_eps_le {M : ℕ} {τ : ℝ} {k : ℕ} {A B μ ε₀ : ℝ}
    (hA : 0 < A) (hB : 1 < B) (hε₀ : 0 < ε₀)
    (hε_le : ε₀ ≤ distInt (μ * (τ.convergent k).den) -
      (M : ℝ) * distInt (τ * (τ.convergent k).den))
    {u v w : ℕ} (huM : u ≤ M)
    (hineq : |(u : ℝ) * τ - v + μ| < A * B ^ (-(w : ℝ))) :
    (w : ℝ) < Real.log (A * (τ.convergent k).den / ε₀) / Real.log B := by
  set q : ℕ := (τ.convergent k).den
  set ε : ℝ := distInt (μ * q) - (M : ℝ) * distInt (τ * q)
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (τ.convergent k).pos
  have hlt : (w : ℝ) < Real.log (A * q / ε) / Real.log B :=
    dujellaPetho_of_pos (τ.convergent k).pos hA hB (Nat.cast_nonneg u)
      (by exact_mod_cast huM) (v : ℤ) (hε₀.trans_le hε_le) (by simpa using hineq)
  have hlog_le : Real.log (A * q / ε) ≤ Real.log (A * q / ε₀) :=
    Real.log_le_log (div_pos (mul_pos hA hq_pos) (hε₀.trans_le hε_le))
      (div_le_div_of_nonneg_left (mul_pos hA hq_pos).le hε₀ hε_le)
  exact hlt.trans_le (div_le_div_of_nonneg_right hlog_le (Real.log_pos hB).le)

/-- **Homogeneous coprime-approximation lower bound** (`μ = 0` counterpart of Dujella–Pethő): if
`gcd(|p|, q) = 1` and `1 ≤ u < q`, then for every `v ∈ ℤ` and `τ ∈ ℝ`,
`1 / q - u |τ - p / q| ≤ |u τ - v|`. -/
theorem abs_mul_sub_ge_of_coprime_approx {p : ℤ} {q : ℕ} (hcop : Nat.Coprime p.natAbs q)
    {u : ℕ} (hu1 : 1 ≤ u) (huq : u < q) (v : ℤ) (τ : ℝ) :
    1 / (q : ℝ) - (u : ℝ) * |τ - (p : ℝ) / q| ≤ |(u : ℝ) * τ - v| := by
  have hq_pos : 0 < q := (Nat.zero_lt_one.trans_le hu1).trans huq
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  have hne : (u : ℤ) * p - v * (q : ℤ) ≠ 0 := by
    intro hzero
    have hdvdZ : (q : ℤ) ∣ p * (u : ℤ) := ⟨v, by linarith⟩
    have hcopZ : IsCoprime (q : ℤ) p :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop.symm)
    have hdvd : q ∣ u := Int.natCast_dvd_natCast.mp (hcopZ.dvd_of_dvd_mul_left hdvdZ)
    exact (Nat.le_of_dvd hu1 hdvd).not_gt huq
  have h1 : (1 : ℝ) ≤ |((u : ℝ) * p - v * q)| := by
    have hZ : (1 : ℤ) ≤ |(u : ℤ) * p - v * (q : ℤ)| := Int.one_le_abs hne
    exact_mod_cast hZ
  have hrat_ge : 1 / (q : ℝ) ≤ |(u : ℝ) * ((p : ℝ) / q) - v| := by
    rw [div_le_iff₀ hqR]
    calc (1 : ℝ) ≤ |((u : ℝ) * p - v * q)| := h1
      _ = |(u : ℝ) * ((p : ℝ) / q) - v| * q := by
        rw [show (u : ℝ) * p - v * q = ((u : ℝ) * ((p : ℝ) / q) - v) * q by
          field_simp [hqR.ne'], abs_mul, abs_of_pos hqR]
  have htri : |(u : ℝ) * ((p : ℝ) / q) - v| ≤
      (u : ℝ) * |τ - (p : ℝ) / q| + |(u : ℝ) * τ - v| := by
    calc |(u : ℝ) * ((p : ℝ) / q) - v|
        = |((u : ℝ) * ((p : ℝ) / q - τ)) + ((u : ℝ) * τ - v)| := by ring_nf
      _ ≤ |(u : ℝ) * ((p : ℝ) / q - τ)| + |(u : ℝ) * τ - v| := abs_add_le _ _
      _ = (u : ℝ) * |τ - (p : ℝ) / q| + |(u : ℝ) * τ - v| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg u), abs_sub_comm]
  linarith

/-! ### de Weger Inequalities and `x = 0` Counterexample -/

private lemma neg_log_one_sub_div_lt_of_lt {t a : ℝ} (ht0 : 0 < t) (hta : t < a) (ha1 : a < 1) :
    -Real.log (1 - t) / t < -Real.log (1 - a) / a := by
  have ht1 : t < 1 := hta.trans ha1
  have hsum_u : ∀ {u : ℝ}, 0 < u → u < 1 →
      HasSum (fun k : ℕ ↦ u ^ (k + 2) / ((k + 2 : ℕ) + 1))
        (-Real.log (1 - u) / u - (1 + u / 2)) := by
    intro u hu0 hu1
    have h0 := (Real.hasSum_pow_div_log_of_abs_lt_one (x := u)
      (by rwa [abs_of_pos hu0])).mul_left u⁻¹
    have h1 : HasSum (fun k : ℕ ↦ u ^ k / (k + 1)) (-Real.log (1 - u) / u) := by
      rw [div_eq_inv_mul]
      refine h0.congr_fun fun k ↦ ?_
      rw [pow_succ']
      field_simp [hu0.ne']
    have h2 := (hasSum_nat_add_iff' 2).mpr h1
    convert h2 using 1
    norm_num [Finset.sum_range_succ]
  have hle := hasSum_le (fun k ↦ by gcongr)
    (hsum_u ht0 ht1) (hsum_u (ht0.trans hta) ha1)
  linarith

/-- **de Weger's strict logarithmic inequality** (de Weger 1989, Lemma 2.2.1): for `0 < a < 1`
and `0 < |x| < a`, `|log(x + 1)| < (-log(1 - a) / a) |x|`. -/
theorem abs_log_add_one_lt {a x : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hx0 : x ≠ 0) (hxa : |x| < a) :
    |Real.log (x + 1)| < (-Real.log (1 - a) / a) * |x| := by
  rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
  · have ht0 : 0 < -x := neg_pos.mpr hx_neg
    have hta : -x < a := by rwa [abs_of_neg hx_neg] at hxa
    have ht1 : -x < 1 := hta.trans ha1
    have hlog_neg : Real.log (x + 1) < 0 := Real.log_neg (by linarith) (by linarith)
    rw [abs_of_neg hlog_neg, abs_of_neg hx_neg, show x + 1 = 1 - (-x) by ring]
    exact (div_lt_iff₀ ht0).mp (neg_log_one_sub_div_lt_of_lt ht0 hta ha1)
  · have hxa' : x < a := by rwa [abs_of_pos hx_pos] at hxa
    have hx1 : x < 1 := hxa'.trans ha1
    rw [abs_of_pos (Real.log_pos (by linarith)), abs_of_pos hx_pos]
    have hsum_log : Real.log (1 + x) + Real.log (1 - x) < 0 := by
      rw [← Real.log_mul (by linarith) (by linarith)]
      exact Real.log_neg (by nlinarith) (by nlinarith)
    have hlt_neg : Real.log (x + 1) < -Real.log (1 - x) := by rw [add_comm x 1]; linarith
    exact hlt_neg.trans
      ((div_lt_iff₀ hx_pos).mp (neg_log_one_sub_div_lt_of_lt hx_pos hxa' ha1))

/-- **de Weger's logarithmic inequality** (de Weger 1989, Lemma 2.2.1): for `0 < a < 1` and
`|x| < a`, `|log(x + 1)| ≤ (-log(1 - a) / a) |x|`. -/
theorem abs_log_add_one_le {a x : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hxa : |x| < a) :
    |Real.log (x + 1)| ≤ (-Real.log (1 - a) / a) * |x| := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · exact (abs_log_add_one_lt ha0 ha1 hx0 hxa).le

private lemma one_sub_exp_neg_div_lt_of_lt {t a : ℝ} (ht0 : 0 < t) (hta : t < a) :
    (1 - Real.exp (-a)) / a < (1 - Real.exp (-t)) / t := by
  let ψ : ℝ → ℝ := fun u ↦ (1 - Real.exp (-u)) / u
  have hderiv : ∀ u > (0 : ℝ),
      HasDerivAt ψ ((Real.exp (-u) * u - (1 - Real.exp (-u))) / u ^ 2) u := fun u hu ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-u)) u := by
      simpa using ((hasDerivAt_id' u).neg.exp).const_sub 1
    simpa only [mul_one] using h1.fun_div (hasDerivAt_id' u) hu.ne'
  have hanti : StrictAntiOn ψ (Set.Ioi 0) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi 0)
      (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hderiv u (interior_subset hu)).hasDerivWithinAt) ?_
    intro u hu
    have hu0 : 0 < u := interior_subset hu
    have hnum_eq : Real.exp (-u) * u - (1 - Real.exp (-u)) =
        Real.exp (-u) * (u + 1 - Real.exp u) := by
      rw [mul_sub, mul_add, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      ring
    have hu_lt : u + 1 - Real.exp u < 0 := sub_neg.mpr (Real.add_one_lt_exp hu0.ne')
    rw [hnum_eq]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.exp_pos _) hu_lt) (sq_pos_of_pos hu0)
  exact hanti ht0 (ht0.trans hta) hta

/-- **de Weger's strict exponential inequality** (de Weger 1989, Lemma 2.2.1): for `a > 0`
and `0 < |x| < a`, `|x| < (a / (1 - e^{-a})) |e^x - 1|`. -/
theorem abs_lt_mul_abs_exp_sub_one {a x : ℝ} (ha0 : 0 < a) (hx0 : x ≠ 0) (hxa : |x| < a) :
    |x| < (a / (1 - Real.exp (-a))) * |Real.exp x - 1| := by
  have h1_sub_pos : 0 < 1 - Real.exp (-a) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha0))
  rw [div_mul_eq_mul_div, lt_div_iff₀ h1_sub_pos]
  rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
  · have ht0 : 0 < -x := neg_pos.mpr hx_neg
    have hta : -x < a := by rwa [abs_of_neg hx_neg] at hxa
    rw [abs_of_neg hx_neg, abs_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr hx_neg)), neg_sub,
      show Real.exp x = Real.exp (-(-x)) by ring_nf]
    have hsec := (div_lt_div_iff₀ ha0 ht0).mp (one_sub_exp_neg_div_lt_of_lt ht0 hta)
    linarith
  · rw [abs_of_pos hx_pos, abs_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx_pos))]
    have ha_lt : 1 - Real.exp (-a) < a := by
      linarith [Real.add_one_lt_exp (neg_ne_zero.mpr ha0.ne')]
    have hx_lt : x < Real.exp x - 1 := by linarith [Real.add_one_lt_exp hx_pos.ne']
    nlinarith

/-- **de Weger's exponential inequality** (de Weger 1989, Lemma 2.2.1): for `a > 0` and
`|x| < a`, `|x| ≤ (a / (1 - e^{-a})) |e^x - 1|`. -/
theorem abs_le_mul_abs_exp_sub_one {a x : ℝ} (ha0 : 0 < a) (hxa : |x| < a) :
    |x| ≤ (a / (1 - Real.exp (-a))) * |Real.exp x - 1| := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · exact (abs_lt_mul_abs_exp_sub_one ha0 hx0 hxa).le

/-- **Inverted strict de Weger inequality**: for `0 < a < 1`, `z ≠ 0`, and `|e^z - 1| < a`,
`|z| < (-log(1 - a) / a) |e^z - 1|`. -/
theorem abs_lt_mul_abs_exp_sub_one_of_lt {a z : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hz0 : z ≠ 0) (hz : |Real.exp z - 1| < a) :
    |z| < (-Real.log (1 - a) / a) * |Real.exp z - 1| := by
  have hx0 : Real.exp z - 1 ≠ 0 :=
    sub_ne_zero.mpr fun h1 ↦ hz0 (by simpa using congrArg Real.log h1)
  have h := abs_log_add_one_lt ha0 ha1 hx0 hz
  rwa [sub_add_cancel, Real.log_exp] at h

/-- **Inverted de Weger inequality**: for `0 < a < 1` and `|e^z - 1| < a`,
`|z| ≤ (-log(1 - a) / a) |e^z - 1|`. -/
theorem abs_le_mul_abs_exp_sub_one_of_lt {a z : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hz : |Real.exp z - 1| < a) :
    |z| ≤ (-Real.log (1 - a) / a) * |Real.exp z - 1| := by
  have h := abs_log_add_one_le ha0 ha1 hz
  rwa [sub_add_cancel, Real.log_exp] at h

/-- **de Weger's strict transition inequalities (`\label{weber}` repaired with `x ≠ 0`)**: for
`0 < a < 1`, `x ≠ 0`, and `|x| < a`, both `|log(x + 1)| < (-log(1 - a) / a) |x|` and
`|x| < (a / (1 - e^{-a})) |e^x - 1|` hold. -/
theorem weber_repaired {a x : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hx0 : x ≠ 0) (hxa : |x| < a) :
    |Real.log (x + 1)| < (-Real.log (1 - a) / a) * |x| ∧
      |x| < (a / (1 - Real.exp (-a))) * |Real.exp x - 1| :=
  ⟨abs_log_add_one_lt ha0 ha1 hx0 hxa, abs_lt_mul_abs_exp_sub_one ha0 hx0 hxa⟩

/-- **de Weger's non-strict transition inequalities (`\label{weber}` with `≤` on all `|x| < a`)**:
for `0 < a < 1` and `|x| < a`, both `|log(x + 1)| ≤ (-log(1 - a) / a) |x|` and
`|x| ≤ (a / (1 - e^{-a})) |e^x - 1|` hold unconditionally (including at `x = 0`). -/
theorem weber_nonstrict {a x : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hxa : |x| < a) :
    |Real.log (x + 1)| ≤ (-Real.log (1 - a) / a) * |x| ∧
      |x| ≤ (a / (1 - Real.exp (-a))) * |Real.exp x - 1| :=
  ⟨abs_log_add_one_le ha0 ha1 hxa, abs_le_mul_abs_exp_sub_one ha0 hxa⟩

/-- **Counterexample at `x = 0` to the literal strict inequalities of `\label{weber}`**: there
exist `a, x ∈ ℝ` (`a = 1 / 2`, `x = 0`) satisfying `0 < a < 1` and `|x| < a` at which both strict
inequalities `|log(x + 1)| < (-log(1 - a) / a) |x|` and `|x| < (a / (1 - e^{-a})) |e^x - 1|`
fail. -/
theorem weber_counterexample_zero :
    ∃ a x : ℝ, 0 < a ∧ a < 1 ∧ |x| < a ∧
      ¬ (|Real.log (x + 1)| < (-Real.log (1 - a) / a) * |x|) ∧
      ¬ (|x| < (a / (1 - Real.exp (-a))) * |Real.exp x - 1|) := by
  refine ⟨1 / 2, 0, by norm_num, by norm_num, by norm_num, ?_, ?_⟩ <;> simp

end Papers.arxiv_2310_08422
