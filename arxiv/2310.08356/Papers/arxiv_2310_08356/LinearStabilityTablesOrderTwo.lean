module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gauthier Wissocq, Rémi Abgrall, "A new
   local and explicit kinetic method for linear and non-linear convection-diffusion problems
   with finite kinetic speeds: I. One-dimensional case", arXiv:2310.08356,
   https://arxiv.org/abs/2310.08356v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_08356/README.md.
-/


public import Papers.arxiv_2310_08356.LinearStabilityCertEngine
public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection

/-!
# Order-2 Linear Stability Tables (Table 1 `lobattoIIIC2` & Table 2 `lobattoIIIA2`)

Complete formalization of every second-order entry (`M = 1..6` deferred correction iterations
across `δ_x^1`, `δ_x^2`, and `δ_x^4`) in Table 1 (`lobattoIIIC2`) and Table 2 (`lobattoIIIA2`) of
Wissocq and Abgrall (`arXiv:2310.08356v1`), under standard Lean axioms.

## Main declarations
- `decTransportMatrix_mulVec_one_succ`,
  `sum_lastRow_decTransportMatrix_lobattoIIIC2_{four,five,six}`,
  `sum_lastRow_decTransportMatrix_lobattoIIIA2_{three,four,five,six}`.
- `lobattoIIIC2_dec{3,4,5,6}_fourierSymbol{1,2,4}_*`,
  `lobattoIIIA2_dec{1,2,3,4,5,6}_fourierSymbol{1,2,4}_*`.

## Source correspondence
- `main6.tex` (`arXiv:2310.08356v1`, Order-2 rows of Table 1 and
  Table 2, lines 1064–1110; `M = 1, 2` for `lobattoIIIC2` and `DeC(2)` are in
  `LinearStabilityOrderOneTwo`).

## Formalization notes
- Table 2 prints `0.03` and `0.07` for `lobattoIIIA2` (`M = 5, 6`) with `δ_x^4`; both schemes are
  unconditionally unstable (`λ = 0` iff stable) and explicitly refuted at `θ = π / 2` in
  `lobattoIIIA2_dec5_fourierSymbol4_unstable_at_3_div_100` and
  `lobattoIIIA2_dec6_fourierSymbol4_unstable_at_7_div_100`.
-/

public section

namespace Papers.arxiv_2310_08356

open scoped Matrix

/-! ### Last-Row Amplification Polynomials for Order-2 DeC (`M = 3..6`) -/

section DeCOrderTwoAmplification

/-- Recurrence `decTransportMatrix T (M + 1) z *ᵥ 1` advancing the DeC stage-sum vector. -/
theorem decTransportMatrix_mulVec_one_succ {s : ℕ} (T : ButcherTableau s) (M : ℕ) (z : ℂ) :
    decTransportMatrix T (M + 1) z *ᵥ 1 =
      decTransportMatrix T M z *ᵥ 1 + z ^ (M + 1) • (T.complexMatrix ^ (M + 1) *ᵥ 1) := by
  rw [decTransportMatrix_succ, Matrix.add_mulVec, Matrix.smul_mulVec]

private lemma sum_lastRow_decTransportMatrix_succ {s : ℕ} (T : ButcherTableau (s + 1))
    (M : ℕ) (z : ℂ) :
    (∑ j : Fin (s + 1), decTransportMatrix T (M + 1) z (Fin.last s) j) =
      (∑ j : Fin (s + 1), decTransportMatrix T M z (Fin.last s) j) +
        z ^ (M + 1) * ((T.complexMatrix ^ (M + 1) *ᵥ 1) (Fin.last s)) := by
  have hrow : ∀ B : Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ,
      (∑ j : Fin (s + 1), B (Fin.last s) j) = (B *ᵥ 1) (Fin.last s) := fun B ↦ by
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
  rw [hrow, hrow, decTransportMatrix_mulVec_one_succ]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private lemma complexMatrix_pow_mulVec_one {s : ℕ} (T : ButcherTableau s) (m : ℕ) (i : Fin s) :
    ((T.complexMatrix ^ m) *ᵥ 1) i = (((T.matrix ^ m) *ᵥ 1) i : ℂ) := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    have hfun : T.complexMatrix ^ m *ᵥ 1 = fun j ↦ ((T.matrix ^ m *ᵥ 1) j : ℂ) := funext ih
    rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hfun]
    simp only [Matrix.mulVec, dotProduct, ButcherTableau.complexMatrix_apply]; push_cast; rfl

private lemma mulVec_fin2_eq (A : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → ℝ)
    (h0 : A 0 0 * u 0 + A 0 1 * u 1 = v 0) (h1 : A 1 0 * u 0 + A 1 1 * u 1 = v 1) :
    A *ᵥ u = v := by
  ext i; fin_cases i <;> simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma vec2_one (a b : ℝ) : (![a, b] : Fin 2 → ℝ) 1 = b := rfl

private lemma iiic2_step {a b c d : ℝ} (h0 : a / 2 - b / 2 = c) (h1 : a / 2 + b / 2 = d) :
    lobattoIIIC2.matrix *ᵥ ![a, b] = ![c, d] :=
  mulVec_fin2_eq _ _ _
    (by simp only [lobattoIIIC2_matrix_00, lobattoIIIC2_matrix_01, Matrix.cons_val_zero,
      Matrix.cons_val_one]; linarith)
    (by simp only [lobattoIIIC2_matrix_10, lobattoIIIC2_matrix_11, Matrix.cons_val_zero,
      Matrix.cons_val_one]; linarith)

private lemma lobattoIIIC2_pow_mulVec_one :
    (lobattoIIIC2.matrix ^ 1 *ᵥ 1 = ![0, 1]) ∧
    (lobattoIIIC2.matrix ^ 2 *ᵥ 1 = ![-1 / 2, 1 / 2]) ∧
    (lobattoIIIC2.matrix ^ 3 *ᵥ 1 = ![-1 / 2, 0]) ∧
    (lobattoIIIC2.matrix ^ 4 *ᵥ 1 = ![-1 / 4, -1 / 4]) ∧
    (lobattoIIIC2.matrix ^ 5 *ᵥ 1 = ![0, -1 / 4]) ∧
    (lobattoIIIC2.matrix ^ 6 *ᵥ 1 = ![1 / 8, -1 / 8]) := by
  have h1 : lobattoIIIC2.matrix ^ 1 *ᵥ 1 = ![0, 1] := by
    rw [pow_one, show (1 : Fin 2 → ℝ) = ![1, 1] from by ext i; fin_cases i <;> rfl]
    exact iiic2_step (by norm_num) (by norm_num)
  have h2 : lobattoIIIC2.matrix ^ 2 *ᵥ 1 = ![-1 / 2, 1 / 2] := by
    rw [pow_succ' _ 1, ← Matrix.mulVec_mulVec, h1]; exact iiic2_step (by norm_num) (by norm_num)
  have h3 : lobattoIIIC2.matrix ^ 3 *ᵥ 1 = ![-1 / 2, 0] := by
    rw [pow_succ' _ 2, ← Matrix.mulVec_mulVec, h2]; exact iiic2_step (by norm_num) (by norm_num)
  have h4 : lobattoIIIC2.matrix ^ 4 *ᵥ 1 = ![-1 / 4, -1 / 4] := by
    rw [pow_succ' _ 3, ← Matrix.mulVec_mulVec, h3]; exact iiic2_step (by norm_num) (by norm_num)
  have h5 : lobattoIIIC2.matrix ^ 5 *ᵥ 1 = ![0, -1 / 4] := by
    rw [pow_succ' _ 4, ← Matrix.mulVec_mulVec, h4]; exact iiic2_step (by norm_num) (by norm_num)
  have h6 : lobattoIIIC2.matrix ^ 6 *ᵥ 1 = ![1 / 8, -1 / 8] := by
    rw [pow_succ' _ 5, ← Matrix.mulVec_mulVec, h5]; exact iiic2_step (by norm_num) (by norm_num)
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private lemma lobattoIIIA2_pow_mulVec_one (m : ℕ) :
    lobattoIIIA2.matrix ^ (m + 1) *ᵥ 1 = ![0, (1 / 2 : ℝ) ^ m] := by
  induction m with
  | zero => rw [pow_one, pow_zero]; exact mulVec_fin2_eq _ _ _ (by simp) (by simp; norm_num)
  | succ m ih =>
    rw [pow_succ' lobattoIIIA2.matrix (m + 1), ← Matrix.mulVec_mulVec, ih]
    exact mulVec_fin2_eq _ _ _ (by simp) (by simp [pow_succ]; ring)

private lemma expTaylorPoly_two_eq (z : ℂ) : Dahlquist.expTaylorPoly 2 z = 1 + z + z ^ 2 / 2 := by
  simp only [Dahlquist.expTaylorPoly_succ, Dahlquist.expTaylorPoly_zero, Nat.factorial]
  push_cast; ring

/-- Last-row amplification of `lobattoIIIC2` DeC after `M = 4` iterations. -/
theorem sum_lastRow_decTransportMatrix_lobattoIIIC2_four (z : ℂ) :
    (∑ j : Fin 2, decTransportMatrix lobattoIIIC2 4 z 1 j) = 1 + z + z ^ 2 / 2 - z ^ 4 / 4 := by
  rw [show (1 : Fin 2) = Fin.last 1 from rfl, sum_lastRow_decTransportMatrix_succ,
    show (Fin.last 1 : Fin 2) = 1 from rfl,
    sum_lastRow_decTransportMatrix_lobattoIIIC2_three_eq_expTaylorPoly, expTaylorPoly_two_eq,
    complexMatrix_pow_mulVec_one, lobattoIIIC2_pow_mulVec_one.2.2.2.1, vec2_one]; push_cast; ring

/-- Last-row amplification of `lobattoIIIC2` DeC after `M = 5` iterations. -/
theorem sum_lastRow_decTransportMatrix_lobattoIIIC2_five (z : ℂ) :
    (∑ j : Fin 2, decTransportMatrix lobattoIIIC2 5 z 1 j) =
      1 + z + z ^ 2 / 2 - z ^ 4 / 4 - z ^ 5 / 4 := by
  rw [show (1 : Fin 2) = Fin.last 1 from rfl, sum_lastRow_decTransportMatrix_succ,
    show (Fin.last 1 : Fin 2) = 1 from rfl, sum_lastRow_decTransportMatrix_lobattoIIIC2_four,
    complexMatrix_pow_mulVec_one, lobattoIIIC2_pow_mulVec_one.2.2.2.2.1, vec2_one]; push_cast; ring

/-- Last-row amplification of `lobattoIIIC2` DeC after `M = 6` iterations. -/
theorem sum_lastRow_decTransportMatrix_lobattoIIIC2_six (z : ℂ) :
    (∑ j : Fin 2, decTransportMatrix lobattoIIIC2 6 z 1 j) =
      1 + z + z ^ 2 / 2 - z ^ 4 / 4 - z ^ 5 / 4 - z ^ 6 / 8 := by
  rw [show (1 : Fin 2) = Fin.last 1 from rfl, sum_lastRow_decTransportMatrix_succ,
    show (Fin.last 1 : Fin 2) = 1 from rfl, sum_lastRow_decTransportMatrix_lobattoIIIC2_five,
    complexMatrix_pow_mulVec_one, lobattoIIIC2_pow_mulVec_one.2.2.2.2.2, vec2_one]; push_cast; ring

/-- Last-row amplification of `lobattoIIIA2` DeC after `M = 3` iterations. -/
theorem sum_lastRow_decTransportMatrix_lobattoIIIA2_three (z : ℂ) :
    (∑ j : Fin 2, decTransportMatrix lobattoIIIA2 3 z 1 j) = 1 + z + z ^ 2 / 2 + z ^ 3 / 4 := by
  rw [show (1 : Fin 2) = Fin.last 1 from rfl, sum_lastRow_decTransportMatrix_succ,
    show (Fin.last 1 : Fin 2) = 1 from rfl,
    sum_lastRow_decTransportMatrix_lobattoIIIA2_two_eq_expTaylorPoly, expTaylorPoly_two_eq,
    complexMatrix_pow_mulVec_one, lobattoIIIA2_pow_mulVec_one, vec2_one]; push_cast; ring

/-- Last-row amplification of `lobattoIIIA2` DeC after `M = 4` iterations. -/
theorem sum_lastRow_decTransportMatrix_lobattoIIIA2_four (z : ℂ) :
    (∑ j : Fin 2, decTransportMatrix lobattoIIIA2 4 z 1 j) =
      1 + z + z ^ 2 / 2 + z ^ 3 / 4 + z ^ 4 / 8 := by
  rw [show (1 : Fin 2) = Fin.last 1 from rfl, sum_lastRow_decTransportMatrix_succ,
    show (Fin.last 1 : Fin 2) = 1 from rfl, sum_lastRow_decTransportMatrix_lobattoIIIA2_three,
    complexMatrix_pow_mulVec_one, lobattoIIIA2_pow_mulVec_one, vec2_one]; push_cast; ring

/-- Last-row amplification of `lobattoIIIA2` DeC after `M = 5` iterations. -/
theorem sum_lastRow_decTransportMatrix_lobattoIIIA2_five (z : ℂ) :
    (∑ j : Fin 2, decTransportMatrix lobattoIIIA2 5 z 1 j) =
      1 + z + z ^ 2 / 2 + z ^ 3 / 4 + z ^ 4 / 8 + z ^ 5 / 16 := by
  rw [show (1 : Fin 2) = Fin.last 1 from rfl, sum_lastRow_decTransportMatrix_succ,
    show (Fin.last 1 : Fin 2) = 1 from rfl, sum_lastRow_decTransportMatrix_lobattoIIIA2_four,
    complexMatrix_pow_mulVec_one, lobattoIIIA2_pow_mulVec_one, vec2_one]; push_cast; ring

/-- Last-row amplification of `lobattoIIIA2` DeC after `M = 6` iterations. -/
theorem sum_lastRow_decTransportMatrix_lobattoIIIA2_six (z : ℂ) :
    (∑ j : Fin 2, decTransportMatrix lobattoIIIA2 6 z 1 j) =
      1 + z + z ^ 2 / 2 + z ^ 3 / 4 + z ^ 4 / 8 + z ^ 5 / 16 + z ^ 6 / 32 := by
  rw [show (1 : Fin 2) = Fin.last 1 from rfl, sum_lastRow_decTransportMatrix_succ,
    show (Fin.last 1 : Fin 2) = 1 from rfl, sum_lastRow_decTransportMatrix_lobattoIIIA2_five,
    complexMatrix_pow_mulVec_one, lobattoIIIA2_pow_mulVec_one, vec2_one]; push_cast; ring

end DeCOrderTwoAmplification

/-! ### Order-2 Table 1 (`lobattoIIIC2`) and Table 2 (`lobattoIIIA2`) Certificates -/

section OrderTwoCertificates

private def iiic2_m4_g1_Q : Poly2 :=
  [[32], [0, -32], [0, 32], [0, 16, -128, 64], [0, 0, 96, -64], [0, 0, -32, 32], [],
   [0, 0, 0, -16]]
private def iiic2_m4_g1_tree : BernTree := .split (.leaf 16) (.split (.leaf 16) (.leaf 16))
private def iiic2_m4_g2_Q : Poly2 :=
  [[69984], [0, 0, -23328], [0, 69984, 11664, -15552],
   [104976, 34992, -43740, -101088, -10368, 20736, 5184],
   [0, 0, 209952, 69984, -87480, -31104, 7776, 3456],
   [0, -209952, -104976, 122472, 69012, -19440, -14904, 576, 1152], [],
   [0, 0, -104976, -69984, 75816, 44712, -23409, -9936, 3744, 768, -256]]
private def iiic2_m4_g2_tree : BernTree :=
  .split (.leaf 16) (.split (.leaf 16) (.split (.leaf 16) (.split (.leaf 16) (.leaf 16))))
private def iiic2_m5_g1_Q : Poly2 :=
  [[32], [0, -32], [0, 32], [0, 16, -128, 64], [0, 0, -64, 256, -128], [0, 0, 32, -224, 128],
   [0, 0, 0, 96, -64], [0, 0, 0, -16], [0, 0, 0, 0, 32], [0, 0, 0, 0, -32]]
private def iiic2_m5_g2_Q : Poly2 :=
  [[629856], [0, 0, -209952], [0, 629856, 104976, -139968],
   [944784, 314928, -393660, -909792, -93312, 186624, 46656],
   [0, 0, -1259712, -419904, 524880, 653184, 31104, -124416, -31104],
   [0, 1889568, 944784, -1102248, -1880820, -244944, 659016, 181440, -57024, -20736],
   [0, 0, 0, 1889568, 944784, -1102248, -551124, 198288, 104976, -10368, -6912],
   [0, 0, -944784, -629856, 682344, 402408, -210681, -89424, 33696, 6912, -2304],
   [0, 0, 0, 0, 629856, 419904, -454896, -268272, 140454, 59616, -22464, -4608, 1536],
   [0, 0, 0, -1889568, -1574640, 1574640, 1312200, -590490, -427923, 131220, 64800, -17280,
    -3840, 1024]]
private def iiic2_m5_g2_tree : BernTree :=
  .split (.leaf 16) (.split (.leaf 16) (.split (.leaf 16) (.leaf 16)))
private def iiic2_m6_g1_Q : Poly2 :=
  [[128], [0, -128], [0, 128], [0, 64, -512, 256], [0, 0, -256, 1024, -512],
   [0, 0, 0, 256, -1024, 512], [0, 0, 0, -256, 1024, -512], [0, 0, 0, 64, -512, 256],
   [0, 0, 0, 0, 128], [0, 0, 0, 0, 0, -128], [0, 0, 0, 0, 0, 128], [0, 0, 0, 0, 0, -64]]
private def iiic2_m6_g1_tree : BernTree :=
  .split (.leaf 16) (.split (.leaf 16) (.split (.leaf 16) (.split (.leaf 16) (.leaf 16))))
private def iiic2_m6_g2_Q : Poly2 :=
  [[22674816], [0, 0, -7558272], [0, 22674816, 3779136, -5038848],
   [34012224, 11337408, -14171760, -32752512, -3359232, 6718464, 1679616],
   [0, 0, -45349632, -15116544, 18895680, 23514624, 1119744, -4478976, -1119744],
   [0, 0, 0, 0, 15116544, 5038848, -6298560, -7838208, -373248, 1492992, 373248],
   [0, 0, 0, -45349632, -22674816, 26453952, 30023136, 839808, -9517824, -2115072, 808704,
    248832],
   [0, 0, 34012224, 22674816, -24564384, -44719776, -7532028, 20855232, 7045056, -3608064,
    -1363392, 207360, 82944],
   [0, 0, 0, 0, 22674816, 15116544, -16376256, -9657792, 5056344, 2146176, -808704, -165888,
    55296],
   [0, 0, 0, 0, 0, 0, -7558272, -5038848, 5458752, 3219264, -1685448, -715392, 269568, 55296,
    -18432],
   [0, 0, 0, 0, 0, 22674816, 18895680, -18895680, -15746400, 7085880, 5135076, -1574640,
    -777600, 207360, 46080, -12288],
   [0, 0, 0, 0, -34012224, -34012224, 31177872, 34642080, -12990780, -14722884, 3440151,
    3271752, -641520, -380160, 76032, 18432, -4096]]
private def iiic2_m6_g2_tree : BernTree :=
  .split (.leaf 16) (.split (.split (.leaf 16) (.leaf 16)) (.leaf 16))
private def iiia2_m3_g1_Q : Poly2 :=
  [[32], [0, -32], [0, -16, 32], [0, 16, -32], [0, 0, 16], [0, 0, -8]]
private def iiia2_m4_g1_Q : Poly2 :=
  [[128], [0, -128], [0, -64, 128], [0, 0, 128, -128], [0, 0, -128, 128], [0, 0, 32, -64],
   [0, 0, 0, 32], [0, 0, 0, -16]]
private def iiia2_m5_g1_Q : Poly2 :=
  [[512], [0, -512], [0, -256, 512], [0, 0, 512, -512], [0, 0, 128, -768, 512],
   [0, 0, -128, 768, -512], [0, 0, 0, -256, 256], [0, 0, 0, 64, -128], [0, 0, 0, 0, 64],
   [0, 0, 0, 0, -32]]
private def iiia2_m6_g1_Q : Poly2 :=
  [[2048], [0, -2048], [0, -1024, 2048], [0, 0, 2048, -2048], [0, 0, 512, -3072, 2048],
   [0, 0, 0, -1536, 4096, -2048], [0, 0, 0, 1536, -4096, 2048], [0, 0, 0, -256, 1536, -1024],
   [0, 0, 0, 0, -512, 512], [0, 0, 0, 0, 128, -256], [0, 0, 0, 0, 0, 128], [0, 0, 0, 0, 0, -64]]
private def iiia2_m3_g2_Q : Poly2 :=
  [[7776], [0, 0, -2592], [0, -3888, -648, 864, 864], [11664, 3888, -4860, -3456, 144, 576],
   [0, 0, 3888, 1296, -1620, -288, 192], [0, -5832, -2916, 3402, 1269, -756, -144, 64]]
private def iiia2_m3_g2_tree : BernTree :=
  .split (.leaf 16) (.split (.leaf 16) (.split (.leaf 16) (.leaf 16)))
private def iiia2_m4_g2_Q : Poly2 :=
  [[279936], [0, 0, -93312], [0, -139968, -23328, 31104, 31104],
   [0, 0, 0, 93312, 15552, -20736, -10368],
   [0, 0, -279936, -93312, 116640, 51840, -8640, -6912],
   [0, 209952, 104976, -122472, -92340, 11664, 24624, 1152, -2304],
   [0, 0, 0, 69984, 34992, -40824, -15228, 9072, 1728, -768],
   [0, 0, -104976, -69984, 75816, 44712, -23409, -9936, 3744, 768, -256]]
private def iiia2_m4_g2_tree : BernTree :=
  .split (.leaf 16) (.split (.split (.leaf 16) (.leaf 16)) (.leaf 16))
private def iiia2_m5_g2_Q : Poly2 :=
  [[10077696], [0, 0, -3359232], [0, -5038848, -839808, 1119744, 1119744],
   [0, 0, 0, 3359232, 559872, -746496, -373248],
   [0, 0, 2519424, 839808, -1049760, -1866240, -155520, 373248, 124416],
   [0, -7558272, -3779136, 4408992, 6683472, 699840, -2286144, -663552, 186624, 82944],
   [0, 0, 0, -5038848, -2519424, 2939328, 1656288, -466560, -357696, 13824, 27648],
   [0, 0, 3779136, 2519424, -2729376, -2449440, 422820, 847584, 47952, -136512, -11520, 9216],
   [0, 0, 0, 0, 1259712, 839808, -909792, -536544, 280908, 119232, -44928, -9216, 3072],
   [0, 0, 0, -1889568, -1574640, 1574640, 1312200, -590490, -427923, 131220, 64800, -17280,
    -3840, 1024]]
private def iiia2_m5_g2_tree : BernTree := .split (.split (.leaf 16) (.leaf 16)) (.leaf 16)
private def iiia2_m6_g2_Q : Poly2 :=
  [[362797056], [0, 0, -120932352], [0, -181398528, -30233088, 40310784, 40310784],
   [0, 0, 0, 120932352, 20155392, -26873856, -13436928],
   [0, 0, 90699264, 30233088, -37791360, -67184640, -5598720, 13436928, 4478976],
   [0, 0, 0, 0, -90699264, -30233088, 37791360, 33592320, 0, -5971968, -1492992],
   [0, 0, 0, 272097792, 136048896, -158723712, -139828032, 8398080, 40310784, 7464960, -3234816,
    -995328],
   [0, 0, -136048896, -90699264, 98257536, 148646016, 15011568, -65784960, -21601728, 10513152,
    4707072, -497664, -331776],
   [0, 0, 0, 0, -90699264, -60466176, 65505024, 48708864, -15186528, -14463360, 1041984,
    1969920, 27648, -110592],
   [0, 0, 0, 68024448, 56687040, -56687040, -62355744, 11179944, 26322732, 1714608, -5703696,
    -808704, 677376, 73728, -36864],
   [0, 0, 0, 0, 0, 22674816, 18895680, -18895680, -15746400, 7085880, 5135076, -1574640,
    -777600, 207360, 46080, -12288],
   [0, 0, 0, 0, -34012224, -34012224, 31177872, 34642080, -12990780, -14722884, 3440151,
    3271752, -641520, -380160, 76032, 18432, -4096]]
private def iiia2_m6_g2_tree : BernTree :=
  .split (.leaf 16) (.split (.leaf 16) (.split (.split (.leaf 16) (.leaf 16)) (.leaf 16)))

end OrderTwoCertificates

/-! ### Table 1 (`lobattoIIIC2`, `M = 3..6`) and Table 2 (`lobattoIIIA2`, `M = 1..6`) Bounds -/

section OrderTwoTables

private lemma complex_norm_sq_eq' (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring
private lemma complex_norm_le_one_iff_sq' (z : ℂ) : ‖z‖ ≤ 1 ↔ ‖z‖ ^ 2 ≤ 1 :=
  ⟨fun _ ↦ by nlinarith [norm_nonneg z], fun _ ↦ by nlinarith [norm_nonneg z]⟩
private lemma complex_one_lt_norm_iff_sq' (z : ℂ) : 1 < ‖z‖ ↔ 1 < ‖z‖ ^ 2 :=
  ⟨fun _ ↦ by nlinarith [norm_nonneg z], fun _ ↦ by nlinarith [norm_nonneg z]⟩
private lemma neg_mul_fourierSymbol4_eq (lam θ : ℝ) :
    -(lam : ℂ) * fourierSymbol4 θ = Complex.I * ((-(lam * (fourierSymbol4 θ).im) : ℝ) : ℂ) := by
  rw [fourierSymbol4_im, fourierSymbol4_apply]; push_cast; ring
private lemma fourierSymbol4_pi_div_two_im : (fourierSymbol4 (Real.pi / 2)).im = 4 / 3 := by
  rw [fourierSymbol4_im, show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi_div_two,
    Real.sin_pi]; norm_num
private lemma fourierSymbol1_pi : fourierSymbol1 Real.pi = 2 := by
  apply Complex.ext <;> [rw [fourierSymbol1_re, Real.cos_pi]; rw [fourierSymbol1_im, Real.sin_pi]]
  <;> norm_num
private lemma fourierSymbol4_im_sq_mul_le {lam c : ℝ} (hlam0 : 0 ≤ lam) (hlam : lam ≤ c)
    (θ : ℝ) : (lam * (fourierSymbol4 θ).im) ^ 2 ≤ c ^ 2 * (1883 / 1000) := by
  have him := fourierSymbol4_im_sq_le θ; have him0 : 0 ≤ (fourierSymbol4 θ).im ^ 2 := sq_nonneg _
  have hlam2 : lam ^ 2 ≤ c ^ 2 := by nlinarith
  rw [mul_pow]; nlinarith
private lemma g4_arccos_neg_quarter_sq (c : ℝ) :
    (-(c * (fourierSymbol4 (Real.arccos (-1 / 4))).im)) ^ 2 = c ^ 2 * (1445 / 768) := by
  rw [neg_sq, mul_pow, fourierSymbol4_im_sq_at_arccos_neg_quarter]
private lemma one_add_mul_div_le_one_iff (a P c : ℝ) (ha : 0 ≤ a) (hc : 0 < c)
    (h0 : a = 0 → P ≤ 0) : 1 + a * P / c ≤ 1 ↔ P ≤ 0 := by
  refine ⟨fun h ↦ ?_, fun hP ↦ ?_⟩
  · by_cases ha0 : a = 0
    · exact h0 ha0
    · by_contra hgt; push Not at hgt
      have : 0 < a * P / c := div_pos (mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) hgt) hc
      linarith
  · have : a * P / c ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ha hP) hc.le
    linarith
private lemma one_add_evenPow_sub_four_le_iff (k : ℕ) (_ : 1 ≤ k) (c : ℝ) (hc : 0 < c)
    (y : ℝ) : 1 + y ^ (2 * k) * (y ^ 2 - 4) / c ≤ 1 ↔ y ^ 2 ≤ 4 := by
  rw [one_add_mul_div_le_one_iff (y ^ (2 * k)) (y ^ 2 - 4) c
    (Even.pow_nonneg (even_two_mul k) y) hc (fun h ↦ by
    have hy2 : y ^ 2 = 0 := by
      by_contra hne
      have hp : 0 < (y ^ 2) ^ k := pow_pos (lt_of_le_of_ne (sq_nonneg y) (Ne.symm hne)) k
      rw [← pow_mul] at hp; linarith
    rw [hy2]; norm_num)]
  exact sub_nonpos

private lemma dec_g1_stable {T : ButcherTableau 2} {M : ℕ} (D : ℤ) (cs : List ℤ) (Q : Poly2)
    (p q d : ℕ) (tr : BernTree) (n1 n2 : ℕ)
    (hamp : ∀ z, (∑ j : Fin 2, decTransportMatrix T M z 1 j) = evalPoly1Complex cs z / (D : ℂ))
    (hchk : (decide (0 < D ∧ 0 < p ∧ 0 < q) && checkCertG1 D cs Q p q d tr n1 n2) = true)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ (p : ℝ) / q) (θ : ℝ) :
    ‖∑ j : Fin 2, decTransportMatrix T M (-(lam : ℂ) * fourierSymbol1 θ) 1 j‖ ≤ 1 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rw [hamp]
  exact stable_of_checkCertG1 D hchk.1.1 cs Q p q d hchk.1.2.1 hchk.1.2.2 tr n1 n2 hchk.2 h0 h1 θ

private lemma dec_g2_stable {T : ButcherTableau 2} {M : ℕ} (D : ℤ) (cs : List ℤ) (Q : Poly2)
    (p q d : ℕ) (tr : BernTree) (n1 n2 : ℕ)
    (hamp : ∀ z, (∑ j : Fin 2, decTransportMatrix T M z 1 j) =
      evalPoly1Complex cs (3 * z) / (D : ℂ))
    (hchk : (decide (0 < D ∧ 0 < p ∧ 0 < q) && checkCertG2 D cs Q p q d tr n1 n2) = true)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ (p : ℝ) / q) (θ : ℝ) :
    ‖∑ j : Fin 2, decTransportMatrix T M (-(lam : ℂ) * fourierSymbol2 θ) 1 j‖ ≤ 1 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rw [hamp, show 3 * (-(lam : ℂ) * fourierSymbol2 θ) = -(lam : ℂ) * (3 * fourierSymbol2 θ) by ring]
  exact stable_of_checkCertG2 D hchk.1.1 cs Q p q d hchk.1.2.1 hchk.1.2.2 tr n1 n2 hchk.2 h0 h1 θ

private lemma dec_g1_unstable {T : ButcherTableau 2} {M : ℕ} (D : ℤ) (cs : List ℤ) (Q : Poly2)
    (p q un ud : ℕ)
    (hamp : ∀ z, (∑ j : Fin 2, decTransportMatrix T M z 1 j) = evalPoly1Complex cs z / (D : ℂ))
    (hchk : (decide (0 < D ∧ 0 < p ∧ 0 < q ∧ 0 < un ∧ 0 < ud ∧ un ≤ 2 * ud) &&
      (poly2ComplexNormSqDefect D cs [0, 1] [1] [0, 2, -1] == poly2Mul [[], [0, 1]] Q) &&
      checkPoly2NegAt Q p q un ud) = true) :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 2, decTransportMatrix T M
      (-(((p : ℝ) / q : ℝ) : ℂ) * fourierSymbol1 θ) 1 j‖ := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  refine ⟨Real.arccos (1 - (un : ℝ) / ud), ?_⟩
  rw [hamp]; exact unstable_of_cert_g1 D hchk.1.1.1 cs Q p q un ud hchk.1.1.2.1
    hchk.1.1.2.2.1 hchk.1.1.2.2.2.1 hchk.1.1.2.2.2.2.1 hchk.1.1.2.2.2.2.2 hchk.1.2 hchk.2

private lemma dec_g2_unstable {T : ButcherTableau 2} {M : ℕ} (D : ℤ) (cs : List ℤ) (Q : Poly2)
    (p q un ud : ℕ)
    (hamp : ∀ z, (∑ j : Fin 2, decTransportMatrix T M z 1 j) =
      evalPoly1Complex cs (3 * z) / (D : ℂ))
    (hchk : (decide (0 < D ∧ 0 < p ∧ 0 < q ∧ 0 < un ∧ 0 < ud ∧ un ≤ 2 * ud) &&
      (poly2ComplexNormSqDefect D cs [0, 0, 1] [3, 1] [0, 2, -1] ==
        poly2Mul [[], [0, 0, 1]] Q) &&
      checkPoly2NegAt Q p q un ud) = true) :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 2, decTransportMatrix T M
      (-(((p : ℝ) / q : ℝ) : ℂ) * fourierSymbol2 θ) 1 j‖ := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  refine ⟨Real.arccos (1 - (un : ℝ) / ud), ?_⟩
  rw [hamp, show 3 * (-(((p : ℝ) / q : ℝ) : ℂ) * fourierSymbol2 _) =
    -(((p : ℝ) / q : ℝ) : ℂ) * (3 * fourierSymbol2 _) by ring]
  exact unstable_of_cert_g2 D hchk.1.1.1 cs Q p q un ud hchk.1.1.2.1
    hchk.1.1.2.2.1 hchk.1.1.2.2.2.1 hchk.1.1.2.2.2.2.1 hchk.1.1.2.2.2.2.2 hchk.1.2 hchk.2

private lemma iiic2_m4_amp1 (z : ℂ) : (∑ j : Fin 2, decTransportMatrix lobattoIIIC2 4 z 1 j) =
    evalPoly1Complex [4, 4, 2, 0, -1] z / (4 : ℤ) := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIC2_four]; simp; ring
private lemma iiic2_m4_amp2 (z : ℂ) : (∑ j : Fin 2, decTransportMatrix lobattoIIIC2 4 z 1 j) =
    evalPoly1Complex [324, 108, 18, 0, -1] (3 * z) / (324 : ℤ) := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIC2_four]; simp; ring
private lemma iiic2_m5_amp1 (z : ℂ) : (∑ j : Fin 2, decTransportMatrix lobattoIIIC2 5 z 1 j) =
    evalPoly1Complex [4, 4, 2, 0, -1, -1] z / (4 : ℤ) := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIC2_five]; simp; ring
private lemma iiic2_m5_amp2 (z : ℂ) : (∑ j : Fin 2, decTransportMatrix lobattoIIIC2 5 z 1 j) =
    evalPoly1Complex [972, 324, 54, 0, -3, -1] (3 * z) / (972 : ℤ) := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIC2_five]; simp; ring
private lemma iiic2_m6_amp1 (z : ℂ) : (∑ j : Fin 2, decTransportMatrix lobattoIIIC2 6 z 1 j) =
    evalPoly1Complex [8, 8, 4, 0, -2, -2, -1] z / (8 : ℤ) := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIC2_six]; simp; ring
private lemma iiic2_m6_amp2 (z : ℂ) : (∑ j : Fin 2, decTransportMatrix lobattoIIIC2 6 z 1 j) =
    evalPoly1Complex [5832, 1944, 324, 0, -18, -6, -1] (3 * z) / (5832 : ℤ) := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIC2_six]; simp; ring

/-! #### Table 1 (`lobattoIIIC2`, `M = 3..6`) -/

/-- Exact CFL condition `λ ≤ 1` for `lobattoIIIC2` DeC (`M = 3`) with `δ_x^1`. -/
theorem lobattoIIIC2_dec3_fourierSymbol1_stable_iff {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ θ : ℝ, ‖∑ j : Fin 2, decTransportMatrix lobattoIIIC2 3
      (-(lam : ℂ) * fourierSymbol1 θ) 1 j‖ ≤ 1) ↔ lam ≤ 1 := by
  simpa only [sum_lastRow_decTransportMatrix_lobattoIIIC2_three_eq_expTaylorPoly] using
    dec2_fourierSymbol1_stable_iff hlam

/-- Exact CFL condition `3 λ^3 ≤ 2` for `lobattoIIIC2` DeC (`M = 3`) with `δ_x^2`. -/
theorem lobattoIIIC2_dec3_fourierSymbol2_stable_iff {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ θ : ℝ, ‖∑ j : Fin 2, decTransportMatrix lobattoIIIC2 3
      (-(lam : ℂ) * fourierSymbol2 θ) 1 j‖ ≤ 1) ↔ 3 * lam ^ 3 ≤ 2 := by
  simpa only [sum_lastRow_decTransportMatrix_lobattoIIIC2_three_eq_expTaylorPoly] using
    dec2_fourierSymbol2_stable_iff hlam

/-- Stability of `lobattoIIIC2` DeC (`M = 3`) with `δ_x^2` for `0 ≤ λ ≤ 87 / 100`. -/
theorem lobattoIIIC2_dec3_fourierSymbol2_stable_of_le_87_div_100 {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ 87 / 100) (θ : ℝ) :
    ‖∑ j : Fin 2, decTransportMatrix lobattoIIIC2 3 (-(lam : ℂ) * fourierSymbol2 θ) 1 j‖ ≤ 1 := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIC2_three_eq_expTaylorPoly]
  exact dec2_fourierSymbol2_stable_of_le_87_div_100 hlam0 hlam θ

/-- Instability of `lobattoIIIC2` DeC (`M = 3`) with `δ_x^2` at `λ = 88 / 100`. -/
theorem lobattoIIIC2_dec3_fourierSymbol2_unstable_at_88_div_100 :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 2, decTransportMatrix lobattoIIIC2 3
      (-((88 / 100 : ℝ) : ℂ) * fourierSymbol2 θ) 1 j‖ := by
  simpa only [sum_lastRow_decTransportMatrix_lobattoIIIC2_three_eq_expTaylorPoly] using
    dec2_fourierSymbol2_unstable_at_88_div_100

/-- Unconditional instability (`λ = 0`) for `lobattoIIIC2` DeC (`M = 3`) with `δ_x^4`. -/
theorem lobattoIIIC2_dec3_fourierSymbol4_stable_iff {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ θ : ℝ, ‖∑ j : Fin 2, decTransportMatrix lobattoIIIC2 3
      (-(lam : ℂ) * fourierSymbol4 θ) 1 j‖ ≤ 1) ↔ lam = 0 := by
  simpa only [sum_lastRow_decTransportMatrix_lobattoIIIC2_three_eq_expTaylorPoly] using
    dec2_fourierSymbol4_stable_iff hlam

/-- Stability of `lobattoIIIC2` DeC (`M = 4`) with `δ_x^1` for `0 ≤ λ ≤ 78 / 100`. -/
theorem lobattoIIIC2_dec4_fourierSymbol1_stable_of_le_78_div_100 {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ 78 / 100) (θ : ℝ) :
    ‖∑ j : Fin 2, decTransportMatrix lobattoIIIC2 4 (-(lam : ℂ) * fourierSymbol1 θ) 1 j‖ ≤ 1 :=
  dec_g1_stable 4 [4, 4, 2, 0, -1] iiic2_m4_g1_Q 78 100 7 iiic2_m4_g1_tree 6 4 iiic2_m4_amp1
    (by decide) hlam0 hlam θ

/-- Instability of `lobattoIIIC2` DeC (`M = 4`) with `δ_x^1` at `λ = 79 / 100`. -/
theorem lobattoIIIC2_dec4_fourierSymbol1_unstable_at_79_div_100 :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 2, decTransportMatrix lobattoIIIC2 4
      (-((79 / 100 : ℝ) : ℂ) * fourierSymbol1 θ) 1 j‖ := by
  simpa only [Nat.cast_ofNat] using
    dec_g1_unstable 4 [4, 4, 2, 0, -1] iiic2_m4_g1_Q 79 100 5 3 iiic2_m4_amp1 (by decide)

/-- Stability of `lobattoIIIC2` DeC (`M = 4`) with `δ_x^2` for `0 ≤ λ ≤ 96 / 100`. -/
theorem lobattoIIIC2_dec4_fourierSymbol2_stable_of_le_96_div_100 {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ 96 / 100) (θ : ℝ) :
    ‖∑ j : Fin 2, decTransportMatrix lobattoIIIC2 4 (-(lam : ℂ) * fourierSymbol2 θ) 1 j‖ ≤ 1 :=
  dec_g2_stable 324 [324, 108, 18, 0, -1] iiic2_m4_g2_Q 96 100 7 iiic2_m4_g2_tree 6 11
    iiic2_m4_amp2 (by decide) hlam0 hlam θ

/-- Instability of `lobattoIIIC2` DeC (`M = 4`) with `δ_x^2` at `λ = 97 / 100`. -/
theorem lobattoIIIC2_dec4_fourierSymbol2_unstable_at_97_div_100 :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 2, decTransportMatrix lobattoIIIC2 4
      (-((97 / 100 : ℝ) : ℂ) * fourierSymbol2 θ) 1 j‖ := by
  simpa only [Nat.cast_ofNat] using
    dec_g2_unstable 324 [324, 108, 18, 0, -1] iiic2_m4_g2_Q 97 100 9 5 iiic2_m4_amp2 (by decide)

/-- Imaginary-axis squared modulus for `lobattoIIIC2` DeC (`M = 4`). -/
theorem lobattoIIIC2_dec4_norm_sq_mul_I (y : ℝ) :
    ‖∑ j : Fin 2, decTransportMatrix lobattoIIIC2 4 (Complex.I * (y : ℂ)) 1 j‖ ^ 2 =
      1 + y ^ 4 * (y ^ 4 + 4 * y ^ 2 - 4) / 16 := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIC2_four, complex_norm_sq_eq']
  have hre : (1 + Complex.I * (y : ℂ) + (Complex.I * (y : ℂ)) ^ 2 / 2 -
      (Complex.I * (y : ℂ)) ^ 4 / 4).re = 1 - y ^ 2 / 2 - y ^ 4 / 4 := by
    simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
  have him : (1 + Complex.I * (y : ℂ) + (Complex.I * (y : ℂ)) ^ 2 / 2 -
      (Complex.I * (y : ℂ)) ^ 4 / 4).im = y := by
    simp [pow_succ, Complex.mul_re, Complex.mul_im]
  rw [hre, him]; ring

/-- Exact imaginary-axis criterion `Y^2 + 4 Y - 4 ≤ 0` (`Y = (λ Im(g_4))^2`) for `lobattoIIIC2`
DeC (`M = 4`) with `δ_x^4`. -/
theorem lobattoIIIC2_dec4_fourierSymbol4_stable_iff {lam : ℝ} (_ : 0 ≤ lam) :
    (∀ θ : ℝ, ‖∑ j : Fin 2, decTransportMatrix lobattoIIIC2 4
      (-(lam : ℂ) * fourierSymbol4 θ) 1 j‖ ≤ 1) ↔
      ∀ θ : ℝ, (lam * (fourierSymbol4 θ).im) ^ 4 +
        4 * (lam * (fourierSymbol4 θ).im) ^ 2 - 4 ≤ 0 := by
  refine forall_congr' fun θ ↦ ?_
  rw [complex_norm_le_one_iff_sq', neg_mul_fourierSymbol4_eq, lobattoIIIC2_dec4_norm_sq_mul_I,
    one_add_mul_div_le_one_iff ((-(lam * (fourierSymbol4 θ).im)) ^ 4) _ 16 (by positivity)
      (by norm_num) (fun h ↦ by
        have hy0 : (-(lam * (fourierSymbol4 θ).im)) ^ 2 = 0 := by nlinarith
        rw [h, hy0]; norm_num)]
  simp only [neg_sq, show (-(lam * (fourierSymbol4 θ).im)) ^ 4 =
    (lam * (fourierSymbol4 θ).im) ^ 4 by ring]

/-- Stability of `lobattoIIIC2` DeC (`M = 4`) with `δ_x^4` for `0 ≤ λ ≤ 66 / 100`. -/
theorem lobattoIIIC2_dec4_fourierSymbol4_stable_of_le_66_div_100 {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ 66 / 100) (θ : ℝ) :
    ‖∑ j : Fin 2, decTransportMatrix lobattoIIIC2 4 (-(lam : ℂ) * fourierSymbol4 θ) 1 j‖ ≤ 1 := by
  refine (lobattoIIIC2_dec4_fourierSymbol4_stable_iff hlam0).mpr (fun θ ↦ ?_) θ
  set Y : ℝ := (lam * (fourierSymbol4 θ).im) ^ 2
  have hY0 : 0 ≤ Y := sq_nonneg _
  have hY_le : Y ≤ 821 / 1000 := by linarith [fourierSymbol4_im_sq_mul_le hlam0 hlam θ]
  rw [show (lam * (fourierSymbol4 θ).im) ^ 4 = Y ^ 2 by dsimp [Y]; ring]; nlinarith

/-- Instability of `lobattoIIIC2` DeC (`M = 4`) with `δ_x^4` at `λ = 67 / 100`. -/
theorem lobattoIIIC2_dec4_fourierSymbol4_unstable_at_67_div_100 :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 2, decTransportMatrix lobattoIIIC2 4
      (-((67 / 100 : ℝ) : ℂ) * fourierSymbol4 θ) 1 j‖ := by
  refine ⟨Real.arccos (-1 / 4), ?_⟩
  rw [complex_one_lt_norm_iff_sq', neg_mul_fourierSymbol4_eq, lobattoIIIC2_dec4_norm_sq_mul_I,
    show (-(67 / 100 * (fourierSymbol4 (Real.arccos (-1 / 4))).im)) ^ 4 =
      ((-(67 / 100 * (fourierSymbol4 (Real.arccos (-1 / 4))).im)) ^ 2) ^ 2 by ring,
    g4_arccos_neg_quarter_sq]
  norm_num

/-- Stability of `lobattoIIIC2` DeC (`M = 5`) with `δ_x^1` for `0 ≤ λ ≤ 707 / 1000`. -/
theorem lobattoIIIC2_dec5_fourierSymbol1_stable_of_le_707_div_1000 {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ 707 / 1000) (θ : ℝ) :
    ‖∑ j : Fin 2, decTransportMatrix lobattoIIIC2 5 (-(lam : ℂ) * fourierSymbol1 θ) 1 j‖ ≤ 1 :=
  dec_g1_stable 4 [4, 4, 2, 0, -1, -1] iiic2_m5_g1_Q 707 1000 9 (.leaf 16) 8 4 iiic2_m5_amp1
    (by decide) hlam0 hlam θ

/-- Instability of `lobattoIIIC2` DeC (`M = 5`) with `δ_x^1` at `λ = 71 / 100`. -/
theorem lobattoIIIC2_dec5_fourierSymbol1_unstable_at_71_div_100 :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 2, decTransportMatrix lobattoIIIC2 5
      (-((71 / 100 : ℝ) : ℂ) * fourierSymbol1 θ) 1 j‖ := by
  simpa only [Nat.cast_ofNat] using
    dec_g1_unstable 4 [4, 4, 2, 0, -1, -1] iiic2_m5_g1_Q 71 100 2 1 iiic2_m5_amp1 (by decide)

/-- Stability of `lobattoIIIC2` DeC (`M = 5`) with `δ_x^2` for `0 ≤ λ ≤ 88 / 100`. -/
theorem lobattoIIIC2_dec5_fourierSymbol2_stable_of_le_88_div_100 {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ 88 / 100) (θ : ℝ) :
    ‖∑ j : Fin 2, decTransportMatrix lobattoIIIC2 5 (-(lam : ℂ) * fourierSymbol2 θ) 1 j‖ ≤ 1 :=
  dec_g2_stable 972 [972, 324, 54, 0, -3, -1] iiic2_m5_g2_Q 88 100 9 iiic2_m5_g2_tree 8 12
    iiic2_m5_amp2 (by decide) hlam0 hlam θ

/-- Instability of `lobattoIIIC2` DeC (`M = 5`) with `δ_x^2` at `λ = 89 / 100`. -/
theorem lobattoIIIC2_dec5_fourierSymbol2_unstable_at_89_div_100 :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 2, decTransportMatrix lobattoIIIC2 5
      (-((89 / 100 : ℝ) : ℂ) * fourierSymbol2 θ) 1 j‖ := by
  simpa only [Nat.cast_ofNat] using
    dec_g2_unstable 972 [972, 324, 54, 0, -3, -1] iiic2_m5_g2_Q 89 100 3 2 iiic2_m5_amp2
      (by decide)

/-- Imaginary-axis squared modulus for `lobattoIIIC2` DeC (`M = 5`). -/
theorem lobattoIIIC2_dec5_norm_sq_mul_I (y : ℝ) :
    ‖∑ j : Fin 2, decTransportMatrix lobattoIIIC2 5 (Complex.I * (y : ℂ)) 1 j‖ ^ 2 =
      1 + y ^ 4 * (y ^ 4 - 4) * (y ^ 2 + 1) / 16 := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIC2_five, complex_norm_sq_eq']
  have hre : (1 + Complex.I * (y : ℂ) + (Complex.I * (y : ℂ)) ^ 2 / 2 -
      (Complex.I * (y : ℂ)) ^ 4 / 4 - (Complex.I * (y : ℂ)) ^ 5 / 4).re =
      1 - y ^ 2 / 2 - y ^ 4 / 4 := by simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
  have him : (1 + Complex.I * (y : ℂ) + (Complex.I * (y : ℂ)) ^ 2 / 2 -
      (Complex.I * (y : ℂ)) ^ 4 / 4 - (Complex.I * (y : ℂ)) ^ 5 / 4).im = y - y ^ 5 / 4 := by
    simp [pow_succ, Complex.mul_re, Complex.mul_im]
  rw [hre, him]; ring

/-- Exact imaginary-axis criterion `Y ≤ 2` (`Y = (λ Im(g_4))^2`) for `lobattoIIIC2` DeC (`M = 5`)
with `δ_x^4`. -/
theorem lobattoIIIC2_dec5_fourierSymbol4_stable_iff {lam : ℝ} (_ : 0 ≤ lam) :
    (∀ θ : ℝ, ‖∑ j : Fin 2, decTransportMatrix lobattoIIIC2 5
      (-(lam : ℂ) * fourierSymbol4 θ) 1 j‖ ≤ 1) ↔
      ∀ θ : ℝ, (lam * (fourierSymbol4 θ).im) ^ 2 ≤ 2 := by
  refine forall_congr' fun θ ↦ ?_
  rw [complex_norm_le_one_iff_sq', neg_mul_fourierSymbol4_eq, lobattoIIIC2_dec5_norm_sq_mul_I,
    mul_assoc, one_add_mul_div_le_one_iff ((-(lam * (fourierSymbol4 θ).im)) ^ 4) _ 16
      (by positivity) (by norm_num) (fun h ↦ by
        have hy0 : (-(lam * (fourierSymbol4 θ).im)) ^ 2 = 0 := by nlinarith
        rw [h, hy0]; norm_num)]
  set Y : ℝ := (lam * (fourierSymbol4 θ).im) ^ 2
  have hfac : ((-(lam * (fourierSymbol4 θ).im)) ^ 4 - 4) *
      ((-(lam * (fourierSymbol4 θ).im)) ^ 2 + 1) = (Y - 2) * ((Y + 2) * (Y + 1)) := by
    dsimp [Y]; ring
  have hpos : 0 < (Y + 2) * (Y + 1) := by dsimp [Y]; positivity
  rw [hfac]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le⟩

/-- Stability of `lobattoIIIC2` DeC (`M = 5`) with `δ_x^4` for `0 ≤ λ ≤ 103 / 100`. -/
theorem lobattoIIIC2_dec5_fourierSymbol4_stable_of_le_103_div_100 {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ 103 / 100) (θ : ℝ) :
    ‖∑ j : Fin 2, decTransportMatrix lobattoIIIC2 5 (-(lam : ℂ) * fourierSymbol4 θ) 1 j‖ ≤ 1 :=
  (lobattoIIIC2_dec5_fourierSymbol4_stable_iff hlam0).mpr
    (fun θ ↦ by linarith [fourierSymbol4_im_sq_mul_le hlam0 hlam θ]) θ

/-- Instability of `lobattoIIIC2` DeC (`M = 5`) with `δ_x^4` at `λ = 104 / 100`. -/
theorem lobattoIIIC2_dec5_fourierSymbol4_unstable_at_104_div_100 :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 2, decTransportMatrix lobattoIIIC2 5
      (-((104 / 100 : ℝ) : ℂ) * fourierSymbol4 θ) 1 j‖ := by
  refine ⟨Real.arccos (-1 / 4), ?_⟩
  rw [complex_one_lt_norm_iff_sq', neg_mul_fourierSymbol4_eq, lobattoIIIC2_dec5_norm_sq_mul_I,
    show (-(104 / 100 * (fourierSymbol4 (Real.arccos (-1 / 4))).im)) ^ 4 =
      ((-(104 / 100 * (fourierSymbol4 (Real.arccos (-1 / 4))).im)) ^ 2) ^ 2 by ring,
    g4_arccos_neg_quarter_sq]
  norm_num

/-- Stability of `lobattoIIIC2` DeC (`M = 6`) with `δ_x^1` for `0 ≤ λ ≤ 85 / 100`. -/
theorem lobattoIIIC2_dec6_fourierSymbol1_stable_of_le_85_div_100 {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ 85 / 100) (θ : ℝ) :
    ‖∑ j : Fin 2, decTransportMatrix lobattoIIIC2 6 (-(lam : ℂ) * fourierSymbol1 θ) 1 j‖ ≤ 1 :=
  dec_g1_stable 8 [8, 8, 4, 0, -2, -2, -1] iiic2_m6_g1_Q 85 100 11 iiic2_m6_g1_tree 10 7
    iiic2_m6_amp1 (by decide) hlam0 hlam θ

/-- Instability of `lobattoIIIC2` DeC (`M = 6`) with `δ_x^1` at `λ = 86 / 100`. -/
theorem lobattoIIIC2_dec6_fourierSymbol1_unstable_at_86_div_100 :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 2, decTransportMatrix lobattoIIIC2 6
      (-((86 / 100 : ℝ) : ℂ) * fourierSymbol1 θ) 1 j‖ := by
  simpa only [Nat.cast_ofNat] using
    dec_g1_unstable 8 [8, 8, 4, 0, -2, -2, -1] iiic2_m6_g1_Q 86 100 7 4 iiic2_m6_amp1 (by decide)

/-- Stability of `lobattoIIIC2` DeC (`M = 6`) with `δ_x^2` for `0 ≤ λ ≤ 98 / 100`. -/
theorem lobattoIIIC2_dec6_fourierSymbol2_stable_of_le_98_div_100 {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ 98 / 100) (θ : ℝ) :
    ‖∑ j : Fin 2, decTransportMatrix lobattoIIIC2 6 (-(lam : ℂ) * fourierSymbol2 θ) 1 j‖ ≤ 1 :=
  dec_g2_stable 5832 [5832, 1944, 324, 0, -18, -6, -1] iiic2_m6_g2_Q 98 100 11 iiic2_m6_g2_tree
    10 15 iiic2_m6_amp2 (by decide) hlam0 hlam θ

/-- Instability of `lobattoIIIC2` DeC (`M = 6`) with `δ_x^2` at `λ = 99 / 100`. -/
theorem lobattoIIIC2_dec6_fourierSymbol2_unstable_at_99_div_100 :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 2, decTransportMatrix lobattoIIIC2 6
      (-((99 / 100 : ℝ) : ℂ) * fourierSymbol2 θ) 1 j‖ := by
  simpa only [Nat.cast_ofNat] using
    dec_g2_unstable 5832 [5832, 1944, 324, 0, -18, -6, -1] iiic2_m6_g2_Q 99 100 4 3 iiic2_m6_amp2
      (by decide)

/-- Imaginary-axis squared modulus for `lobattoIIIC2` DeC (`M = 6`). -/
theorem lobattoIIIC2_dec6_norm_sq_mul_I (y : ℝ) :
    ‖∑ j : Fin 2, decTransportMatrix lobattoIIIC2 6 (Complex.I * (y : ℂ)) 1 j‖ ^ 2 =
      1 + y ^ 4 * (y ^ 8 - 4 * y ^ 4 - 16) / 64 := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIC2_six, complex_norm_sq_eq']
  have hre : (1 + Complex.I * (y : ℂ) + (Complex.I * (y : ℂ)) ^ 2 / 2 -
      (Complex.I * (y : ℂ)) ^ 4 / 4 - (Complex.I * (y : ℂ)) ^ 5 / 4 -
      (Complex.I * (y : ℂ)) ^ 6 / 8).re = 1 - y ^ 2 / 2 - y ^ 4 / 4 + y ^ 6 / 8 := by
    simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
  have him : (1 + Complex.I * (y : ℂ) + (Complex.I * (y : ℂ)) ^ 2 / 2 -
      (Complex.I * (y : ℂ)) ^ 4 / 4 - (Complex.I * (y : ℂ)) ^ 5 / 4 -
      (Complex.I * (y : ℂ)) ^ 6 / 8).im = y - y ^ 5 / 4 := by
    simp [pow_succ, Complex.mul_re, Complex.mul_im]
  rw [hre, him]; ring

/-- Exact imaginary-axis criterion `Y^4 - 4 Y^2 - 16 ≤ 0` (`Y = (λ Im(g_4))^2`) for `lobattoIIIC2`
DeC (`M = 6`) with `δ_x^4`. -/
theorem lobattoIIIC2_dec6_fourierSymbol4_stable_iff {lam : ℝ} (_ : 0 ≤ lam) :
    (∀ θ : ℝ, ‖∑ j : Fin 2, decTransportMatrix lobattoIIIC2 6
      (-(lam : ℂ) * fourierSymbol4 θ) 1 j‖ ≤ 1) ↔
      ∀ θ : ℝ, (lam * (fourierSymbol4 θ).im) ^ 8 -
        4 * (lam * (fourierSymbol4 θ).im) ^ 4 - 16 ≤ 0 := by
  refine forall_congr' fun θ ↦ ?_
  rw [complex_norm_le_one_iff_sq', neg_mul_fourierSymbol4_eq, lobattoIIIC2_dec6_norm_sq_mul_I,
    one_add_mul_div_le_one_iff ((-(lam * (fourierSymbol4 θ).im)) ^ 4) _ 64 (by positivity)
      (by norm_num) (fun h ↦ by
        have h8 : (-(lam * (fourierSymbol4 θ).im)) ^ 8 = 0 := by
          rw [show (-(lam * (fourierSymbol4 θ).im)) ^ 8 =
            ((-(lam * (fourierSymbol4 θ).im)) ^ 4) ^ 2 by ring, h]; ring
        rw [h, h8]; norm_num)]
  simp only [show (-(lam * (fourierSymbol4 θ).im)) ^ 8 = (lam * (fourierSymbol4 θ).im) ^ 8 by ring,
    show (-(lam * (fourierSymbol4 θ).im)) ^ 4 = (lam * (fourierSymbol4 θ).im) ^ 4 by ring]

/-- Stability of `lobattoIIIC2` DeC (`M = 6`) with `δ_x^4` for `0 ≤ λ ≤ 116 / 100`. -/
theorem lobattoIIIC2_dec6_fourierSymbol4_stable_of_le_116_div_100 {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ 116 / 100) (θ : ℝ) :
    ‖∑ j : Fin 2, decTransportMatrix lobattoIIIC2 6 (-(lam : ℂ) * fourierSymbol4 θ) 1 j‖ ≤ 1 := by
  refine (lobattoIIIC2_dec6_fourierSymbol4_stable_iff hlam0).mpr (fun θ ↦ ?_) θ
  set Y : ℝ := (lam * (fourierSymbol4 θ).im) ^ 2
  have hY0 : 0 ≤ Y := sq_nonneg _
  have hY_le : Y ≤ 2534 / 1000 := by linarith [fourierSymbol4_im_sq_mul_le hlam0 hlam θ]
  have hY2 : Y ^ 2 - 2 ≤ 4422 / 1000 := by nlinarith
  have hY2_low : -(4422 / 1000 : ℝ) ≤ Y ^ 2 - 2 := by nlinarith
  have hsq : (Y ^ 2 - 2) ^ 2 ≤ (4422 / 1000 : ℝ) ^ 2 := by nlinarith
  rw [show (lam * (fourierSymbol4 θ).im) ^ 8 - 4 * (lam * (fourierSymbol4 θ).im) ^ 4 - 16 =
    (Y ^ 2 - 2) ^ 2 - 20 by dsimp [Y]; ring]; linarith

/-- Instability of `lobattoIIIC2` DeC (`M = 6`) with `δ_x^4` at `λ = 117 / 100`. -/
theorem lobattoIIIC2_dec6_fourierSymbol4_unstable_at_117_div_100 :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 2, decTransportMatrix lobattoIIIC2 6
      (-((117 / 100 : ℝ) : ℂ) * fourierSymbol4 θ) 1 j‖ := by
  refine ⟨Real.arccos (-1 / 4), ?_⟩
  rw [complex_one_lt_norm_iff_sq', neg_mul_fourierSymbol4_eq, lobattoIIIC2_dec6_norm_sq_mul_I,
    show (-(117 / 100 * (fourierSymbol4 (Real.arccos (-1 / 4))).im)) ^ 8 =
      (((-(117 / 100 * (fourierSymbol4 (Real.arccos (-1 / 4))).im)) ^ 2) ^ 2) ^ 2 by ring,
    show (-(117 / 100 * (fourierSymbol4 (Real.arccos (-1 / 4))).im)) ^ 4 =
      ((-(117 / 100 * (fourierSymbol4 (Real.arccos (-1 / 4))).im)) ^ 2) ^ 2 by ring,
    g4_arccos_neg_quarter_sq]
  norm_num

/-! #### Table 2 (`lobattoIIIA2`, `M = 1..6`) -/

private lemma iiia2_m3_amp1 (z : ℂ) : (∑ j : Fin 2, decTransportMatrix lobattoIIIA2 3 z 1 j) =
    evalPoly1Complex [4, 4, 2, 1] z / (4 : ℤ) := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIA2_three]; simp; ring
private lemma iiia2_m4_amp1 (z : ℂ) : (∑ j : Fin 2, decTransportMatrix lobattoIIIA2 4 z 1 j) =
    evalPoly1Complex [8, 8, 4, 2, 1] z / (8 : ℤ) := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIA2_four]; simp; ring
private lemma iiia2_m5_amp1 (z : ℂ) : (∑ j : Fin 2, decTransportMatrix lobattoIIIA2 5 z 1 j) =
    evalPoly1Complex [16, 16, 8, 4, 2, 1] z / (16 : ℤ) := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIA2_five]; simp; ring
private lemma iiia2_m6_amp1 (z : ℂ) : (∑ j : Fin 2, decTransportMatrix lobattoIIIA2 6 z 1 j) =
    evalPoly1Complex [32, 32, 16, 8, 4, 2, 1] z / (32 : ℤ) := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIA2_six]; simp; ring
private lemma iiia2_m3_amp2 (z : ℂ) : (∑ j : Fin 2, decTransportMatrix lobattoIIIA2 3 z 1 j) =
    evalPoly1Complex [108, 36, 6, 1] (3 * z) / (108 : ℤ) := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIA2_three]; simp; ring
private lemma iiia2_m4_amp2 (z : ℂ) : (∑ j : Fin 2, decTransportMatrix lobattoIIIA2 4 z 1 j) =
    evalPoly1Complex [648, 216, 36, 6, 1] (3 * z) / (648 : ℤ) := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIA2_four]; simp; ring
private lemma iiia2_m5_amp2 (z : ℂ) : (∑ j : Fin 2, decTransportMatrix lobattoIIIA2 5 z 1 j) =
    evalPoly1Complex [3888, 1296, 216, 36, 6, 1] (3 * z) / (3888 : ℤ) := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIA2_five]; simp; ring
private lemma iiia2_m6_amp2 (z : ℂ) : (∑ j : Fin 2, decTransportMatrix lobattoIIIA2 6 z 1 j) =
    evalPoly1Complex [23328, 7776, 1296, 216, 36, 6, 1] (3 * z) / (23328 : ℤ) := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIA2_six]; simp; ring

/-- Exact CFL condition `λ ≤ 1` for `lobattoIIIA2` DeC (`M = 1`) with `δ_x^1`. -/
theorem lobattoIIIA2_dec1_fourierSymbol1_stable_iff {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ θ : ℝ, ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 1
      (-(lam : ℂ) * fourierSymbol1 θ) 1 j‖ ≤ 1) ↔ lam ≤ 1 := by
  simpa only [sum_lastRow_decTransportMatrix_lobattoIIIA2_one] using
    forwardEulerAmp_fourierSymbol1_stable_iff hlam

/-- Unconditional instability (`λ = 0`) for `lobattoIIIA2` DeC (`M = 1`) with `δ_x^2`. -/
theorem lobattoIIIA2_dec1_fourierSymbol2_stable_iff {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ θ : ℝ, ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 1
      (-(lam : ℂ) * fourierSymbol2 θ) 1 j‖ ≤ 1) ↔ lam = 0 := by
  simpa only [sum_lastRow_decTransportMatrix_lobattoIIIA2_one] using
    forwardEulerAmp_fourierSymbol2_stable_iff hlam

/-- Unconditional instability (`λ = 0`) for `lobattoIIIA2` DeC (`M = 1`) with `δ_x^4`. -/
theorem lobattoIIIA2_dec1_fourierSymbol4_stable_iff {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ θ : ℝ, ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 1
      (-(lam : ℂ) * fourierSymbol4 θ) 1 j‖ ≤ 1) ↔ lam = 0 := by
  simpa only [sum_lastRow_decTransportMatrix_lobattoIIIA2_one] using
    forwardEulerAmp_fourierSymbol4_stable_iff hlam

/-- Exact CFL condition `λ ≤ 1` for `lobattoIIIA2` DeC (`M = 2`) with `δ_x^1`. -/
theorem lobattoIIIA2_dec2_fourierSymbol1_stable_iff {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ θ : ℝ, ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 2
      (-(lam : ℂ) * fourierSymbol1 θ) 1 j‖ ≤ 1) ↔ lam ≤ 1 := by
  simpa only [sum_lastRow_decTransportMatrix_lobattoIIIA2_two_eq_expTaylorPoly] using
    dec2_fourierSymbol1_stable_iff hlam

/-- Exact CFL condition `3 λ^3 ≤ 2` for `lobattoIIIA2` DeC (`M = 2`) with `δ_x^2`. -/
theorem lobattoIIIA2_dec2_fourierSymbol2_stable_iff {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ θ : ℝ, ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 2
      (-(lam : ℂ) * fourierSymbol2 θ) 1 j‖ ≤ 1) ↔ 3 * lam ^ 3 ≤ 2 := by
  simpa only [sum_lastRow_decTransportMatrix_lobattoIIIA2_two_eq_expTaylorPoly] using
    dec2_fourierSymbol2_stable_iff hlam

/-- Stability of `lobattoIIIA2` DeC (`M = 2`) with `δ_x^2` for `0 ≤ λ ≤ 87 / 100`. -/
theorem lobattoIIIA2_dec2_fourierSymbol2_stable_of_le_87_div_100 {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ 87 / 100) (θ : ℝ) :
    ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 2 (-(lam : ℂ) * fourierSymbol2 θ) 1 j‖ ≤ 1 := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIA2_two_eq_expTaylorPoly]
  exact dec2_fourierSymbol2_stable_of_le_87_div_100 hlam0 hlam θ

/-- Instability of `lobattoIIIA2` DeC (`M = 2`) with `δ_x^2` at `λ = 88 / 100`. -/
theorem lobattoIIIA2_dec2_fourierSymbol2_unstable_at_88_div_100 :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 2
      (-((88 / 100 : ℝ) : ℂ) * fourierSymbol2 θ) 1 j‖ := by
  simpa only [sum_lastRow_decTransportMatrix_lobattoIIIA2_two_eq_expTaylorPoly] using
    dec2_fourierSymbol2_unstable_at_88_div_100

/-- Unconditional instability (`λ = 0`) for `lobattoIIIA2` DeC (`M = 2`) with `δ_x^4`. -/
theorem lobattoIIIA2_dec2_fourierSymbol4_stable_iff {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ θ : ℝ, ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 2
      (-(lam : ℂ) * fourierSymbol4 θ) 1 j‖ ≤ 1) ↔ lam = 0 := by
  simpa only [sum_lastRow_decTransportMatrix_lobattoIIIA2_two_eq_expTaylorPoly] using
    dec2_fourierSymbol4_stable_iff hlam

/-- Exact CFL condition `λ ≤ 1` for `lobattoIIIA2` DeC (`M = 3`) with `δ_x^1`. -/
theorem lobattoIIIA2_dec3_fourierSymbol1_stable_iff {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ θ : ℝ, ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 3
      (-(lam : ℂ) * fourierSymbol1 θ) 1 j‖ ≤ 1) ↔ lam ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun hle θ ↦ dec_g1_stable 4 [4, 4, 2, 1] iiia2_m3_g1_Q 1 1 5 (.leaf 16)
    4 2 iiia2_m3_amp1 (by decide) hlam (by simpa using hle) θ⟩
  by_contra hgt; have hlt : 1 < lam := lt_of_not_ge hgt; have hpi := h Real.pi
  rw [sum_lastRow_decTransportMatrix_lobattoIIIA2_three, fourierSymbol1_pi,
    show (1 + -(lam : ℂ) * 2 + (-(lam : ℂ) * 2) ^ 2 / 2 + (-(lam : ℂ) * 2) ^ 3 / 4) =
      (((1 - 2 * lam + 2 * lam ^ 2 - 2 * lam ^ 3 : ℝ) : ℂ)) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs] at hpi
  have hp4 : 1 < lam ^ 4 := one_lt_pow₀ hlt (by decide)
  have hfac : (1 + lam) * (1 - 2 * lam + 2 * lam ^ 2 - 2 * lam ^ 3 + 1) = 2 * (1 - lam ^ 4) := by
    ring
  nlinarith [neg_le_abs (1 - 2 * lam + 2 * lam ^ 2 - 2 * lam ^ 3)]

/-- Exact CFL condition `λ ≤ 1` for `lobattoIIIA2` DeC (`M = 4`) with `δ_x^1`. -/
theorem lobattoIIIA2_dec4_fourierSymbol1_stable_iff {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ θ : ℝ, ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 4
      (-(lam : ℂ) * fourierSymbol1 θ) 1 j‖ ≤ 1) ↔ lam ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun hle θ ↦ dec_g1_stable 8 [8, 8, 4, 2, 1] iiia2_m4_g1_Q 1 1 7 (.leaf 16)
    6 3 iiia2_m4_amp1 (by decide) hlam (by simpa using hle) θ⟩
  by_contra hgt; have hlt : 1 < lam := lt_of_not_ge hgt; have hpi := h Real.pi
  rw [sum_lastRow_decTransportMatrix_lobattoIIIA2_four, fourierSymbol1_pi,
    show (1 + -(lam : ℂ) * 2 + (-(lam : ℂ) * 2) ^ 2 / 2 + (-(lam : ℂ) * 2) ^ 3 / 4 +
      (-(lam : ℂ) * 2) ^ 4 / 8) =
      (((1 - 2 * lam + 2 * lam ^ 2 - 2 * lam ^ 3 + 2 * lam ^ 4 : ℝ) : ℂ)) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs] at hpi
  have hp4 : 1 < lam ^ 4 := one_lt_pow₀ hlt (by decide)
  have hfac : (1 + lam) * (1 - 2 * lam + 2 * lam ^ 2 - 2 * lam ^ 3 + 2 * lam ^ 4 - 1) =
      2 * lam * (lam ^ 4 - 1) := by ring
  nlinarith [le_abs_self (1 - 2 * lam + 2 * lam ^ 2 - 2 * lam ^ 3 + 2 * lam ^ 4)]

/-- Exact CFL condition `λ ≤ 1` for `lobattoIIIA2` DeC (`M = 5`) with `δ_x^1`. -/
theorem lobattoIIIA2_dec5_fourierSymbol1_stable_iff {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ θ : ℝ, ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 5
      (-(lam : ℂ) * fourierSymbol1 θ) 1 j‖ ≤ 1) ↔ lam ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun hle θ ↦ dec_g1_stable 16 [16, 16, 8, 4, 2, 1] iiia2_m5_g1_Q 1 1 9
    (.leaf 16) 8 4 iiia2_m5_amp1 (by decide) hlam (by simpa using hle) θ⟩
  by_contra hgt; have hlt : 1 < lam := lt_of_not_ge hgt; have hpi := h Real.pi
  rw [sum_lastRow_decTransportMatrix_lobattoIIIA2_five, fourierSymbol1_pi,
    show (1 + -(lam : ℂ) * 2 + (-(lam : ℂ) * 2) ^ 2 / 2 + (-(lam : ℂ) * 2) ^ 3 / 4 +
      (-(lam : ℂ) * 2) ^ 4 / 8 + (-(lam : ℂ) * 2) ^ 5 / 16) =
      (((1 - 2 * lam + 2 * lam ^ 2 - 2 * lam ^ 3 + 2 * lam ^ 4 - 2 * lam ^ 5 : ℝ) : ℂ))
      by push_cast; ring, Complex.norm_real, Real.norm_eq_abs] at hpi
  have hp6 : 1 < lam ^ 6 := one_lt_pow₀ hlt (by decide)
  have hfac : (1 + lam) * (1 - 2 * lam + 2 * lam ^ 2 - 2 * lam ^ 3 + 2 * lam ^ 4 -
      2 * lam ^ 5 + 1) = 2 * (1 - lam ^ 6) := by ring
  nlinarith [neg_le_abs (1 - 2 * lam + 2 * lam ^ 2 - 2 * lam ^ 3 + 2 * lam ^ 4 - 2 * lam ^ 5)]

/-- Exact CFL condition `λ ≤ 1` for `lobattoIIIA2` DeC (`M = 6`) with `δ_x^1`. -/
theorem lobattoIIIA2_dec6_fourierSymbol1_stable_iff {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ θ : ℝ, ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 6
      (-(lam : ℂ) * fourierSymbol1 θ) 1 j‖ ≤ 1) ↔ lam ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun hle θ ↦ dec_g1_stable 32 [32, 32, 16, 8, 4, 2, 1] iiia2_m6_g1_Q 1 1 11
    (.leaf 16) 10 5 iiia2_m6_amp1 (by decide) hlam (by simpa using hle) θ⟩
  by_contra hgt; have hlt : 1 < lam := lt_of_not_ge hgt; have hpi := h Real.pi
  rw [sum_lastRow_decTransportMatrix_lobattoIIIA2_six, fourierSymbol1_pi,
    show (1 + -(lam : ℂ) * 2 + (-(lam : ℂ) * 2) ^ 2 / 2 + (-(lam : ℂ) * 2) ^ 3 / 4 +
      (-(lam : ℂ) * 2) ^ 4 / 8 + (-(lam : ℂ) * 2) ^ 5 / 16 + (-(lam : ℂ) * 2) ^ 6 / 32) =
      (((1 - 2 * lam + 2 * lam ^ 2 - 2 * lam ^ 3 + 2 * lam ^ 4 - 2 * lam ^ 5 +
        2 * lam ^ 6 : ℝ) : ℂ)) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs] at hpi
  have hp6 : 1 < lam ^ 6 := one_lt_pow₀ hlt (by decide)
  have hfac : (1 + lam) * (1 - 2 * lam + 2 * lam ^ 2 - 2 * lam ^ 3 +
      2 * lam ^ 4 - 2 * lam ^ 5 + 2 * lam ^ 6 - 1) = 2 * lam * (lam ^ 6 - 1) := by ring
  nlinarith [le_abs_self (1 - 2 * lam + 2 * lam ^ 2 - 2 * lam ^ 3 +
    2 * lam ^ 4 - 2 * lam ^ 5 + 2 * lam ^ 6)]

/-- Stability of `lobattoIIIA2` DeC (`M = 3`) with `δ_x^2` for `0 ≤ λ ≤ 122 / 100`. -/
theorem lobattoIIIA2_dec3_fourierSymbol2_stable_of_le_122_div_100 {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ 122 / 100) (θ : ℝ) :
    ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 3 (-(lam : ℂ) * fourierSymbol2 θ) 1 j‖ ≤ 1 :=
  dec_g2_stable 108 [108, 36, 6, 1] iiia2_m3_g2_Q 122 100 5 iiia2_m3_g2_tree 4 7 iiia2_m3_amp2
    (by decide) hlam0 hlam θ

/-- Instability of `lobattoIIIA2` DeC (`M = 3`) with `δ_x^2` at `λ = 123 / 100`. -/
theorem lobattoIIIA2_dec3_fourierSymbol2_unstable_at_123_div_100 :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 3
      (-((123 / 100 : ℝ) : ℂ) * fourierSymbol2 θ) 1 j‖ := by
  simpa only [Nat.cast_ofNat] using
    dec_g2_unstable 108 [108, 36, 6, 1] iiia2_m3_g2_Q 123 100 7 4 iiia2_m3_amp2 (by decide)

/-- Stability of `lobattoIIIA2` DeC (`M = 4`) with `δ_x^2` for `0 ≤ λ ≤ 102 / 100`. -/
theorem lobattoIIIA2_dec4_fourierSymbol2_stable_of_le_102_div_100 {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ 102 / 100) (θ : ℝ) :
    ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 4 (-(lam : ℂ) * fourierSymbol2 θ) 1 j‖ ≤ 1 :=
  dec_g2_stable 648 [648, 216, 36, 6, 1] iiia2_m4_g2_Q 102 100 7 iiia2_m4_g2_tree 6 9
    iiia2_m4_amp2 (by decide) hlam0 hlam θ

/-- Instability of `lobattoIIIA2` DeC (`M = 4`) with `δ_x^2` at `λ = 103 / 100`. -/
theorem lobattoIIIA2_dec4_fourierSymbol2_unstable_at_103_div_100 :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 4
      (-((103 / 100 : ℝ) : ℂ) * fourierSymbol2 θ) 1 j‖ := by
  simpa only [Nat.cast_ofNat] using
    dec_g2_unstable 648 [648, 216, 36, 6, 1] iiia2_m4_g2_Q 103 100 4 3 iiia2_m4_amp2 (by decide)

/-- Stability of `lobattoIIIA2` DeC (`M = 5`) with `δ_x^2` for `0 ≤ λ ≤ 108 / 100`. -/
theorem lobattoIIIA2_dec5_fourierSymbol2_stable_of_le_108_div_100 {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ 108 / 100) (θ : ℝ) :
    ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 5 (-(lam : ℂ) * fourierSymbol2 θ) 1 j‖ ≤ 1 :=
  dec_g2_stable 3888 [3888, 1296, 216, 36, 6, 1] iiia2_m5_g2_Q 108 100 9 iiia2_m5_g2_tree 8 12
    iiia2_m5_amp2 (by decide) hlam0 hlam θ

/-- Instability of `lobattoIIIA2` DeC (`M = 5`) with `δ_x^2` at `λ = 109 / 100`. -/
theorem lobattoIIIA2_dec5_fourierSymbol2_unstable_at_109_div_100 :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 5
      (-((109 / 100 : ℝ) : ℂ) * fourierSymbol2 θ) 1 j‖ := by
  simpa only [Nat.cast_ofNat] using
    dec_g2_unstable 3888 [3888, 1296, 216, 36, 6, 1] iiia2_m5_g2_Q 109 100 3 4 iiia2_m5_amp2
      (by decide)

/-- Stability of `lobattoIIIA2` DeC (`M = 6`) with `δ_x^2` for `0 ≤ λ ≤ 1239 / 1000`. -/
theorem lobattoIIIA2_dec6_fourierSymbol2_stable_of_le_1239_div_1000 {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ 1239 / 1000) (θ : ℝ) :
    ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 6 (-(lam : ℂ) * fourierSymbol2 θ) 1 j‖ ≤ 1 :=
  dec_g2_stable 23328 [23328, 7776, 1296, 216, 36, 6, 1] iiia2_m6_g2_Q 1239 1000 11
    iiia2_m6_g2_tree 10 16 iiia2_m6_amp2 (by decide) hlam0 hlam θ

/-- Instability of `lobattoIIIA2` DeC (`M = 6`) with `δ_x^2` at `λ = 124 / 100`. -/
theorem lobattoIIIA2_dec6_fourierSymbol2_unstable_at_124_div_100 :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 6
      (-((124 / 100 : ℝ) : ℂ) * fourierSymbol2 θ) 1 j‖ := by
  simpa only [Nat.cast_ofNat] using
    dec_g2_unstable 23328 [23328, 7776, 1296, 216, 36, 6, 1] iiia2_m6_g2_Q 124 100 171 100
      iiia2_m6_amp2 (by decide)

/-- Imaginary-axis squared modulus for `lobattoIIIA2` DeC (`M = 3`). -/
theorem lobattoIIIA2_dec3_norm_sq_mul_I (y : ℝ) :
    ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 3 (Complex.I * (y : ℂ)) 1 j‖ ^ 2 =
      1 + y ^ 4 * (y ^ 2 - 4) / 16 := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIA2_three, complex_norm_sq_eq']
  have hre : (1 + Complex.I * (y : ℂ) + (Complex.I * (y : ℂ)) ^ 2 / 2 +
      (Complex.I * (y : ℂ)) ^ 3 / 4).re = 1 - y ^ 2 / 2 := by
    simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
  have him : (1 + Complex.I * (y : ℂ) + (Complex.I * (y : ℂ)) ^ 2 / 2 +
      (Complex.I * (y : ℂ)) ^ 3 / 4).im = y - y ^ 3 / 4 := by
    simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
  rw [hre, him]; ring

/-- Imaginary-axis squared modulus for `lobattoIIIA2` DeC (`M = 4`). -/
theorem lobattoIIIA2_dec4_norm_sq_mul_I (y : ℝ) :
    ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 4 (Complex.I * (y : ℂ)) 1 j‖ ^ 2 =
      1 + y ^ 6 * (y ^ 2 - 4) / 64 := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIA2_four, complex_norm_sq_eq']
  have hre : (1 + Complex.I * (y : ℂ) + (Complex.I * (y : ℂ)) ^ 2 / 2 +
      (Complex.I * (y : ℂ)) ^ 3 / 4 + (Complex.I * (y : ℂ)) ^ 4 / 8).re =
      1 - y ^ 2 / 2 + y ^ 4 / 8 := by simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
  have him : (1 + Complex.I * (y : ℂ) + (Complex.I * (y : ℂ)) ^ 2 / 2 +
      (Complex.I * (y : ℂ)) ^ 3 / 4 + (Complex.I * (y : ℂ)) ^ 4 / 8).im = y - y ^ 3 / 4 := by
    simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
  rw [hre, him]; ring

/-- Exact imaginary-axis criterion `Y ≤ 4` (`Y = (λ Im(g_4))^2`) for `lobattoIIIA2` DeC (`M = 3`)
with `δ_x^4`. -/
theorem lobattoIIIA2_dec3_fourierSymbol4_stable_iff {lam : ℝ} (_ : 0 ≤ lam) :
    (∀ θ : ℝ, ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 3
      (-(lam : ℂ) * fourierSymbol4 θ) 1 j‖ ≤ 1) ↔
      ∀ θ : ℝ, (lam * (fourierSymbol4 θ).im) ^ 2 ≤ 4 := by
  refine forall_congr' fun θ ↦ ?_
  rw [complex_norm_le_one_iff_sq', neg_mul_fourierSymbol4_eq, lobattoIIIA2_dec3_norm_sq_mul_I,
    one_add_evenPow_sub_four_le_iff 2 (by omega) 16 (by norm_num), neg_sq]

/-- Exact imaginary-axis criterion `Y ≤ 4` (`Y = (λ Im(g_4))^2`) for `lobattoIIIA2` DeC (`M = 4`)
with `δ_x^4`. -/
theorem lobattoIIIA2_dec4_fourierSymbol4_stable_iff {lam : ℝ} (_ : 0 ≤ lam) :
    (∀ θ : ℝ, ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 4
      (-(lam : ℂ) * fourierSymbol4 θ) 1 j‖ ≤ 1) ↔
      ∀ θ : ℝ, (lam * (fourierSymbol4 θ).im) ^ 2 ≤ 4 := by
  refine forall_congr' fun θ ↦ ?_
  rw [complex_norm_le_one_iff_sq', neg_mul_fourierSymbol4_eq, lobattoIIIA2_dec4_norm_sq_mul_I,
    one_add_evenPow_sub_four_le_iff 3 (by omega) 64 (by norm_num), neg_sq]

/-- Stability of `lobattoIIIA2` DeC (`M = 3`) with `δ_x^4` for `0 ≤ λ ≤ 1457 / 1000`. -/
theorem lobattoIIIA2_dec3_fourierSymbol4_stable_of_le_1457_div_1000 {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ 1457 / 1000) (θ : ℝ) :
    ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 3 (-(lam : ℂ) * fourierSymbol4 θ) 1 j‖ ≤ 1 :=
  (lobattoIIIA2_dec3_fourierSymbol4_stable_iff hlam0).mpr
    (fun θ ↦ by linarith [fourierSymbol4_im_sq_mul_le hlam0 hlam θ]) θ

/-- Instability of `lobattoIIIA2` DeC (`M = 3`) with `δ_x^4` at `λ = 146 / 100`. -/
theorem lobattoIIIA2_dec3_fourierSymbol4_unstable_at_146_div_100 :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 3
      (-((146 / 100 : ℝ) : ℂ) * fourierSymbol4 θ) 1 j‖ := by
  refine ⟨Real.arccos (-1 / 4), ?_⟩
  rw [complex_one_lt_norm_iff_sq', neg_mul_fourierSymbol4_eq, lobattoIIIA2_dec3_norm_sq_mul_I,
    show (-(146 / 100 * (fourierSymbol4 (Real.arccos (-1 / 4))).im)) ^ 4 =
      ((-(146 / 100 * (fourierSymbol4 (Real.arccos (-1 / 4))).im)) ^ 2) ^ 2 by ring,
    g4_arccos_neg_quarter_sq]
  norm_num

/-- Stability of `lobattoIIIA2` DeC (`M = 4`) with `δ_x^4` for `0 ≤ λ ≤ 1457 / 1000`. -/
theorem lobattoIIIA2_dec4_fourierSymbol4_stable_of_le_1457_div_1000 {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ 1457 / 1000) (θ : ℝ) :
    ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 4 (-(lam : ℂ) * fourierSymbol4 θ) 1 j‖ ≤ 1 :=
  (lobattoIIIA2_dec4_fourierSymbol4_stable_iff hlam0).mpr
    (fun θ ↦ by linarith [fourierSymbol4_im_sq_mul_le hlam0 hlam θ]) θ

/-- Instability of `lobattoIIIA2` DeC (`M = 4`) with `δ_x^4` at `λ = 146 / 100`. -/
theorem lobattoIIIA2_dec4_fourierSymbol4_unstable_at_146_div_100 :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 4
      (-((146 / 100 : ℝ) : ℂ) * fourierSymbol4 θ) 1 j‖ := by
  refine ⟨Real.arccos (-1 / 4), ?_⟩
  rw [complex_one_lt_norm_iff_sq', neg_mul_fourierSymbol4_eq, lobattoIIIA2_dec4_norm_sq_mul_I,
    show (-(146 / 100 * (fourierSymbol4 (Real.arccos (-1 / 4))).im)) ^ 6 =
      ((-(146 / 100 * (fourierSymbol4 (Real.arccos (-1 / 4))).im)) ^ 2) ^ 3 by ring,
    g4_arccos_neg_quarter_sq]
  norm_num

/-- Imaginary-axis squared modulus `1 + y^6 ((y^2 - 2)^2 + 12) / 256` for `lobattoIIIA2` DeC
(`M = 5`). -/
theorem lobattoIIIA2_dec5_norm_sq_mul_I (y : ℝ) :
    ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 5 (Complex.I * (y : ℂ)) 1 j‖ ^ 2 =
      1 + y ^ 6 * ((y ^ 2 - 2) ^ 2 + 12) / 256 := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIA2_five, complex_norm_sq_eq']
  have hre : (1 + Complex.I * (y : ℂ) + (Complex.I * (y : ℂ)) ^ 2 / 2 +
      (Complex.I * (y : ℂ)) ^ 3 / 4 + (Complex.I * (y : ℂ)) ^ 4 / 8 +
      (Complex.I * (y : ℂ)) ^ 5 / 16).re = 1 - y ^ 2 / 2 + y ^ 4 / 8 := by
    simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
  have him : (1 + Complex.I * (y : ℂ) + (Complex.I * (y : ℂ)) ^ 2 / 2 +
      (Complex.I * (y : ℂ)) ^ 3 / 4 + (Complex.I * (y : ℂ)) ^ 4 / 8 +
      (Complex.I * (y : ℂ)) ^ 5 / 16).im = y - y ^ 3 / 4 + y ^ 5 / 16 := by
    simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
  rw [hre, him]; ring

/-- Imaginary-axis squared modulus `1 + y^8 ((y^2 - 2)^2 + 12) / 1024` for `lobattoIIIA2` DeC
(`M = 6`). -/
theorem lobattoIIIA2_dec6_norm_sq_mul_I (y : ℝ) :
    ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 6 (Complex.I * (y : ℂ)) 1 j‖ ^ 2 =
      1 + y ^ 8 * ((y ^ 2 - 2) ^ 2 + 12) / 1024 := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIA2_six, complex_norm_sq_eq']
  have hre : (1 + Complex.I * (y : ℂ) + (Complex.I * (y : ℂ)) ^ 2 / 2 +
      (Complex.I * (y : ℂ)) ^ 3 / 4 + (Complex.I * (y : ℂ)) ^ 4 / 8 +
      (Complex.I * (y : ℂ)) ^ 5 / 16 + (Complex.I * (y : ℂ)) ^ 6 / 32).re =
      1 - y ^ 2 / 2 + y ^ 4 / 8 - y ^ 6 / 32 := by
    simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
  have him : (1 + Complex.I * (y : ℂ) + (Complex.I * (y : ℂ)) ^ 2 / 2 +
      (Complex.I * (y : ℂ)) ^ 3 / 4 + (Complex.I * (y : ℂ)) ^ 4 / 8 +
      (Complex.I * (y : ℂ)) ^ 5 / 16 + (Complex.I * (y : ℂ)) ^ 6 / 32).im =
      y - y ^ 3 / 4 + y ^ 5 / 16 := by simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
  rw [hre, him]; ring

/-- For every `λ ≠ 0`, `lobattoIIIA2` DeC (`M = 5`) with `δ_x^4` is unstable at `θ = π / 2`. -/
theorem lobattoIIIA2_dec5_fourierSymbol4_unstable_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 5
      (-(lam : ℂ) * fourierSymbol4 θ) 1 j‖ := by
  refine ⟨Real.pi / 2, ?_⟩
  rw [complex_one_lt_norm_iff_sq', neg_mul_fourierSymbol4_eq, lobattoIIIA2_dec5_norm_sq_mul_I,
    fourierSymbol4_pi_div_two_im]
  have hne : -(lam * (4 / 3 : ℝ)) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hlam (by norm_num))
  have hp6 : 0 < (-(lam * (4 / 3 : ℝ))) ^ 6 := Even.pow_pos (by decide) hne
  have hpos : 0 < (-(lam * (4 / 3 : ℝ))) ^ 6 *
      (((-(lam * (4 / 3 : ℝ))) ^ 2 - 2) ^ 2 + 12) / 256 := by positivity
  linarith

/-- Unconditional instability (`λ = 0` iff stable) for `lobattoIIIA2` DeC (`M = 5`) with
`δ_x^4`. -/
theorem lobattoIIIA2_dec5_fourierSymbol4_stable_iff {lam : ℝ} (_ : 0 ≤ lam) :
    (∀ θ : ℝ, ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 5
      (-(lam : ℂ) * fourierSymbol4 θ) 1 j‖ ≤ 1) ↔ lam = 0 :=
  ⟨fun h ↦ by
    by_contra hne
    obtain ⟨θ, hθ⟩ := lobattoIIIA2_dec5_fourierSymbol4_unstable_of_ne_zero hne
    exact (not_lt_of_ge (h θ)) hθ, by rintro rfl θ; simp⟩

/-- Explicit instability witness at `λ = 3 / 100` (`θ = π / 2`) showing Table 2's `0.03` entry
for `lobattoIIIA2` (`M = 5`, `δ_x^4`) is a numerical-tolerance artifact. -/
theorem lobattoIIIA2_dec5_fourierSymbol4_unstable_at_3_div_100 :
    1 < ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 5
      (-((3 / 100 : ℝ) : ℂ) * fourierSymbol4 (Real.pi / 2)) 1 j‖ := by
  rw [complex_one_lt_norm_iff_sq', neg_mul_fourierSymbol4_eq, lobattoIIIA2_dec5_norm_sq_mul_I,
    fourierSymbol4_pi_div_two_im]; norm_num

/-- For every `λ ≠ 0`, `lobattoIIIA2` DeC (`M = 6`) with `δ_x^4` is unstable at `θ = π / 2`. -/
theorem lobattoIIIA2_dec6_fourierSymbol4_unstable_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 6
      (-(lam : ℂ) * fourierSymbol4 θ) 1 j‖ := by
  refine ⟨Real.pi / 2, ?_⟩
  rw [complex_one_lt_norm_iff_sq', neg_mul_fourierSymbol4_eq, lobattoIIIA2_dec6_norm_sq_mul_I,
    fourierSymbol4_pi_div_two_im]
  have hne : -(lam * (4 / 3 : ℝ)) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hlam (by norm_num))
  have hp8 : 0 < (-(lam * (4 / 3 : ℝ))) ^ 8 := Even.pow_pos (by decide) hne
  have hpos : 0 < (-(lam * (4 / 3 : ℝ))) ^ 8 *
      (((-(lam * (4 / 3 : ℝ))) ^ 2 - 2) ^ 2 + 12) / 1024 := by positivity
  linarith

/-- Unconditional instability (`λ = 0` iff stable) for `lobattoIIIA2` DeC (`M = 6`) with
`δ_x^4`. -/
theorem lobattoIIIA2_dec6_fourierSymbol4_stable_iff {lam : ℝ} (_ : 0 ≤ lam) :
    (∀ θ : ℝ, ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 6
      (-(lam : ℂ) * fourierSymbol4 θ) 1 j‖ ≤ 1) ↔ lam = 0 :=
  ⟨fun h ↦ by
    by_contra hne
    obtain ⟨θ, hθ⟩ := lobattoIIIA2_dec6_fourierSymbol4_unstable_of_ne_zero hne
    exact (not_lt_of_ge (h θ)) hθ, by rintro rfl θ; simp⟩

/-- Explicit instability witness at `λ = 7 / 100` (`θ = π / 2`) showing Table 2's `0.07` entry
for `lobattoIIIA2` (`M = 6`, `δ_x^4`) is a numerical-tolerance artifact. -/
theorem lobattoIIIA2_dec6_fourierSymbol4_unstable_at_7_div_100 :
    1 < ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 6
      (-((7 / 100 : ℝ) : ℂ) * fourierSymbol4 (Real.pi / 2)) 1 j‖ := by
  rw [complex_one_lt_norm_iff_sq', neg_mul_fourierSymbol4_eq, lobattoIIIA2_dec6_norm_sq_mul_I,
    fourierSymbol4_pi_div_two_im]; norm_num

end OrderTwoTables

end Papers.arxiv_2310_08356
