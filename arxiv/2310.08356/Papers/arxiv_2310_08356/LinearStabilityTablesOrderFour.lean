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
public import Papers.arxiv_2310_08356.LinearStabilityOrderFour
public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection

import Papers.arxiv_2310_08356.TimeSpaceDiscretization

/-!
# Order-4 Linear Stability Tables (Table 1 `lobattoIIIC4` & Table 2 `lobattoIIIA4`)

Complete formalization of every fourth-order entry (`M = 1..6` deferred correction iterations
across `δ_x^1`, `δ_x^2`, and `δ_x^4`) in Table 1 (`lobattoIIIC4`) and Table 2 (`lobattoIIIA4`) of
Wissocq and Abgrall (`arXiv:2310.08356v1`), together with strict stability separations between
`lobattoIIIC4` and `lobattoIIIA4` at `M = 5, 6`, under standard Lean axioms.

## Main declarations
- `sum_lastRow_decTransportMatrix_lobattoIIIC4_{one,two,three,five,six}`,
  `sum_lastRow_decTransportMatrix_lobattoIIIA4_{one,two,three,five,six}`,
  `sum_lastRow_decTransportMatrix_lobattoIIIA4_six_eq_five`.
- `lobattoIIIC4_dec{1,2,3,4,5,6}_fourierSymbol{1,2,4}_*`,
  `lobattoIIIA4_dec{1,2,3,4,5,6}_fourierSymbol{1,2,4}_*`.
- `lobattoIIIC4_vs_lobattoIIIA4_dec_five_six`.

## Source correspondence
- `main6.tex` (`arXiv:2310.08356v1`, Order-4 rows of Table 1 and
  Table 2, lines 1064–1110; `M = 4` SOS bounds are in `LinearStabilityOrderFour`).

## Formalization notes
- Table 1 prints `0.04` for `lobattoIIIC4` (`M = 5`) with `δ_x^4`; the exact squared modulus
  `1 + y^6 (y^2 - 8)^2 / 9216` proves unconditional instability (`λ = 0` iff stable), explicitly
  refuted at `λ = 4 / 100`, `θ = π / 2` in
  `lobattoIIIC4_dec5_fourierSymbol4_unstable_at_4_div_100`.
-/

public section

namespace Papers.arxiv_2310_08356

open scoped Matrix

/-! ### Last-Row Amplification Polynomials for Order-4 DeC (`M = 1..6`) -/

section DeCOrderFourAmplification

private lemma sum_lastRow_decTransportMatrix_succ3 {s : ℕ} (T : ButcherTableau (s + 1))
    (M : ℕ) (z : ℂ) :
    (∑ j : Fin (s + 1), decTransportMatrix T (M + 1) z (Fin.last s) j) =
      (∑ j : Fin (s + 1), decTransportMatrix T M z (Fin.last s) j) +
        z ^ (M + 1) * ((T.complexMatrix ^ (M + 1) *ᵥ 1) (Fin.last s)) := by
  have hrow : ∀ B : Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ,
      (∑ j : Fin (s + 1), B (Fin.last s) j) = (B *ᵥ 1) (Fin.last s) := fun B ↦ by
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
  rw [hrow, hrow, decTransportMatrix_succ, Matrix.add_mulVec, Matrix.smul_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private lemma complexMatrix_pow_mulVec_one3 {s : ℕ} (T : ButcherTableau s) (m : ℕ) (i : Fin s) :
    ((T.complexMatrix ^ m) *ᵥ 1) i = (((T.matrix ^ m) *ᵥ 1) i : ℂ) := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    have hfun : T.complexMatrix ^ m *ᵥ 1 = fun j ↦ ((T.matrix ^ m *ᵥ 1) j : ℂ) := funext ih
    rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hfun]
    simp only [Matrix.mulVec, dotProduct, ButcherTableau.complexMatrix_apply]; push_cast; rfl

private lemma mulVec_fin3_eq' (A : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℝ)
    (h0 : A 0 0 * u 0 + A 0 1 * u 1 + A 0 2 * u 2 = v 0)
    (h1 : A 1 0 * u 0 + A 1 1 * u 1 + A 1 2 * u 2 = v 1)
    (h2 : A 2 0 * u 0 + A 2 1 * u 1 + A 2 2 * u 2 = v 2) :
    A *ᵥ u = v := by
  ext i; fin_cases i <;> simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma vec3_two (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl

private lemma lobattoIIIC4_pow_five_six_mulVec_one :
    (lobattoIIIC4.matrix ^ 5 *ᵥ 1 = ![5 / 384, 1 / 1536, 1 / 96]) ∧
      (lobattoIIIC4.matrix ^ 6 *ᵥ 1 = ![17 / 4608, 29 / 18432, 5 / 1152]) := by
  have h1 : lobattoIIIC4.matrix ^ 1 *ᵥ 1 = ![0, 1 / 2, 1] := by
    rw [pow_one, show (1 : Fin 3 → ℝ) = ![1, 1, 1] from by ext i; fin_cases i <;> rfl]
    exact mulVec_fin3_eq' _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have h2 : lobattoIIIC4.matrix ^ 2 *ᵥ 1 = ![0, 1 / 8, 1 / 2] := by
    rw [pow_succ' _ 1, ← Matrix.mulVec_mulVec, h1]
    exact mulVec_fin3_eq' _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have h3 : lobattoIIIC4.matrix ^ 3 *ᵥ 1 = ![1 / 24, 1 / 96, 1 / 6] := by
    rw [pow_succ' _ 2, ← Matrix.mulVec_mulVec, h2]
    exact mulVec_fin3_eq' _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have h4 : lobattoIIIC4.matrix ^ 4 *ᵥ 1 = ![1 / 32, -1 / 384, 1 / 24] := by
    rw [pow_succ' _ 3, ← Matrix.mulVec_mulVec, h3]
    exact mulVec_fin3_eq' _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have h5 : lobattoIIIC4.matrix ^ 5 *ᵥ 1 = ![5 / 384, 1 / 1536, 1 / 96] := by
    rw [pow_succ' _ 4, ← Matrix.mulVec_mulVec, h4]
    exact mulVec_fin3_eq' _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have h6 : lobattoIIIC4.matrix ^ 6 *ᵥ 1 = ![17 / 4608, 29 / 18432, 5 / 1152] := by
    rw [pow_succ' _ 5, ← Matrix.mulVec_mulVec, h5]
    exact mulVec_fin3_eq' _ _ _ (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h5, h6⟩

private lemma lobattoIIIA4_pow_five_six_mulVec_one :
    (lobattoIIIA4.matrix ^ 5 *ᵥ 1 = ![0, -1 / 576, 1 / 144]) ∧
      (lobattoIIIA4.matrix ^ 6 *ᵥ 1 = ![0, -1 / 1152, 0]) := by
  have h1 : lobattoIIIA4.matrix ^ 1 *ᵥ 1 = ![0, 1 / 2, 1] := by
    rw [pow_one, show (1 : Fin 3 → ℝ) = ![1, 1, 1] from by ext i; fin_cases i <;> rfl]
    exact mulVec_fin3_eq' _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have h2 : lobattoIIIA4.matrix ^ 2 *ᵥ 1 = ![0, 1 / 8, 1 / 2] := by
    rw [pow_succ' _ 1, ← Matrix.mulVec_mulVec, h1]
    exact mulVec_fin3_eq' _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have h3 : lobattoIIIA4.matrix ^ 3 *ᵥ 1 = ![0, 1 / 48, 1 / 6] := by
    rw [pow_succ' _ 2, ← Matrix.mulVec_mulVec, h2]
    exact mulVec_fin3_eq' _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have h4 : lobattoIIIA4.matrix ^ 4 *ᵥ 1 = ![0, 0, 1 / 24] := by
    rw [pow_succ' _ 3, ← Matrix.mulVec_mulVec, h3]
    exact mulVec_fin3_eq' _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have h5 : lobattoIIIA4.matrix ^ 5 *ᵥ 1 = ![0, -1 / 576, 1 / 144] := by
    rw [pow_succ' _ 4, ← Matrix.mulVec_mulVec, h4]
    exact mulVec_fin3_eq' _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have h6 : lobattoIIIA4.matrix ^ 6 *ᵥ 1 = ![0, -1 / 1152, 0] := by
    rw [pow_succ' _ 5, ← Matrix.mulVec_mulVec, h5]
    exact mulVec_fin3_eq' _ _ _ (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h5, h6⟩

private lemma expTaylorPoly_one_eq' (z : ℂ) : Dahlquist.expTaylorPoly 1 z = 1 + z := by
  simp only [Dahlquist.expTaylorPoly_succ, Dahlquist.expTaylorPoly_zero, Nat.factorial]
  push_cast; ring

private lemma expTaylorPoly_two_eq' (z : ℂ) :
    Dahlquist.expTaylorPoly 2 z = 1 + z + z ^ 2 / 2 := by
  simp only [Dahlquist.expTaylorPoly_succ, Dahlquist.expTaylorPoly_zero, Nat.factorial]
  push_cast; ring

private lemma expTaylorPoly_three_eq' (z : ℂ) :
    Dahlquist.expTaylorPoly 3 z = 1 + z + z ^ 2 / 2 + z ^ 3 / 6 := by
  simp only [Dahlquist.expTaylorPoly_succ, Dahlquist.expTaylorPoly_zero, Nat.factorial]
  push_cast; ring

/-- Last-row amplification of `lobattoIIIC4` DeC after `M = 1` iteration. -/
theorem sum_lastRow_decTransportMatrix_lobattoIIIC4_one (z : ℂ) :
    (∑ j : Fin 3, decTransportMatrix lobattoIIIC4 1 z 2 j) = forwardEulerAmp z := by
  rw [show (2 : Fin 3) = Fin.last 2 from rfl,
    micalizziTorlo_stifflyAccurate (M := 1) lobattoIIIC4 lobattoIIIC4_isStifflyAccurate
      (fun m hm ↦ lobattoIIIC4_linearOrder_four m (by omega)),
    expTaylorPoly_one_eq', forwardEulerAmp_apply]

/-- Last-row amplification of `lobattoIIIC4` DeC after `M = 2` iterations. -/
theorem sum_lastRow_decTransportMatrix_lobattoIIIC4_two (z : ℂ) :
    (∑ j : Fin 3, decTransportMatrix lobattoIIIC4 2 z 2 j) = Dahlquist.expTaylorPoly 2 z :=
  micalizziTorlo_stifflyAccurate (M := 2) lobattoIIIC4 lobattoIIIC4_isStifflyAccurate
    (fun m hm ↦ lobattoIIIC4_linearOrder_four m (by omega)) z

/-- Last-row amplification of `lobattoIIIC4` DeC after `M = 3` iterations. -/
theorem sum_lastRow_decTransportMatrix_lobattoIIIC4_three (z : ℂ) :
    (∑ j : Fin 3, decTransportMatrix lobattoIIIC4 3 z 2 j) =
      1 + z + z ^ 2 / 2 + z ^ 3 / 6 := by
  rw [show (2 : Fin 3) = Fin.last 2 from rfl,
    micalizziTorlo_stifflyAccurate (M := 3) lobattoIIIC4 lobattoIIIC4_isStifflyAccurate
      (fun m hm ↦ lobattoIIIC4_linearOrder_four m (by omega)),
    expTaylorPoly_three_eq']

/-- Last-row amplification of `lobattoIIIC4` DeC after `M = 5` iterations. -/
theorem sum_lastRow_decTransportMatrix_lobattoIIIC4_five (z : ℂ) :
    (∑ j : Fin 3, decTransportMatrix lobattoIIIC4 5 z 2 j) =
      1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 96 := by
  rw [show (2 : Fin 3) = Fin.last 2 from rfl, sum_lastRow_decTransportMatrix_succ3,
    show (Fin.last 2 : Fin 3) = 2 from rfl, sum_lastRow_decTransportMatrix_lobattoIIIC4_four,
    complexMatrix_pow_mulVec_one3, lobattoIIIC4_pow_five_six_mulVec_one.1, vec3_two]
  push_cast; ring

/-- Last-row amplification of `lobattoIIIC4` DeC after `M = 6` iterations. -/
theorem sum_lastRow_decTransportMatrix_lobattoIIIC4_six (z : ℂ) :
    (∑ j : Fin 3, decTransportMatrix lobattoIIIC4 6 z 2 j) =
      1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 96 + 5 * z ^ 6 / 1152 := by
  rw [show (2 : Fin 3) = Fin.last 2 from rfl, sum_lastRow_decTransportMatrix_succ3,
    show (Fin.last 2 : Fin 3) = 2 from rfl, sum_lastRow_decTransportMatrix_lobattoIIIC4_five,
    complexMatrix_pow_mulVec_one3, lobattoIIIC4_pow_five_six_mulVec_one.2, vec3_two]
  push_cast; ring

/-- Last-row amplification of `lobattoIIIA4` DeC after `M = 1` iteration. -/
theorem sum_lastRow_decTransportMatrix_lobattoIIIA4_one (z : ℂ) :
    (∑ j : Fin 3, decTransportMatrix lobattoIIIA4 1 z 2 j) = forwardEulerAmp z := by
  rw [← lobattoIIIC4_eq_lobattoIIIA4_dec_amplification (by omega),
    sum_lastRow_decTransportMatrix_lobattoIIIC4_one]

/-- Last-row amplification of `lobattoIIIA4` DeC after `M = 2` iterations. -/
theorem sum_lastRow_decTransportMatrix_lobattoIIIA4_two (z : ℂ) :
    (∑ j : Fin 3, decTransportMatrix lobattoIIIA4 2 z 2 j) = Dahlquist.expTaylorPoly 2 z := by
  rw [← lobattoIIIC4_eq_lobattoIIIA4_dec_amplification (by omega),
    sum_lastRow_decTransportMatrix_lobattoIIIC4_two]

/-- Last-row amplification of `lobattoIIIA4` DeC after `M = 3` iterations. -/
theorem sum_lastRow_decTransportMatrix_lobattoIIIA4_three (z : ℂ) :
    (∑ j : Fin 3, decTransportMatrix lobattoIIIA4 3 z 2 j) =
      1 + z + z ^ 2 / 2 + z ^ 3 / 6 := by
  rw [← lobattoIIIC4_eq_lobattoIIIA4_dec_amplification (by omega),
    sum_lastRow_decTransportMatrix_lobattoIIIC4_three]

/-- Last-row amplification of `lobattoIIIA4` DeC after `M = 5` iterations. -/
theorem sum_lastRow_decTransportMatrix_lobattoIIIA4_five (z : ℂ) :
    (∑ j : Fin 3, decTransportMatrix lobattoIIIA4 5 z 2 j) =
      1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 144 := by
  rw [show (2 : Fin 3) = Fin.last 2 from rfl, sum_lastRow_decTransportMatrix_succ3,
    show (Fin.last 2 : Fin 3) = 2 from rfl,
    ← lobattoIIIC4_eq_lobattoIIIA4_dec_amplification (by omega),
    sum_lastRow_decTransportMatrix_lobattoIIIC4_four, complexMatrix_pow_mulVec_one3,
    lobattoIIIA4_pow_five_six_mulVec_one.1, vec3_two]
  push_cast; ring

/-- Exact coincidence `(A^6 1)_2 = 0`: `lobattoIIIA4` DeC at `M = 6` has the identical last-row
amplification polynomial as `M = 5`. -/
theorem sum_lastRow_decTransportMatrix_lobattoIIIA4_six_eq_five (z : ℂ) :
    (∑ j : Fin 3, decTransportMatrix lobattoIIIA4 6 z 2 j) =
      ∑ j : Fin 3, decTransportMatrix lobattoIIIA4 5 z 2 j := by
  rw [show (2 : Fin 3) = Fin.last 2 from rfl, sum_lastRow_decTransportMatrix_succ3,
    show (Fin.last 2 : Fin 3) = 2 from rfl, complexMatrix_pow_mulVec_one3,
    lobattoIIIA4_pow_five_six_mulVec_one.2, vec3_two]
  simp

/-- Last-row amplification of `lobattoIIIA4` DeC after `M = 6` iterations. -/
theorem sum_lastRow_decTransportMatrix_lobattoIIIA4_six (z : ℂ) :
    (∑ j : Fin 3, decTransportMatrix lobattoIIIA4 6 z 2 j) =
      1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 144 := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIA4_six_eq_five,
    sum_lastRow_decTransportMatrix_lobattoIIIA4_five]

end DeCOrderFourAmplification

/-! ### Order-4 Table 1 (`lobattoIIIC4`) and Table 2 (`lobattoIIIA4`) Certificates -/

section OrderFourCertificates

private def iiic4_m3_g1_Q : Poly2 :=
  [[72], [0, -72], [0, 0, 48], [0, 12, -48], [0, 0, 24], [0, 0, -8]]
private def iiic4_m3_g2_Q : Poly2 :=
  [[17496], [0, 0, -5832], [0, 0, 0, 0, 1296], [8748, 2916, -3645, -4536, -216, 864],
   [0, 0, 5832, 1944, -2430, -432, 288], [0, -5832, -2916, 3402, 1269, -756, -144, 64]]
private def iiic4_m3_g2_tree : BernTree :=
  .split (.leaf 16) (.split (.leaf 16) (.split (.leaf 16) (.split (.leaf 16) (.leaf 16))))
private def iiic4_m5_g1_Q : Poly2 :=
  [[18432], [0, -18432], [0, 0, 12288], [0, 0, 0, -6144], [0, 0, 768, -1536, 3072],
   [0, 0, -512, 3072, -3072], [0, 0, 0, -1280, 1536], [0, 0, 0, 256, -512], [0, 0, 0, 0, 128],
   [0, 0, 0, 0, -32]]
private def iiic4_m5_g2_Q : Poly2 :=
  [[362797056], [0, 0, -120932352], [0, 0, 0, 0, 26873856], [0, 0, 0, 0, 0, 0, -4478976],
   [0, 0, 15116544, 5038848, -6298560, -4478976, 186624, 746496, 746496],
   [0, -30233088, -15116544, 17635968, 26733888, 2799360, -9144576, -3400704, 622080, 497664],
   [0, 0, 0, -25194240, -12597120, 14696640, 8841312, -2146176, -2021760, 27648, 165888],
   [0, 0, 15116544, 10077696, -10917504, -9797760, 1691280, 3390336, 191808, -546048, -46080,
    36864],
   [0, 0, 0, 0, 2519424, 1679616, -1819584, -1073088, 561816, 238464, -89856, -18432, 6144],
   [0, 0, 0, -1889568, -1574640, 1574640, 1312200, -590490, -427923, 131220, 64800, -17280, -3840,
    1024]]
private def iiic4_m5_g2_tree : BernTree :=
  .split (.leaf 16) (.split (.split (.split (.leaf 16) (.leaf 16)) (.leaf 16)) (.leaf 16))
private def iiic4_m6_g1_Q : Poly2 :=
  [[2654208], [0, -2654208], [0, 0, 1769472], [0, 0, 0, -884736], [0, 0, 110592, -221184, 442368],
   [0, 0, 18432, -387072, 663552, -368640], [0, 0, 0, 276480, -700416, 368640],
   [0, 0, 0, -55296, 294912, -184320], [0, 0, 0, 0, -73728, 61440], [0, 0, 0, 0, 10752, -15360],
   [0, 0, 0, 0, 0, 3840], [0, 0, 0, 0, 0, -1600]]
private def iiic4_m6_g2_Q : Poly2 :=
  [[470184984576], [0, 0, -156728328192], [0, 0, 0, 0, 34828517376],
   [0, 0, 0, 0, 0, 0, -5804752896],
   [0, 0, 19591041024, 6530347008, -8162933760, -5804752896, 241864704, 967458816, 967458816],
   [0, 9795520512, 4897760256, -5714053632, -24987647232, -6348948480, 9765287424, 5939122176,
    -403107840, -967458816, -268738560],
   [0, 0, 0, 48977602560, 24488801280, -28570268160, -24443451648, 1753519104, 6953610240,
    1289945088, -546435072, -179159040],
   [0, 0, -29386561536, -19591041024, 21223627776, 29930757120, 2154107520, -12939761664,
    -3950456832, 2069286912, 862202880, -101523456, -59719680],
   [0, 0, 0, 0, -13060694016, -8707129344, 9432723456, 6772211712, -2307792384, -1941636096,
    202673664, 252315648, -1990656, -13271040],
   [0, 0, 0, 5714053632, 4761711360, -4761711360, -4875085440, 1180980000, 1949089392, -10497600,
    -398208960, -33592320, 43960320, 3538944, -2211840],
   [0, 0, 0, 0, 0, 680244480, 566870400, -566870400, -472392000, 212576400, 154052280, -47239200,
    -23328000, 6220800, 1382400, -368640],
   [0, 0, 0, 0, -850305600, -850305600, 779446800, 866052000, -324769500, -368072100, 86003775,
    81793800, -16038000, -9504000, 1900800, 460800, -102400]]
private def iiic4_m6_g2_tree : BernTree :=
  .split (.leaf 16)
    (.split (.leaf 16)
      (.split (.split (.leaf 16) (.split (.leaf 16) (.split (.leaf 16) (.leaf 16)))) (.leaf 16)))
private def iiia4_m5_g1_Q : Poly2 :=
  [[41472], [0, -41472], [0, 0, 27648], [0, 0, 0, -13824], [0, 0, -1152, 2304, 4608],
   [0, 0, 0, 2304, -4608], [0, 0, 0, -1152, 2304], [0, 0, 0, 192, -768], [0, 0, 0, 0, 192],
   [0, 0, 0, 0, -32]]
private def iiia4_m5_g2_Q : Poly2 :=
  [[816293376], [0, 0, -272097792], [0, 0, 0, 0, 60466176], [0, 0, 0, 0, 0, 0, -10077696],
   [0, 0, -22674816, -7558272, 9447840, 6718464, -279936, -1119744, 1119744],
   [0, 0, 0, 0, 15116544, 5038848, -6298560, -4478976, 186624, 746496],
   [0, 0, 0, -22674816, -11337408, 13226976, 9972720, -1259712, -2659392, -124416, 248832],
   [0, 0, 11337408, 7558272, -8188128, -9867744, 8748, 4012416, 692064, -736128, -96768, 55296],
   [0, 0, 0, 0, 3779136, 2519424, -2729376, -1609632, 842724, 357696, -134784, -27648, 9216],
   [0, 0, 0, -1889568, -1574640, 1574640, 1312200, -590490, -427923, 131220, 64800, -17280, -3840,
    1024]]
private def iiia4_m5_g2_tree : BernTree :=
  .split (.leaf 16) (.split (.split (.leaf 16) (.split (.leaf 16) (.leaf 16))) (.leaf 16))

end OrderFourCertificates

/-! ### Order-4 Table 1 (`lobattoIIIC4`, `M = 1..6`) and Table 2 (`lobattoIIIA4`, `M = 1..6`) -/

section OrderFourTables

private lemma complex_norm_sq_eq'' (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring
private lemma complex_norm_le_one_iff_sq'' (z : ℂ) : ‖z‖ ≤ 1 ↔ ‖z‖ ^ 2 ≤ 1 :=
  ⟨fun _ ↦ by nlinarith [norm_nonneg z], fun _ ↦ by nlinarith [norm_nonneg z]⟩
private lemma complex_one_lt_norm_iff_sq'' (z : ℂ) : 1 < ‖z‖ ↔ 1 < ‖z‖ ^ 2 :=
  ⟨fun _ ↦ by nlinarith [norm_nonneg z], fun _ ↦ by nlinarith [norm_nonneg z]⟩
private lemma neg_mul_fourierSymbol4_eq' (lam θ : ℝ) :
    -(lam : ℂ) * fourierSymbol4 θ = Complex.I * ((-(lam * (fourierSymbol4 θ).im) : ℝ) : ℂ) := by
  rw [fourierSymbol4_im, fourierSymbol4_apply]; push_cast; ring
private lemma fourierSymbol4_pi_div_two_im' : (fourierSymbol4 (Real.pi / 2)).im = 4 / 3 := by
  rw [fourierSymbol4_im, show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi_div_two,
    Real.sin_pi]; norm_num
private lemma fourierSymbol4_pi_div_three_im_sq :
    (fourierSymbol4 (Real.pi / 3)).im ^ 2 = 49 / 48 := by
  rw [fourierSymbol4_im_eq, Real.sin_pi_div_three, Real.cos_pi_div_three]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ring_nf; rw [hs3]; norm_num
private lemma fourierSymbol4_im_sq_mul_le' {lam c : ℝ} (hlam0 : 0 ≤ lam) (hlam : lam ≤ c)
    (θ : ℝ) : (lam * (fourierSymbol4 θ).im) ^ 2 ≤ c ^ 2 * (1883 / 1000) := by
  have him := fourierSymbol4_im_sq_le θ; have him0 : 0 ≤ (fourierSymbol4 θ).im ^ 2 := sq_nonneg _
  have hlam2 : lam ^ 2 ≤ c ^ 2 := by nlinarith
  rw [mul_pow]; nlinarith
private lemma g4_arccos_neg_quarter_sq' (c : ℝ) :
    (-(c * (fourierSymbol4 (Real.arccos (-1 / 4))).im)) ^ 2 = c ^ 2 * (1445 / 768) := by
  rw [neg_sq, mul_pow, fourierSymbol4_im_sq_at_arccos_neg_quarter]
private lemma one_add_mul_div_le_one_iff' (a P c : ℝ) (ha : 0 ≤ a) (hc : 0 < c)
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

private lemma dec3_g1_stable {T : ButcherTableau 3} {M : ℕ} (D : ℤ) (cs : List ℤ) (Q : Poly2)
    (p q d : ℕ) (tr : BernTree) (n1 n2 : ℕ)
    (hamp : ∀ z, (∑ j : Fin 3, decTransportMatrix T M z 2 j) = evalPoly1Complex cs z / (D : ℂ))
    (hchk : (decide (0 < D ∧ 0 < p ∧ 0 < q) && checkCertG1 D cs Q p q d tr n1 n2) = true)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ (p : ℝ) / q) (θ : ℝ) :
    ‖∑ j : Fin 3, decTransportMatrix T M (-(lam : ℂ) * fourierSymbol1 θ) 2 j‖ ≤ 1 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rw [hamp]
  exact stable_of_checkCertG1 D hchk.1.1 cs Q p q d hchk.1.2.1 hchk.1.2.2 tr n1 n2 hchk.2 h0 h1 θ

private lemma dec3_g2_stable {T : ButcherTableau 3} {M : ℕ} (D : ℤ) (cs : List ℤ) (Q : Poly2)
    (p q d : ℕ) (tr : BernTree) (n1 n2 : ℕ)
    (hamp : ∀ z, (∑ j : Fin 3, decTransportMatrix T M z 2 j) =
      evalPoly1Complex cs (3 * z) / (D : ℂ))
    (hchk : (decide (0 < D ∧ 0 < p ∧ 0 < q) && checkCertG2 D cs Q p q d tr n1 n2) = true)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ (p : ℝ) / q) (θ : ℝ) :
    ‖∑ j : Fin 3, decTransportMatrix T M (-(lam : ℂ) * fourierSymbol2 θ) 2 j‖ ≤ 1 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rw [hamp, show 3 * (-(lam : ℂ) * fourierSymbol2 θ) = -(lam : ℂ) * (3 * fourierSymbol2 θ) by ring]
  exact stable_of_checkCertG2 D hchk.1.1 cs Q p q d hchk.1.2.1 hchk.1.2.2 tr n1 n2 hchk.2 h0 h1 θ

private lemma dec3_g1_unstable {T : ButcherTableau 3} {M : ℕ} (D : ℤ) (cs : List ℤ) (Q : Poly2)
    (p q un ud : ℕ)
    (hamp : ∀ z, (∑ j : Fin 3, decTransportMatrix T M z 2 j) = evalPoly1Complex cs z / (D : ℂ))
    (hchk : (decide (0 < D ∧ 0 < p ∧ 0 < q ∧ 0 < un ∧ 0 < ud ∧ un ≤ 2 * ud) &&
      (poly2ComplexNormSqDefect D cs [0, 1] [1] [0, 2, -1] == poly2Mul [[], [0, 1]] Q) &&
      checkPoly2NegAt Q p q un ud) = true) :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 3, decTransportMatrix T M
      (-(((p : ℝ) / q : ℝ) : ℂ) * fourierSymbol1 θ) 2 j‖ := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  refine ⟨Real.arccos (1 - (un : ℝ) / ud), ?_⟩
  rw [hamp]; exact unstable_of_cert_g1 D hchk.1.1.1 cs Q p q un ud hchk.1.1.2.1
    hchk.1.1.2.2.1 hchk.1.1.2.2.2.1 hchk.1.1.2.2.2.2.1 hchk.1.1.2.2.2.2.2 hchk.1.2 hchk.2

private lemma dec3_g2_unstable {T : ButcherTableau 3} {M : ℕ} (D : ℤ) (cs : List ℤ) (Q : Poly2)
    (p q un ud : ℕ)
    (hamp : ∀ z, (∑ j : Fin 3, decTransportMatrix T M z 2 j) =
      evalPoly1Complex cs (3 * z) / (D : ℂ))
    (hchk : (decide (0 < D ∧ 0 < p ∧ 0 < q ∧ 0 < un ∧ 0 < ud ∧ un ≤ 2 * ud) &&
      (poly2ComplexNormSqDefect D cs [0, 0, 1] [3, 1] [0, 2, -1] ==
        poly2Mul [[], [0, 0, 1]] Q) &&
      checkPoly2NegAt Q p q un ud) = true) :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 3, decTransportMatrix T M
      (-(((p : ℝ) / q : ℝ) : ℂ) * fourierSymbol2 θ) 2 j‖ := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  refine ⟨Real.arccos (1 - (un : ℝ) / ud), ?_⟩
  rw [hamp, show 3 * (-(((p : ℝ) / q : ℝ) : ℂ) * fourierSymbol2 _) =
    -(((p : ℝ) / q : ℝ) : ℂ) * (3 * fourierSymbol2 _) by ring]
  exact unstable_of_cert_g2 D hchk.1.1.1 cs Q p q un ud hchk.1.1.2.1
    hchk.1.1.2.2.1 hchk.1.1.2.2.2.1 hchk.1.1.2.2.2.2.1 hchk.1.1.2.2.2.2.2 hchk.1.2 hchk.2

private lemma iiic4_m3_amp1 (z : ℂ) : (∑ j : Fin 3, decTransportMatrix lobattoIIIC4 3 z 2 j) =
    evalPoly1Complex [6, 6, 3, 1] z / (6 : ℤ) := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIC4_three]; simp; ring
private lemma iiic4_m3_amp2 (z : ℂ) : (∑ j : Fin 3, decTransportMatrix lobattoIIIC4 3 z 2 j) =
    evalPoly1Complex [162, 54, 9, 1] (3 * z) / (162 : ℤ) := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIC4_three]; simp; ring
private lemma iiic4_m5_amp1 (z : ℂ) : (∑ j : Fin 3, decTransportMatrix lobattoIIIC4 5 z 2 j) =
    evalPoly1Complex [96, 96, 48, 16, 4, 1] z / (96 : ℤ) := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIC4_five]; simp; ring
private lemma iiic4_m5_amp2 (z : ℂ) : (∑ j : Fin 3, decTransportMatrix lobattoIIIC4 5 z 2 j) =
    evalPoly1Complex [23328, 7776, 1296, 144, 12, 1] (3 * z) / (23328 : ℤ) := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIC4_five]; simp; ring
private lemma iiic4_m6_amp1 (z : ℂ) : (∑ j : Fin 3, decTransportMatrix lobattoIIIC4 6 z 2 j) =
    evalPoly1Complex [1152, 1152, 576, 192, 48, 12, 5] z / (1152 : ℤ) := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIC4_six]; simp; ring
private lemma iiic4_m6_amp2 (z : ℂ) : (∑ j : Fin 3, decTransportMatrix lobattoIIIC4 6 z 2 j) =
    evalPoly1Complex [839808, 279936, 46656, 5184, 432, 36, 5] (3 * z) / (839808 : ℤ) := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIC4_six]; simp; ring
private lemma iiia4_m5_amp1 (z : ℂ) : (∑ j : Fin 3, decTransportMatrix lobattoIIIA4 5 z 2 j) =
    evalPoly1Complex [144, 144, 72, 24, 6, 1] z / (144 : ℤ) := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIA4_five]; simp; ring
private lemma iiia4_m5_amp2 (z : ℂ) : (∑ j : Fin 3, decTransportMatrix lobattoIIIA4 5 z 2 j) =
    evalPoly1Complex [34992, 11664, 1944, 216, 18, 1] (3 * z) / (34992 : ℤ) := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIA4_five]; simp; ring

/-! #### `lobattoIIIC4` & `lobattoIIIA4` (`M = 1, 2, 3, 4`) -/

/-- Exact CFL condition `λ ≤ 1` for `lobattoIIIC4` DeC (`M = 1`) with `δ_x^1`. -/
theorem lobattoIIIC4_dec1_fourierSymbol1_stable_iff {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ θ : ℝ, ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 1
      (-(lam : ℂ) * fourierSymbol1 θ) 2 j‖ ≤ 1) ↔ lam ≤ 1 := by
  simpa only [sum_lastRow_decTransportMatrix_lobattoIIIC4_one] using
    forwardEulerAmp_fourierSymbol1_stable_iff hlam

/-- Unconditional instability (`λ = 0`) for `lobattoIIIC4` DeC (`M = 1`) with `δ_x^2`. -/
theorem lobattoIIIC4_dec1_fourierSymbol2_stable_iff {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ θ : ℝ, ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 1
      (-(lam : ℂ) * fourierSymbol2 θ) 2 j‖ ≤ 1) ↔ lam = 0 := by
  simpa only [sum_lastRow_decTransportMatrix_lobattoIIIC4_one] using
    forwardEulerAmp_fourierSymbol2_stable_iff hlam

/-- Unconditional instability (`λ = 0`) for `lobattoIIIC4` DeC (`M = 1`) with `δ_x^4`. -/
theorem lobattoIIIC4_dec1_fourierSymbol4_stable_iff {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ θ : ℝ, ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 1
      (-(lam : ℂ) * fourierSymbol4 θ) 2 j‖ ≤ 1) ↔ lam = 0 := by
  simpa only [sum_lastRow_decTransportMatrix_lobattoIIIC4_one] using
    forwardEulerAmp_fourierSymbol4_stable_iff hlam

/-- Exact CFL condition `λ ≤ 1` for `lobattoIIIC4` DeC (`M = 2`) with `δ_x^1`. -/
theorem lobattoIIIC4_dec2_fourierSymbol1_stable_iff {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ θ : ℝ, ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 2
      (-(lam : ℂ) * fourierSymbol1 θ) 2 j‖ ≤ 1) ↔ lam ≤ 1 := by
  simpa only [sum_lastRow_decTransportMatrix_lobattoIIIC4_two] using
    dec2_fourierSymbol1_stable_iff hlam

/-- Exact CFL condition `3 λ^3 ≤ 2` for `lobattoIIIC4` DeC (`M = 2`) with `δ_x^2`. -/
theorem lobattoIIIC4_dec2_fourierSymbol2_stable_iff {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ θ : ℝ, ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 2
      (-(lam : ℂ) * fourierSymbol2 θ) 2 j‖ ≤ 1) ↔ 3 * lam ^ 3 ≤ 2 := by
  simpa only [sum_lastRow_decTransportMatrix_lobattoIIIC4_two] using
    dec2_fourierSymbol2_stable_iff hlam

/-- Stability of `lobattoIIIC4` DeC (`M = 2`) with `δ_x^2` for `0 ≤ λ ≤ 87 / 100`. -/
theorem lobattoIIIC4_dec2_fourierSymbol2_stable_of_le_87_div_100 {lam : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam ≤ 87 / 100) (θ : ℝ) :
    ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 2 (-(lam : ℂ) * fourierSymbol2 θ) 2 j‖ ≤ 1 := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIC4_two]
  exact dec2_fourierSymbol2_stable_of_le_87_div_100 h0 h1 θ

/-- Instability of `lobattoIIIC4` DeC (`M = 2`) with `δ_x^2` at `λ = 88 / 100`. -/
theorem lobattoIIIC4_dec2_fourierSymbol2_unstable_at_88_div_100 :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 2
      (-((88 / 100 : ℝ) : ℂ) * fourierSymbol2 θ) 2 j‖ := by
  simpa only [sum_lastRow_decTransportMatrix_lobattoIIIC4_two] using
    dec2_fourierSymbol2_unstable_at_88_div_100

/-- Unconditional instability (`λ = 0`) for `lobattoIIIC4` DeC (`M = 2`) with `δ_x^4`. -/
theorem lobattoIIIC4_dec2_fourierSymbol4_stable_iff {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ θ : ℝ, ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 2
      (-(lam : ℂ) * fourierSymbol4 θ) 2 j‖ ≤ 1) ↔ lam = 0 := by
  simpa only [sum_lastRow_decTransportMatrix_lobattoIIIC4_two] using
    dec2_fourierSymbol4_stable_iff hlam

/-- Exact CFL condition `λ ≤ 1` for `lobattoIIIA4` DeC (`M = 1`) with `δ_x^1`. -/
theorem lobattoIIIA4_dec1_fourierSymbol1_stable_iff {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ θ : ℝ, ‖∑ j : Fin 3, decTransportMatrix lobattoIIIA4 1
      (-(lam : ℂ) * fourierSymbol1 θ) 2 j‖ ≤ 1) ↔ lam ≤ 1 := by
  simpa only [← lobattoIIIC4_eq_lobattoIIIA4_dec_amplification (K := 1) (by omega)] using
    lobattoIIIC4_dec1_fourierSymbol1_stable_iff hlam

/-- Unconditional instability (`λ = 0`) for `lobattoIIIA4` DeC (`M = 1`) with `δ_x^2`. -/
theorem lobattoIIIA4_dec1_fourierSymbol2_stable_iff {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ θ : ℝ, ‖∑ j : Fin 3, decTransportMatrix lobattoIIIA4 1
      (-(lam : ℂ) * fourierSymbol2 θ) 2 j‖ ≤ 1) ↔ lam = 0 := by
  simpa only [← lobattoIIIC4_eq_lobattoIIIA4_dec_amplification (K := 1) (by omega)] using
    lobattoIIIC4_dec1_fourierSymbol2_stable_iff hlam

/-- Unconditional instability (`λ = 0`) for `lobattoIIIA4` DeC (`M = 1`) with `δ_x^4`. -/
theorem lobattoIIIA4_dec1_fourierSymbol4_stable_iff {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ θ : ℝ, ‖∑ j : Fin 3, decTransportMatrix lobattoIIIA4 1
      (-(lam : ℂ) * fourierSymbol4 θ) 2 j‖ ≤ 1) ↔ lam = 0 := by
  simpa only [← lobattoIIIC4_eq_lobattoIIIA4_dec_amplification (K := 1) (by omega)] using
    lobattoIIIC4_dec1_fourierSymbol4_stable_iff hlam

/-- Exact CFL condition `λ ≤ 1` for `lobattoIIIA4` DeC (`M = 2`) with `δ_x^1`. -/
theorem lobattoIIIA4_dec2_fourierSymbol1_stable_iff {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ θ : ℝ, ‖∑ j : Fin 3, decTransportMatrix lobattoIIIA4 2
      (-(lam : ℂ) * fourierSymbol1 θ) 2 j‖ ≤ 1) ↔ lam ≤ 1 := by
  simpa only [← lobattoIIIC4_eq_lobattoIIIA4_dec_amplification (K := 2) (by omega)] using
    lobattoIIIC4_dec2_fourierSymbol1_stable_iff hlam

/-- Exact CFL condition `3 λ^3 ≤ 2` for `lobattoIIIA4` DeC (`M = 2`) with `δ_x^2`. -/
theorem lobattoIIIA4_dec2_fourierSymbol2_stable_iff {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ θ : ℝ, ‖∑ j : Fin 3, decTransportMatrix lobattoIIIA4 2
      (-(lam : ℂ) * fourierSymbol2 θ) 2 j‖ ≤ 1) ↔ 3 * lam ^ 3 ≤ 2 := by
  simpa only [← lobattoIIIC4_eq_lobattoIIIA4_dec_amplification (K := 2) (by omega)] using
    lobattoIIIC4_dec2_fourierSymbol2_stable_iff hlam

/-- Stability of `lobattoIIIA4` DeC (`M = 2`) with `δ_x^2` for `0 ≤ λ ≤ 87 / 100`. -/
theorem lobattoIIIA4_dec2_fourierSymbol2_stable_of_le_87_div_100 {lam : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam ≤ 87 / 100) (θ : ℝ) :
    ‖∑ j : Fin 3, decTransportMatrix lobattoIIIA4 2 (-(lam : ℂ) * fourierSymbol2 θ) 2 j‖ ≤ 1 := by
  rw [← lobattoIIIC4_eq_lobattoIIIA4_dec_amplification (by omega)]
  exact lobattoIIIC4_dec2_fourierSymbol2_stable_of_le_87_div_100 h0 h1 θ

/-- Instability of `lobattoIIIA4` DeC (`M = 2`) with `δ_x^2` at `λ = 88 / 100`. -/
theorem lobattoIIIA4_dec2_fourierSymbol2_unstable_at_88_div_100 :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 3, decTransportMatrix lobattoIIIA4 2
      (-((88 / 100 : ℝ) : ℂ) * fourierSymbol2 θ) 2 j‖ := by
  simpa only [← lobattoIIIC4_eq_lobattoIIIA4_dec_amplification (K := 2) (by omega)] using
    lobattoIIIC4_dec2_fourierSymbol2_unstable_at_88_div_100

/-- Unconditional instability (`λ = 0`) for `lobattoIIIA4` DeC (`M = 2`) with `δ_x^4`. -/
theorem lobattoIIIA4_dec2_fourierSymbol4_stable_iff {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ θ : ℝ, ‖∑ j : Fin 3, decTransportMatrix lobattoIIIA4 2
      (-(lam : ℂ) * fourierSymbol4 θ) 2 j‖ ≤ 1) ↔ lam = 0 := by
  simpa only [← lobattoIIIC4_eq_lobattoIIIA4_dec_amplification (K := 2) (by omega)] using
    lobattoIIIC4_dec2_fourierSymbol4_stable_iff hlam

/-- Stability of `lobattoIIIC4` DeC (`M = 3`) with `δ_x^1` for `0 ≤ λ ≤ 1256 / 1000`. -/
theorem lobattoIIIC4_dec3_fourierSymbol1_stable_of_le_1256_div_1000 {lam : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1256 / 1000) (θ : ℝ) :
    ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 3 (-(lam : ℂ) * fourierSymbol1 θ) 2 j‖ ≤ 1 :=
  dec3_g1_stable 6 [6, 6, 3, 1] iiic4_m3_g1_Q 1256 1000 5 (.leaf 16) 4 2 iiic4_m3_amp1
    (by decide) h0 h1 θ

/-- Instability of `lobattoIIIC4` DeC (`M = 3`) with `δ_x^1` at `λ = 126 / 100`. -/
theorem lobattoIIIC4_dec3_fourierSymbol1_unstable_at_126_div_100 :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 3
      (-((126 / 100 : ℝ) : ℂ) * fourierSymbol1 θ) 2 j‖ := by
  simpa only [Nat.cast_ofNat] using
    dec3_g1_unstable 6 [6, 6, 3, 1] iiic4_m3_g1_Q 126 100 2 1 iiic4_m3_amp1 (by decide)

/-- Stability of `lobattoIIIC4` DeC (`M = 3`) with `δ_x^2` for `0 ≤ λ ≤ 1625 / 1000`. -/
theorem lobattoIIIC4_dec3_fourierSymbol2_stable_of_le_1625_div_1000 {lam : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1625 / 1000) (θ : ℝ) :
    ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 3 (-(lam : ℂ) * fourierSymbol2 θ) 2 j‖ ≤ 1 :=
  dec3_g2_stable 162 [162, 54, 9, 1] iiic4_m3_g2_Q 1625 1000 5 iiic4_m3_g2_tree 4 6
    iiic4_m3_amp2 (by decide) h0 h1 θ

/-- Instability of `lobattoIIIC4` DeC (`M = 3`) with `δ_x^2` at `λ = 163 / 100`. -/
theorem lobattoIIIC4_dec3_fourierSymbol2_unstable_at_163_div_100 :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 3
      (-((163 / 100 : ℝ) : ℂ) * fourierSymbol2 θ) 2 j‖ := by
  simpa only [Nat.cast_ofNat] using
    dec3_g2_unstable 162 [162, 54, 9, 1] iiic4_m3_g2_Q 163 100 7 4 iiic4_m3_amp2 (by decide)

/-- Imaginary-axis squared modulus `1 + y^4 (y^2 - 3) / 36` for `lobattoIIIC4` DeC (`M = 3`). -/
theorem lobattoIIIC4_dec3_norm_sq_mul_I (y : ℝ) :
    ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 3 (Complex.I * (y : ℂ)) 2 j‖ ^ 2 =
      1 + y ^ 4 * (y ^ 2 - 3) / 36 := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIC4_three, complex_norm_sq_eq'']
  have hre : (1 + Complex.I * (y : ℂ) + (Complex.I * (y : ℂ)) ^ 2 / 2 +
      (Complex.I * (y : ℂ)) ^ 3 / 6).re = 1 - y ^ 2 / 2 := by
    simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
  have him : (1 + Complex.I * (y : ℂ) + (Complex.I * (y : ℂ)) ^ 2 / 2 +
      (Complex.I * (y : ℂ)) ^ 3 / 6).im = y - y ^ 3 / 6 := by
    simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
  rw [hre, him]; ring

/-- Exact imaginary-axis criterion `Y ≤ 3` (`Y = (λ Im(g_4))^2`) for `lobattoIIIC4` DeC (`M = 3`)
with `δ_x^4`. -/
theorem lobattoIIIC4_dec3_fourierSymbol4_stable_iff {lam : ℝ} (_ : 0 ≤ lam) :
    (∀ θ : ℝ, ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 3
      (-(lam : ℂ) * fourierSymbol4 θ) 2 j‖ ≤ 1) ↔
      ∀ θ : ℝ, (lam * (fourierSymbol4 θ).im) ^ 2 ≤ 3 := by
  refine forall_congr' fun θ ↦ ?_
  rw [complex_norm_le_one_iff_sq'', neg_mul_fourierSymbol4_eq', lobattoIIIC4_dec3_norm_sq_mul_I,
    one_add_mul_div_le_one_iff' ((-(lam * (fourierSymbol4 θ).im)) ^ 4) _ 36 (by positivity)
      (by norm_num) (fun h ↦ by
        have hy0 : (-(lam * (fourierSymbol4 θ).im)) ^ 2 = 0 := by nlinarith
        rw [hy0]; norm_num), neg_sq]
  exact sub_nonpos

/-- Stability of `lobattoIIIC4` DeC (`M = 3`) with `δ_x^4` for `0 ≤ λ ≤ 126 / 100`. -/
theorem lobattoIIIC4_dec3_fourierSymbol4_stable_of_le_126_div_100 {lam : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam ≤ 126 / 100) (θ : ℝ) :
    ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 3 (-(lam : ℂ) * fourierSymbol4 θ) 2 j‖ ≤ 1 :=
  (lobattoIIIC4_dec3_fourierSymbol4_stable_iff h0).mpr
    (fun θ ↦ by linarith [fourierSymbol4_im_sq_mul_le' h0 h1 θ]) θ

/-- Instability of `lobattoIIIC4` DeC (`M = 3`) with `δ_x^4` at `λ = 127 / 100`. -/
theorem lobattoIIIC4_dec3_fourierSymbol4_unstable_at_127_div_100 :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 3
      (-((127 / 100 : ℝ) : ℂ) * fourierSymbol4 θ) 2 j‖ := by
  refine ⟨Real.arccos (-1 / 4), ?_⟩
  rw [complex_one_lt_norm_iff_sq'', neg_mul_fourierSymbol4_eq', lobattoIIIC4_dec3_norm_sq_mul_I,
    show (-(127 / 100 * (fourierSymbol4 (Real.arccos (-1 / 4))).im)) ^ 4 =
      ((-(127 / 100 * (fourierSymbol4 (Real.arccos (-1 / 4))).im)) ^ 2) ^ 2 by ring,
    g4_arccos_neg_quarter_sq']
  norm_num

/-- Stability of `lobattoIIIA4` DeC (`M = 3`) with `δ_x^1` for `0 ≤ λ ≤ 1256 / 1000`. -/
theorem lobattoIIIA4_dec3_fourierSymbol1_stable_of_le_1256_div_1000 {lam : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1256 / 1000) (θ : ℝ) :
    ‖∑ j : Fin 3, decTransportMatrix lobattoIIIA4 3 (-(lam : ℂ) * fourierSymbol1 θ) 2 j‖ ≤ 1 := by
  rw [← lobattoIIIC4_eq_lobattoIIIA4_dec_amplification (by omega)]
  exact lobattoIIIC4_dec3_fourierSymbol1_stable_of_le_1256_div_1000 h0 h1 θ

/-- Instability of `lobattoIIIA4` DeC (`M = 3`) with `δ_x^1` at `λ = 126 / 100`. -/
theorem lobattoIIIA4_dec3_fourierSymbol1_unstable_at_126_div_100 :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 3, decTransportMatrix lobattoIIIA4 3
      (-((126 / 100 : ℝ) : ℂ) * fourierSymbol1 θ) 2 j‖ := by
  simpa only [← lobattoIIIC4_eq_lobattoIIIA4_dec_amplification (K := 3) (by omega)] using
    lobattoIIIC4_dec3_fourierSymbol1_unstable_at_126_div_100

/-- Stability of `lobattoIIIA4` DeC (`M = 3`) with `δ_x^2` for `0 ≤ λ ≤ 1625 / 1000`. -/
theorem lobattoIIIA4_dec3_fourierSymbol2_stable_of_le_1625_div_1000 {lam : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1625 / 1000) (θ : ℝ) :
    ‖∑ j : Fin 3, decTransportMatrix lobattoIIIA4 3 (-(lam : ℂ) * fourierSymbol2 θ) 2 j‖ ≤ 1 := by
  rw [← lobattoIIIC4_eq_lobattoIIIA4_dec_amplification (by omega)]
  exact lobattoIIIC4_dec3_fourierSymbol2_stable_of_le_1625_div_1000 h0 h1 θ

/-- Instability of `lobattoIIIA4` DeC (`M = 3`) with `δ_x^2` at `λ = 163 / 100`. -/
theorem lobattoIIIA4_dec3_fourierSymbol2_unstable_at_163_div_100 :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 3, decTransportMatrix lobattoIIIA4 3
      (-((163 / 100 : ℝ) : ℂ) * fourierSymbol2 θ) 2 j‖ := by
  simpa only [← lobattoIIIC4_eq_lobattoIIIA4_dec_amplification (K := 3) (by omega)] using
    lobattoIIIC4_dec3_fourierSymbol2_unstable_at_163_div_100

/-- Stability of `lobattoIIIA4` DeC (`M = 3`) with `δ_x^4` for `0 ≤ λ ≤ 126 / 100`. -/
theorem lobattoIIIA4_dec3_fourierSymbol4_stable_of_le_126_div_100 {lam : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam ≤ 126 / 100) (θ : ℝ) :
    ‖∑ j : Fin 3, decTransportMatrix lobattoIIIA4 3 (-(lam : ℂ) * fourierSymbol4 θ) 2 j‖ ≤ 1 := by
  rw [← lobattoIIIC4_eq_lobattoIIIA4_dec_amplification (by omega)]
  exact lobattoIIIC4_dec3_fourierSymbol4_stable_of_le_126_div_100 h0 h1 θ

/-- Instability of `lobattoIIIA4` DeC (`M = 3`) with `δ_x^4` at `λ = 127 / 100`. -/
theorem lobattoIIIA4_dec3_fourierSymbol4_unstable_at_127_div_100 :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 3, decTransportMatrix lobattoIIIA4 3
      (-((127 / 100 : ℝ) : ℂ) * fourierSymbol4 θ) 2 j‖ := by
  simpa only [← lobattoIIIC4_eq_lobattoIIIA4_dec_amplification (K := 3) (by omega)] using
    lobattoIIIC4_dec3_fourierSymbol4_unstable_at_127_div_100

/-! #### `lobattoIIIC4` (`M = 5, 6`) -/

/-- Stability of `lobattoIIIC4` DeC (`M = 5`) with `δ_x^1` for `0 ≤ λ ≤ 146 / 100`. -/
theorem lobattoIIIC4_dec5_fourierSymbol1_stable_of_le_146_div_100 {lam : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam ≤ 146 / 100) (θ : ℝ) :
    ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 5 (-(lam : ℂ) * fourierSymbol1 θ) 2 j‖ ≤ 1 :=
  dec3_g1_stable 96 [96, 96, 48, 16, 4, 1] iiic4_m5_g1_Q 146 100 9 (.leaf 16) 8 4 iiic4_m5_amp1
    (by decide) h0 h1 θ

/-- Instability of `lobattoIIIC4` DeC (`M = 5`) with `δ_x^1` at `λ = 147 / 100`. -/
theorem lobattoIIIC4_dec5_fourierSymbol1_unstable_at_147_div_100 :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 5
      (-((147 / 100 : ℝ) : ℂ) * fourierSymbol1 θ) 2 j‖ := by
  simpa only [Nat.cast_ofNat] using
    dec3_g1_unstable 96 [96, 96, 48, 16, 4, 1] iiic4_m5_g1_Q 147 100 2 1 iiic4_m5_amp1
      (by decide)

/-- Stability of `lobattoIIIC4` DeC (`M = 5`) with `δ_x^2` for `0 ≤ λ ≤ 1807 / 1000`. -/
theorem lobattoIIIC4_dec5_fourierSymbol2_stable_of_le_1807_div_1000 {lam : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1807 / 1000) (θ : ℝ) :
    ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 5 (-(lam : ℂ) * fourierSymbol2 θ) 2 j‖ ≤ 1 :=
  dec3_g2_stable 23328 [23328, 7776, 1296, 144, 12, 1] iiic4_m5_g2_Q 1807 1000 9 iiic4_m5_g2_tree
    8 12 iiic4_m5_amp2 (by decide) h0 h1 θ

/-- Instability of `lobattoIIIC4` DeC (`M = 5`) with `δ_x^2` at `λ = 181 / 100`. -/
theorem lobattoIIIC4_dec5_fourierSymbol2_unstable_at_181_div_100 :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 5
      (-((181 / 100 : ℝ) : ℂ) * fourierSymbol2 θ) 2 j‖ := by
  simpa only [Nat.cast_ofNat] using
    dec3_g2_unstable 23328 [23328, 7776, 1296, 144, 12, 1] iiic4_m5_g2_Q 181 100 6 5
      iiic4_m5_amp2 (by decide)

/-- Imaginary-axis squared modulus `1 + y^6 (y^2 - 8)^2 / 9216` for `lobattoIIIC4` DeC (`M = 5`).
-/
theorem lobattoIIIC4_dec5_norm_sq_mul_I (y : ℝ) :
    ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 5 (Complex.I * (y : ℂ)) 2 j‖ ^ 2 =
      1 + y ^ 6 * (y ^ 2 - 8) ^ 2 / 9216 := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIC4_five, complex_norm_sq_eq'']
  have hre : (1 + Complex.I * (y : ℂ) + (Complex.I * (y : ℂ)) ^ 2 / 2 +
      (Complex.I * (y : ℂ)) ^ 3 / 6 + (Complex.I * (y : ℂ)) ^ 4 / 24 +
      (Complex.I * (y : ℂ)) ^ 5 / 96).re = 1 - y ^ 2 / 2 + y ^ 4 / 24 := by
    simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
  have him : (1 + Complex.I * (y : ℂ) + (Complex.I * (y : ℂ)) ^ 2 / 2 +
      (Complex.I * (y : ℂ)) ^ 3 / 6 + (Complex.I * (y : ℂ)) ^ 4 / 24 +
      (Complex.I * (y : ℂ)) ^ 5 / 96).im = y - y ^ 3 / 6 + y ^ 5 / 96 := by
    simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
  rw [hre, him]; ring

/-- For every `λ ≠ 0`, `lobattoIIIC4` DeC (`M = 5`) with `δ_x^4` is unstable at either `θ = π / 2`
or `θ = π / 3`. -/
theorem lobattoIIIC4_dec5_fourierSymbol4_unstable_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 5
      (-(lam : ℂ) * fourierSymbol4 θ) 2 j‖ := by
  by_cases h8 : (lam * (fourierSymbol4 (Real.pi / 2)).im) ^ 2 = 8
  · refine ⟨Real.pi / 3, ?_⟩
    rw [complex_one_lt_norm_iff_sq'', neg_mul_fourierSymbol4_eq',
      lobattoIIIC4_dec5_norm_sq_mul_I]
    have hlam2 : lam ^ 2 = 9 / 2 := by
      have hsq : (fourierSymbol4 (Real.pi / 2)).im ^ 2 = 16 / 9 := by
        rw [fourierSymbol4_pi_div_two_im']; norm_num
      rw [mul_pow, hsq] at h8; linarith
    have hy2 : (-(lam * (fourierSymbol4 (Real.pi / 3)).im)) ^ 2 = 147 / 32 := by
      rw [neg_sq, mul_pow, fourierSymbol4_pi_div_three_im_sq, hlam2]; norm_num
    rw [show (-(lam * (fourierSymbol4 (Real.pi / 3)).im)) ^ 6 =
      ((-(lam * (fourierSymbol4 (Real.pi / 3)).im)) ^ 2) ^ 3 by ring, hy2]
    norm_num
  · refine ⟨Real.pi / 2, ?_⟩
    rw [complex_one_lt_norm_iff_sq'', neg_mul_fourierSymbol4_eq',
      lobattoIIIC4_dec5_norm_sq_mul_I]
    set y : ℝ := -(lam * (fourierSymbol4 (Real.pi / 2)).im)
    have hy_ne : y ≠ 0 := by
      rw [show y = -(lam * (fourierSymbol4 (Real.pi / 2)).im) from rfl,
        fourierSymbol4_pi_div_two_im']
      exact neg_ne_zero.mpr (mul_ne_zero hlam (by norm_num))
    have hy2_ne : y ^ 2 - 8 ≠ 0 := by
      dsimp [y]; rw [neg_sq]; exact sub_ne_zero.mpr h8
    have hpos : 0 < y ^ 6 * (y ^ 2 - 8) ^ 2 / 9216 :=
      div_pos (mul_pos (Even.pow_pos (by decide) hy_ne) (sq_pos_of_ne_zero hy2_ne)) (by norm_num)
    linarith

/-- Unconditional instability (`λ = 0` iff stable) for `lobattoIIIC4` DeC (`M = 5`) with
`δ_x^4`. -/
theorem lobattoIIIC4_dec5_fourierSymbol4_stable_iff {lam : ℝ} (_ : 0 ≤ lam) :
    (∀ θ : ℝ, ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 5
      (-(lam : ℂ) * fourierSymbol4 θ) 2 j‖ ≤ 1) ↔ lam = 0 :=
  ⟨fun h ↦ by
    by_contra hne
    obtain ⟨θ, hθ⟩ := lobattoIIIC4_dec5_fourierSymbol4_unstable_of_ne_zero hne
    exact (not_lt_of_ge (h θ)) hθ, by rintro rfl θ; simp [Fin.sum_univ_three]⟩

/-- Explicit instability witness at `λ = 4 / 100` (`θ = π / 2`) showing Table 1's `0.04` entry
for `lobattoIIIC4` (`M = 5`, `δ_x^4`) is a numerical-tolerance artifact. -/
theorem lobattoIIIC4_dec5_fourierSymbol4_unstable_at_4_div_100 :
    1 < ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 5
      (-((4 / 100 : ℝ) : ℂ) * fourierSymbol4 (Real.pi / 2)) 2 j‖ := by
  rw [complex_one_lt_norm_iff_sq'', neg_mul_fourierSymbol4_eq', lobattoIIIC4_dec5_norm_sq_mul_I,
    fourierSymbol4_pi_div_two_im']
  norm_num

/-- Stability of `lobattoIIIC4` DeC (`M = 6`) with `δ_x^1` for `0 ≤ λ ≤ 1335 / 1000`. -/
theorem lobattoIIIC4_dec6_fourierSymbol1_stable_of_le_1335_div_1000 {lam : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1335 / 1000) (θ : ℝ) :
    ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 6 (-(lam : ℂ) * fourierSymbol1 θ) 2 j‖ ≤ 1 :=
  dec3_g1_stable 1152 [1152, 1152, 576, 192, 48, 12, 5] iiic4_m6_g1_Q 1335 1000 11 (.leaf 16)
    10 5 iiic4_m6_amp1 (by decide) h0 h1 θ

/-- Instability of `lobattoIIIC4` DeC (`M = 6`) with `δ_x^1` at `λ = 134 / 100`. -/
theorem lobattoIIIC4_dec6_fourierSymbol1_unstable_at_134_div_100 :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 6
      (-((134 / 100 : ℝ) : ℂ) * fourierSymbol1 θ) 2 j‖ := by
  simpa only [Nat.cast_ofNat] using
    dec3_g1_unstable 1152 [1152, 1152, 576, 192, 48, 12, 5] iiic4_m6_g1_Q 134 100 2 1
      iiic4_m6_amp1 (by decide)

/-- Stability of `lobattoIIIC4` DeC (`M = 6`) with `δ_x^2` for `0 ≤ λ ≤ 1767 / 1000`. -/
theorem lobattoIIIC4_dec6_fourierSymbol2_stable_of_le_1767_div_1000 {lam : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1767 / 1000) (θ : ℝ) :
    ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 6 (-(lam : ℂ) * fourierSymbol2 θ) 2 j‖ ≤ 1 :=
  dec3_g2_stable 839808 [839808, 279936, 46656, 5184, 432, 36, 5] iiic4_m6_g2_Q 1767 1000 11
    iiic4_m6_g2_tree 10 16 iiic4_m6_amp2 (by decide) h0 h1 θ

/-- Instability of `lobattoIIIC4` DeC (`M = 6`) with `δ_x^2` at `λ = 177 / 100`. -/
theorem lobattoIIIC4_dec6_fourierSymbol2_unstable_at_177_div_100 :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 6
      (-((177 / 100 : ℝ) : ℂ) * fourierSymbol2 θ) 2 j‖ := by
  simpa only [Nat.cast_ofNat] using
    dec3_g2_unstable 839808 [839808, 279936, 46656, 5184, 432, 36, 5] iiic4_m6_g2_Q 177 100
      17 10 iiic4_m6_amp2 (by decide)

/-- Imaginary-axis squared modulus for `lobattoIIIC4` DeC (`M = 6`). -/
theorem lobattoIIIC4_dec6_norm_sq_mul_I (y : ℝ) :
    ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 6 (Complex.I * (y : ℂ)) 2 j‖ ^ 2 =
      1 + y ^ 6 * (25 * y ^ 6 - 336 * y ^ 4 + 3456 * y ^ 2 - 2304) / 1327104 := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIC4_six, complex_norm_sq_eq'']
  have hre : (1 + Complex.I * (y : ℂ) + (Complex.I * (y : ℂ)) ^ 2 / 2 +
      (Complex.I * (y : ℂ)) ^ 3 / 6 + (Complex.I * (y : ℂ)) ^ 4 / 24 +
      (Complex.I * (y : ℂ)) ^ 5 / 96 + 5 * (Complex.I * (y : ℂ)) ^ 6 / 1152).re =
      1 - y ^ 2 / 2 + y ^ 4 / 24 - 5 * y ^ 6 / 1152 := by
    simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
  have him : (1 + Complex.I * (y : ℂ) + (Complex.I * (y : ℂ)) ^ 2 / 2 +
      (Complex.I * (y : ℂ)) ^ 3 / 6 + (Complex.I * (y : ℂ)) ^ 4 / 24 +
      (Complex.I * (y : ℂ)) ^ 5 / 96 + 5 * (Complex.I * (y : ℂ)) ^ 6 / 1152).im =
      y - y ^ 3 / 6 + y ^ 5 / 96 := by
    simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
  rw [hre, him]; ring

/-- Exact imaginary-axis criterion `25 Y^3 - 336 Y^2 + 3456 Y - 2304 ≤ 0` (`Y = (λ Im(g_4))^2`)
for `lobattoIIIC4` DeC (`M = 6`) with `δ_x^4`. -/
theorem lobattoIIIC4_dec6_fourierSymbol4_stable_iff {lam : ℝ} (_ : 0 ≤ lam) :
    (∀ θ : ℝ, ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 6
      (-(lam : ℂ) * fourierSymbol4 θ) 2 j‖ ≤ 1) ↔
      ∀ θ : ℝ,
        let Y := (lam * (fourierSymbol4 θ).im) ^ 2
        25 * Y ^ 3 - 336 * Y ^ 2 + 3456 * Y - 2304 ≤ 0 := by
  refine forall_congr' fun θ ↦ ?_
  rw [complex_norm_le_one_iff_sq'', neg_mul_fourierSymbol4_eq', lobattoIIIC4_dec6_norm_sq_mul_I,
    one_add_mul_div_le_one_iff' ((-(lam * (fourierSymbol4 θ).im)) ^ 6) _ 1327104 (by positivity)
      (by norm_num) (fun h ↦ by
        have hzp : lam * (fourierSymbol4 θ).im = 0 :=
          neg_eq_zero.mp (by_contra fun h0 ↦ (pow_ne_zero 6 h0) h)
        simp only [hzp]; norm_num)]
  have hY : (-(lam * (fourierSymbol4 θ).im)) ^ 2 = (lam * (fourierSymbol4 θ).im) ^ 2 := neg_sq _
  rw [show (-(lam * (fourierSymbol4 θ).im)) ^ 6 =
      ((-(lam * (fourierSymbol4 θ).im)) ^ 2) ^ 3 by ring,
    show (-(lam * (fourierSymbol4 θ).im)) ^ 4 =
      ((-(lam * (fourierSymbol4 θ).im)) ^ 2) ^ 2 by ring, hY]

/-- Stability of `lobattoIIIC4` DeC (`M = 6`) with `δ_x^4` for `0 ≤ λ ≤ 615 / 1000`. -/
theorem lobattoIIIC4_dec6_fourierSymbol4_stable_of_le_615_div_1000 {lam : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam ≤ 615 / 1000) (θ : ℝ) :
    ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 6 (-(lam : ℂ) * fourierSymbol4 θ) 2 j‖ ≤ 1 := by
  refine (lobattoIIIC4_dec6_fourierSymbol4_stable_iff h0).mpr (fun θ ↦ ?_) θ
  set Y : ℝ := (lam * (fourierSymbol4 θ).im) ^ 2
  have hY_le : Y ≤ 713 / 1000 := by linarith [fourierSymbol4_im_sq_mul_le' h0 h1 θ]
  have hid : 25 * Y ^ 3 - 336 * Y ^ 2 + 3456 * Y - 2304 =
      (Y - 713 / 1000) * (25 * (Y - 12727 / 2000) ^ 2 + 354686067 / 160000) -
        64892263 / 40000000 := by ring
  have hq : 0 ≤ 25 * (Y - 12727 / 2000) ^ 2 + 354686067 / 160000 := by positivity
  have hprod : (Y - 713 / 1000) *
      (25 * (Y - 12727 / 2000) ^ 2 + 354686067 / 160000) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hq
  dsimp only; linarith

/-- Instability of `lobattoIIIC4` DeC (`M = 6`) with `δ_x^4` at `λ = 62 / 100`. -/
theorem lobattoIIIC4_dec6_fourierSymbol4_unstable_at_62_div_100 :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 6
      (-((62 / 100 : ℝ) : ℂ) * fourierSymbol4 θ) 2 j‖ := by
  refine ⟨Real.arccos (-1 / 4), ?_⟩
  rw [complex_one_lt_norm_iff_sq'', neg_mul_fourierSymbol4_eq', lobattoIIIC4_dec6_norm_sq_mul_I,
    show (-(62 / 100 * (fourierSymbol4 (Real.arccos (-1 / 4))).im)) ^ 6 =
      ((-(62 / 100 * (fourierSymbol4 (Real.arccos (-1 / 4))).im)) ^ 2) ^ 3 by ring,
    show (-(62 / 100 * (fourierSymbol4 (Real.arccos (-1 / 4))).im)) ^ 4 =
      ((-(62 / 100 * (fourierSymbol4 (Real.arccos (-1 / 4))).im)) ^ 2) ^ 2 by ring,
    g4_arccos_neg_quarter_sq']
  norm_num

/-! #### `lobattoIIIA4` (`M = 5, 6`) and Stability Comparison -/

/-- Stability of `lobattoIIIA4` DeC (`M = 5`) with `δ_x^1` for `0 ≤ λ ≤ 177 / 100`. -/
theorem lobattoIIIA4_dec5_fourierSymbol1_stable_of_le_177_div_100 {lam : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam ≤ 177 / 100) (θ : ℝ) :
    ‖∑ j : Fin 3, decTransportMatrix lobattoIIIA4 5 (-(lam : ℂ) * fourierSymbol1 θ) 2 j‖ ≤ 1 :=
  dec3_g1_stable 144 [144, 144, 72, 24, 6, 1] iiia4_m5_g1_Q 177 100 9 (.leaf 16) 8 4 iiia4_m5_amp1
    (by decide) h0 h1 θ

/-- Instability of `lobattoIIIA4` DeC (`M = 5`) with `δ_x^1` at `λ = 178 / 100`. -/
theorem lobattoIIIA4_dec5_fourierSymbol1_unstable_at_178_div_100 :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 3, decTransportMatrix lobattoIIIA4 5
      (-((178 / 100 : ℝ) : ℂ) * fourierSymbol1 θ) 2 j‖ := by
  simpa only [Nat.cast_ofNat] using
    dec3_g1_unstable 144 [144, 144, 72, 24, 6, 1] iiia4_m5_g1_Q 178 100 2 1 iiia4_m5_amp1
      (by decide)

/-- Stability of `lobattoIIIA4` DeC (`M = 5`) with `δ_x^2` for `0 ≤ λ ≤ 206 / 100`. -/
theorem lobattoIIIA4_dec5_fourierSymbol2_stable_of_le_206_div_100 {lam : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam ≤ 206 / 100) (θ : ℝ) :
    ‖∑ j : Fin 3, decTransportMatrix lobattoIIIA4 5 (-(lam : ℂ) * fourierSymbol2 θ) 2 j‖ ≤ 1 :=
  dec3_g2_stable 34992 [34992, 11664, 1944, 216, 18, 1] iiia4_m5_g2_Q 206 100 9 iiia4_m5_g2_tree
    8 12 iiia4_m5_amp2 (by decide) h0 h1 θ

/-- Instability of `lobattoIIIA4` DeC (`M = 5`) with `δ_x^2` at `λ = 207 / 100`. -/
theorem lobattoIIIA4_dec5_fourierSymbol2_unstable_at_207_div_100 :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 3, decTransportMatrix lobattoIIIA4 5
      (-((207 / 100 : ℝ) : ℂ) * fourierSymbol2 θ) 2 j‖ := by
  simpa only [Nat.cast_ofNat] using
    dec3_g2_unstable 34992 [34992, 11664, 1944, 216, 18, 1] iiia4_m5_g2_Q 207 100 4 3
      iiia4_m5_amp2 (by decide)

/-- Imaginary-axis squared modulus `1 + y^8 (y^2 - 12) / 20736` for `lobattoIIIA4` DeC
(`M = 5, 6`). -/
theorem lobattoIIIA4_dec5_norm_sq_mul_I (y : ℝ) :
    ‖∑ j : Fin 3, decTransportMatrix lobattoIIIA4 5 (Complex.I * (y : ℂ)) 2 j‖ ^ 2 =
      1 + y ^ 8 * (y ^ 2 - 12) / 20736 := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIA4_five, complex_norm_sq_eq'']
  have hre : (1 + Complex.I * (y : ℂ) + (Complex.I * (y : ℂ)) ^ 2 / 2 +
      (Complex.I * (y : ℂ)) ^ 3 / 6 + (Complex.I * (y : ℂ)) ^ 4 / 24 +
      (Complex.I * (y : ℂ)) ^ 5 / 144).re = 1 - y ^ 2 / 2 + y ^ 4 / 24 := by
    simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
  have him : (1 + Complex.I * (y : ℂ) + (Complex.I * (y : ℂ)) ^ 2 / 2 +
      (Complex.I * (y : ℂ)) ^ 3 / 6 + (Complex.I * (y : ℂ)) ^ 4 / 24 +
      (Complex.I * (y : ℂ)) ^ 5 / 144).im = y - y ^ 3 / 6 + y ^ 5 / 144 := by
    simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
  rw [hre, him]; ring

/-- Exact imaginary-axis criterion `Y ≤ 12` (`Y = (λ Im(g_4))^2`) for `lobattoIIIA4` DeC (`M = 5`)
with `δ_x^4`. -/
theorem lobattoIIIA4_dec5_fourierSymbol4_stable_iff {lam : ℝ} (_ : 0 ≤ lam) :
    (∀ θ : ℝ, ‖∑ j : Fin 3, decTransportMatrix lobattoIIIA4 5
      (-(lam : ℂ) * fourierSymbol4 θ) 2 j‖ ≤ 1) ↔
      ∀ θ : ℝ, (lam * (fourierSymbol4 θ).im) ^ 2 ≤ 12 := by
  refine forall_congr' fun θ ↦ ?_
  rw [complex_norm_le_one_iff_sq'', neg_mul_fourierSymbol4_eq', lobattoIIIA4_dec5_norm_sq_mul_I,
    one_add_mul_div_le_one_iff' ((-(lam * (fourierSymbol4 θ).im)) ^ 8) _ 20736 (by positivity)
      (by norm_num) (fun h ↦ by
        have hzp : lam * (fourierSymbol4 θ).im = 0 :=
          neg_eq_zero.mp (by_contra fun h0 ↦ (pow_ne_zero 8 h0) h)
        simp only [hzp]; norm_num), neg_sq]
  exact sub_nonpos

/-- Stability of `lobattoIIIA4` DeC (`M = 5`) with `δ_x^4` for `0 ≤ λ ≤ 252 / 100`. -/
theorem lobattoIIIA4_dec5_fourierSymbol4_stable_of_le_252_div_100 {lam : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam ≤ 252 / 100) (θ : ℝ) :
    ‖∑ j : Fin 3, decTransportMatrix lobattoIIIA4 5 (-(lam : ℂ) * fourierSymbol4 θ) 2 j‖ ≤ 1 :=
  (lobattoIIIA4_dec5_fourierSymbol4_stable_iff h0).mpr
    (fun θ ↦ by linarith [fourierSymbol4_im_sq_mul_le' h0 h1 θ]) θ

/-- Instability of `lobattoIIIA4` DeC (`M = 5`) with `δ_x^4` at `λ = 253 / 100`. -/
theorem lobattoIIIA4_dec5_fourierSymbol4_unstable_at_253_div_100 :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 3, decTransportMatrix lobattoIIIA4 5
      (-((253 / 100 : ℝ) : ℂ) * fourierSymbol4 θ) 2 j‖ := by
  refine ⟨Real.arccos (-1 / 4), ?_⟩
  rw [complex_one_lt_norm_iff_sq'', neg_mul_fourierSymbol4_eq', lobattoIIIA4_dec5_norm_sq_mul_I,
    show (-(253 / 100 * (fourierSymbol4 (Real.arccos (-1 / 4))).im)) ^ 8 =
      ((-(253 / 100 * (fourierSymbol4 (Real.arccos (-1 / 4))).im)) ^ 2) ^ 4 by ring,
    g4_arccos_neg_quarter_sq']
  norm_num

/-- Stability of `lobattoIIIA4` DeC (`M = 6`) with `δ_x^1` for `0 ≤ λ ≤ 177 / 100`. -/
theorem lobattoIIIA4_dec6_fourierSymbol1_stable_of_le_177_div_100 {lam : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam ≤ 177 / 100) (θ : ℝ) :
    ‖∑ j : Fin 3, decTransportMatrix lobattoIIIA4 6 (-(lam : ℂ) * fourierSymbol1 θ) 2 j‖ ≤ 1 := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIA4_six_eq_five]
  exact lobattoIIIA4_dec5_fourierSymbol1_stable_of_le_177_div_100 h0 h1 θ

/-- Instability of `lobattoIIIA4` DeC (`M = 6`) with `δ_x^1` at `λ = 178 / 100`. -/
theorem lobattoIIIA4_dec6_fourierSymbol1_unstable_at_178_div_100 :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 3, decTransportMatrix lobattoIIIA4 6
      (-((178 / 100 : ℝ) : ℂ) * fourierSymbol1 θ) 2 j‖ := by
  simpa only [sum_lastRow_decTransportMatrix_lobattoIIIA4_six_eq_five] using
    lobattoIIIA4_dec5_fourierSymbol1_unstable_at_178_div_100

/-- Stability of `lobattoIIIA4` DeC (`M = 6`) with `δ_x^2` for `0 ≤ λ ≤ 206 / 100`. -/
theorem lobattoIIIA4_dec6_fourierSymbol2_stable_of_le_206_div_100 {lam : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam ≤ 206 / 100) (θ : ℝ) :
    ‖∑ j : Fin 3, decTransportMatrix lobattoIIIA4 6 (-(lam : ℂ) * fourierSymbol2 θ) 2 j‖ ≤ 1 := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIA4_six_eq_five]
  exact lobattoIIIA4_dec5_fourierSymbol2_stable_of_le_206_div_100 h0 h1 θ

/-- Instability of `lobattoIIIA4` DeC (`M = 6`) with `δ_x^2` at `λ = 207 / 100`. -/
theorem lobattoIIIA4_dec6_fourierSymbol2_unstable_at_207_div_100 :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 3, decTransportMatrix lobattoIIIA4 6
      (-((207 / 100 : ℝ) : ℂ) * fourierSymbol2 θ) 2 j‖ := by
  simpa only [sum_lastRow_decTransportMatrix_lobattoIIIA4_six_eq_five] using
    lobattoIIIA4_dec5_fourierSymbol2_unstable_at_207_div_100

/-- Exact imaginary-axis criterion `Y ≤ 12` for `lobattoIIIA4` DeC (`M = 6`) with `δ_x^4`. -/
theorem lobattoIIIA4_dec6_fourierSymbol4_stable_iff {lam : ℝ} (h0 : 0 ≤ lam) :
    (∀ θ : ℝ, ‖∑ j : Fin 3, decTransportMatrix lobattoIIIA4 6
      (-(lam : ℂ) * fourierSymbol4 θ) 2 j‖ ≤ 1) ↔
      ∀ θ : ℝ, (lam * (fourierSymbol4 θ).im) ^ 2 ≤ 12 := by
  simpa only [sum_lastRow_decTransportMatrix_lobattoIIIA4_six_eq_five] using
    lobattoIIIA4_dec5_fourierSymbol4_stable_iff h0

/-- Stability of `lobattoIIIA4` DeC (`M = 6`) with `δ_x^4` for `0 ≤ λ ≤ 252 / 100`. -/
theorem lobattoIIIA4_dec6_fourierSymbol4_stable_of_le_252_div_100 {lam : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam ≤ 252 / 100) (θ : ℝ) :
    ‖∑ j : Fin 3, decTransportMatrix lobattoIIIA4 6 (-(lam : ℂ) * fourierSymbol4 θ) 2 j‖ ≤ 1 := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIA4_six_eq_five]
  exact lobattoIIIA4_dec5_fourierSymbol4_stable_of_le_252_div_100 h0 h1 θ

/-- Instability of `lobattoIIIA4` DeC (`M = 6`) with `δ_x^4` at `λ = 253 / 100`. -/
theorem lobattoIIIA4_dec6_fourierSymbol4_unstable_at_253_div_100 :
    ∃ θ : ℝ, 1 < ‖∑ j : Fin 3, decTransportMatrix lobattoIIIA4 6
      (-((253 / 100 : ℝ) : ℂ) * fourierSymbol4 θ) 2 j‖ := by
  simpa only [sum_lastRow_decTransportMatrix_lobattoIIIA4_six_eq_five] using
    lobattoIIIA4_dec5_fourierSymbol4_unstable_at_253_div_100

/-- **Tables 1–2 stability comparison beyond the Micalizzi–Torlo threshold (`M = 5, 6`)**:
unlike `K ≤ 4` (where `lobattoIIIC4` and `lobattoIIIA4` share identical amplification factors),
at `M = 5` and `M = 6`, `lobattoIIIA4` remains stable across all wavenumbers while `lobattoIIIC4` is
unstable for `δ_x^1` (`λ = 147 / 100`), `δ_x^2` (`λ = 181 / 100`), and `δ_x^4` (`λ = 2`). -/
theorem lobattoIIIC4_vs_lobattoIIIA4_dec_five_six :
    ((∀ θ : ℝ, ‖∑ j : Fin 3, decTransportMatrix lobattoIIIA4 5
        (-((147 / 100 : ℝ) : ℂ) * fourierSymbol1 θ) 2 j‖ ≤ 1) ∧
      (∃ θ : ℝ, 1 < ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 5
        (-((147 / 100 : ℝ) : ℂ) * fourierSymbol1 θ) 2 j‖) ∧
      (∀ θ : ℝ, ‖∑ j : Fin 3, decTransportMatrix lobattoIIIA4 6
        (-((147 / 100 : ℝ) : ℂ) * fourierSymbol1 θ) 2 j‖ ≤ 1)) ∧
    ((∀ θ : ℝ, ‖∑ j : Fin 3, decTransportMatrix lobattoIIIA4 5
        (-((181 / 100 : ℝ) : ℂ) * fourierSymbol2 θ) 2 j‖ ≤ 1) ∧
      (∃ θ : ℝ, 1 < ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 5
        (-((181 / 100 : ℝ) : ℂ) * fourierSymbol2 θ) 2 j‖) ∧
      (∀ θ : ℝ, ‖∑ j : Fin 3, decTransportMatrix lobattoIIIA4 6
        (-((181 / 100 : ℝ) : ℂ) * fourierSymbol2 θ) 2 j‖ ≤ 1)) ∧
    ((∀ θ : ℝ, ‖∑ j : Fin 3, decTransportMatrix lobattoIIIA4 5
        (-(2 : ℂ) * fourierSymbol4 θ) 2 j‖ ≤ 1) ∧
      (∃ θ : ℝ, 1 < ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 5
        (-(2 : ℂ) * fourierSymbol4 θ) 2 j‖) ∧
      (∀ θ : ℝ, ‖∑ j : Fin 3, decTransportMatrix lobattoIIIA4 6
        (-(2 : ℂ) * fourierSymbol4 θ) 2 j‖ ≤ 1) ∧
      (∃ θ : ℝ, 1 < ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 6
        (-(2 : ℂ) * fourierSymbol4 θ) 2 j‖)) := by
  refine ⟨⟨fun θ ↦ lobattoIIIA4_dec5_fourierSymbol1_stable_of_le_177_div_100
      (by norm_num) (by norm_num) θ,
      lobattoIIIC4_dec5_fourierSymbol1_unstable_at_147_div_100,
      fun θ ↦ lobattoIIIA4_dec6_fourierSymbol1_stable_of_le_177_div_100
      (by norm_num) (by norm_num) θ⟩,
    ⟨fun θ ↦ lobattoIIIA4_dec5_fourierSymbol2_stable_of_le_206_div_100
      (by norm_num) (by norm_num) θ,
      lobattoIIIC4_dec5_fourierSymbol2_unstable_at_181_div_100,
      fun θ ↦ lobattoIIIA4_dec6_fourierSymbol2_stable_of_le_206_div_100
      (by norm_num) (by norm_num) θ⟩,
    ⟨fun θ ↦ by
        simpa only [Complex.ofReal_ofNat] using
          lobattoIIIA4_dec5_fourierSymbol4_stable_of_le_252_div_100
            (lam := 2) (by norm_num) (by norm_num) θ,
      ⟨Real.pi / 2, by
        rw [complex_one_lt_norm_iff_sq'',
          show -(2 : ℂ) * fourierSymbol4 (Real.pi / 2) =
            Complex.I * ((-(2 * (fourierSymbol4 (Real.pi / 2)).im) : ℝ) : ℂ) by
              simpa using neg_mul_fourierSymbol4_eq' 2 (Real.pi / 2),
          lobattoIIIC4_dec5_norm_sq_mul_I, fourierSymbol4_pi_div_two_im']
        norm_num⟩,
      fun θ ↦ by
        simpa only [Complex.ofReal_ofNat] using
          lobattoIIIA4_dec6_fourierSymbol4_stable_of_le_252_div_100
            (lam := 2) (by norm_num) (by norm_num) θ,
      ⟨Real.pi / 2, by
        rw [complex_one_lt_norm_iff_sq'',
          show -(2 : ℂ) * fourierSymbol4 (Real.pi / 2) =
            Complex.I * ((-(2 * (fourierSymbol4 (Real.pi / 2)).im) : ℝ) : ℂ) by
              simpa using neg_mul_fourierSymbol4_eq' 2 (Real.pi / 2),
          lobattoIIIC4_dec6_norm_sq_mul_I, fourierSymbol4_pi_div_two_im']
        norm_num⟩⟩⟩

end OrderFourTables

end Papers.arxiv_2310_08356
