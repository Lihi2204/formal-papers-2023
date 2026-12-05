module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mihai Halic, "A study of the One-Dimensional Heat-Conduction Equation with Radiation",
arXiv:2311.04065, https://arxiv.org/abs/2311.04065. Original paper copyright (c) 2023 Mihai Halic,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2311_04065.DeformedODE
public import Papers.arxiv_2311_04065.ExactSolutions
public import Papers.arxiv_2311_04065.Residue
public import Papers.arxiv_2311_04065.EnvelopesMajorantIterates
public import Papers.arxiv_2311_04065.EnvelopesMajorantBounds
public import Papers.arxiv_2311_04065.EnvelopesMajorantParams
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partial Boundary-Layer Majorant Right-Endpoint Slope Bound

Proves `partialPlus_slope_at_sqrt_le_half`, establishing the boundary-layer entry slope comparison
`deformedSlope (B / qTwoPlus B t) (cTwoPlus B t) (epsPlus B t) (√(t⁻¹)) ≤`
`B * √(heatPoly (√(t⁻¹)) + heatDelta B t⁻¹)` across all `1 ≤ B` and `t ∈ (0, 1 / 2)`, supporting
Proposition 5.3.

## Source correspondence

* `heat-arxiv.tex`, Section 5.2.

## Formalization Notes

None in this slope estimate (see `README.md#formalization-notes` for the `1 ≤ B` requirement
in Section 5.2).
-/

public section

namespace Papers.arxiv_2311_04065

open Set

private lemma diff_rad0_le_sqrt {w : ℝ} (hw0 : 0 ≤ w) (hw_hi : w ≤ 3 / 5) :
    1 - (5 / 2) * w ^ 4 + (7 / 4) * w ^ 5 ≤ Real.sqrt (1 - 5 * w ^ 4 + 4 * w ^ 5) := by
  have hw4 : w ^ 4 ≤ (3 / 5) ^ 4 := pow_le_pow_left₀ hw0 hw_hi 4
  have hnn : 0 ≤ 1 - (5 / 2) * w ^ 4 + (7 / 4) * w ^ 5 := by
    nlinarith only [hw4, show (0 : ℝ) ≤ w ^ 5 by positivity]
  rw [← Real.sqrt_sq hnn]
  refine Real.sqrt_le_sqrt ?_
  rcases eq_or_lt_of_le hw0 with rfl | hw_pos
  · norm_num
  · set P := ((1 - 5 * w ^ 4 + 4 * w ^ 5) -
        (1 - (5 / 2) * w ^ 4 + (7 / 4) * w ^ 5) ^ 2) / w ^ 5
    have ha : 0 ≤ w := hw_pos.le
    have hv : 0 ≤ 3 / 5 - w := sub_nonneg.mpr hw_hi
    have hid : (3 / 5 : ℝ) ^ 5 * P =
        (1 / 2) * ((3 / 5) - w) ^ 5 + (5 / 2) * w * ((3 / 5) - w) ^ 4
          + 5 * w ^ 2 * ((3 / 5) - w) ^ 3 + (73 / 20) * w ^ 3 * ((3 / 5) - w) ^ 2
          + (467 / 500) * w ^ 4 * ((3 / 5) - w) + (2293 / 50000) * w ^ 5 := by
      dsimp [P]; field_simp [hw_pos.ne']; ring
    have hcert : (0 : ℝ) ≤ (3 / 5 : ℝ) ^ 5 * P := by rw [hid]; positivity
    have hP : 0 ≤ P :=
      (mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < (3 / 5) ^ 5)).mp hcert
    have heq : w ^ 5 * P =
        (1 - 5 * w ^ 4 + 4 * w ^ 5) - (1 - (5 / 2) * w ^ 4 + (7 / 4) * w ^ 5) ^ 2 := by
      dsimp [P]; field_simp [hw_pos.ne']
    have hdiff := mul_nonneg (pow_nonneg hw_pos.le 5) hP
    rw [heq] at hdiff
    linarith only [hdiff]

private lemma rad_Lw_le_sqrt {w : ℝ} (hw_lo : 13 / 22 ≤ w) (hw_hi : w ≤ 5 / 7) :
    (3 / 500) * (110 + 261 * w - 364 * w ^ 2) ≤ Real.sqrt (1 - 5 * w ^ 4 + 4 * w ^ 5) := by
  have hw2_hi : w ^ 2 ≤ (5 / 7) ^ 2 := by nlinarith only [hw_lo, hw_hi]
  have hnn : 0 ≤ (3 / 500) * (110 + 261 * w - 364 * w ^ 2) := by
    nlinarith only [hw_lo, hw2_hi]
  rw [← Real.sqrt_sq hnn]
  refine Real.sqrt_le_sqrt ?_
  have ha : 0 ≤ w - 13 / 22 := sub_nonneg.mpr hw_lo
  have hv : 0 ≤ 5 / 7 - w := sub_nonneg.mpr hw_hi
  have hid : (5 / 7 - 13 / 22 : ℝ) ^ 5 *
      ((1 - 5 * w ^ 4 + 4 * w ^ 5) - ((3 / 500) * (110 + 261 * w - 364 * w ^ 2)) ^ 2) =
      (10440369 / 6442040000) * ((5 / 7) - w) ^ 5
        + (1573047 / 266200000) * (w - (13 / 22)) * ((5 / 7) - w) ^ 4
        + (823561331 / 65219000000) * (w - (13 / 22)) ^ 2 * ((5 / 7) - w) ^ 3
        + (595250417 / 41503000000) * (w - (13 / 22)) ^ 3 * ((5 / 7) - w) ^ 2
        + (899317 / 132055000) * (w - (13 / 22)) ^ 4 * ((5 / 7) - w)
        + (6193 / 6722800) * (w - (13 / 22)) ^ 5 := by ring
  have hcert : (0 : ℝ) ≤ (5 / 7 - 13 / 22 : ℝ) ^ 5 *
      ((1 - 5 * w ^ 4 + 4 * w ^ 5) - ((3 / 500) * (110 + 261 * w - 364 * w ^ 2)) ^ 2) := by
    rw [hid]; positivity
  have hsub :=
    (mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < (5 / 7 - 13 / 22) ^ 5)).mp hcert
  linarith only [hsub]

private lemma rad_4q_le_sqrt {w : ℝ} (hw_lo : 16 / 25 ≤ w) (hw_hi : w ≤ 5 / 7) :
    619 / 1000 + (2113 / 1250) * w - (911 / 400) * w ^ 2 ≤
      Real.sqrt (1 - 5 * w ^ 4 + 4 * w ^ 5) := by
  have hw2_hi : w ^ 2 ≤ (5 / 7) ^ 2 := by nlinarith only [hw_lo, hw_hi]
  have hnn : 0 ≤ 619 / 1000 + (2113 / 1250) * w - (911 / 400) * w ^ 2 := by
    nlinarith only [hw_lo, hw2_hi]
  rw [← Real.sqrt_sq hnn]
  refine Real.sqrt_le_sqrt ?_
  have ha : 0 ≤ w - 16 / 25 := sub_nonneg.mpr hw_lo
  have hv : 0 ≤ 5 / 7 - w := sub_nonneg.mpr hw_hi
  have hid : (5 / 7 - 16 / 25 : ℝ) ^ 5 *
      ((1 - 5 * w ^ 4 + 4 * w ^ 5) -
        (619 / 1000 + (2113 / 1250) * w - (911 / 400) * w ^ 2) ^ 2) =
      (12878399 / 15625000000) * ((5 / 7) - w) ^ 5
        + (400664741 / 109375000000) * (w - (16 / 25)) * ((5 / 7) - w) ^ 4
        + (1147114547 / 153125000000) * (w - (16 / 25)) ^ 2 * ((5 / 7) - w) ^ 3
        + (42441566243 / 5359375000000) * (w - (16 / 25)) ^ 3 * ((5 / 7) - w) ^ 2
        + (954526519 / 240100000000) * (w - (16 / 25)) ^ 4 * ((5 / 7) - w)
        + (1930297 / 2689120000) * (w - (16 / 25)) ^ 5 := by ring
  have hcert : (0 : ℝ) ≤ (5 / 7 - 16 / 25 : ℝ) ^ 5 *
      ((1 - 5 * w ^ 4 + 4 * w ^ 5) -
        (619 / 1000 + (2113 / 1250) * w - (911 / 400) * w ^ 2) ^ 2) := by
    rw [hid]; positivity
  have hsub :=
    (mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < (5 / 7 - 16 / 25) ^ 5)).mp hcert
  linarith only [hsub]

private lemma slope_cert_0_14 {w : ℝ} (hw0 : 0 < w) (hw_hi : w ≤ 1 / 2) :
    2 - (7 / 4) * w ^ 3 ≤
      (2 - (4 / 5) * w ^ 6 + (9 / 10) * w ^ 8) * (1 - (5 / 2) * w ^ 4 + (7 / 4) * w ^ 5) := by
  set P := ((2 - (4 / 5) * w ^ 6 + (9 / 10) * w ^ 8) * (1 - (5 / 2) * w ^ 4 + (7 / 4) * w ^ 5) -
      (2 - (7 / 4) * w ^ 3)) / w ^ 3
  have ha : 0 ≤ w := hw0.le
  have hv : 0 ≤ 1 / 2 - w := sub_nonneg.mpr hw_hi
  have hid : (1 / 2 : ℝ) ^ 10 * P =
      (7 / 4) * ((1 / 2) - w) ^ 10
        + 15 * w * ((1 / 2) - w) ^ 9
        + (457 / 8) * w ^ 2 * ((1 / 2) - w) ^ 8
        + (1269 / 10) * w ^ 3 * ((1 / 2) - w) ^ 7
        + (1813 / 10) * w ^ 4 * ((1 / 2) - w) ^ 6
        + (55337 / 320) * w ^ 5 * ((1 / 2) - w) ^ 5
        + (7065 / 64) * w ^ 6 * ((1 / 2) - w) ^ 4
        + (2931 / 64) * w ^ 7 * ((1 / 2) - w) ^ 3
        + (2937 / 256) * w ^ 8 * ((1 / 2) - w) ^ 2
        + (3015 / 2048) * w ^ 9 * ((1 / 2) - w)
        + (495 / 8192) * w ^ 10 := by
    dsimp [P]; field_simp [hw0.ne']; ring
  have hcert : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ 10 * P := by rw [hid]; positivity
  have hP : 0 ≤ P := (mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < (1 / 2) ^ 10)).mp hcert
  have heq : w ^ 3 * P =
      (2 - (4 / 5) * w ^ 6 + (9 / 10) * w ^ 8) * (1 - (5 / 2) * w ^ 4 + (7 / 4) * w ^ 5) -
        (2 - (7 / 4) * w ^ 3) := by
    dsimp [P]; field_simp [hw0.ne']
  have hdiff := mul_nonneg (pow_nonneg hw0.le 3) hP
  rw [heq] at hdiff
  linarith only [hdiff]

private lemma slope_cert_14_35 {u : ℝ} (hu_lo : 7 / 10 ≤ u) (hu_hi : u ≤ 77 / 100) :
    2 - (73 / 100) * u ^ 15 - (7 / 4) * u ^ 6 ≤
      (2 - (4 / 5) * u ^ 12 + (8 / 5) * u ^ 16) * (1 - (5 / 2) * u ^ 8 + (7 / 4) * u ^ 10) := by
  have ha : 0 ≤ u - 7 / 10 := sub_nonneg.mpr hu_lo
  have hv : 0 ≤ 77 / 100 - u := sub_nonneg.mpr hu_hi
  have hid : (77 / 100 - 7 / 10 : ℝ) ^ 26 *
      ((2 - (4 / 5) * u ^ 12 + (8 / 5) * u ^ 16) * (1 - (5 / 2) * u ^ 8 + (7 / 4) * u ^ 10) -
        (2 - (73 / 100) * u ^ 15 - (7 / 4) * u ^ 6)) =
      (3691747771419260789023543 / 250000000000000000000000000) * ((77 / 100) - u) ^ 26
        + (471247230325146002143197649 / 1250000000000000000000000000)
            * (u - (7 / 10)) * ((77 / 100) - u) ^ 25
        + (4623556406708469728763127499 / 1000000000000000000000000000)
            * (u - (7 / 10)) ^ 2 * ((77 / 100) - u) ^ 24
        + (45327828397683209688830459709 / 1250000000000000000000000000)
            * (u - (7 / 10)) ^ 3 * ((77 / 100) - u) ^ 23
        + (10213003640933250489953956402417 / 50000000000000000000000000000)
            * (u - (7 / 10)) ^ 4 * ((77 / 100) - u) ^ 22
        + (1099747879247470945814232571083577 / 1250000000000000000000000000000)
            * (u - (7 / 10)) ^ 5 * ((77 / 100) - u) ^ 21
        + (75308310186532921215748744458638229 / 25000000000000000000000000000000)
            * (u - (7 / 10)) ^ 6 * ((77 / 100) - u) ^ 20
        + (105178010797889739508081517629389197 / 12500000000000000000000000000000)
            * (u - (7 / 10)) ^ 7 * ((77 / 100) - u) ^ 19
        + (19526143826583879778224501615045911813 / 1000000000000000000000000000000000)
            * (u - (7 / 10)) ^ 8 * ((77 / 100) - u) ^ 18
        + (190699064516538492199763395101722993903 / 5000000000000000000000000000000000)
            * (u - (7 / 10)) ^ 9 * ((77 / 100) - u) ^ 17
        + (31649575758150789308792807060320194738821 / 500000000000000000000000000000000000)
            * (u - (7 / 10)) ^ 10 * ((77 / 100) - u) ^ 16
        + (28082588860210962372083878974025236501721 / 312500000000000000000000000000000000)
            * (u - (7 / 10)) ^ 11 * ((77 / 100) - u) ^ 15
        + (274065284891764639018218003774535127543771 / 2500000000000000000000000000000000000)
            * (u - (7 / 10)) ^ 12 * ((77 / 100) - u) ^ 14
        + (1440308376195912288478240477030913145709179 /
              12500000000000000000000000000000000000)
            * (u - (7 / 10)) ^ 13 * ((77 / 100) - u) ^ 13
        + (26113505051423167771890286593526731635716691 /
              250000000000000000000000000000000000000)
            * (u - (7 / 10)) ^ 14 * ((77 / 100) - u) ^ 12
        + (255063817051244240019825418387959848898261661 /
              3125000000000000000000000000000000000000)
            * (u - (7 / 10)) ^ 15
            * ((77 / 100) - u) ^ 11
        + (27425927919349703992082911333043449846247925581 /
              500000000000000000000000000000000000000000)
            * (u - (7 / 10)) ^ 16
            * ((77 / 100) - u) ^ 10
        + (15787048928821383428967799415217733661401330343 /
              500000000000000000000000000000000000000000)
            * (u - (7 / 10)) ^ 17
            * ((77 / 100) - u) ^ 9
        + (154705993398090907403056408290052442188267739613 /
              10000000000000000000000000000000000000000000)
            * (u - (7 / 10)) ^ 18
            * ((77 / 100) - u) ^ 8
        + (79935966373767146264918027430117141524335661337 /
              12500000000000000000000000000000000000000000)
            * (u - (7 / 10)) ^ 19
            * ((77 / 100) - u) ^ 7
        + (5505430358500322546394324176748000044957371270189 /
              2500000000000000000000000000000000000000000000)
            * (u - (7 / 10)) ^ 20
            * ((77 / 100) - u) ^ 6
        + (7758883233233003844134217329205911289066876477897 /
              12500000000000000000000000000000000000000000000)
            * (u - (7 / 10)) ^ 21
            * ((77 / 100) - u) ^ 5
        + (6980230365374548489585789102112336669831134526777 /
              50000000000000000000000000000000000000000000000)
            * (u - (7 / 10)) ^ 22
            * ((77 / 100) - u) ^ 4
        + (3014183339508299496350073125527577396346527903009 /
              125000000000000000000000000000000000000000000000)
            * (u - (7 / 10)) ^ 23
            * ((77 / 100) - u) ^ 3
        + (30058570373617083673946677717670631330185219263779 /
              10000000000000000000000000000000000000000000000000)
            * (u - (7 / 10)) ^ 24
            * ((77 / 100) - u) ^ 2
        + (301117715405220387114300218649879320100522263688809 /
              1250000000000000000000000000000000000000000000000000)
            * (u - (7 / 10)) ^ 25
            * ((77 / 100) - u)
        + (233191535210974192631250822630310727089244011768223 /
              25000000000000000000000000000000000000000000000000000)
            * (u - (7 / 10)) ^ 26 := by ring
  have hcert : (0 : ℝ) ≤ (77 / 100 - 7 / 10 : ℝ) ^ 26 *
      ((2 - (4 / 5) * u ^ 12 + (8 / 5) * u ^ 16) * (1 - (5 / 2) * u ^ 8 + (7 / 4) * u ^ 10) -
        (2 - (73 / 100) * u ^ 15 - (7 / 4) * u ^ 6)) := by rw [hid]; positivity
  have hsub :=
    (mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < (77 / 100 - 7 / 10) ^ 26)).mp hcert
  linarith only [hsub]

private lemma slope_cert_35_425 {u : ℝ} (hu_lo : 23 / 30 ≤ u) (hu_hi : u ≤ 4 / 5) :
    2 - (19 / 11) * u ^ 6 - (8 / 11) * u ^ 15 ≤
      (2 - (4 / 5) * u ^ 12 + (19 / 10) * u ^ 16) *
        ((3 / 500) * (110 + 261 * u ^ 2 - 364 * u ^ 4)) := by
  have ha : 0 ≤ u - 23 / 30 := sub_nonneg.mpr hu_lo
  have hv : 0 ≤ 4 / 5 - u := sub_nonneg.mpr hu_hi
  have hid : (4 / 5 - 23 / 30 : ℝ) ^ 20 *
      ((2 - (4 / 5) * u ^ 12 + (19 / 10) * u ^ 16) *
        ((3 / 500) * (110 + 261 * u ^ 2 - 364 * u ^ 4)) -
        (2 - (19 / 11) * u ^ 6 - (8 / 11) * u ^ 15)) =
      (8971722204446066658065622678953 / 799054758562500000000000000000000)
            * ((4 / 5) - u) ^ 20
        + (11940312469420136327643619254947 / 53270317237500000000000000000000)
            * (u - (23 / 30)) * ((4 / 5) - u) ^ 19
        + (75504823477093554831925158002153 / 35513544825000000000000000000000)
            * (u - (23 / 30)) ^ 2 * ((4 / 5) - u) ^ 18
        + (349146829677908639244008873939 / 27402426562500000000000000000)
            * (u - (23 / 30)) ^ 3 * ((4 / 5) - u) ^ 17
        + (988529090418656049849325777769 / 18268284375000000000000000000)
            * (u - (23 / 30)) ^ 4 * ((4 / 5) - u) ^ 16
        + (13342597076427697880985965848037 / 77069324707031250000000000000)
            * (u - (23 / 30)) ^ 5 * ((4 / 5) - u) ^ 15
        + (1483153787576649412950390587149 / 3425303320312500000000000000)
            * (u - (23 / 30)) ^ 6 * ((4 / 5) - u) ^ 14
        + (61868944883792107545465314713 / 71360485839843750000000000)
            * (u - (23 / 30)) ^ 7 * ((4 / 5) - u) ^ 13
        + (201466048678306313706862085213 / 142720971679687500000000000)
            * (u - (23 / 30)) ^ 8 * ((4 / 5) - u) ^ 12
        + (103929315913494338768280881 / 55062103271484375000000)
            * (u - (23 / 30)) ^ 9 * ((4 / 5) - u) ^ 11
        + (156490076565104618827598807 / 75084686279296875000000)
            * (u - (23 / 30)) ^ 10 * ((4 / 5) - u) ^ 10
        + (78627961812995653026199763 / 41296577453613281250000)
            * (u - (23 / 30)) ^ 11 * ((4 / 5) - u) ^ 9
        + (8789297373932498899316341 / 6118011474609375000000)
            * (u - (23 / 30)) ^ 12 * ((4 / 5) - u) ^ 8
        + (2724113287151077054594049 / 3059005737304687500000)
            * (u - (23 / 30)) ^ 13 * ((4 / 5) - u) ^ 7
        + (2747563107400300403499247 / 6118011474609375000000)
            * (u - (23 / 30)) ^ 14 * ((4 / 5) - u) ^ 6
        + (38542242802014825831973 / 212430953979492187500)
            * (u - (23 / 30)) ^ 15 * ((4 / 5) - u) ^ 5
        + (90240765595405104227 / 1573562622070312500)
            * (u - (23 / 30)) ^ 16 * ((4 / 5) - u) ^ 4
        + (193579313198379478583 / 14162063598632812500)
            * (u - (23 / 30)) ^ 17 * ((4 / 5) - u) ^ 3
        + (220423924664728479 / 95367431640625000) * (u - (23 / 30)) ^ 18 * ((4 / 5) - u) ^ 2
        + (32419642560133782 / 131130218505859375) * (u - (23 / 30)) ^ 19 * ((4 / 5) - u)
        + (8249458587741109 / 655651092529296875) * (u - (23 / 30)) ^ 20 := by ring
  have hcert : (0 : ℝ) ≤ (4 / 5 - 23 / 30 : ℝ) ^ 20 *
      ((2 - (4 / 5) * u ^ 12 + (19 / 10) * u ^ 16) *
        ((3 / 500) * (110 + 261 * u ^ 2 - 364 * u ^ 4)) -
        (2 - (19 / 11) * u ^ 6 - (8 / 11) * u ^ 15)) := by rw [hid]; positivity
  have hsub := (mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < (4 / 5 - 23 / 30) ^ 20)).mp
    hcert
  linarith only [hsub]

private lemma slope_cert_425_452 {u : ℝ} (hu_lo : 4 / 5 ≤ u) (hu_hi : u ≤ 41 / 50) :
    2 - (1805 / 1061) * u ^ 6 - (760 / 1061) * u ^ 15 ≤
      (2 - (4 / 5) * u ^ 12 + (19 / 10) * u ^ 16) *
        ((3 / 500) * (110 + 261 * u ^ 2 - 364 * u ^ 4)) := by
  have ha : 0 ≤ u - 4 / 5 := sub_nonneg.mpr hu_lo
  have hv : 0 ≤ 41 / 50 - u := sub_nonneg.mpr hu_hi
  have hid : (41 / 50 - 4 / 5 : ℝ) ^ 20 *
      ((2 - (4 / 5) * u ^ 12 + (19 / 10) * u ^ 16) *
        ((3 / 500) * (110 + 261 * u ^ 2 - 364 * u ^ 4)) -
        (2 - (1805 / 1061) * u ^ 6 - (760 / 1061) * u ^ 15)) =
      (339476373235756059 / 63240528106689453125) * ((41 / 50) - u) ^ 20
        + (6882911207825482242 / 63240528106689453125) * (u - (4 / 5)) * ((41 / 50) - u) ^ 19
        + (2654857327872408768339 / 2529621124267578125000)
            * (u - (4 / 5)) ^ 2 * ((41 / 50) - u) ^ 18
        + (40473248556287395474079 / 6324052810668945312500)
            * (u - (4 / 5)) ^ 3 * ((41 / 50) - u) ^ 17
        + (875201097994529171347319 / 31620264053344726562500)
            * (u - (4 / 5)) ^ 4 * ((41 / 50) - u) ^ 16
        + (71337305661629524892488783 / 790506601333618164062500)
            * (u - (4 / 5)) ^ 5 * ((41 / 50) - u) ^ 15
        + (2910879033963931867248970033 / 12648105621337890625000000)
            * (u - (4 / 5)) ^ 6 * ((41 / 50) - u) ^ 14
        + (14864790063191550723102694811 / 31620264053344726562500000)
            * (u - (4 / 5)) ^ 7 * ((41 / 50) - u) ^ 13
        + (246990682867379682383848942579 / 316202640533447265625000000)
            * (u - (4 / 5)) ^ 8 * ((41 / 50) - u) ^ 12
        + (421392188352620701431268334651 / 395253300666809082031250000)
            * (u - (4 / 5)) ^ 9 * ((41 / 50) - u) ^ 11
        + (47501622262809133608683564474569 / 39525330066680908203125000000)
            * (u - (4 / 5)) ^ 10 * ((41 / 50) - u) ^ 10
        + (44299536104761454388491294252651 / 39525330066680908203125000000)
            * (u - (4 / 5)) ^ 11 * ((41 / 50) - u) ^ 9
        + (5458821192002007951818993595440883 / 6324052810668945312500000000000)
            * (u - (4 / 5)) ^ 12 * ((41 / 50) - u) ^ 8
        + (8632148539320277779696765191349243 / 15810132026672363281250000000000)
            * (u - (4 / 5)) ^ 13 * ((41 / 50) - u) ^ 7
        + (355227362322539226196250980232457033 / 1264810562133789062500000000000000)
            * (u - (4 / 5)) ^ 14 * ((41 / 50) - u) ^ 6
        + (1828844028607596193040323808391640941 / 15810132026672363281250000000000000)
            * (u - (4 / 5)) ^ 15 * ((41 / 50) - u) ^ 5
        + (18846378339257315604288567525790411479 / 505924224853515625000000000000000000)
            * (u - (4 / 5)) ^ 16 * ((41 / 50) - u) ^ 4
        + (11432974987579203233709510685370666883 / 1264810562133789062500000000000000000)
            * (u - (4 / 5)) ^ 17 * ((41 / 50) - u) ^ 3
        + (157320496709001950436807744633776737781 / 101184844970703125000000000000000000000)
            * (u - (4 / 5)) ^ 18 * ((41 / 50) - u) ^ 2
        + (42753750059612026827840812190126782593 / 252962112426757812500000000000000000000)
            * (u - (4 / 5)) ^ 19 * ((41 / 50) - u)
        + (55223038051578208506275941920723029309 / 6324052810668945312500000000000000000000)
            * (u - (4 / 5)) ^ 20 := by ring
  have hcert : (0 : ℝ) ≤ (41 / 50 - 4 / 5 : ℝ) ^ 20 *
      ((2 - (4 / 5) * u ^ 12 + (19 / 10) * u ^ 16) *
        ((3 / 500) * (110 + 261 * u ^ 2 - 364 * u ^ 4)) -
        (2 - (1805 / 1061) * u ^ 6 - (760 / 1061) * u ^ 15)) := by rw [hid]; positivity
  have hsub := (mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < (41 / 50 - 4 / 5) ^ 20)).mp
    hcert
  linarith only [hsub]

private lemma slope_cert_452_50 {u : ℝ} (hu_lo : 41 / 50 ≤ u) (hu_hi : u ≤ 841 / 1000) :
    2 - (1444 / 865) * u ^ 6 - (608 / 865) * u ^ 15 ≤
      (2 - (4 / 5) * u ^ 12 + (39 / 20) * u ^ 16) *
        (619 / 1000 + (2113 / 1250) * u ^ 2 - (911 / 400) * u ^ 4) := by
  have ha : 0 ≤ u - 41 / 50 := sub_nonneg.mpr hu_lo
  have hv : 0 ≤ 841 / 1000 - u := sub_nonneg.mpr hu_hi
  have hid : (841 / 1000 - 41 / 50 : ℝ) ^ 20 *
      ((2 - (4 / 5) * u ^ 12 + (39 / 20) * u ^ 16) *
        (619 / 1000 + (2113 / 1250) * u ^ 2 - (911 / 400) * u ^ 4) -
        (2 - (1444 / 865) * u ^ 6 - (608 / 865) * u ^ 15)) =
      (8284216431330038331024973785519356683 /
              13198852539062500000000000000000000000000)
            * ((841 / 1000) - u) ^ 20
        + (226353432145772993164214590110292242203 / 13198852539062500000000000000000000000000)
            * (u - (41 / 50)) * ((841 / 1000) - u) ^ 19
        + (110467092783463934812686882998957784326017 /
              527954101562500000000000000000000000000000)
            * (u - (41 / 50)) ^ 2
            * ((841 / 1000) - u) ^ 18
        + (8181619029046778773117805104734707773324371 /
              5279541015625000000000000000000000000000000)
            * (u - (41 / 50)) ^ 3
            * ((841 / 1000) - u) ^ 17
        + (3340222008722853887944214400577795856812149027 /
              422363281250000000000000000000000000000000000)
            * (u - (41 / 50)) ^ 4
            * ((841 / 1000) - u) ^ 16
        + (78596361759073912985424546926769330812545023027 /
              2639770507812500000000000000000000000000000000)
            * (u - (41 / 50)) ^ 5
            * ((841 / 1000) - u) ^ 15
        + (1820569325465663802679590747062579017133848328307 /
              21118164062500000000000000000000000000000000000)
            * (u - (41 / 50)) ^ 6
            * ((841 / 1000) - u) ^ 14
        + (41647456238685643494588394379051535485179780956867 /
              211181640625000000000000000000000000000000000000)
            * (u - (41 / 50)) ^ 7
            * ((841 / 1000) - u) ^ 13
        + (12260036294389423957833253708937373190318528247509191 /
              33789062500000000000000000000000000000000000000000)
            * (u - (41 / 50)) ^ 8
            * ((841 / 1000) - u) ^ 12
        + (91759690725977196688439845863930249562822201975757917 /
              168945312500000000000000000000000000000000000000000)
            * (u - (41 / 50)) ^ 9
            * ((841 / 1000) - u) ^ 11
        + (22501615001905399560452218078330533203230657774908639487 /
              33789062500000000000000000000000000000000000000000000)
            * (u - (41 / 50)) ^ 10
            * ((841 / 1000) - u) ^ 10
        + (45323053605734202251707447088437229325203519114805523597 /
              67578125000000000000000000000000000000000000000000000)
            * (u - (41 / 50)) ^ 11
            * ((841 / 1000) - u) ^ 9
        + (2996530585755610227530767917146994457719182889863774195271 /
              5406250000000000000000000000000000000000000000000000000)
            * (u - (41 / 50)) ^ 12
            * ((841 / 1000) - u) ^ 8
        + (5056123074314666053630767965249908487117933162161108669107 /
              13515625000000000000000000000000000000000000000000000000)
            * (u - (41 / 50)) ^ 13
            * ((841 / 1000) - u) ^ 7
        + (110447711840958937953047246344377152653251949475655774336627 /
              540625000000000000000000000000000000000000000000000000000)
            * (u - (41 / 50)) ^ 14
            * ((841 / 1000) - u) ^ 6
        + (2403732025712709572174273283890443168235121225536883545663427 /
              27031250000000000000000000000000000000000000000000000000000)
            * (u - (41 / 50)) ^ 15
            * ((841 / 1000) - u) ^ 5
        + (52139650027048393689039388338492392807799965425819326482841507 /
              1730000000000000000000000000000000000000000000000000000000000)
            * (u - (41 / 50)) ^ 16
            * ((841 / 1000) - u) ^ 4
        + (66327229345938195119651427776428919041006497941145236305986051 /
              8650000000000000000000000000000000000000000000000000000000000)
            * (u - (41 / 50)) ^ 17
            * ((841 / 1000) - u) ^ 3
        + (476817173028459453640769978335187893696191843339221592989686657 /
              346000000000000000000000000000000000000000000000000000000000000)
            * (u - (41 / 50)) ^ 18
            * ((841 / 1000) - u) ^ 2
        + (539871040582976729150593711557343935872140989154705052785167083 /
              3460000000000000000000000000000000000000000000000000000000000000)
            * (u - (41 / 50)) ^ 19
            * ((841 / 1000) - u)
        + (11587259786509958157624948986945318865828106663307143408514079883 /
              1384000000000000000000000000000000000000000000000000000000000000000)
            * (u - (41 / 50)) ^ 20 := by ring
  have hcert : (0 : ℝ) ≤ (841 / 1000 - 41 / 50 : ℝ) ^ 20 *
      ((2 - (4 / 5) * u ^ 12 + (39 / 20) * u ^ 16) *
        (619 / 1000 + (2113 / 1250) * u ^ 2 - (911 / 400) * u ^ 4) -
        (2 - (1444 / 865) * u ^ 6 - (608 / 865) * u ^ 15)) := by rw [hid]; positivity
  have hsub := (mul_nonneg_iff_of_pos_left
    (by norm_num : (0 : ℝ) < (841 / 1000 - 41 / 50) ^ 20)).mp hcert
  linarith only [hsub]

/-- Uniform right-endpoint boundary-layer slope bound at `y = √(t⁻¹)` for `yPartialPlus B t`
across `1 ≤ B` and `t ∈ (0, 1 / 2)`. -/
theorem partialPlus_slope_at_sqrt_le_half {B t : ℝ} (hB : 1 ≤ B)
    (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    deformedSlope (B / qTwoPlus B t) (cTwoPlus B t) (epsPlus B t) (Real.sqrt t⁻¹) ≤
      B * Real.sqrt (heatPoly (Real.sqrt t⁻¹) + heatDelta B t⁻¹) := by
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 / 2 := ht.2
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hT : 2 < t⁻¹ := by rw [← one_div, lt_div_iff₀ ht0]; linarith only [ht1]
  have hT1 : 1 < t⁻¹ := by linarith only [hT]
  obtain ⟨hc0_lo, hc0_hi, _, _, _, _, _⟩ := partialPlus_firstIterate_bounds hB ht
  obtain ⟨hq2_ge, hq2_lt_q1, _, hq2_mid, hq2_hi, h19, hc2_736, _, _⟩ :=
    partialPlus_param_bounds_half hB ht
  set q := qTwoPlus B t; set C := cTwoPlus B t; set ep := epsPlus B t
  have ht3_pos : 0 < t ^ 3 := by positivity
  have ht3_lt : t ^ 3 < 1 / 8 := by nlinarith only [ht0, ht1, sq_nonneg t]
  have hq0_lo : 37 / 40 < qZeroPlus t := by rw [qZeroPlus_def]; linarith only [ht3_lt]
  have hq_pos : 0 < q := by linarith only [hq0_lo, hq2_ge, show (0 : ℝ) ≤ t ^ 4 by positivity]
  have ht_23 : t ∈ Ioo (0 : ℝ) (2 / 3) := ⟨ht0, by linarith only [ht1]⟩
  have hep_mem := epsPartialPlus_mem_Ioo ht_23 ⟨hc0_lo.le, hc0_hi.le⟩
  have hep_lo_t3 : 1 + (2 / 5) * t ^ 3 < ep := by dsimp [ep]; rw [epsPlus_def]; exact hep_mem.1
  have hep_ub_t3 : ep < 1 + (13 / 20) * t ^ 3 := by dsimp [ep]; rw [epsPlus_def]; exact hep_mem.2
  have hep_gt1 : 1 < ep := by linarith only [hep_lo_t3, ht3_pos]
  have hep_pos : 0 < ep := zero_lt_one.trans hep_gt1
  have hep_173 : ep < 173 / 160 := by linarith only [hep_ub_t3, ht3_lt]
  have hC_pos : 0 < C := lt_trans (by norm_num) hc2_736
  set w := Real.sqrt t
  have hw_pos : 0 < w := Real.sqrt_pos.mpr ht0
  have ht_eq_w : t = w ^ 2 := (Real.sq_sqrt ht0.le).symm
  set u := Real.sqrt w
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hw_pos
  have hw_eq_u : w = u ^ 2 := (Real.sq_sqrt hw_pos.le).symm
  have ht_eq_u : t = u ^ 4 := by rw [ht_eq_w, hw_eq_u]; ring
  set y := Real.sqrt t⁻¹
  have hy_eq : y = w⁻¹ := by dsimp [y, w]; rw [Real.sqrt_inv]
  have hy_u : y = (u⁻¹) ^ 2 := by rw [hy_eq, hw_eq_u, inv_pow]
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (by positivity)
  have hy52 : y ^ ((5 : ℝ) / 2) = (u⁻¹) ^ 5 := by
    rw [hy_u, ← Real.rpow_natCast (u⁻¹) 2, ← Real.rpow_mul (inv_nonneg.mpr hu_pos.le),
      show ((2 : ℕ) : ℝ) * (5 / 2) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hym12 : y ^ (-(1 : ℝ) / 2) = u := by
    rw [hy_u, ← Real.rpow_natCast (u⁻¹) 2, ← Real.rpow_mul (inv_nonneg.mpr hu_pos.le),
      show ((2 : ℕ) : ℝ) * (-(1 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one, inv_inv]
  have hu_eq_u5 : (u⁻¹) ^ 2 = (u⁻¹) ^ 5 * u ^ 3 := by field_simp [hu_pos.ne']
  have hum_eq_u5 : u = (u⁻¹) ^ 5 * u ^ 6 := by field_simp [hu_pos.ne']
  have ht34_eq : t ^ ((3 : ℝ) / 4) = u ^ 3 := by
    rw [ht_eq_u, ← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]; norm_num
  have ht32_eq : t ^ ((3 : ℝ) / 2) = w ^ 3 := by
    rw [ht_eq_w, ← Real.rpow_natCast, ← Real.rpow_mul hw_pos.le]; norm_num
  have ht2_eq : t ^ 2 = w ^ 4 := by rw [ht_eq_w]; ring
  have ht52_eq : t ^ ((5 : ℝ) / 2) = w ^ 5 := by
    rw [ht_eq_w, ← Real.rpow_natCast, ← Real.rpow_mul hw_pos.le]; norm_num
  have hw45_pos : 0 < 1 - 5 * w ^ 4 + 4 * w ^ 5 := by
    have hw_lt1 : w < 1 := by nlinarith only [ht_eq_w, ht1, hw_pos]
    have hfac : 1 - 5 * w ^ 4 + 4 * w ^ 5 = (1 - w) ^ 2 * (1 + 2 * w + 3 * w ^ 2 + 4 * w ^ 3) := by
      ring
    rw [hfac]; have h1w : 0 < 1 - w := sub_pos.mpr hw_lt1; positivity
  have hrad_pos : 0 < Real.sqrt (1 - 5 * w ^ 4 + 4 * w ^ 5) := Real.sqrt_pos.mpr hw45_pos
  have hheat_eq : heatPoly y = (u⁻¹) ^ 10 * (1 - 5 * w ^ 4 + 4 * w ^ 5) := by
    rw [heatPoly_def, hy_u, hw_eq_u]; field_simp [hu_pos.ne']
  have hsqrt_heat : Real.sqrt (heatPoly y) = (u⁻¹) ^ 5 * Real.sqrt (1 - 5 * w ^ 4 + 4 * w ^ 5) := by
    rw [hheat_eq, Real.sqrt_mul (by positivity),
      show (u⁻¹) ^ 10 = ((u⁻¹) ^ 5) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hslope_eq : deformedSlope (B / q) C ep y =
      B * (u⁻¹) ^ 5 * (2 * (1 + (1 - ep) * C * t ^ ((3 : ℝ) / 4) -
        ep * C ^ 2 * t ^ ((3 : ℝ) / 2)) / (q * (1 + ep))) := by
    rw [deformedSlope_def, hy52, hym12, ht34_eq, ht32_eq, hw_eq_u, hy_u, hu_eq_u5, hum_eq_u5]
    field_simp [hq_pos.ne', (show 1 + ep ≠ 0 by linarith only [hep_gt1])]
  have hcore : 2 * (1 + (1 - ep) * C * t ^ ((3 : ℝ) / 4) - ep * C ^ 2 * t ^ ((3 : ℝ) / 2)) ≤
      q * (1 + ep) * Real.sqrt (1 - 5 * w ^ 4 + 4 * w ^ 5) := by
    rcases le_or_gt t (1 / 4) with ht_14 | ht_14
    · have hw_hi : w ≤ 1 / 2 := by
        rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩; linarith only [ht_14]
      have ht3_le : t ^ 3 ≤ 1 / 64 := by nlinarith only [ht0, ht_14, sq_nonneg t]
      have hep_14 : ep < 1293 / 1280 := by linarith only [hep_ub_t3, ht3_le]
      have hC_93 : 93 / 100 < C := by
        rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100)]
        nlinarith only [h19, hep_14, hC_pos]
      have h2epC2 : 7 / 4 ≤ 2 * ep * C ^ 2 := by nlinarith only [h19, hC_93, hep_pos, hC_pos]
      have h1m_np : (1 - ep) * C * t ^ ((3 : ℝ) / 4) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hep_gt1])
          hC_pos.le) (Real.rpow_nonneg ht0.le _)
      have hrhs_le : 2 * (1 + (1 - ep) * C * t ^ ((3 : ℝ) / 4) -
          ep * C ^ 2 * t ^ ((3 : ℝ) / 2)) ≤ 2 - (7 / 4) * w ^ 3 := by
        rw [ht32_eq]
        have h1 : (7 / 4) * w ^ 3 ≤ 2 * ep * C ^ 2 * w ^ 3 :=
          mul_le_mul_of_nonneg_right h2epC2 (pow_nonneg hw_pos.le 3)
        linarith only [h1, h1m_np]
      have hqep_ge : 2 - (4 / 5) * w ^ 6 + (9 / 10) * w ^ 8 ≤ q * (1 + ep) := by
        have hq_lb : 1 - (3 / 5) * t ^ 3 + (1 / 2) * t ^ 4 ≤ q := by
          rw [qZeroPlus_def] at hq2_ge; exact hq2_ge
        have h1ep_lb : 2 + (2 / 5) * t ^ 3 ≤ 1 + ep := by linarith only [hep_lo_t3]
        have hprod := mul_le_mul hq_lb h1ep_lb (by positivity) hq_pos.le
        have hpoly : 0 ≤ (1 - (3 / 5) * t ^ 3 + (1 / 2) * t ^ 4) * (2 + (2 / 5) * t ^ 3) -
            (2 - (4 / 5) * t ^ 3 + (9 / 10) * t ^ 4) := by
          have ht2_le : t ^ 2 ≤ 1 / 16 := by nlinarith only [ht0, ht_14]
          have hbr : 0 ≤ 10 * t ^ 3 - 12 * t ^ 2 + 5 := by nlinarith only [ht2_le, ht3_pos]
          have hd : (1 - (3 / 5) * t ^ 3 + (1 / 2) * t ^ 4) * (2 + (2 / 5) * t ^ 3) -
              (2 - (4 / 5) * t ^ 3 + (9 / 10) * t ^ 4) =
              t ^ 4 * (10 * t ^ 3 - 12 * t ^ 2 + 5) / 50 := by ring
          have ht4_nn : 0 ≤ t ^ 4 := by positivity
          nlinarith only [hd, mul_nonneg ht4_nn hbr]
        have heq6 : t ^ 3 = w ^ 6 := by rw [ht_eq_w]; ring
        have heq8 : t ^ 4 = w ^ 8 := by rw [ht_eq_w]; ring
        rw [← heq6, ← heq8]; linarith only [hprod, hpoly]
      have hrad_lb := diff_rad0_le_sqrt hw_pos.le (hw_hi.trans (by norm_num))
      have hmul := mul_le_mul hqep_ge hrad_lb
        (by have hw4 : w ^ 4 ≤ (3 / 5) ^ 4 := pow_le_pow_left₀ hw_pos.le
              (hw_hi.trans (by norm_num)) 4
            nlinarith only [hw4, show (0 : ℝ) ≤ w ^ 5 by positivity])
        (by nlinarith only [hq_pos, hep_pos])
      exact hrhs_le.trans ((slope_cert_0_14 hw_pos hw_hi).trans hmul)
    · rcases lt_or_ge t (7 / 20) with ht_35 | ht_35
      · have hu_lo : 7 / 10 ≤ u := by
          have hw_lo : 49 / 100 ≤ w := by
            rw [Real.le_sqrt (by norm_num) ht0.le]; norm_num; linarith only [ht_14]
          rw [Real.le_sqrt (by norm_num) hw_pos.le]; norm_num; exact hw_lo
        have hu_hi : u ≤ 77 / 100 := by
          have hw_hi : w ≤ 5929 / 10000 := by
            rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩; norm_num; linarith only [ht_35]
          rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩; norm_num; exact hw_hi
        have hw_hi : w ≤ 3 / 5 := by
          rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩; norm_num; linarith only [ht_35]
        have ht3_le : t ^ 3 ≤ (7 / 20) ^ 3 := pow_le_pow_left₀ ht0.le ht_35.le 3
        have hep_ub' : ep < 164459 / 160000 := by linarith only [hep_ub_t3, ht3_le]
        have hC_lo : 152000 / 164459 < C := by
          rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 164459)]
          nlinarith only [h19, hep_ub', hC_pos]
        have h_epC : 73 / 100 ≤ 2 * (2 / 5) * C := by nlinarith only [hC_lo]
        have h_epC2 : 7 / 4 ≤ 2 * ep * C ^ 2 := by nlinarith only [h19, hC_lo, hep_pos, hC_pos]
        have hrhs_le : 2 * (1 + (1 - ep) * C * t ^ ((3 : ℝ) / 4) -
            ep * C ^ 2 * t ^ ((3 : ℝ) / 2)) ≤ 2 - (73 / 100) * u ^ 15 - (7 / 4) * u ^ 6 := by
          have h1 : (73 / 100) * u ^ 15 ≤ 2 * (ep - 1) * C * u ^ 3 := by
            have he1 : (2 / 5) * u ^ 12 ≤ ep - 1 := by
              have : t ^ 3 = u ^ 12 := by rw [ht_eq_u]; ring
              linarith only [hep_lo_t3, this]
            have h12 : (2 / 5) * u ^ 12 * (2 * C) ≤ (ep - 1) * (2 * C) :=
              mul_le_mul_of_nonneg_right he1 (by positivity)
            have h3 : (73 / 100 : ℝ) * u ^ 12 ≤ 2 * (2 / 5) * C * u ^ 12 :=
              mul_le_mul_of_nonneg_right h_epC (by positivity)
            have h4 : (73 / 100 : ℝ) * u ^ 12 * u ^ 3 ≤ 2 * (ep - 1) * C * u ^ 3 :=
              mul_le_mul_of_nonneg_right (by linarith only [h12, h3]) (pow_nonneg hu_pos.le 3)
            linarith only [h4]
          have h2 : (7 / 4) * u ^ 6 ≤ 2 * ep * C ^ 2 * u ^ 6 :=
            mul_le_mul_of_nonneg_right h_epC2 (pow_nonneg hu_pos.le 6)
          rw [ht34_eq, ht32_eq, hw_eq_u]
          have heq6 : (u ^ 2) ^ 3 = u ^ 6 := by ring
          rw [heq6]; linarith only [h1, h2]
        have hqep_ge : 2 - (4 / 5) * u ^ 12 + (8 / 5) * u ^ 16 ≤ q * (1 + ep) := by
          have hq_lb : 1 - (3 / 5) * t ^ 3 + (43 / 50) * t ^ 4 ≤ q := by
            have := hq2_mid ⟨ht_14.le, ht_35⟩
            rw [qZeroPlus_def] at this; exact this
          have h1ep_lb : 2 + (2 / 5) * t ^ 3 ≤ 1 + ep := by linarith only [hep_lo_t3]
          have hprod := mul_le_mul hq_lb h1ep_lb (by positivity) hq_pos.le
          have hpoly : 0 ≤ (1 - (3 / 5) * t ^ 3 + (43 / 50) * t ^ 4) * (2 + (2 / 5) * t ^ 3) -
              (2 - (4 / 5) * t ^ 3 + (8 / 5) * t ^ 4) := by
            have ht2_le : t ^ 2 ≤ 49 / 400 := by nlinarith only [ht0, ht_35]
            have hbr : 0 ≤ 43 * t ^ 3 - 30 * t ^ 2 + 15 := by nlinarith only [ht2_le, ht3_pos]
            have hd : (1 - (3 / 5) * t ^ 3 + (43 / 50) * t ^ 4) * (2 + (2 / 5) * t ^ 3) -
                (2 - (4 / 5) * t ^ 3 + (8 / 5) * t ^ 4) =
                t ^ 4 * (43 * t ^ 3 - 30 * t ^ 2 + 15) / 125 := by ring
            have ht4_nn : 0 ≤ t ^ 4 := by positivity
            nlinarith only [hd, mul_nonneg ht4_nn hbr]
          have heq12 : t ^ 3 = u ^ 12 := by rw [ht_eq_u]; ring
          have heq16 : t ^ 4 = u ^ 16 := by rw [ht_eq_u]; ring
          rw [← heq12, ← heq16]; linarith only [hprod, hpoly]
        have hrad_lb : 1 - (5 / 2) * u ^ 8 + (7 / 4) * u ^ 10 ≤
            Real.sqrt (1 - 5 * w ^ 4 + 4 * w ^ 5) := by
          have h := diff_rad0_le_sqrt hw_pos.le hw_hi
          have heq1 : 1 - (5 / 2) * w ^ 4 + (7 / 4) * w ^ 5 =
              1 - (5 / 2) * u ^ 8 + (7 / 4) * u ^ 10 := by rw [hw_eq_u]; ring
          linarith only [h, heq1]
        have hrad_nn : 0 ≤ 1 - (5 / 2) * u ^ 8 + (7 / 4) * u ^ 10 := by
          have hw4 : w ^ 4 ≤ (3 / 5) ^ 4 := pow_le_pow_left₀ hw_pos.le hw_hi 4
          have hnn_w : 0 ≤ 1 - (5 / 2) * w ^ 4 + (7 / 4) * w ^ 5 := by
            nlinarith only [hw4, show (0 : ℝ) ≤ w ^ 5 by positivity]
          have heq1 : 1 - (5 / 2) * w ^ 4 + (7 / 4) * w ^ 5 =
              1 - (5 / 2) * u ^ 8 + (7 / 4) * u ^ 10 := by rw [hw_eq_u]; ring
          linarith only [hnn_w, heq1]
        have hmul := mul_le_mul hqep_ge hrad_lb hrad_nn (by nlinarith only [hq_pos, hep_pos])
        exact hrhs_le.trans ((slope_cert_14_35 hu_lo hu_hi).trans hmul)
      · have hw_lo : 13 / 22 ≤ w := by
          rw [Real.le_sqrt (by norm_num) ht0.le]; norm_num; linarith only [ht_35]
        have hw_hi : w ≤ 5 / 7 := by
          rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩; norm_num; linarith only [ht1]
        have hrad_Lw := rad_Lw_le_sqrt hw_lo hw_hi
        have hq_197 := (hq2_hi ⟨ht_35, ht1⟩).1
        rw [qZeroPlus_def] at hq_197
        have h1ep_lb : 2 + (2 / 5) * t ^ 3 ≤ 1 + ep := by linarith only [hep_lo_t3]
        have hqep_19 : 2 - (4 / 5) * u ^ 12 + (19 / 10) * u ^ 16 ≤ q * (1 + ep) := by
          have hprod := mul_le_mul hq_197 h1ep_lb (by positivity) hq_pos.le
          have hpoly : 0 ≤ (1 - (3 / 5) * t ^ 3 + (197 / 200) * t ^ 4) * (2 + (2 / 5) * t ^ 3) -
              (2 - (4 / 5) * t ^ 3 + (19 / 10) * t ^ 4) := by
            have ht2_le : t ^ 2 ≤ 1 / 4 := by nlinarith only [ht0, ht1]
            have hbr : 0 ≤ 197 * t ^ 3 - 120 * t ^ 2 + 35 := by nlinarith only [ht2_le, ht3_pos]
            have hd : (1 - (3 / 5) * t ^ 3 + (197 / 200) * t ^ 4) * (2 + (2 / 5) * t ^ 3) -
                (2 - (4 / 5) * t ^ 3 + (19 / 10) * t ^ 4) =
                t ^ 4 * (197 * t ^ 3 - 120 * t ^ 2 + 35) / 500 := by ring
            have ht4_nn : 0 ≤ t ^ 4 := by positivity
            nlinarith only [hd, mul_nonneg ht4_nn hbr]
          have heq12 : t ^ 3 = u ^ 12 := by rw [ht_eq_u]; ring
          have heq16 : t ^ 4 = u ^ 16 := by rw [ht_eq_u]; ring
          rw [← heq12, ← heq16]; linarith only [hprod, hpoly]
        rcases le_or_gt t (256 / 625) with ht_425 | ht_425
        · have hu_lo : 23 / 30 ≤ u := by
            have hw_lo' : 529 / 900 ≤ w := by
              rw [Real.le_sqrt (by norm_num) ht0.le]; norm_num; linarith only [ht_35]
            rw [Real.le_sqrt (by norm_num) hw_pos.le]; norm_num; exact hw_lo'
          have hu_hi : u ≤ 4 / 5 := by
            have hw_hi' : w ≤ 16 / 25 := by
              rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩; norm_num; exact ht_425
            rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩; norm_num; exact hw_hi'
          have ht3_le : t ^ 3 ≤ (256 / 625) ^ 3 := pow_le_pow_left₀ ht0.le ht_425 3
          have hep_ub' : ep < 209 / 200 := by linarith only [hep_ub_t3, ht3_le]
          have hC_lo : 10 / 11 < C := by
            rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 11)]
            nlinarith only [h19, hep_ub', hC_pos]
          have h_epC : 8 / 11 ≤ 2 * (2 / 5) * C := by nlinarith only [hC_lo]
          have h_epC2 : 19 / 11 ≤ 2 * ep * C ^ 2 := by nlinarith only [h19, hC_lo, hep_pos, hC_pos]
          have hrhs_le : 2 * (1 + (1 - ep) * C * t ^ ((3 : ℝ) / 4) -
              ep * C ^ 2 * t ^ ((3 : ℝ) / 2)) ≤ 2 - (19 / 11) * u ^ 6 - (8 / 11) * u ^ 15 := by
            have h1 : (8 / 11) * u ^ 15 ≤ 2 * (ep - 1) * C * u ^ 3 := by
              have he1 : (2 / 5) * u ^ 12 ≤ ep - 1 := by
                have : t ^ 3 = u ^ 12 := by rw [ht_eq_u]; ring
                linarith only [hep_lo_t3, this]
              have h12 : (2 / 5) * u ^ 12 * (2 * C) ≤ (ep - 1) * (2 * C) :=
                mul_le_mul_of_nonneg_right he1 (by positivity)
              have h3 : (8 / 11 : ℝ) * u ^ 12 ≤ 2 * (2 / 5) * C * u ^ 12 :=
                mul_le_mul_of_nonneg_right h_epC (by positivity)
              have h4 : (8 / 11 : ℝ) * u ^ 12 * u ^ 3 ≤ 2 * (ep - 1) * C * u ^ 3 :=
                mul_le_mul_of_nonneg_right (by linarith only [h12, h3]) (pow_nonneg hu_pos.le 3)
              linarith only [h4]
            have h2 : (19 / 11) * u ^ 6 ≤ 2 * ep * C ^ 2 * u ^ 6 :=
              mul_le_mul_of_nonneg_right h_epC2 (pow_nonneg hu_pos.le 6)
            rw [ht34_eq, ht32_eq, hw_eq_u]
            have heq6 : (u ^ 2) ^ 3 = u ^ 6 := by ring
            rw [heq6]; linarith only [h1, h2]
          have hrad_lb : (3 / 500) * (110 + 261 * u ^ 2 - 364 * u ^ 4) ≤
              Real.sqrt (1 - 5 * w ^ 4 + 4 * w ^ 5) := by
            have heq : (3 / 500) * (110 + 261 * w - 364 * w ^ 2) =
                (3 / 500) * (110 + 261 * u ^ 2 - 364 * u ^ 4) := by rw [hw_eq_u]; ring
            linarith only [hrad_Lw, heq]
          have hrad_nn : 0 ≤ (3 / 500) * (110 + 261 * u ^ 2 - 364 * u ^ 4) := by
            have hw2_hi : w ^ 2 ≤ (5 / 7) ^ 2 := by nlinarith only [hw_lo, hw_hi]
            have hnn_w : 0 ≤ (3 / 500) * (110 + 261 * w - 364 * w ^ 2) := by
              nlinarith only [hw_lo, hw2_hi]
            have heq : (3 / 500) * (110 + 261 * w - 364 * w ^ 2) =
                (3 / 500) * (110 + 261 * u ^ 2 - 364 * u ^ 4) := by rw [hw_eq_u]; ring
            linarith only [hnn_w, heq]
          have hmul := mul_le_mul hqep_19 hrad_lb hrad_nn (by nlinarith only [hq_pos, hep_pos])
          exact hrhs_le.trans ((slope_cert_35_425 hu_lo hu_hi).trans hmul)
        · rcases le_or_gt t ((41 / 50) ^ 4) with ht_452 | ht_452
          · have hu_lo : 4 / 5 ≤ u := by
              have hw_lo' : 16 / 25 ≤ w := by
                rw [Real.le_sqrt (by norm_num) ht0.le]; norm_num; linarith only [ht_425]
              rw [Real.le_sqrt (by norm_num) hw_pos.le]; norm_num; exact hw_lo'
            have hu_hi : u ≤ 41 / 50 := by
              have hw_hi' : w ≤ (41 / 50) ^ 2 := by
                rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
                exact ht_452.trans_eq (by ring)
              rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩; exact hw_hi'
            have ht3_le : t ^ 3 ≤ ((41 / 50) ^ 4) ^ 3 := pow_le_pow_left₀ ht0.le ht_452 3
            have hep_ub' : ep < 1061 / 1000 := by linarith only [hep_ub_t3, ht3_le]
            have hC_lo : 950 / 1061 < C := by
              rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 1061)]
              nlinarith only [h19, hep_ub', hC_pos]
            have h_epC : 760 / 1061 ≤ 2 * (2 / 5) * C := by nlinarith only [hC_lo]
            have h_epC2 : 1805 / 1061 ≤ 2 * ep * C ^ 2 := by
              nlinarith only [h19, hC_lo, hep_pos, hC_pos]
            have hrhs_le : 2 * (1 + (1 - ep) * C * t ^ ((3 : ℝ) / 4) -
                ep * C ^ 2 * t ^ ((3 : ℝ) / 2)) ≤
                2 - (1805 / 1061) * u ^ 6 - (760 / 1061) * u ^ 15 := by
              have h1 : (760 / 1061) * u ^ 15 ≤ 2 * (ep - 1) * C * u ^ 3 := by
                have he1 : (2 / 5) * u ^ 12 ≤ ep - 1 := by
                  have : t ^ 3 = u ^ 12 := by rw [ht_eq_u]; ring
                  linarith only [hep_lo_t3, this]
                have h12 : (2 / 5) * u ^ 12 * (2 * C) ≤ (ep - 1) * (2 * C) :=
                  mul_le_mul_of_nonneg_right he1 (by positivity)
                have h3 : (760 / 1061 : ℝ) * u ^ 12 ≤ 2 * (2 / 5) * C * u ^ 12 :=
                  mul_le_mul_of_nonneg_right h_epC (by positivity)
                have h4 : (760 / 1061 : ℝ) * u ^ 12 * u ^ 3 ≤ 2 * (ep - 1) * C * u ^ 3 :=
                  mul_le_mul_of_nonneg_right (by linarith only [h12, h3]) (pow_nonneg hu_pos.le 3)
                linarith only [h4]
              have h2 : (1805 / 1061) * u ^ 6 ≤ 2 * ep * C ^ 2 * u ^ 6 :=
                mul_le_mul_of_nonneg_right h_epC2 (pow_nonneg hu_pos.le 6)
              rw [ht34_eq, ht32_eq, hw_eq_u]
              have heq6 : (u ^ 2) ^ 3 = u ^ 6 := by ring
              rw [heq6]; linarith only [h1, h2]
            have hrad_lb : (3 / 500) * (110 + 261 * u ^ 2 - 364 * u ^ 4) ≤
                Real.sqrt (1 - 5 * w ^ 4 + 4 * w ^ 5) := by
              have heq : (3 / 500) * (110 + 261 * w - 364 * w ^ 2) =
                  (3 / 500) * (110 + 261 * u ^ 2 - 364 * u ^ 4) := by rw [hw_eq_u]; ring
              linarith only [hrad_Lw, heq]
            have hrad_nn : 0 ≤ (3 / 500) * (110 + 261 * u ^ 2 - 364 * u ^ 4) := by
              have hw2_hi : w ^ 2 ≤ (5 / 7) ^ 2 := by nlinarith only [hw_lo, hw_hi]
              have hnn_w : 0 ≤ (3 / 500) * (110 + 261 * w - 364 * w ^ 2) := by
                nlinarith only [hw_lo, hw2_hi]
              have heq : (3 / 500) * (110 + 261 * w - 364 * w ^ 2) =
                  (3 / 500) * (110 + 261 * u ^ 2 - 364 * u ^ 4) := by rw [hw_eq_u]; ring
              linarith only [hnn_w, heq]
            have hmul := mul_le_mul hqep_19 hrad_lb hrad_nn (by nlinarith only [hq_pos, hep_pos])
            exact hrhs_le.trans ((slope_cert_425_452 hu_lo hu_hi).trans hmul)
          · have hw_lo' : 16 / 25 ≤ w := by
              rw [Real.le_sqrt (by norm_num) ht0.le]; norm_num
              linarith only [ht_452, show (256 / 625 : ℝ) ≤ (41 / 50) ^ 4 by norm_num]
            have hu_lo : 41 / 50 ≤ u := by
              have hw_lo'' : (41 / 50) ^ 2 ≤ w := by
                rw [Real.le_sqrt (by norm_num) ht0.le]
                exact (ht_452.trans_eq' (by ring)).le
              rw [Real.le_sqrt (by norm_num) hw_pos.le]; exact hw_lo''
            have hu_hi : u ≤ 841 / 1000 := by
              have hw_hi' : w ≤ (841 / 1000) ^ 2 := by
                rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩; norm_num; linarith only [ht1]
              rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩; exact hw_hi'
            have hC_lo : 152 / 173 < C := by
              rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 173)]
              nlinarith only [h19, hep_173, hC_pos]
            have h_epC : 608 / 865 ≤ 2 * (2 / 5) * C := by nlinarith only [hC_lo]
            have h_epC2 : 1444 / 865 ≤ 2 * ep * C ^ 2 := by
              nlinarith only [h19, hC_lo, hep_pos, hC_pos]
            have hrhs_le : 2 * (1 + (1 - ep) * C * t ^ ((3 : ℝ) / 4) -
                ep * C ^ 2 * t ^ ((3 : ℝ) / 2)) ≤
                2 - (1444 / 865) * u ^ 6 - (608 / 865) * u ^ 15 := by
              have h1 : (608 / 865) * u ^ 15 ≤ 2 * (ep - 1) * C * u ^ 3 := by
                have he1 : (2 / 5) * u ^ 12 ≤ ep - 1 := by
                  have : t ^ 3 = u ^ 12 := by rw [ht_eq_u]; ring
                  linarith only [hep_lo_t3, this]
                have h12 : (2 / 5) * u ^ 12 * (2 * C) ≤ (ep - 1) * (2 * C) :=
                  mul_le_mul_of_nonneg_right he1 (by positivity)
                have h3 : (608 / 865 : ℝ) * u ^ 12 ≤ 2 * (2 / 5) * C * u ^ 12 :=
                  mul_le_mul_of_nonneg_right h_epC (by positivity)
                have h4 : (608 / 865 : ℝ) * u ^ 12 * u ^ 3 ≤ 2 * (ep - 1) * C * u ^ 3 :=
                  mul_le_mul_of_nonneg_right (by linarith only [h12, h3]) (pow_nonneg hu_pos.le 3)
                linarith only [h4]
              have h2 : (1444 / 865) * u ^ 6 ≤ 2 * ep * C ^ 2 * u ^ 6 :=
                mul_le_mul_of_nonneg_right h_epC2 (pow_nonneg hu_pos.le 6)
              rw [ht34_eq, ht32_eq, hw_eq_u]
              have heq6 : (u ^ 2) ^ 3 = u ^ 6 := by ring
              rw [heq6]; linarith only [h1, h2]
            have hqep_39 : 2 - (4 / 5) * u ^ 12 + (39 / 20) * u ^ 16 ≤ q * (1 + ep) := by
              have hprod := mul_le_mul hq_197 h1ep_lb (by positivity) hq_pos.le
              have hpoly : 0 ≤ (1 - (3 / 5) * t ^ 3 + (197 / 200) * t ^ 4) *
                    (2 + (2 / 5) * t ^ 3) -
                  (2 - (4 / 5) * t ^ 3 + (39 / 20) * t ^ 4) := by
                have ht_920 : 9 / 20 ≤ t := by
                  linarith only [ht_452, show (9 / 20 : ℝ) ≤ (41 / 50) ^ 4 by norm_num]
                have ht2_le : t ^ 2 ≤ 1 / 4 := by nlinarith only [ht0, ht1]
                have hlin : -(627 / 20 : ℝ) ≤ 197 * t - 120 := by linarith only [ht_920]
                have hbr : 0 ≤ 197 * t ^ 3 - 120 * t ^ 2 + 10 := by nlinarith only [ht2_le, hlin]
                have hd : (1 - (3 / 5) * t ^ 3 + (197 / 200) * t ^ 4) *
                      (2 + (2 / 5) * t ^ 3) -
                    (2 - (4 / 5) * t ^ 3 + (39 / 20) * t ^ 4) =
                    t ^ 4 * (197 * t ^ 3 - 120 * t ^ 2 + 10) / 500 := by ring
                have ht4_nn : 0 ≤ t ^ 4 := by positivity
                nlinarith only [hd, mul_nonneg ht4_nn hbr]
              have heq12 : t ^ 3 = u ^ 12 := by rw [ht_eq_u]; ring
              have heq16 : t ^ 4 = u ^ 16 := by rw [ht_eq_u]; ring
              rw [← heq12, ← heq16]; linarith only [hprod, hpoly]
            have hrad_4q := rad_4q_le_sqrt hw_lo' hw_hi
            have hrad_lb : 619 / 1000 + (2113 / 1250) * u ^ 2 - (911 / 400) * u ^ 4 ≤
                Real.sqrt (1 - 5 * w ^ 4 + 4 * w ^ 5) := by
              have heq : 619 / 1000 + (2113 / 1250) * w - (911 / 400) * w ^ 2 =
                  619 / 1000 + (2113 / 1250) * u ^ 2 - (911 / 400) * u ^ 4 := by rw [hw_eq_u]; ring
              linarith only [hrad_4q, heq]
            have hrad_nn : 0 ≤ 619 / 1000 + (2113 / 1250) * u ^ 2 - (911 / 400) * u ^ 4 := by
              have hw2_hi : w ^ 2 ≤ (5 / 7) ^ 2 := by nlinarith only [hw_lo', hw_hi]
              have hnn_w : 0 ≤ 619 / 1000 + (2113 / 1250) * w - (911 / 400) * w ^ 2 := by
                nlinarith only [hw_lo', hw2_hi]
              have heq : 619 / 1000 + (2113 / 1250) * w - (911 / 400) * w ^ 2 =
                  619 / 1000 + (2113 / 1250) * u ^ 2 - (911 / 400) * u ^ 4 := by rw [hw_eq_u]; ring
              linarith only [hnn_w, heq]
            have hmul := mul_le_mul hqep_39 hrad_lb hrad_nn (by nlinarith only [hq_pos, hep_pos])
            exact hrhs_le.trans ((slope_cert_452_50 hu_lo hu_hi).trans hmul)
  have hqep_pos : 0 < q * (1 + ep) := by positivity
  have hdiv : 2 * (1 + (1 - ep) * C * t ^ ((3 : ℝ) / 4) - ep * C ^ 2 * t ^ ((3 : ℝ) / 2)) /
      (q * (1 + ep)) ≤ Real.sqrt (1 - 5 * w ^ 4 + 4 * w ^ 5) :=
    (div_le_iff₀ hqep_pos).mpr (hcore.trans_eq (mul_comm _ _))
  have hslope_le : deformedSlope (B / q) C ep y ≤ B * Real.sqrt (heatPoly y) := by
    calc deformedSlope (B / q) C ep y
        = B * (u⁻¹) ^ 5 * (2 * (1 + (1 - ep) * C * t ^ ((3 : ℝ) / 4) -
            ep * C ^ 2 * t ^ ((3 : ℝ) / 2)) / (q * (1 + ep))) := hslope_eq
      _ ≤ B * (u⁻¹) ^ 5 * Real.sqrt (1 - 5 * w ^ 4 + 4 * w ^ 5) :=
          mul_le_mul_of_nonneg_left hdiv
            (mul_nonneg hB0.le (pow_nonneg (inv_nonneg.mpr hu_pos.le) 5))
      _ = B * ((u⁻¹) ^ 5 * Real.sqrt (1 - 5 * w ^ 4 + 4 * w ^ 5)) := by ring
      _ = B * Real.sqrt (heatPoly y) := by rw [← hsqrt_heat]
  have hheat_le : B * Real.sqrt (heatPoly y) ≤ B * Real.sqrt (heatPoly y + heatDelta B t⁻¹) := by
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hB0.le
    linarith only [heatDelta_pos hB0 hT1]
  exact hslope_le.trans hheat_le

end Papers.arxiv_2311_04065
