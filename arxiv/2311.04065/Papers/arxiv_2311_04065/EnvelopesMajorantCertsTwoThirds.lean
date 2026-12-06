module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mihai Halic, "A study of the One-Dimensional Heat-Conduction Equation with Radiation",
arXiv:2311.04065, https://arxiv.org/abs/2311.04065. Original paper copyright (c) 2023 Mihai Halic,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2311_04065.EnvelopesMajorantIterates
import Papers.arxiv_2311_04065.EnvelopesMajorantBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partial Boundary-Layer Majorant Certificates and First-Iterate Bounds on `[1 / 2, 2 / 3)`

Provides certified Taylor-midpoint polynomial envelopes and `epsPlus` / `qOnePlus` bounds on
`t ∈ [1 / 2, 2 / 3)` for `1 ≤ B`, supporting `yHeat_le_yPartialPlus_two_thirds`.

## Source correspondence

* `heat-arxiv.tex`, Section 5.2.

## Formalization Notes

None in the `[1 / 2, 2 / 3)` partial-majorant estimates formalized here (all results are proved
under standard Lean axioms).
-/

public section

namespace Papers.arxiv_2311_04065

open Set

/-! ### 1. Polynomial Evaluation and Interval Certificate Helpers -/

private noncomputable def evalPoly (cs : List ℝ) (x : ℝ) : ℝ :=
  match cs with
  | [] => 0
  | c :: rest => c + x * evalPoly rest x

private noncomputable def evalAbsPoly (cs : List ℝ) (r : ℝ) : ℝ :=
  match cs with
  | [] => 0
  | c :: rest => |c| + r * evalAbsPoly rest r

private lemma abs_evalPoly_le (cs : List ℝ) {d r : ℝ} (hd : |d| ≤ r) :
    |evalPoly cs d| ≤ evalAbsPoly cs r := by
  induction cs with
  | nil => simp [evalPoly, evalAbsPoly]
  | cons c rest ih =>
    dsimp [evalPoly, evalAbsPoly]
    have hr : 0 ≤ r := (abs_nonneg d).trans hd
    calc |c + d * evalPoly rest d|
        ≤ |c| + |d * evalPoly rest d| := abs_add_le _ _
      _ = |c| + |d| * |evalPoly rest d| := by rw [abs_mul]
      _ ≤ |c| + r * evalAbsPoly rest r := by gcongr

private lemma nonneg_of_poly_split {p d a₀ a₁ a₂ r R : ℝ} {cs : List ℝ}
    (hp : p = a₀ + a₁ * d + a₂ * d ^ 2 + d ^ 3 * evalPoly cs d)
    (hd : |d| ≤ r) (hR : evalAbsPoly cs r * r ^ 3 ≤ R)
    (hq : 0 ≤ a₀ + a₁ * d + a₂ * d ^ 2 - R) :
    0 ≤ p := by
  have habs : |d ^ 3 * evalPoly cs d| ≤ R := by
    rw [abs_mul, abs_pow]
    have hd3 : |d| ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (abs_nonneg d) hd 3
    have hev : |evalPoly cs d| ≤ evalAbsPoly cs r := abs_evalPoly_le cs hd
    have hmul : |evalPoly cs d| * |d| ^ 3 ≤ evalAbsPoly cs r * r ^ 3 :=
      mul_le_mul hev hd3 (pow_nonneg (abs_nonneg d) 3) ((abs_nonneg _).trans hev)
    rw [mul_comm] at hmul
    exact hmul.trans hR
  have hlb : -R ≤ d ^ 3 * evalPoly cs d := (abs_le.mp habs).1
  linarith only [hp, hlb, hq]

private lemma quad_concave_nonneg {d r a₀ a₁ a₂ R : ℝ} (hd_lo : -r ≤ d) (hd_hi : d ≤ r)
    (ha₂ : a₂ ≤ 0)
    (h_left : 0 ≤ a₀ + a₁ * (-r) + a₂ * r ^ 2 - R)
    (h_right : 0 ≤ a₀ + a₁ * r + a₂ * r ^ 2 - R) :
    0 ≤ a₀ + a₁ * d + a₂ * d ^ 2 - R := by
  have hr2 : d ^ 2 ≤ r ^ 2 := by nlinarith only [hd_lo, hd_hi]
  have h2 : a₂ * r ^ 2 ≤ a₂ * d ^ 2 := mul_le_mul_of_nonpos_left hr2 ha₂
  rcases le_or_gt 0 a₁ with h | h
  · have h1 : a₁ * (-r) ≤ a₁ * d := mul_le_mul_of_nonneg_left hd_lo h
    linarith only [h_left, h1, h2]
  · have h1 : a₁ * r ≤ a₁ * d := mul_le_mul_of_nonpos_left hd_hi h.le
    linarith only [h_right, h1, h2]

private lemma quad_concave_Icc_nonneg {d d_lo d_hi a₀ a₁ a₂ R : ℝ}
    (hd_lo : d_lo ≤ d) (hd_hi : d ≤ d_hi) (h_lt : d_lo < d_hi) (ha₂ : a₂ ≤ 0)
    (h_left : 0 ≤ a₀ + a₁ * d_lo + a₂ * d_lo ^ 2 - R)
    (h_right : 0 ≤ a₀ + a₁ * d_hi + a₂ * d_hi ^ 2 - R) :
    0 ≤ a₀ + a₁ * d + a₂ * d ^ 2 - R := by
  have hid : (a₀ + a₁ * d + a₂ * d ^ 2 - R) * (d_hi - d_lo) =
      (d_hi - d) * (a₀ + a₁ * d_lo + a₂ * d_lo ^ 2 - R) +
      (d - d_lo) * (a₀ + a₁ * d_hi + a₂ * d_hi ^ 2 - R) +
      (-a₂) * (d_hi - d) * (d - d_lo) * (d_hi - d_lo) := by ring
  have h1 : 0 ≤ (d_hi - d) * (a₀ + a₁ * d_lo + a₂ * d_lo ^ 2 - R) :=
    mul_nonneg (sub_nonneg.mpr hd_hi) h_left
  have h2 : 0 ≤ (d - d_lo) * (a₀ + a₁ * d_hi + a₂ * d_hi ^ 2 - R) :=
    mul_nonneg (sub_nonneg.mpr hd_lo) h_right
  have h3 : 0 ≤ (-a₂) * (d_hi - d) * (d - d_lo) * (d_hi - d_lo) := by
    have ha₂_nn : 0 ≤ -a₂ := neg_nonneg.mpr ha₂
    have hlen : 0 ≤ d_hi - d_lo := sub_nonneg.mpr h_lt.le
    have hda : 0 ≤ d_hi - d := sub_nonneg.mpr hd_hi
    have hdb : 0 ≤ d - d_lo := sub_nonneg.mpr hd_lo
    positivity
  have hprod : 0 ≤ (a₀ + a₁ * d + a₂ * d ^ 2 - R) * (d_hi - d_lo) := by
    linarith only [hid, h1, h2, h3]
  exact nonneg_of_mul_nonneg_left hprod (sub_pos.mpr h_lt)

private lemma quad_convex_global_nonneg {d a₀ a₁ a₂ R : ℝ}
    (ha₂ : 0 < a₂)
    (hdisc : 0 ≤ 4 * a₂ * (a₀ - R) - a₁ ^ 2) :
    0 ≤ a₀ + a₁ * d + a₂ * d ^ 2 - R := by
  have hsq : 0 ≤ (2 * a₂ * d + a₁) ^ 2 := sq_nonneg _
  have hid : 4 * a₂ * (a₀ + a₁ * d + a₂ * d ^ 2 - R) =
      (2 * a₂ * d + a₁) ^ 2 + (4 * a₂ * (a₀ - R) - a₁ ^ 2) := by ring
  nlinarith only [hid, hsq, hdisc, ha₂]

private lemma quad_convex_right_nonneg {d r a₀ a₁ a₂ R : ℝ} (hd_lo : -r ≤ d)
    (ha₂ : 0 ≤ a₂) (hslope : 0 ≤ a₁ + 2 * a₂ * (-r))
    (h_left : 0 ≤ a₀ + a₁ * (-r) + a₂ * r ^ 2 - R) :
    0 ≤ a₀ + a₁ * d + a₂ * d ^ 2 - R := by
  have hdiff : (a₀ + a₁ * d + a₂ * d ^ 2 - R) -
      (a₀ + a₁ * (-r) + a₂ * r ^ 2 - R) =
      (d - (-r)) * (a₁ + 2 * a₂ * (-r)) + a₂ * (d - (-r)) ^ 2 := by ring
  have h1 : 0 ≤ (d - (-r)) * (a₁ + 2 * a₂ * (-r)) :=
    mul_nonneg (by linarith only [hd_lo]) hslope
  have h2 : 0 ≤ a₂ * (d - (-r)) ^ 2 := mul_nonneg ha₂ (sq_nonneg _)
  linarith only [hdiff, h1, h2, h_left]

/-! ### 2. Certified Polynomial Inequalities on `[1 / 2, 2 / 3)` -/

private noncomputable def resPolyLoW (w : ℝ) : ℝ :=
  (-(1 / 5)) + 5 * w ^ 2 + (-(77 / 25)) * w ^ 3 + (-(1081 / 500)) * w ^ 6 + (-(19 / 5)) * w ^ 8
    + (11 / 25) * w ^ 9 + (-(1243 / 1250)) * w ^ 12 + (-(299 / 500)) * w ^ 14
    + (121 / 625) * w ^ 15 + (-(3509 / 12500)) * w ^ 18 + (627 / 1250) * w ^ 20
    + (1089 / 12500) * w ^ 26
private noncomputable def resPolyHiW (w : ℝ) : ℝ :=
  (-(172589 / 250000)) + 5 * w ^ 2 + (-(399371 / 100000)) * w ^ 3
    + (-(1776326477921 / 1000000000000)) * w ^ 6 + (-(61 / 20)) * w ^ 8
    + (53349632717 / 100000000000) * w ^ 9 + (-(46031146747339 / 50000000000000)) * w ^ 12
    + (-(10439 / 8000)) * w ^ 14 + (3147628330303 / 10000000000000) * w ^ 15
    + (-(4610206595403001 / 10000000000000000)) * w ^ 18 + (10797 / 20000) * w ^ 20
    + (31329 / 200000) * w ^ 26

private lemma resPolyLoW_nonneg_1 {w : ℝ} (hlo : (707 / 1000 : ℝ) ≤ w)
    (hhi : w ≤ (381 / 500 : ℝ)) :
    0 ≤ resPolyLoW w := by
  set d := w - (3 / 4)
  have hd : |d| ≤ (43 / 1000) := abs_le.mpr ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
  refine nonneg_of_poly_split
    (a₀ := (6096004179180008149 / 11258999068426240000))
    (a₁ := (-(35763334048737716217 / 7036874417766400000)))
    (a₂ := (-(118976145226428058907 / 3518437208883200000)))
    (r := (43 / 1000)) (R := (7421 / 1000000))
    (cs :=
      [(-(9514203560483217161 / 109951162777600000)),
      (-(3291960012271991361 / 21990232555520000)),
      (-(2526501762813609369 / 13743895347200000)), (-(494978917267579493 / 6871947673600000)),
      (188447325289705131 / 429496729600000), (1518022639627473467 / 858993459200000),
      (93977150465908501 / 21474836480000), (458418079981176183 / 53687091200000),
      (11837261312533143 / 838860800000), (17108980997669969 / 838860800000),
      (2742156604291953 / 104857600000), (312914571237173 / 10485760000),
      (98886050189927 / 3276800000), (351329803131087 / 13107200000),
      (33876067531977 / 1638400000), (11206030070851 / 819200000), (7840928403 / 1024000),
      (3656018091 / 1024000), (870358203 / 640000), (26374491 / 64000), (382239 / 4000),
      (127413 / 8000), (42471 / 25000), (1089 / 12500)])
    (by dsimp [d, evalPoly, resPolyLoW]; ring) hd (by norm_num [evalAbsPoly])
    (quad_concave_nonneg (r := (43 / 1000)) (by dsimp [d]; linarith) (by dsimp [d]; linarith)
      (by norm_num) (by norm_num) (by norm_num))
private lemma resPolyLoW_nonneg_2 {w : ℝ} (hlo : (381 / 500 : ℝ) ≤ w)
    (hhi : w ≤ (817 / 1000 : ℝ)) :
    0 ≤ resPolyLoW w := by
  set d := w - (4 / 5)
  have hd : |d| ≤ (19 / 500) := abs_le.mpr ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
  refine nonneg_of_poly_split
    (a₀ := (889284300220924351911 / 4656612873077392578125))
    (a₁ := (-(8562052719176280111016 / 931322574615478515625)))
    (a₂ := (-(367112386581013607627 / 7450580596923828125)))
    (r := (19 / 500)) (R := (7069 / 1000000))
    (cs :=
      [(-(180473299446791699629 / 1490116119384765625)),
      (-(58252140569980768412 / 298023223876953125)),
      (-(49410987784083538766 / 298023223876953125)),
      (63126139194215176819 / 238418579101562500), (4059131613472241248 / 2384185791015625),
      (2414373327128143241 / 476837158203125), (1076203472030985683 / 95367431640625),
      (1985424979640760592 / 95367431640625), (631410826915242488 / 19073486328125),
      (70569378790186561 / 1525878906250), (8725911750095126 / 152587890625),
      (7637402081740117 / 122070312500), (1838694075712373 / 30517578125),
      (309181170290652 / 6103515625), (8990294457078 / 244140625), (4471759853539 / 195312500),
      (117444208728 / 9765625), (102704901387 / 19531250), (3667682304 / 1953125),
      (41678208 / 78125), (1812096 / 15625), (56628 / 3125), (28314 / 15625), (1089 / 12500)])
    (by dsimp [d, evalPoly, resPolyLoW]; ring) hd (by norm_num [evalAbsPoly])
    (quad_concave_Icc_nonneg (d_lo := (-(19 / 500))) (d_hi := (17 / 1000))
      (by dsimp [d]; linarith) (by dsimp [d]; linarith)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
private lemma resPolyHiW_nonpos_1 {w : ℝ} (hlo : (707 / 1000 : ℝ) ≤ w)
    (hhi : w ≤ (381 / 500 : ℝ)) :
    0 ≤ -resPolyHiW w := by
  set d := w - (3 / 4)
  have hd : |d| ≤ (43 / 1000) := abs_le.mpr ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
  refine nonneg_of_poly_split
    (a₀ := (8494470737220844307824461371 / 43980465111040000000000000000))
    (a₁ := (29549467156519437031048963413 / 5497558138880000000000000000))
    (a₂ := (86662441256178544690331716207 / 2748779069440000000000000000))
    (r := (43 / 1000)) (R := (57 / 8000))
    (cs :=
      [(7054474606453069556121730021 / 85899345920000000000000000),
      (2789395660008927689036879421 / 17179869184000000000000000),
      (2754271867553652158563165749 / 10737418240000000000000000),
      (1289633216548072321751101393 / 5368709120000000000000000),
      (-(78760651018468206477885951 / 335544320000000000000000)),
      (-(1226151499774379940070718287 / 671088640000000000000000)),
      (-(90618212316162095691494081 / 16777216000000000000000)),
      (-(491293186626031233432402843 / 41943040000000000000000)),
      (-(13730025713164564872547323 / 655360000000000000000)),
      (-(21124349710026104560938829 / 655360000000000000000)),
      (-(3551977629279329681565933 / 81920000000000000000)),
      (-(419438183593982891789473 / 8192000000000000000)),
      (-(135535329497628848692747 / 2560000000000000000)),
      (-(487874006886418869249747 / 10240000000000000000)),
      (-(47364153246852020567397 / 1280000000000000000)),
      (-(15716560028060853192311 / 640000000000000000)), (-(225483517683 / 16384000)),
      (-(105172572171 / 16384000)), (-(25038982683 / 10240000)), (-(758757051 / 1024000)),
      (-(10996479 / 64000)), (-(3665493 / 128000)), (-(1221831 / 400000)), (-(31329 / 200000))])
    (by dsimp [d, evalPoly, resPolyHiW]; ring) hd (by norm_num [evalAbsPoly])
    (quad_convex_right_nonneg (r := (43 / 1000))
      (by dsimp [d]; linarith) (by norm_num) (by norm_num) (by norm_num))
private lemma resPolyHiW_nonpos_2 {w : ℝ} (hlo : (381 / 500 : ℝ) ≤ w)
    (hhi : w ≤ (817 / 1000 : ℝ)) :
    0 ≤ -resPolyHiW w := by
  set d := w - (4 / 5)
  have hd : |d| ≤ (19 / 500) := abs_le.mpr ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
  refine nonneg_of_poly_split
    (a₀ := (5141606620618407384991341 / 9313225746154785156250000))
    (a₁ := (1074900378959540802080342 / 116415321826934814453125))
    (a₂ := (17368217586710348101756753 / 372529029846191406250000))
    (r := (19 / 500)) (R := (359 / 50000))
    (cs :=
      [(18107801037979307712771133 / 149011611938476562500000),
      (11130170265528943984556387 / 47683715820312500000000),
      (28430281461236651546143459 / 95367431640625000000000),
      (-(6939735130892309988012511 / 152587890625000000000000)),
      (-(400515677290549021996573 / 238418579101562500000)),
      (-(4674823359016100713204589 / 762939453125000000000)),
      (-(1862234118567729854297617 / 122070312500000000000)),
      (-(465105936657364774277077 / 15258789062500000000)),
      (-(314938119510194258929903 / 6103515625000000000)),
      (-(1478460854257626051494357 / 19531250000000000000)),
      (-(23695050580498528658831 / 244140625000000000)),
      (-(4252765989585676600229 / 39062500000000000)),
      (-(16642382182471767153847 / 156250000000000000)),
      (-(1411993853985378860847 / 15625000000000000)),
      (-(412504218233134172991 / 6250000000000000)),
      (-(411228184685897396999 / 10000000000000000)), (-(422224970901 / 19531250)),
      (-(2954562577557 / 312500000)), (-(6594629184 / 1953125)), (-(74938968 / 78125)),
      (-(3258216 / 15625)), (-(407277 / 12500)), (-(407277 / 125000)), (-(31329 / 200000))])
    (by dsimp [d, evalPoly, resPolyHiW]; ring) hd (by norm_num [evalAbsPoly])
    (quad_convex_global_nonneg (by norm_num) (by norm_num))

private noncomputable def pRadLo (t : ℝ) : ℝ :=
  901 / 1000 - 7 / 10 * (t - 1 / 2) - 37 / 20 * (t - 1 / 2) ^ 2
private noncomputable def pRadHi (t : ℝ) : ℝ :=
  903 / 1000 - 7 / 10 * (t - 1 / 2) - 7 / 4 * (t - 1 / 2) ^ 2
/-- Linear lower bound `uLo` for `√t` on `[1 / 2, 2 / 3)`. -/
noncomputable def uLo (t : ℝ) : ℝ := 707 / 1000 + 13 / 20 * (t - 1 / 2)
/-- Certified helper `uHi` for `[1 / 2, 2 / 3)` partial-majorant bounds. -/
noncomputable def uHi (t : ℝ) : ℝ := 708 / 1000 + 71 / 100 * (t - 1 / 2)

-- half1
/-- Certified helper `q1Lo1` for `[1 / 2, 2 / 3)` partial-majorant bounds. -/
noncomputable def q1Lo1 (t : ℝ) : ℝ :=
  (279 / 250) + (607 / 500) * (t - (13 / 24)) + (2599 / 500) * (t - (13 / 24)) ^ 2
/-- Certified helper `q1Hi1` for `[1 / 2, 2 / 3)` partial-majorant bounds. -/
noncomputable def q1Hi1 (t : ℝ) : ℝ :=
  (1133 / 1000) + (643 / 500) * (t - (13 / 24)) + (2753 / 500) * (t - (13 / 24)) ^ 2
private lemma rad_ge_pRadLo_1 {t : ℝ} (hlo : (1 / 2 : ℝ) ≤ t)
    (hhi : t ≤ (7 / 12 : ℝ)) :
    0 ≤ 1 - 5 * t ^ 4 + 4 * t ^ 5 - pRadLo t ^ 2 := by
  set d := t - (13 / 24)
  have hd : |d| ≤ (1 / 24) := abs_le.mpr ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
  refine nonneg_of_poly_split
    (a₀ := (395295293 / 248832000000))
    (a₁ := (561299 / 20736000))
    (a₂ := (339343 / 8640000))
    (r := (1 / 24)) (R := (173 / 1000000))
    (cs :=
      [(-(3251 / 1440)), (2893 / 1200), 4])
    (by dsimp [d, evalPoly, pRadLo]; ring) hd (by norm_num [evalAbsPoly])
    (quad_convex_right_nonneg (r := (1 / 24))
      (by dsimp [d]; linarith) (by norm_num) (by norm_num) (by norm_num))
private lemma rad_le_pRadHi_1 {t : ℝ} (hlo : (1 / 2 : ℝ) ≤ t)
    (hhi : t ≤ (7 / 12 : ℝ)) :
    0 ≤ pRadHi t ^ 2 - (1 - 5 * t ^ 4 + 4 * t ^ 5) := by
  set d := t - (13 / 24)
  have hd : |d| ≤ (1 / 24) := abs_le.mpr ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
  refine nonneg_of_poly_split
    (a₀ := (545492563 / 248832000000))
    (a₁ := (-(1686751 / 103680000)))
    (a₂ := (194701 / 1728000))
    (r := (1 / 24)) (R := (159 / 1000000))
    (cs :=
      [(2963 / 1440), (-(133 / 48)), (-4 : ℝ)])
    (by dsimp [d, evalPoly, pRadHi]; ring) hd (by norm_num [evalAbsPoly])
    (quad_convex_global_nonneg (by norm_num) (by norm_num))
private lemma q1Lo1_cert {t : ℝ} (hlo : (1 / 2 : ℝ) ≤ t)
    (hhi : t ≤ (7 / 12 : ℝ)) :
    0 ≤ 2 * (1 + 4 / 5 * t ^ 4 * uLo t - (1 - 4 / 5 * t ^ 3) * t ^ 3) -
      q1Lo1 t * (1 + (1 - 4 / 5 * t ^ 3)) * pRadHi t := by
  set d := t - (13 / 24)
  have hd : |d| ≤ (1 / 24) := abs_le.mpr ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
  refine nonneg_of_poly_split
    (a₀ := (13478506091 / 3732480000000))
    (a₁ := (-(10629164633 / 2488320000000)))
    (a₂ := (-(21319171961 / 2488320000000)))
    (r := (1 / 24)) (R := (1647 / 1000000))
    (cs :=
      [(2248623349967 / 103680000000), (54032607203 / 2160000000), (-(666512557 / 90000000)),
      (-(4632709 / 300000)), (-(18193 / 2500))])
    (by dsimp [d, evalPoly, uLo, q1Lo1, pRadHi]; ring) hd (by norm_num [evalAbsPoly])
    (quad_concave_nonneg (r := (1 / 24)) (by dsimp [d]; linarith) (by dsimp [d]; linarith)
      (by norm_num) (by norm_num) (by norm_num))
private lemma q1Hi1_cert {t : ℝ} (hlo : (1 / 2 : ℝ) ≤ t)
    (hhi : t ≤ (7 / 12 : ℝ)) :
    0 ≤ q1Hi1 t * (1 + (1 - 4 / 5 * t ^ 3)) * pRadLo t -
      2 * (1 + 4 / 5 * (967 / 1000) * t ^ 4 * uHi t -
        (967 / 1000) ^ 2 * (1 - 4 / 5 * t ^ 3) * t ^ 3) := by
  set d := t - (13 / 24)
  have hd : |d| ≤ (1 / 24) := abs_le.mpr ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
  refine nonneg_of_poly_split
    (a₀ := (521109839711 / 119439360000000))
    (a₁ := (-(917054339 / 155520000000)))
    (a₂ := (-(25816989211 / 2488320000000)))
    (r := (1 / 24)) (R := (1721 / 1000000))
    (cs :=
      [(-(2348901730703 / 103680000000)), (-(56980760477 / 2160000000)),
      (823322161 / 90000000), (130586257 / 7500000), (101861 / 12500)])
    (by dsimp [d, evalPoly, uHi, q1Hi1, pRadLo]; ring) hd (by norm_num [evalAbsPoly])
    (quad_concave_nonneg (r := (1 / 24)) (by dsimp [d]; linarith) (by dsimp [d]; linarith)
      (by norm_num) (by norm_num) (by norm_num))
/-- Certified helper `Q2QuadT1` for `[1 / 2, 2 / 3)` partial-majorant bounds. -/
noncomputable def Q2QuadT1 (t : ℝ) : ℝ :=
  (642 / 625) + (953 / 2500) * (t - (13 / 24)) + (7623 / 5000) * (t - (13 / 24)) ^ 2
/-- Certified helper `Q2QuadT1_cert` for `[1 / 2, 2 / 3)` partial-majorant bounds. -/
theorem Q2QuadT1_cert {t : ℝ} (hlo : (1 / 2 : ℝ) ≤ t)
    (hhi : t ≤ (7 / 12 : ℝ)) :
    0 ≤ (q1Lo1 t + (5 - 5 * (q1Hi1 t * (1 + (1 + 59 / 100 * t ^ 3)) / 2) ^ 2 +
        5 * (q1Lo1 t * (1 + (1 + 11 / 25 * t ^ 3)) / 2) ^ 2 * t ^ 4 -
        7 * (59 / 100 * t ^ 3) * t * uHi t -
        2 * (4 * (1 + 59 / 100 * t ^ 3) - 1 - (1 + 11 / 25 * t ^ 3) ^ 2) * t ^ 3 -
        (1 + 59 / 100 * t ^ 3) ^ 2 * t ^ 6) / 20) *
      (1 + (1 + 11 / 25 * t ^ 3)) / 2 - Q2QuadT1 t := by
  set d := t - (13 / 24)
  have hd : |d| ≤ (1 / 24) := abs_le.mpr ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
  refine nonneg_of_poly_split
    (a₀ := (6935788178572895533056272021 / 15776790092376440832000000000000))
    (a₁ := (988197307366005882894277 / 219122084616339456000000000000))
    (a₂ := (-(3154151448815859611854153 / 109561042308169728000000000000)))
    (r := (1 / 24)) (R := (53 / 250000))
    (cs :=
      [(-(150796273606800734047927510237 / 54780521154084864000000000000)),
      (-(2638150506361808820055051757 / 876488338465357824000000000)),
      (12178180135509445162422366763 / 913008685901414400000000000),
      (311146364448234980718135361 / 10567230160896000000000000),
      (197277959967600409582113901 / 3962711310336000000000000),
      (20294627433609139784812541 / 330225942528000000000000),
      (18556486424626324357097 / 305764761600000000000),
      (2505607035548141772001 / 47775744000000000000),
      (73675269582645375577 / 1990656000000000000), (7625012783982010523 / 331776000000000000),
      (510624993589278161 / 41472000000000000), (905486074813133 / 172800000000000),
      (7654358628477 / 4000000000000), (1620207443723 / 3000000000000),
      (8990640131 / 125000000000)])
    (by dsimp [d, evalPoly, q1Lo1, q1Hi1, uHi, Q2QuadT1]; ring) hd (by norm_num [evalAbsPoly])
    (quad_concave_nonneg (r := (1 / 24)) (by dsimp [d]; linarith) (by dsimp [d]; linarith)
      (by norm_num) (by norm_num) (by norm_num))
/-- Certified helper `Q2QuadW1` for `[1 / 2, 2 / 3)` partial-majorant bounds. -/
noncomputable def Q2QuadW1 (w : ℝ) : ℝ :=
  (5131 / 5000) + (9457 / 10000) * (w - (6 / 7)) + (113287 / 10000) * (w - (6 / 7)) ^ 2
/-- Certified helper `Q2QuadW1_cert` for `[1 / 2, 2 / 3)` partial-majorant bounds. -/
theorem Q2QuadW1_cert {w : ℝ} (hlo : (84089 / 100000 : ℝ) ≤ w)
    (hhi : w ≤ (17479 / 20000 : ℝ)) :
    0 ≤ Q2QuadT1 (w ^ 4) - Q2QuadW1 w := by
  set d := w - (6 / 7)
  have hd : |d| ≤ (2353 / 140000) := abs_le.mpr ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
  refine nonneg_of_poly_split
    (a₀ := (224837107 / 790601280000))
    (a₁ := (-(5713 / 1176490000)))
    (a₂ := (557 / 24010000))
    (r := (2353 / 140000)) (R := (173 / 1000000))
    (cs :=
      [(30137133 / 857500), (55208719 / 980000), (235224 / 4375), (19602 / 625), (6534 / 625),
      (7623 / 5000)])
    (by dsimp [d, evalPoly, Q2QuadT1, Q2QuadW1]; ring) hd (by norm_num [evalAbsPoly])
    (quad_convex_global_nonneg (by norm_num) (by norm_num))
/-- Certified helper `epLoW1` for `[1 / 2, 2 / 3)` partial-majorant bounds. -/
noncomputable def epLoW1 (w : ℝ) : ℝ :=
  (10689 / 10000) + (1211 / 1250) * (w - (6 / 7)) + (62163 / 10000) * (w - (6 / 7)) ^ 2
/-- Certified helper `epHiW1` for `[1 / 2, 2 / 3)` partial-majorant bounds. -/
noncomputable def epHiW1 (w : ℝ) : ℝ :=
  (10931 / 10000) + (1299 / 1000) * (w - (6 / 7)) + (41677 / 5000) * (w - (6 / 7)) ^ 2
/-- Certified helper `epLoW1_cert` for `[1 / 2, 2 / 3)` partial-majorant bounds. -/
theorem epLoW1_cert {w : ℝ} (hlo : (84089 / 100000 : ℝ) ≤ w)
    (hhi : w ≤ (17479 / 20000 : ℝ)) :
    0 ≤ (1 + 11 / 25 * w ^ 12) - epLoW1 w := by
  set d := w - (6 / 7)
  have hd : |d| ≤ (2353 / 140000) := abs_le.mpr ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
  refine nonneg_of_poly_split
    (a₀ := (41195396911 / 138412872010000))
    (a₁ := (-(82116173 / 2471658428750)))
    (a₂ := (-(131393187 / 2824752490000)))
    (r := (2353 / 140000)) (R := (121 / 1000000))
    (cs :=
      [(4877604864 / 201768035), (1829101824 / 28824005), (2438802432 / 20588575),
      (67744512 / 420175), (67744512 / 420175), (1411344 / 12005), (104544 / 1715),
      (26136 / 1225), (792 / 175), (11 / 25)])
    (by dsimp [d, evalPoly, epLoW1]; ring) hd (by norm_num [evalAbsPoly])
    (quad_concave_nonneg (r := (2353 / 140000)) (by dsimp [d]; linarith) (by dsimp [d]; linarith)
      (by norm_num) (by norm_num) (by norm_num))
/-- Certified helper `epHiW1_cert` for `[1 / 2, 2 / 3)` partial-majorant bounds. -/
theorem epHiW1_cert {w : ℝ} (hlo : (84089 / 100000 : ℝ) ≤ w)
    (hhi : w ≤ (17479 / 20000 : ℝ)) :
    0 ≤ epHiW1 w - (1 + 59 / 100 * w ^ 12) := by
  set d := w - (6 / 7)
  have hd : |d| ≤ (2353 / 140000) := abs_le.mpr ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
  refine nonneg_of_poly_split
    (a₀ := (43222601731 / 138412872010000))
    (a₁ := (-(55717323 / 1977326743000)))
    (a₂ := (-(43514627 / 1412376245000)))
    (r := (2353 / 140000)) (R := (81 / 500000))
    (cs :=
      [(-(6540424704 / 201768035)), (-(2452659264 / 28824005)), (-(3270212352 / 20588575)),
      (-(90839232 / 420175)), (-(90839232 / 420175)), (-(1892484 / 12005)), (-(140184 / 1715)),
      (-(35046 / 1225)), (-(1062 / 175)), (-(59 / 100))])
    (by dsimp [d, evalPoly, epHiW1]; ring) hd (by norm_num [evalAbsPoly])
    (quad_concave_nonneg (r := (2353 / 140000)) (by dsimp [d]; linarith) (by dsimp [d]; linarith)
      (by norm_num) (by norm_num) (by norm_num))
/-- Certified helper `slope_cert_1` for `[1 / 2, 2 / 3)` partial-majorant bounds. -/
theorem slope_cert_1 {w : ℝ} (hlo : (84089 / 100000 : ℝ) ≤ w)
    (hhi : w ≤ (17479 / 20000 : ℝ)) :
    0 ≤ (epLoW1 w * Q2QuadW1 w) ^ 2 * (1 - 5 * w ^ 8 + 4 * w ^ 10) -
      (epLoW1 w * (1 - 47 / 50 * w ^ 3) + 47 / 50 * w ^ 3 - (47 / 50) ^ 2 * w ^ 6) ^ 2 := by
  set d := w - (6 / 7)
  have hd : |d| ≤ (2353 / 140000) := abs_le.mpr ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
  refine nonneg_of_poly_split
    (a₀ := (738110439832515373525977 / 34603218002500000000000000))
    (a₁ := (1972706797993503868155261 / 4943316857500000000000000))
    (a₂ := (9622573676075802613088733 / 2824752490000000000000000))
    (r := (2353 / 140000)) (R := (109 / 250000))
    (cs :=
      [(-(18033851937133206987222811 / 201768035000000000000000)),
      (-(7174326812151601202616141 / 57648010000000000000000)),
      (-(84087501811314883785199 / 1801500312500000000000)),
      (2893059199779291799715643573 / 403536070000000000000000),
      (7613674248055658577218913857 / 201768035000000000000000),
      (85688801832081295176956794177 / 564950498000000000000000),
      (44150359777272279473140074059 / 100884017500000000000000),
      (58671733014625005569259756143 / 57648010000000000000000),
      (7778335819868377193489957663 / 4117715000000000000000),
      (93868349811754729939781143 / 33614000000000000000),
      (9661760392770736729719939 / 3001250000000000000),
      (9580273655906566885292379 / 3430000000000000000),
      (2981167272961614227324683 / 1715000000000000000),
      (355008435091909006048399 / 490000000000000000),
      (1570885854524308460079 / 8750000000000000), (49593422823090167961 / 2500000000000000)])
    (by dsimp [d, evalPoly, epLoW1, Q2QuadW1]; ring) hd (by norm_num [evalAbsPoly])
    (quad_convex_global_nonneg (by norm_num) (by norm_num))
/-- Certified helper `res_cert_1` for `[1 / 2, 2 / 3)` partial-majorant bounds. -/
theorem res_cert_1 {w : ℝ} (hlo : (84089 / 100000 : ℝ) ≤ w)
    (hhi : w ≤ (17479 / 20000 : ℝ)) :
    0 ≤ -(5 * epHiW1 w ^ 2 * w ^ 8 -
      5 * epLoW1 w ^ 2 * (Q2QuadW1 w ^ 2 - 1) * (1 - w ^ 8) -
      7 * (47 / 50) * (epLoW1 w - 1) * epLoW1 w * w ^ 3 -
      2 * (47 / 50) ^ 2 * (4 * epLoW1 w - 1 - epLoW1 w ^ 2) * w ^ 6 +
      (epHiW1 w - 1) * w ^ 9 - (47 / 50) ^ 4 * w ^ 16) := by
  set d := w - (6 / 7)
  have hd : |d| ≤ (2353 / 140000) := abs_le.mpr ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
  refine nonneg_of_poly_split
    (a₀ := (1054549542585899817829381797 / 3323293056960100000000000000))
    (a₁ := (12039663553157789171359546077 / 2373780754971500000000000000))
    (a₂ := (63955339859540178843994434237 / 1356446145698000000000000000))
    (r := (2353 / 140000)) (R := (2671 / 1000000))
    (cs :=
      [(-(7023501489008676558941992813 / 13841287201000000000000000)),
      (-(11544362953606622974625097003 / 3954653486000000000000000)),
      (-(337274609118828735897997999 / 17654703062500000000000)),
      (-(5094453902428505601329276043 / 80707214000000000000000)),
      (-(8013826194725235112850645887 / 40353607000000000000000)),
      (-(5169127215103315769746795547 / 11529602000000000000000)),
      (-(366546776278551695620705409 / 411771500000000000000)),
      (-(46552242915698309647941131 / 33614000000000000000)),
      (-(4177450123512823989581131 / 2401000000000000000)),
      (-(233282426502763960350177 / 137200000000000000)),
      (-(1073167430234774052593 / 875000000000000)),
      (-(59437789406187459397603 / 98000000000000000)),
      (-(1273250365685607452313 / 7000000000000000)),
      (-(49591861325170167961 / 2000000000000000))])
    (by dsimp [d, evalPoly, epHiW1, epLoW1, Q2QuadW1]; ring) hd (by norm_num [evalAbsPoly])
    (quad_convex_global_nonneg (by norm_num) (by norm_num))

-- half2
/-- Certified helper `q1Lo2` for `[1 / 2, 2 / 3)` partial-majorant bounds. -/
noncomputable def q1Lo2 (t : ℝ) : ℝ :=
  (1261 / 1000) + (2457 / 1000) * (t - (5 / 8)) + (1308 / 125) * (t - (5 / 8)) ^ 2
/-- Certified helper `q1Hi2` for `[1 / 2, 2 / 3)` partial-majorant bounds. -/
noncomputable def q1Hi2 (t : ℝ) : ℝ :=
  (129 / 100) + (2599 / 1000) * (t - (5 / 8)) + (11051 / 1000) * (t - (5 / 8)) ^ 2
private lemma rad_ge_pRadLo_2 {t : ℝ} (hlo : (7 / 12 : ℝ) ≤ t)
    (hhi : t ≤ (2 / 3 : ℝ)) :
    0 ≤ 1 - 5 * t ^ 4 + 4 * t ^ 5 - pRadLo t ^ 2 := by
  set d := t - (5 / 8)
  have hd : |d| ≤ (1 / 24) := abs_le.mpr ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
  refine nonneg_of_poly_split
    (a₀ := (3013551 / 1024000000))
    (a₁ := (-(8799 / 1280000)))
    (a₂ := (-(128491 / 320000)))
    (r := (1 / 24)) (R := (99 / 1000000))
    (cs :=
      [(-(941 / 800)), (1631 / 400), 4])
    (by dsimp [d, evalPoly, pRadLo]; ring) hd (by norm_num [evalAbsPoly])
    (quad_concave_nonneg (r := (1 / 24)) (by dsimp [d]; linarith) (by dsimp [d]; linarith)
      (by norm_num) (by norm_num) (by norm_num))
private lemma rad_le_pRadHi_2 {t : ℝ} (hlo : (7 / 12 : ℝ) ≤ t)
    (hhi : t ≤ (2 / 3 : ℝ)) :
    0 ≤ pRadHi t ^ 2 - (1 - 5 * t ^ 4 + 4 * t ^ 5) := by
  set d := t - (5 / 8)
  have hd : |d| ≤ (1 / 24) := abs_le.mpr ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
  refine nonneg_of_poly_split
    (a₀ := (2723841 / 1024000000))
    (a₁ := (48639 / 1280000))
    (a₂ := (31263 / 64000))
    (r := (1 / 24)) (R := (77 / 1000000))
    (cs :=
      [(137 / 160), (-(71 / 16)), (-4 : ℝ)])
    (by dsimp [d, evalPoly, pRadHi]; ring) hd (by norm_num [evalAbsPoly])
    (quad_convex_global_nonneg (by norm_num) (by norm_num))
private lemma q1Lo2_cert {t : ℝ} (hlo : (7 / 12 : ℝ) ≤ t)
    (hhi : t ≤ (2 / 3 : ℝ)) :
    0 ≤ 2 * (1 + 4 / 5 * t ^ 4 * uLo t - (1 - 4 / 5 * t ^ 3) * t ^ 3) -
      q1Lo2 t * (1 + (1 - 4 / 5 * t ^ 3)) * pRadHi t := by
  set d := t - (5 / 8)
  have hd : |d| ≤ (1 / 24) := abs_le.mpr ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
  refine nonneg_of_poly_split
    (a₀ := (24224689 / 4096000000))
    (a₁ := (-(50373187 / 4096000000)))
    (a₂ := (-(6265559 / 512000000)))
    (r := (1 / 24)) (R := (3387 / 1000000))
    (cs :=
      [(7237539939 / 160000000), (727279121 / 20000000), (-(159173907 / 5000000)),
      (-(970751 / 25000)), (-(9156 / 625))])
    (by dsimp [d, evalPoly, uLo, q1Lo2, pRadHi]; ring) hd (by norm_num [evalAbsPoly])
    (quad_concave_nonneg (r := (1 / 24)) (by dsimp [d]; linarith) (by dsimp [d]; linarith)
      (by norm_num) (by norm_num) (by norm_num))
private lemma q1Hi2_cert {t : ℝ} (hlo : (7 / 12 : ℝ) ≤ t)
    (hhi : t ≤ (2 / 3 : ℝ)) :
    0 ≤ q1Hi2 t * (1 + (1 - 4 / 5 * t ^ 3)) * pRadLo t -
      2 * (1 + 4 / 5 * (967 / 1000) * t ^ 4 * uHi t -
        (967 / 1000) ^ 2 * (1 - 4 / 5 * t ^ 3) * t ^ 3) := by
  set d := t - (5 / 8)
  have hd : |d| ≤ (1 / 24) := abs_le.mpr ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
  refine nonneg_of_poly_split
    (a₀ := (38538463 / 6553600000))
    (a₁ := (-(45552867 / 4096000000)))
    (a₂ := (-(64014473 / 4096000000)))
    (r := (1 / 24)) (R := (223 / 62500))
    (cs :=
      [(-(24387126833 / 512000000)), (-(6146451093 / 160000000)), (726595439 / 20000000),
      (216471663 / 5000000), (408887 / 25000)])
    (by dsimp [d, evalPoly, uHi, q1Hi2, pRadLo]; ring) hd (by norm_num [evalAbsPoly])
    (quad_concave_nonneg (r := (1 / 24)) (by dsimp [d]; linarith) (by dsimp [d]; linarith)
      (by norm_num) (by norm_num) (by norm_num))
/-- Certified helper `Q2QuadT2` for `[1 / 2, 2 / 3)` partial-majorant bounds. -/
noncomputable def Q2QuadT2 (t : ℝ) : ℝ :=
  (427 / 400) + (6917 / 10000) * (t - (5 / 8)) + (1387 / 625) * (t - (5 / 8)) ^ 2
/-- Certified helper `Q2QuadT2_cert` for `[1 / 2, 2 / 3)` partial-majorant bounds. -/
theorem Q2QuadT2_cert {t : ℝ} (hlo : (7 / 12 : ℝ) ≤ t)
    (hhi : t ≤ (2 / 3 : ℝ)) :
    0 ≤ (q1Lo2 t + (5 - 5 * (q1Hi2 t * (1 + (1 + 59 / 100 * t ^ 3)) / 2) ^ 2 +
        5 * (q1Lo2 t * (1 + (1 + 11 / 25 * t ^ 3)) / 2) ^ 2 * t ^ 4 -
        7 * (59 / 100 * t ^ 3) * t * uHi t -
        2 * (4 * (1 + 59 / 100 * t ^ 3) - 1 - (1 + 11 / 25 * t ^ 3) ^ 2) * t ^ 3 -
        (1 + 59 / 100 * t ^ 3) ^ 2 * t ^ 6) / 20) *
      (1 + (1 + 11 / 25 * t ^ 3)) / 2 - Q2QuadT2 t := by
  set d := t - (5 / 8)
  have hd : |d| ≤ (1 / 24) := abs_le.mpr ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
  refine nonneg_of_poly_split
    (a₀ := (2316578642519321 / 2814749767106560000))
    (a₁ := (-(16031231089269 / 879609302220800000)))
    (a₂ := (-(178968958907449 / 17592186044416000000)))
    (r := (1 / 24)) (R := (167 / 250000))
    (cs :=
      [(-(19305327415035321289 / 2199023255552000000)),
      (-(992759118898035153 / 137438953472000000)),
      (30469311344378788671 / 429496729600000000), (18009432504595654741 / 107374182400000000),
      (19226996576151216369 / 67108864000000000), (3759523458919145767 / 10485760000000000),
      (476576723457778577 / 1310720000000000), (1021789051585764149 / 3276800000000000),
      (453196306287243529 / 2048000000000000), (17404054738554727 / 128000000000000),
      (224296944147243 / 3200000000000), (116717288920947 / 4000000000000),
      (5037784032347 / 500000000000), (19571302179 / 7812500000), (142322499 / 488281250)])
    (by dsimp [d, evalPoly, q1Lo2, q1Hi2, uHi, Q2QuadT2]; ring) hd (by norm_num [evalAbsPoly])
    (quad_concave_nonneg (r := (1 / 24)) (by dsimp [d]; linarith) (by dsimp [d]; linarith)
      (by norm_num) (by norm_num) (by norm_num))
/-- Certified helper `Q2QuadW2` for `[1 / 2, 2 / 3)` partial-majorant bounds. -/
noncomputable def Q2QuadW2 (w : ℝ) : ℝ :=
  (5333 / 5000) + (1209 / 625) * (w - (8 / 9)) + (20779 / 1000) * (w - (8 / 9)) ^ 2
/-- Certified helper `Q2QuadW2_cert` for `[1 / 2, 2 / 3)` partial-majorant bounds. -/
theorem Q2QuadW2_cert {w : ℝ} (hlo : (87393 / 100000 : ℝ) ≤ w)
    (hhi : w ≤ (90361 / 100000 : ℝ)) :
    0 ≤ Q2QuadT2 (w ^ 4) - Q2QuadW2 w := by
  set d := w - (8 / 9)
  have hd : |d| ≤ (13463 / 900000) := abs_le.mpr ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
  refine nonneg_of_poly_split
    (a₀ := (1424011349 / 3443737680000))
    (a₁ := (67087 / 2989355625))
    (a₂ := (-(50599 / 2657205000)))
    (r := (13463 / 900000)) (R := (53 / 250000))
    (cs :=
      [(454383338 / 7381125), (6226270537 / 65610000), (39768064 / 455625), (2485504 / 50625),
      (88768 / 5625), (1387 / 625)])
    (by dsimp [d, evalPoly, Q2QuadT2, Q2QuadW2]; ring) hd (by norm_num [evalAbsPoly])
    (quad_concave_nonneg (r := (13463 / 900000)) (by dsimp [d]; linarith) (by dsimp [d]; linarith)
      (by norm_num) (by norm_num) (by norm_num))
/-- Certified helper `epLoW2` for `[1 / 2, 2 / 3)` partial-majorant bounds. -/
noncomputable def epLoW2 (w : ℝ) : ℝ :=
  (2767 / 2500) + (14453 / 10000) * (w - (8 / 9)) + (22357 / 2500) * (w - (8 / 9)) ^ 2
/-- Certified helper `epHiW2` for `[1 / 2, 2 / 3)` partial-majorant bounds. -/
noncomputable def epHiW2 (w : ℝ) : ℝ :=
  (143 / 125) + (969 / 500) * (w - (8 / 9)) + (59957 / 5000) * (w - (8 / 9)) ^ 2
/-- Certified helper `epLoW2_cert` for `[1 / 2, 2 / 3)` partial-majorant bounds. -/
theorem epLoW2_cert {w : ℝ} (hlo : (87393 / 100000 : ℝ) ≤ w)
    (hhi : w ≤ (90361 / 100000 : ℝ)) :
    0 ≤ (1 + 11 / 25 * w ^ 12) - epLoW2 w := by
  set d := w - (8 / 9)
  have hd : |d| ≤ (13463 / 900000) := abs_le.mpr ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
  refine nonneg_of_poly_split
    (a₀ := (182738169173 / 706073841202500))
    (a₁ := (-(636023759 / 104603532030000)))
    (a₂ := (-(127476919 / 2905653667500)))
    (r := (13463 / 900000)) (R := (59 / 500000))
    (cs :=
      [(64961380352 / 1937102445), (2030043136 / 23914845), (2030043136 / 13286025),
      (888143872 / 4428675), (31719424 / 164025), (495616 / 3645), (247808 / 3645),
      (15488 / 675), (352 / 75), (11 / 25)])
    (by dsimp [d, evalPoly, epLoW2]; ring) hd (by norm_num [evalAbsPoly])
    (quad_concave_nonneg (r := (13463 / 900000)) (by dsimp [d]; linarith) (by dsimp [d]; linarith)
      (by norm_num) (by norm_num) (by norm_num))
/-- Certified helper `epHiW2_cert` for `[1 / 2, 2 / 3)` partial-majorant bounds. -/
theorem epHiW2_cert {w : ℝ} (hlo : (87393 / 100000 : ℝ) ≤ w)
    (hhi : w ≤ (90361 / 100000 : ℝ)) :
    0 ≤ epHiW2 w - (1 + 59 / 100 * w ^ 12) := by
  set d := w - (8 / 9)
  have hd : |d| ≤ (13463 / 900000) := abs_le.mpr ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
  refine nonneg_of_poly_split
    (a₀ := (15670247378 / 35303692060125))
    (a₁ := (-(40564853 / 5230176601500)))
    (a₂ := (-(133600681 / 5811307335000)))
    (r := (13463 / 900000)) (R := (79 / 500000))
    (cs :=
      [(-(87107305472 / 1937102445)), (-(2722103296 / 23914845)), (-(2722103296 / 13286025)),
      (-(1190920192 / 4428675)), (-(42532864 / 164025)), (-(664576 / 3645)),
      (-(332288 / 3645)), (-(20768 / 675)), (-(472 / 75)), (-(59 / 100))])
    (by dsimp [d, evalPoly, epHiW2]; ring) hd (by norm_num [evalAbsPoly])
    (quad_concave_nonneg (r := (13463 / 900000)) (by dsimp [d]; linarith) (by dsimp [d]; linarith)
      (by norm_num) (by norm_num) (by norm_num))
/-- Certified helper `slope_cert_2` for `[1 / 2, 2 / 3)` partial-majorant bounds. -/
theorem slope_cert_2 {w : ℝ} (hlo : (87393 / 100000 : ℝ) ≤ w)
    (hhi : w ≤ (90361 / 100000 : ℝ)) :
    0 ≤ (epLoW2 w * Q2QuadW2 w) ^ 2 * (1 - 5 * w ^ 8 + 4 * w ^ 10) -
      (epLoW2 w * (1 - 47 / 50 * w ^ 3) + 47 / 50 * w ^ 3 - (47 / 50) ^ 2 * w ^ 6) ^ 2 := by
  set d := w - (8 / 9)
  have hd : |d| ≤ (13463 / 900000) := abs_le.mpr ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
  refine nonneg_of_poly_split
    (a₀ := (1498363813530571423727417 / 44129615075156250000000000))
    (a₁ := (366327497629943861211301 / 653772075187500000000000))
    (a₂ := (386205284052252650796109 / 1743392200500000000000000))
    (r := (13463 / 900000)) (R := (577 / 1000000))
    (cs :=
      [(-(20461250384643852750979067 / 121068902812500000000000)),
      (-(142721060699367816667904497 / 871696100250000000000000)),
      (121219157938466573607704063 / 121068902812500000000000),
      (265682797386354671317531809497 / 8716961002500000000000000),
      (38144491048539222311755043701 / 217924025062500000000000),
      (433613461712743111486214609923 / 544810062656250000000000),
      (62562176116302698430281005997 / 24213780562500000000000),
      (80050235594284768764209241971 / 11957422500000000000000),
      (6746483443298970713074497481 / 498225937500000000000),
      (939655648183755949284518053 / 44286750000000000000),
      (51584425560911846181312529 / 2050312500000000000),
      (23923348003952632749195653 / 1093500000000000000),
      (203393351285993210081201 / 15187500000000000),
      (30516735381810300104509 / 5625000000000000), (182544422242820972477 / 140625000000000),
      (215812372834546609 / 1562500000000)])
    (by dsimp [d, evalPoly, epLoW2, Q2QuadW2]; ring) hd (by norm_num [evalAbsPoly])
    (quad_convex_right_nonneg (r := (13463 / 900000))
      (by dsimp [d]; linarith) (by norm_num) (by norm_num) (by norm_num))
/-- Certified helper `res_cert_2` for `[1 / 2, 2 / 3)` partial-majorant bounds. -/
theorem res_cert_2 {w : ℝ} (hlo : (87393 / 100000 : ℝ) ≤ w)
    (hhi : w ≤ (90361 / 100000 : ℝ)) :
    0 ≤ -(5 * epHiW2 w ^ 2 * w ^ 8 -
      5 * epLoW2 w ^ 2 * (Q2QuadW2 w ^ 2 - 1) * (1 - w ^ 8) -
      7 * (47 / 50) * (epLoW2 w - 1) * epLoW2 w * w ^ 3 -
      2 * (47 / 50) ^ 2 * (4 * epLoW2 w - 1 - epLoW2 w ^ 2) * w ^ 6 +
      (epHiW2 w - 1) * w ^ 9 - (47 / 50) ^ 4 * w ^ 16) := by
  set d := w - (8 / 9)
  have hd : |d| ≤ (13463 / 900000) := abs_le.mpr ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
  refine nonneg_of_poly_split
    (a₀ := (5776157472998755338639724741 / 11581376180324006250000000000))
    (a₁ := (107225536912619180287306311563 / 12868195755915562500000000000))
    (a₂ := (190471994188191363592860529931 / 3812798742493500000000000000))
    (r := (13463 / 900000)) (R := (4829 / 1000000))
    (cs :=
      [(-(204695574980432649363681983771 / 158866614270562500000000000)),
      (-(650186581437257107415713795141 / 70607384120250000000000000)),
      (-(43758178989718334223296116039 / 653772075187500000000000)),
      (-(464160132763327393072151981863 / 1743392200500000000000000)),
      (-(4723124628344054353865803139 / 4842756112500000000000)),
      (-(1710983144280207320454689861 / 672605015625000000000)),
      (-(63064049623227169814470537 / 11071687500000000000)),
      (-(2563454028444046586089050593 / 265720500000000000000)),
      (-(47341470128805386879061653 / 3690562500000000000)),
      (-(782558111292868865513633 / 60750000000000000)),
      (-(424004807164608063398143 / 45562500000000000)),
      (-(183133981458373195791001 / 40500000000000000)),
      (-(49337731130319171679 / 37500000000000)), (-(215811396898346609 / 1250000000000))])
    (by dsimp [d, evalPoly, epHiW2, epLoW2, Q2QuadW2]; ring) hd (by norm_num [evalAbsPoly])
    (quad_convex_global_nonneg (by norm_num) (by norm_num))

/-! ### 3. Tight `epsPlus` and `qOnePlus` Estimates on `[1 / 2, 2 / 3)` -/

private lemma residueFunc_partialPlus_anti_C_two_thirds {t C₁ C₂ ε : ℝ}
    (ht : t ∈ Ioo 0 (2 / 3)) (hC₁ : 24 / 25 ≤ C₁) (hC : C₁ ≤ C₂)
    (hε : ε ∈ Icc (1 + (2 / 5) * t ^ 3) (1 + (13 / 20) * t ^ 3)) :
    residueFunc t⁻¹ (1 - (3 / 5) * t ^ 3) C₂ ε ≤
      residueFunc t⁻¹ (1 - (3 / 5) * t ^ 3) C₁ ε := by
  have ht0 : 0 < t := ht.1
  have ht_inv_pos : 0 < t⁻¹ := inv_pos.mpr ht0
  have hε1 : 0 ≤ ε - 1 := by linarith [hε.1, show (0 : ℝ) ≤ (2 / 5) * t ^ 3 by positivity]
  have hε_gt1 : 1 ≤ ε := by linarith
  have hε_lt2 : ε ≤ 2 := by linarith [hε.2, pow_lt_pow_left₀ ht.2 ht0.le (by norm_num : 3 ≠ 0)]
  have hquad : 0 ≤ 4 * ε - 1 - ε ^ 2 := by nlinarith only [hε_gt1, hε_lt2]
  have ht_rpow_eq : (t⁻¹) ^ (-2 : ℝ) = t ^ 2 := by
    rw [Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le]; norm_num
  set w := (t⁻¹) ^ (-(1 : ℝ) / 2)
  have hw_pos : 0 < w := Real.rpow_pos_of_pos ht_inv_pos _
  have hw_sq : w ^ 2 = t := by
    dsimp [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht_inv_pos.le,
      show (-(1 : ℝ) / 2) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one, inv_inv]
  have hw_lt1 : w < 1 := by nlinarith only [ht.2, hw_pos, hw_sq]
  have he1 : (ε - 1) * w ≤ (13 / 20) * t ^ 2 := by
    have h_t3 : t ^ 3 = w ^ 6 := by rw [← hw_sq]; ring
    have h_t2 : t ^ 2 = w ^ 4 := by rw [← hw_sq]; ring
    have hw7_le : w ^ 7 ≤ w ^ 4 := pow_le_pow_of_le_one hw_pos.le hw_lt1.le (by norm_num)
    have hm := mul_le_mul_of_nonneg_right hε.2 hw_pos.le
    rw [h_t3] at hm; rw [h_t2]; linarith
  have hC_bound : C₂ ^ 2 + C₂ * C₁ + C₁ ^ 2 ≤ (25 / 32) * ((C₂ + C₁) * (C₂ ^ 2 + C₁ ^ 2)) := by
    have h1 : C₂ ^ 2 + C₂ * C₁ + C₁ ^ 2 ≤ (3 / 2) * (C₂ ^ 2 + C₁ ^ 2) := by
      nlinarith only [sq_nonneg (C₂ - C₁)]
    linarith [mul_le_mul_of_nonneg_right (by linarith : (3 / 2 : ℝ) ≤ (25 / 32) * (C₂ + C₁))
      (by positivity : 0 ≤ C₂ ^ 2 + C₁ ^ 2)]
  have hC1_0 : 0 ≤ C₁ := by linarith
  have hC2_0 : 0 ≤ C₂ := by linarith
  have htail_le : ε * (ε - 1) * w * (C₂ ^ 2 + C₂ * C₁ + C₁ ^ 2) ≤
      ε ^ 2 * t ^ 2 * (C₂ + C₁) * (C₂ ^ 2 + C₁ ^ 2) := calc
    ε * (ε - 1) * w * (C₂ ^ 2 + C₂ * C₁ + C₁ ^ 2)
      = ε * (((ε - 1) * w) * (C₂ ^ 2 + C₂ * C₁ + C₁ ^ 2)) := by ring
    _ ≤ ε * (((13 / 20) * t ^ 2) * ((25 / 32) * ((C₂ + C₁) * (C₂ ^ 2 + C₁ ^ 2)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul he1 hC_bound (by positivity) (by positivity))
          (by linarith)
    _ = ((65 / 128) * ε) * (t ^ 2 * (C₂ + C₁) * (C₂ ^ 2 + C₁ ^ 2)) := by ring
    _ ≤ (ε * ε) * (t ^ 2 * (C₂ + C₁) * (C₂ ^ 2 + C₁ ^ 2)) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hε_gt1]) (by positivity)
    _ = ε ^ 2 * t ^ 2 * (C₂ + C₁) * (C₂ ^ 2 + C₁ ^ 2) := by ring
  have hid : residueFunc t⁻¹ (1 - (3 / 5) * t ^ 3) C₁ ε -
      residueFunc t⁻¹ (1 - (3 / 5) * t ^ 3) C₂ ε =
      (C₂ - C₁) * (7 * (ε - 1) * (t⁻¹) ^ ((5 : ℝ) / 2) + 2 * (4 * ε - 1 - ε ^ 2) * (C₂ + C₁) * t⁻¹
        + (ε ^ 2 * t ^ 2 * (C₂ + C₁) * (C₂ ^ 2 + C₁ ^ 2)
          - ε * (ε - 1) * w * (C₂ ^ 2 + C₂ * C₁ + C₁ ^ 2))) := by
    rw [residueFunc_def, residueFunc_def]; dsimp [w]; rw [ht_rpow_eq]; ring
  have hdiff_nn : 0 ≤ (C₂ - C₁) * (7 * (ε - 1) * (t⁻¹) ^ ((5 : ℝ) / 2) +
      2 * (4 * ε - 1 - ε ^ 2) * (C₂ + C₁) * t⁻¹ +
      (ε ^ 2 * t ^ 2 * (C₂ + C₁) * (C₂ ^ 2 + C₁ ^ 2) -
        ε * (ε - 1) * w * (C₂ ^ 2 + C₂ * C₁ + C₁ ^ 2))) := by
    have h0 : 0 ≤ C₂ - C₁ := sub_nonneg.mpr hC
    have htail : 0 ≤ ε ^ 2 * t ^ 2 * (C₂ + C₁) * (C₂ ^ 2 + C₁ ^ 2) -
        ε * (ε - 1) * w * (C₂ ^ 2 + C₂ * C₁ + C₁ ^ 2) := sub_nonneg.mpr htail_le
    positivity
  linarith only [hid, hdiff_nn]

private lemma resPolyLoW_eq {t w : ℝ} (hw_pos : 0 < w) (ht_eq : t = w ^ 2) :
    w ^ 2 * residueFunc t⁻¹ (1 - (3 / 5) * t ^ 3) 1 (1 + (11 / 25) * t ^ 3) = resPolyLoW w := by
  have htinv : t⁻¹ = (w⁻¹) ^ 2 := by rw [ht_eq, inv_pow]
  rw [htinv, residueFunc_sq (inv_pos.mpr hw_pos), ht_eq]
  have hne : w ≠ 0 := hw_pos.ne'
  dsimp [resPolyLoW]; field_simp; ring

private lemma resPolyHiW_eq {t w : ℝ} (hw_pos : 0 < w) (ht_eq : t = w ^ 2) :
    w ^ 2 * residueFunc t⁻¹ (1 - (3 / 5) * t ^ 3) (967 / 1000) (1 + (59 / 100) * t ^ 3) =
      resPolyHiW w := by
  have htinv : t⁻¹ = (w⁻¹) ^ 2 := by rw [ht_eq, inv_pow]
  rw [htinv, residueFunc_sq (inv_pos.mpr hw_pos), ht_eq]
  have hne : w ≠ 0 := hw_pos.ne'
  dsimp [resPolyHiW]; field_simp; ring

/-- Certified helper `epsPlus_tight_two_thirds` for `[1 / 2, 2 / 3)` partial-majorant bounds. -/
theorem epsPlus_tight_two_thirds {B t : ℝ} (hB : 1 ≤ B)
    (ht : t ∈ Ico (1 / 2 : ℝ) (2 / 3)) :
    1 + (11 / 25) * t ^ 3 ≤ epsPlus B t ∧ epsPlus B t ≤ 1 + (59 / 100) * t ^ 3 := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  have ht_Ioo : t ∈ Ioo (0 : ℝ) (2 / 3) := ⟨ht0, ht.2⟩
  have hc0_lo : 967 / 1000 < cZeroPlus B := tanhFixedPt_gt_of_967 hB
  have hc0_hi : cZeroPlus B < 1 := by rw [cZeroPlus_def]; exact tanhFixedPt_lt_one _
  have hc0_mem : cZeroPlus B ∈ Icc (24 / 25 : ℝ) 1 := ⟨by linarith, hc0_hi.le⟩
  have hep_mem := epsPartialPlus_mem_Ioo ht_Ioo hc0_mem
  have hres_eq : residueFunc t⁻¹ (1 - (3 / 5) * t ^ 3) (cZeroPlus B) (epsPlus B t) = 0 := by
    simpa [epsPlus_def] using residueFunc_epsPartialPlus ht_Ioo hc0_mem
  have hanti := strictAntiOn_residueFunc_partialPlus ht_Ioo hc0_mem
  have hep_in : epsPlus B t ∈ Icc (1 + 2 / 5 * t ^ 3) (1 + 13 / 20 * t ^ 3) := by
    rw [epsPlus_def]; exact ⟨hep_mem.1.le, hep_mem.2.le⟩
  set w := Real.sqrt t
  have hw_pos : 0 < w := Real.sqrt_pos.mpr ht0
  have ht_eq : t = w ^ 2 := (Real.sq_sqrt ht0.le).symm
  have hw_lo : 707 / 1000 ≤ w := by
    by_contra h; rw [not_le] at h
    have : w ^ 2 < (707 / 1000 : ℝ) ^ 2 := pow_lt_pow_left₀ h hw_pos.le (by norm_num)
    linarith [ht.1, ht_eq]
  have hw_hi : w ≤ 817 / 1000 := by
    by_contra h; rw [not_le] at h
    have : (817 / 1000 : ℝ) ^ 2 < w ^ 2 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
    linarith [ht.2, ht_eq]
  have hlo_in : 1 + (11 / 25) * t ^ 3 ∈ Icc (1 + 2 / 5 * t ^ 3) (1 + 13 / 20 * t ^ 3) :=
    ⟨by nlinarith [show 0 < t ^ 3 by positivity], by nlinarith [show 0 < t ^ 3 by positivity]⟩
  have hhi_in : 1 + (59 / 100) * t ^ 3 ∈ Icc (1 + 2 / 5 * t ^ 3) (1 + 13 / 20 * t ^ 3) :=
    ⟨by nlinarith [show 0 < t ^ 3 by positivity], by nlinarith [show 0 < t ^ 3 by positivity]⟩
  have hres_lo_nonneg :
      0 ≤ residueFunc t⁻¹ (1 - (3 / 5) * t ^ 3) (cZeroPlus B) (1 + (11 / 25) * t ^ 3) := by
    refine le_trans ?_ (residueFunc_partialPlus_anti_C_two_thirds ht_Ioo
      (by linarith [hc0_lo]) hc0_hi.le hlo_in)
    have hpoly := resPolyLoW_eq hw_pos ht_eq
    have hnn : 0 ≤ resPolyLoW w := by
      rcases le_or_gt w (381 / 500) with h | h
      · exact resPolyLoW_nonneg_1 hw_lo h
      · exact resPolyLoW_nonneg_2 h.le hw_hi
    rw [← hpoly] at hnn
    exact nonneg_of_mul_nonneg_right hnn (sq_pos_of_pos hw_pos)
  have hres_hi_nonpos :
      residueFunc t⁻¹ (1 - (3 / 5) * t ^ 3) (cZeroPlus B) (1 + (59 / 100) * t ^ 3) ≤ 0 := by
    refine le_trans (residueFunc_partialPlus_anti_C_two_thirds ht_Ioo
      (by norm_num) hc0_lo.le hhi_in) ?_
    have hpoly := resPolyHiW_eq hw_pos ht_eq
    have hnp : resPolyHiW w ≤ 0 := by
      rcases le_or_gt w (381 / 500) with h | h
      · exact neg_nonneg.mp (resPolyHiW_nonpos_1 hw_lo h)
      · exact neg_nonneg.mp (resPolyHiW_nonpos_2 h.le hw_hi)
    rw [← hpoly] at hnp
    exact nonpos_of_mul_nonpos_right hnp (sq_pos_of_pos hw_pos)
  constructor
  · by_contra hlt; rw [not_le] at hlt
    have hlt' := hanti hep_in hlo_in hlt
    rw [hres_eq] at hlt'
    linarith only [hlt', hres_lo_nonneg]
  · by_contra hlt; rw [not_le] at hlt
    have hlt' := hanti hhi_in hep_in hlt
    rw [hres_eq] at hlt'
    linarith only [hlt', hres_hi_nonpos]

/-- Certified helper `fourth_root_t_props` for `[1 / 2, 2 / 3)` partial-majorant bounds. -/
theorem fourth_root_t_props {t : ℝ} (ht0 : 0 < t) :
    let w := t ^ ((1 : ℝ) / 4)
    0 < w ∧ w ^ 2 = Real.sqrt t ∧ w ^ 4 = t := by
  intro w
  have hw_pos : 0 < w := Real.rpow_pos_of_pos ht0 _
  have hw2 : w ^ 2 = Real.sqrt t := by
    rw [Real.sqrt_eq_rpow]
    dsimp [w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    norm_num
  have hw4 : w ^ 4 = t := by
    calc w ^ 4 = (w ^ 2) ^ 2 := by ring
      _ = Real.sqrt t ^ 2 := by rw [hw2]
      _ = t := Real.sq_sqrt ht0.le
  exact ⟨hw_pos, hw2, hw4⟩

/-- Certified helper `sqrt_t_bounds_two_thirds` for `[1 / 2, 2 / 3)` partial-majorant bounds. -/
theorem sqrt_t_bounds_two_thirds {t : ℝ} (ht : t ∈ Ico (1 / 2 : ℝ) (2 / 3)) :
    uLo t ≤ Real.sqrt t ∧ Real.sqrt t ≤ uHi t := by
  set d := t - 1 / 2
  have hd0 : 0 ≤ d := by dsimp [d]; linarith [ht.1]
  have hd1 : d ≤ 1 / 6 := by dsimp [d]; linarith [ht.2]
  have huHi_pos : 0 ≤ uHi t := by dsimp [uHi]; linarith [ht.1]
  have hlo_sq : uLo t ^ 2 ≤ t := by
    have hdiff : t - uLo t ^ 2 =
        151 / 1000000 + d * (809 / 10000 - (169 / 400) * d) := by
      dsimp [uLo, d]; ring
    have hlin : 0 ≤ 809 / 10000 - (169 / 400) * d := by linarith only [hd1]
    have hmul : 0 ≤ d * (809 / 10000 - (169 / 400) * d) := mul_nonneg hd0 hlin
    linarith only [hdiff, hmul]
  have hhi_sq : t ≤ uHi t ^ 2 := by
    have hdiff : uHi t ^ 2 - t =
        79 / 62500 + (67 / 12500) * d + (5041 / 10000) * d ^ 2 := by
      dsimp [uHi, d]; ring
    have hpos : 0 ≤ 79 / 62500 + (67 / 12500) * d + (5041 / 10000) * d ^ 2 := by positivity
    linarith only [hdiff, hpos]
  exact ⟨Real.le_sqrt_of_sq_le hlo_sq, Real.sqrt_le_iff.mpr ⟨huHi_pos, hhi_sq⟩⟩

private lemma sqrt_rad_bounds_half1 {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) (7 / 12)) :
    pRadLo t ≤ Real.sqrt (1 - 5 * t ^ 4 + 4 * t ^ 5) ∧
      Real.sqrt (1 - 5 * t ^ 4 + 4 * t ^ 5) ≤ pRadHi t := by
  have hpLo_nn : 0 ≤ pRadLo t := by
    dsimp [pRadLo]
    have hd0 : 0 ≤ t - 1 / 2 := sub_nonneg.mpr ht.1
    have hd1 : t - 1 / 2 ≤ 1 / 12 := by linarith [ht.2]
    nlinarith only [hd0, hd1]
  have hpHi_nn : 0 ≤ pRadHi t := by
    dsimp [pRadHi]
    have hd0 : 0 ≤ t - 1 / 2 := sub_nonneg.mpr ht.1
    have hd1 : t - 1 / 2 ≤ 1 / 12 := by linarith [ht.2]
    nlinarith only [hd0, hd1]
  have hlo : pRadLo t ^ 2 ≤ 1 - 5 * t ^ 4 + 4 * t ^ 5 :=
    sub_nonneg.mp (rad_ge_pRadLo_1 ht.1 ht.2)
  have hhi : 1 - 5 * t ^ 4 + 4 * t ^ 5 ≤ pRadHi t ^ 2 :=
    sub_nonneg.mp (rad_le_pRadHi_1 ht.1 ht.2)
  exact ⟨Real.le_sqrt_of_sq_le hlo, Real.sqrt_le_iff.mpr ⟨hpHi_nn, hhi⟩⟩

private lemma sqrt_rad_bounds_half2 {t : ℝ} (ht : t ∈ Icc (7 / 12 : ℝ) (2 / 3)) :
    pRadLo t ≤ Real.sqrt (1 - 5 * t ^ 4 + 4 * t ^ 5) ∧
      Real.sqrt (1 - 5 * t ^ 4 + 4 * t ^ 5) ≤ pRadHi t := by
  have hpLo_nn : 0 ≤ pRadLo t := by
    dsimp [pRadLo]
    have hd0 : 0 ≤ t - 1 / 2 := by linarith [ht.1]
    have hd1 : t - 1 / 2 ≤ 1 / 6 := by linarith [ht.2]
    nlinarith only [hd0, hd1]
  have hpHi_nn : 0 ≤ pRadHi t := by
    dsimp [pRadHi]
    have hd0 : 0 ≤ t - 1 / 2 := by linarith [ht.1]
    have hd1 : t - 1 / 2 ≤ 1 / 6 := by linarith [ht.2]
    nlinarith only [hd0, hd1]
  have hlo : pRadLo t ^ 2 ≤ 1 - 5 * t ^ 4 + 4 * t ^ 5 :=
    sub_nonneg.mp (rad_ge_pRadLo_2 ht.1 ht.2)
  have hhi : 1 - 5 * t ^ 4 + 4 * t ^ 5 ≤ pRadHi t ^ 2 :=
    sub_nonneg.mp (rad_le_pRadHi_2 ht.1 ht.2)
  exact ⟨Real.le_sqrt_of_sq_le hlo, Real.sqrt_le_iff.mpr ⟨hpHi_nn, hhi⟩⟩

private lemma qOnePlus_num_anti_two_thirds {t C₁ C₂ : ℝ} (ht : t ∈ Ico (1 / 2 : ℝ) (2 / 3))
    (hC₁ : 967 / 1000 ≤ C₁) (hC : C₁ ≤ C₂) :
    1 + (4 / 5) * C₂ * t ^ 4 * Real.sqrt t - (1 - (4 / 5) * t ^ 3) * C₂ ^ 2 * t ^ 3 ≤
      1 + (4 / 5) * C₁ * t ^ 4 * Real.sqrt t - (1 - (4 / 5) * t ^ 3) * C₁ ^ 2 * t ^ 3 := by
  have hdiff :
      (1 + (4 / 5) * C₁ * t ^ 4 * Real.sqrt t - (1 - (4 / 5) * t ^ 3) * C₁ ^ 2 * t ^ 3) -
      (1 + (4 / 5) * C₂ * t ^ 4 * Real.sqrt t - (1 - (4 / 5) * t ^ 3) * C₂ ^ 2 * t ^ 3) =
      (C₂ - C₁) * t ^ 3 * ((1 - (4 / 5) * t ^ 3) * (C₂ + C₁) - (4 / 5) * t * Real.sqrt t) := by
    ring
  have ht3_lt : t ^ 3 < 8 / 27 := by
    have h1 := pow_lt_pow_left₀ ht.2 (by linarith [ht.1]) (by norm_num : 3 ≠ 0)
    norm_num at h1; exact h1
  have hsqrt_lt : Real.sqrt t < 1 := by
    rw [Real.sqrt_lt' one_pos]; linarith [ht.2]
  have h1 : (1 - (4 / 5) * t ^ 3) * (C₂ + C₁) ≥ (103 / 135) * (1934 / 1000) := by
    have ha : 103 / 135 ≤ 1 - (4 / 5) * t ^ 3 := by linarith only [ht3_lt]
    have hb : 1934 / 1000 ≤ C₂ + C₁ := by linarith only [hC₁, hC]
    nlinarith only [ha, hb]
  have h2 : (4 / 5) * t * Real.sqrt t ≤ 8 / 15 := by
    have ht0 : 0 ≤ t := by linarith [ht.1]
    nlinarith only [ht0, ht.2, Real.sqrt_nonneg t, hsqrt_lt]
  have h3 : 0 ≤ (1 - (4 / 5) * t ^ 3) * (C₂ + C₁) - (4 / 5) * t * Real.sqrt t := by
    linarith only [h1, h2]
  have h4 : 0 ≤ C₂ - C₁ := sub_nonneg.mpr hC
  have h5 : 0 ≤ t ^ 3 := by positivity [show 0 ≤ t by linarith [ht.1]]
  linarith only [hdiff, mul_nonneg (mul_nonneg h4 h5) h3]

/-- Certified helper `qOnePlus_bounds_half1` for `[1 / 2, 2 / 3)` partial-majorant bounds. -/
theorem qOnePlus_bounds_half1 {B t : ℝ} (hB : 1 ≤ B)
    (ht : t ∈ Icc (1 / 2 : ℝ) (7 / 12)) :
    q1Lo1 t ≤ qOnePlus B t ∧ qOnePlus B t ≤ q1Hi1 t := by
  have ht_23 : t ∈ Ico (1 / 2 : ℝ) (2 / 3) := ⟨ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  have hc0_lo : 967 / 1000 < cZeroPlus B := tanhFixedPt_gt_of_967 hB
  have hc0_hi : cZeroPlus B < 1 := by rw [cZeroPlus_def]; exact tanhFixedPt_lt_one _
  have hanti_lo := qOnePlus_num_anti_two_thirds ht_23 hc0_lo.le hc0_hi.le
  have hanti_hi := qOnePlus_num_anti_two_thirds ht_23 le_rfl hc0_lo.le
  have hu := sqrt_t_bounds_two_thirds ht_23
  have hrad := sqrt_rad_bounds_half1 ht
  have hep0_pos : 0 < 1 + epsZeroPlus t := by
    rw [epsZeroPlus_def]
    have ht3 : t ^ 3 ≤ (7 / 12) ^ 3 := pow_le_pow_left₀ ht0.le ht.2 3
    linarith only [ht3]
  have hrad_pos : 0 < Real.sqrt (1 - 5 * t ^ 4 + 4 * t ^ 5) := by
    have hpLo_pos : 0 < pRadLo t := by
      dsimp [pRadLo]
      have hd0 : 0 ≤ t - 1 / 2 := sub_nonneg.mpr ht.1
      have hd1 : t - 1 / 2 ≤ 1 / 12 := by linarith [ht.2]
      nlinarith only [hd0, hd1]
    exact lt_of_lt_of_le hpLo_pos hrad.1
  have hden_pos : 0 < (1 + epsZeroPlus t) * Real.sqrt (1 - 5 * t ^ 4 + 4 * t ^ 5) :=
    mul_pos hep0_pos hrad_pos
  have hq1_eq : qOnePlus B t =
      2 * (1 + (4 / 5) * cZeroPlus B * t ^ 4 * Real.sqrt t -
        (1 - (4 / 5) * t ^ 3) * cZeroPlus B ^ 2 * t ^ 3) /
        ((1 + epsZeroPlus t) * Real.sqrt (1 - 5 * t ^ 4 + 4 * t ^ 5)) := by
    rw [qOnePlus_def, qPlusExact_inv_eq ht0, epsZeroPlus_def]
    have heq : 1 - (1 - (4 / 5) * t ^ 3) = (4 / 5) * t ^ 3 := by ring
    rw [heq]
    have hmul : (4 / 5) * t ^ 3 * cZeroPlus B * (t * Real.sqrt t) =
        (4 / 5) * cZeroPlus B * t ^ 4 * Real.sqrt t := by ring
    rw [hmul]
    field_simp [hep0_pos.ne', hrad_pos.ne']
  rw [hq1_eq]
  constructor
  · rw [le_div_iff₀ hden_pos]
    have hq_nn : 0 ≤ q1Lo1 t := by
      dsimp [q1Lo1]
      have hd0 : -1 / 24 ≤ t - 13 / 24 := by linarith [ht.1]
      have hd1 : t - 13 / 24 ≤ 1 / 24 := by linarith [ht.2]
      nlinarith only [hd0, hd1, sq_nonneg (t - 13 / 24)]
    have h_lhs : q1Lo1 t * ((1 + epsZeroPlus t) * Real.sqrt (1 - 5 * t ^ 4 + 4 * t ^ 5)) ≤
        q1Lo1 t * (1 + (1 - 4 / 5 * t ^ 3)) * pRadHi t := by
      rw [epsZeroPlus_def] at hep0_pos ⊢
      have hm := mul_le_mul_of_nonneg_left hrad.2 (mul_nonneg hq_nn hep0_pos.le)
      linarith only [hm]
    have h_rhs : 2 * (1 + 4 / 5 * t ^ 4 * uLo t - (1 - 4 / 5 * t ^ 3) * t ^ 3) ≤
        2 * (1 + 4 / 5 * cZeroPlus B * t ^ 4 * Real.sqrt t -
          (1 - 4 / 5 * t ^ 3) * cZeroPlus B ^ 2 * t ^ 3) := by
      have h_u : 2 * (1 + 4 / 5 * t ^ 4 * uLo t - (1 - 4 / 5 * t ^ 3) * t ^ 3) ≤
          2 * (1 + 4 / 5 * 1 * t ^ 4 * Real.sqrt t - (1 - 4 / 5 * t ^ 3) * 1 ^ 2 * t ^ 3) := by
        have ht4 : 0 ≤ t ^ 4 := by positivity
        nlinarith only [hu.1, ht4]
      linarith only [h_u, hanti_lo]
    have hcert := sub_nonneg.mp (q1Lo1_cert ht.1 ht.2)
    linarith only [h_lhs, h_rhs, hcert]
  · rw [div_le_iff₀ hden_pos]
    have hq_nn : 0 ≤ q1Hi1 t := by
      dsimp [q1Hi1]
      have hd0 : -1 / 24 ≤ t - 13 / 24 := by linarith [ht.1]
      have hd1 : t - 13 / 24 ≤ 1 / 24 := by linarith [ht.2]
      nlinarith only [hd0, hd1, sq_nonneg (t - 13 / 24)]
    have h_rhs : q1Hi1 t * (1 + (1 - 4 / 5 * t ^ 3)) * pRadLo t ≤
        q1Hi1 t * ((1 + epsZeroPlus t) * Real.sqrt (1 - 5 * t ^ 4 + 4 * t ^ 5)) := by
      rw [epsZeroPlus_def] at hep0_pos ⊢
      have hm := mul_le_mul_of_nonneg_left hrad.1 (mul_nonneg hq_nn hep0_pos.le)
      linarith only [hm]
    have h_lhs : 2 * (1 + 4 / 5 * cZeroPlus B * t ^ 4 * Real.sqrt t -
          (1 - 4 / 5 * t ^ 3) * cZeroPlus B ^ 2 * t ^ 3) ≤
        2 * (1 + 4 / 5 * (967 / 1000) * t ^ 4 * uHi t -
          (967 / 1000) ^ 2 * (1 - 4 / 5 * t ^ 3) * t ^ 3) := by
      have h_u : 2 * (1 + 4 / 5 * (967 / 1000) * t ^ 4 * Real.sqrt t -
            (1 - 4 / 5 * t ^ 3) * (967 / 1000) ^ 2 * t ^ 3) ≤
          2 * (1 + 4 / 5 * (967 / 1000) * t ^ 4 * uHi t -
            (967 / 1000) ^ 2 * (1 - 4 / 5 * t ^ 3) * t ^ 3) := by
        have ht4 : 0 ≤ t ^ 4 := by positivity
        nlinarith only [hu.2, ht4]
      linarith only [h_u, hanti_hi]
    have hcert := sub_nonneg.mp (q1Hi1_cert ht.1 ht.2)
    linarith only [h_lhs, h_rhs, hcert]

/-- Certified helper `qOnePlus_bounds_half2` for `[1 / 2, 2 / 3)` partial-majorant bounds. -/
theorem qOnePlus_bounds_half2 {B t : ℝ} (hB : 1 ≤ B)
    (ht : t ∈ Ico (7 / 12 : ℝ) (2 / 3)) :
    q1Lo2 t ≤ qOnePlus B t ∧ qOnePlus B t ≤ q1Hi2 t := by
  have ht_Icc : t ∈ Icc (7 / 12 : ℝ) (2 / 3) := ⟨ht.1, ht.2.le⟩
  have ht_23 : t ∈ Ico (1 / 2 : ℝ) (2 / 3) := ⟨by linarith [ht.1], ht.2⟩
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  have hc0_lo : 967 / 1000 < cZeroPlus B := tanhFixedPt_gt_of_967 hB
  have hc0_hi : cZeroPlus B < 1 := by rw [cZeroPlus_def]; exact tanhFixedPt_lt_one _
  have hanti_lo := qOnePlus_num_anti_two_thirds ht_23 hc0_lo.le hc0_hi.le
  have hanti_hi := qOnePlus_num_anti_two_thirds ht_23 le_rfl hc0_lo.le
  have hu := sqrt_t_bounds_two_thirds ht_23
  have hrad := sqrt_rad_bounds_half2 ht_Icc
  have hep0_pos : 0 < 1 + epsZeroPlus t := by
    rw [epsZeroPlus_def]
    have ht3 : t ^ 3 ≤ (2 / 3) ^ 3 := pow_le_pow_left₀ ht0.le ht.2.le 3
    linarith only [ht3]
  have hrad_pos : 0 < Real.sqrt (1 - 5 * t ^ 4 + 4 * t ^ 5) := by
    have hpLo_pos : 0 < pRadLo t := by
      dsimp [pRadLo]
      have hd0 : 0 ≤ t - 1 / 2 := by linarith [ht.1]
      have hd1 : t - 1 / 2 ≤ 1 / 6 := by linarith [ht.2]
      nlinarith only [hd0, hd1]
    exact lt_of_lt_of_le hpLo_pos hrad.1
  have hden_pos : 0 < (1 + epsZeroPlus t) * Real.sqrt (1 - 5 * t ^ 4 + 4 * t ^ 5) :=
    mul_pos hep0_pos hrad_pos
  have hq1_eq : qOnePlus B t =
      2 * (1 + (4 / 5) * cZeroPlus B * t ^ 4 * Real.sqrt t -
        (1 - (4 / 5) * t ^ 3) * cZeroPlus B ^ 2 * t ^ 3) /
        ((1 + epsZeroPlus t) * Real.sqrt (1 - 5 * t ^ 4 + 4 * t ^ 5)) := by
    rw [qOnePlus_def, qPlusExact_inv_eq ht0, epsZeroPlus_def]
    have heq : 1 - (1 - (4 / 5) * t ^ 3) = (4 / 5) * t ^ 3 := by ring
    rw [heq]
    have hmul : (4 / 5) * t ^ 3 * cZeroPlus B * (t * Real.sqrt t) =
        (4 / 5) * cZeroPlus B * t ^ 4 * Real.sqrt t := by ring
    rw [hmul]
    field_simp [hep0_pos.ne', hrad_pos.ne']
  rw [hq1_eq]
  constructor
  · rw [le_div_iff₀ hden_pos]
    have hq_nn : 0 ≤ q1Lo2 t := by
      dsimp [q1Lo2]
      have hd0 : -1 / 24 ≤ t - 5 / 8 := by linarith [ht.1]
      have hd1 : t - 5 / 8 ≤ 1 / 24 := by linarith [ht.2]
      nlinarith only [hd0, hd1, sq_nonneg (t - 5 / 8)]
    have h_lhs : q1Lo2 t * ((1 + epsZeroPlus t) * Real.sqrt (1 - 5 * t ^ 4 + 4 * t ^ 5)) ≤
        q1Lo2 t * (1 + (1 - 4 / 5 * t ^ 3)) * pRadHi t := by
      rw [epsZeroPlus_def] at hep0_pos ⊢
      have hm := mul_le_mul_of_nonneg_left hrad.2 (mul_nonneg hq_nn hep0_pos.le)
      linarith only [hm]
    have h_rhs : 2 * (1 + 4 / 5 * t ^ 4 * uLo t - (1 - 4 / 5 * t ^ 3) * t ^ 3) ≤
        2 * (1 + 4 / 5 * cZeroPlus B * t ^ 4 * Real.sqrt t -
          (1 - 4 / 5 * t ^ 3) * cZeroPlus B ^ 2 * t ^ 3) := by
      have h_u : 2 * (1 + 4 / 5 * t ^ 4 * uLo t - (1 - 4 / 5 * t ^ 3) * t ^ 3) ≤
          2 * (1 + 4 / 5 * 1 * t ^ 4 * Real.sqrt t - (1 - 4 / 5 * t ^ 3) * 1 ^ 2 * t ^ 3) := by
        have ht4 : 0 ≤ t ^ 4 := by positivity
        nlinarith only [hu.1, ht4]
      linarith only [h_u, hanti_lo]
    have hcert := sub_nonneg.mp (q1Lo2_cert ht.1 ht.2.le)
    linarith only [h_lhs, h_rhs, hcert]
  · rw [div_le_iff₀ hden_pos]
    have hq_nn : 0 ≤ q1Hi2 t := by
      dsimp [q1Hi2]
      have hd0 : -1 / 24 ≤ t - 5 / 8 := by linarith [ht.1]
      have hd1 : t - 5 / 8 ≤ 1 / 24 := by linarith [ht.2]
      nlinarith only [hd0, hd1, sq_nonneg (t - 5 / 8)]
    have h_rhs : q1Hi2 t * (1 + (1 - 4 / 5 * t ^ 3)) * pRadLo t ≤
        q1Hi2 t * ((1 + epsZeroPlus t) * Real.sqrt (1 - 5 * t ^ 4 + 4 * t ^ 5)) := by
      rw [epsZeroPlus_def] at hep0_pos ⊢
      have hm := mul_le_mul_of_nonneg_left hrad.1 (mul_nonneg hq_nn hep0_pos.le)
      linarith only [hm]
    have h_lhs : 2 * (1 + 4 / 5 * cZeroPlus B * t ^ 4 * Real.sqrt t -
          (1 - 4 / 5 * t ^ 3) * cZeroPlus B ^ 2 * t ^ 3) ≤
        2 * (1 + 4 / 5 * (967 / 1000) * t ^ 4 * uHi t -
          (967 / 1000) ^ 2 * (1 - 4 / 5 * t ^ 3) * t ^ 3) := by
      have h_u : 2 * (1 + 4 / 5 * (967 / 1000) * t ^ 4 * Real.sqrt t -
            (1 - 4 / 5 * t ^ 3) * (967 / 1000) ^ 2 * t ^ 3) ≤
          2 * (1 + 4 / 5 * (967 / 1000) * t ^ 4 * uHi t -
            (967 / 1000) ^ 2 * (1 - 4 / 5 * t ^ 3) * t ^ 3) := by
        have ht4 : 0 ≤ t ^ 4 := by positivity
        nlinarith only [hu.2, ht4]
      linarith only [h_u, hanti_hi]
    have hcert := sub_nonneg.mp (q1Hi2_cert ht.1 ht.2.le)
    linarith only [h_lhs, h_rhs, hcert]

/-! ### 4. Second-Iterate Scale-Factor Bounds (`qTwoPlus`) on `[1 / 2, 2 / 3)` -/

/-- Certified helper `q1_uniform_bounds_half1` for `[1 / 2, 2 / 3)` partial-majorant bounds. -/
theorem q1_uniform_bounds_half1 {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) (7 / 12)) :
    107 / 100 ≤ q1Lo1 t ∧ q1Hi1 t ≤ 6 / 5 := by
  have hd0 : -1 / 24 ≤ t - 13 / 24 := by linarith [ht.1]
  have hd1 : t - 13 / 24 ≤ 1 / 24 := by linarith [ht.2]
  constructor
  · dsimp [q1Lo1]; nlinarith only [hd0, hd1, sq_nonneg (t - 13 / 24 + 1 / 24)]
  · dsimp [q1Hi1]; nlinarith only [hd0, hd1, sq_nonneg (t - 13 / 24)]

/-- Certified helper `q1_uniform_bounds_half2` for `[1 / 2, 2 / 3)` partial-majorant bounds. -/
theorem q1_uniform_bounds_half2 {t : ℝ} (ht : t ∈ Ico (7 / 12 : ℝ) (2 / 3)) :
    117 / 100 ≤ q1Lo2 t ∧ q1Hi2 t ≤ 142 / 100 := by
  have hd0 : -1 / 24 ≤ t - 5 / 8 := by linarith [ht.1]
  have hd1 : t - 5 / 8 ≤ 1 / 24 := by linarith [ht.2]
  constructor
  · dsimp [q1Lo2]; nlinarith only [hd0, hd1, sq_nonneg (t - 5 / 8 + 1 / 24)]
  · dsimp [q1Hi2]; nlinarith only [hd0, hd1, sq_nonneg (t - 5 / 8)]

/-- Global `qOnePlus` bounds on `[1 / 2, 2 / 3)`. -/
theorem qOnePlus_global_bounds_two_thirds {B t : ℝ} (hB : 1 ≤ B)
    (ht : t ∈ Ico (1 / 2 : ℝ) (2 / 3)) :
    107 / 100 ≤ qOnePlus B t ∧ qOnePlus B t ≤ 142 / 100 := by
  rcases le_or_gt t (7 / 12) with h | h
  · have hq := qOnePlus_bounds_half1 hB ⟨ht.1, h⟩
    have hu := q1_uniform_bounds_half1 ⟨ht.1, h⟩
    exact ⟨hu.1.trans hq.1, hq.2.trans (by linarith only [hu.2])⟩
  · have hq := qOnePlus_bounds_half2 hB ⟨h.le, ht.2⟩
    have hu := q1_uniform_bounds_half2 ⟨h.le, ht.2⟩
    exact ⟨by linarith only [hu.1, hq.1], hq.2.trans hu.2⟩



/-- Certified helper `Q2QuadW1_gt_one` for `[1 / 2, 2 / 3)` partial-majorant bounds. -/
theorem Q2QuadW1_gt_one (w : ℝ) : 1 < Q2QuadW1 w := by
  dsimp [Q2QuadW1]
  have hsq : 0 ≤ (2 * (113287 / 10000) * (w - 6 / 7) + 9457 / 10000) ^ 2 := sq_nonneg _
  nlinarith only [hsq]

/-- Certified helper `Q2QuadW2_gt_one` for `[1 / 2, 2 / 3)` partial-majorant bounds. -/
theorem Q2QuadW2_gt_one (w : ℝ) : 1 < Q2QuadW2 w := by
  dsimp [Q2QuadW2]
  have hsq : 0 ≤ (2 * (75267 / 5000) * (w - 8 / 9) + 12363 / 10000) ^ 2 := sq_nonneg _
  nlinarith only [hsq]

/-- Certified helper `epLoW1_ge_one` for `[1 / 2, 2 / 3)` partial-majorant bounds. -/
theorem epLoW1_ge_one {w : ℝ} (hlo : 84089 / 100000 ≤ w) (_hhi : w ≤ 17479 / 20000) :
    1 ≤ epLoW1 w := by
  dsimp [epLoW1]; nlinarith only [hlo, sq_nonneg (w - 6 / 7)]

/-- Certified helper `epHiW1_le` for `[1 / 2, 2 / 3)` partial-majorant bounds. -/
theorem epHiW1_le {w : ℝ} (hlo : 84089 / 100000 ≤ w) (hhi : w ≤ 17479 / 20000) :
    epHiW1 w ≤ 118 / 100 := by
  dsimp [epHiW1]; nlinarith only [hlo, hhi, sq_nonneg (w - 6 / 7)]

/-- Certified helper `epLoW2_ge_one` for `[1 / 2, 2 / 3)` partial-majorant bounds. -/
theorem epLoW2_ge_one {w : ℝ} (hlo : 87393 / 100000 ≤ w) (_hhi : w ≤ 90361 / 100000) :
    1 ≤ epLoW2 w := by
  dsimp [epLoW2]; nlinarith only [hlo, sq_nonneg (w - 8 / 9)]

/-- Certified helper `epHiW2_le` for `[1 / 2, 2 / 3)` partial-majorant bounds. -/
theorem epHiW2_le {w : ℝ} (hlo : 87393 / 100000 ≤ w) (hhi : w ≤ 90361 / 100000) :
    epHiW2 w ≤ 118 / 100 := by
  dsimp [epHiW2]; nlinarith only [hlo, hhi, sq_nonneg (w - 8 / 9)]

end Papers.arxiv_2311_04065
