module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junkai Zhang, Tharmalingam Ratnarajah,
   "Performance Analysis of In-Band-Full-Duplex Multi-Cell Wideband IAB Networks",
   arXiv:2305.04615 (v1), https://arxiv.org/abs/2305.04615, DOI:
   https://doi.org/10.1109/ACCESS.2024.3382719. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04615.ContactDistance

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Association Probabilities and Conditional Serving Distance PDFs

This module formalizes Propositions 2, 3, and 4 (`\label{3-A}`, Eqs. 19–22) and Appendix B
(`\label{app2}`, Eq. 29) of `arXiv:2305.04615v1`.

## Main declarations

- `Papers.«arxiv-2305.04615».gnbBiasedMeanPower`, `iabBiasedMeanPower`: long-term averaged
  biased received desired signal powers for the gNB and LoS/NLoS IAB-node tiers.
- `Papers.«arxiv-2305.04615».deltaIabToGnb`, `deltaIabCross`, `deltaGnbToIab`: tier-association
  distance conversion factors `Δ_{i,1}`, `Δ_{i,2}`, and `Δ_i` (Propositions 2–3).
- `Papers.«arxiv-2305.04615».iab_ge_gnb_power_iff_dist`, `iab_ge_iab_power_iff_dist`: exact
  algebraic equivalences between maximum biased mean received power and contact-distance
  threshold inequalities (`access.tex` Appendix B).
- `Papers.«arxiv-2305.04615».iabAssociationProb`, `gnbAssociationProb`: Propositions 2 and 3
  piecewise integral representations of `A_{s,L}`, `A_{s,N}`, and `A_m` (Eqs. 19–20).
- `Papers.«arxiv-2305.04615».gnbServingDistancePdf`, `iabServingDistancePdf`,
  `integral_gnbServingDistancePdf_eq_one`, `integral_iabServingDistancePdf_eq_one`: Proposition 4
  conditional serving distance PDFs `f̂_{R_{x_m,0}}` and `f̂_{R_{x_s^i,0}}` (Eqs. 21–22) and their
  unit-integral normalizations.

## Source correspondence

- `access.tex` Section V-A, Propositions 2–4, Eqs. (19)–(22): association probabilities and
  conditional serving distance PDFs.
- `access.tex` Appendix B (`\label{app2}`): derivation of `Δ_{i,1}` and `Δ_{i,2}` from mean
  composite Gamma–Lognormal power.
-/

public section

namespace Papers.arxiv_2305_04615

open MeasureTheory Real Set

/-! ### Long-Term Averaged Biased Received Power Equivalence (Appendix B) -/

/-- Long-term averaged biased received desired signal power from a gNB at distance `r_m`
(`access.tex` Appendix B). -/
noncomputable def gnbBiasedMeanPower (pM nTm nRu nM tM : ℝ) (kCount : ℕ)
    (beta zetaM alphaM rM : ℝ) : ℝ :=
  (pM * nTm * nRu ^ 2 * tM / ((kCount : ℝ) * nM ^ 2)) *
    Real.exp (lognormalMu beta + (lognormalVar zetaM : ℝ) / 2) * rM ^ (-alphaM)

/-- Long-term averaged biased received desired signal power from a type-`i` (LoS or NLoS)
IAB-node at distance `r_{s,i}` (`access.tex` Appendix B). -/
noncomputable def iabBiasedMeanPower (pS nTs nRu nS tS : ℝ) (kCount : ℕ)
    (beta zetaSi alphaSi rSi : ℝ) : ℝ :=
  (pS * nTs * nRu ^ 2 * tS / ((kCount : ℝ) * nS ^ 2)) *
    Real.exp (lognormalMu beta + (lognormalVar zetaSi : ℝ) / 2) * rSi ^ (-alphaSi)

/-- Tier-association distance conversion factor `Δ_{i,1}` comparing IAB-node tier `i` against the
gNB tier (`access.tex` Proposition 2, Eq. 19). -/
noncomputable def deltaIabToGnb (pM pS nTm nTs nM nS tM tS alphaM zetaM zetaSi : ℝ) : ℝ :=
  (pM * nTm * nS ^ 2 * tM / (pS * nTs * nM ^ 2 * tS)) ^ (1 / alphaM) *
    Real.exp (((lognormalVar zetaM : ℝ) - (lognormalVar zetaSi : ℝ)) / (2 * alphaM))

/-- Cross-tier IAB-node distance conversion factor `Δ_{i,2}` comparing LoS vs NLoS IAB-node
tiers (`access.tex` Proposition 2, Eq. 19). -/
noncomputable def deltaIabCross (alphaSj zetaSi zetaSj : ℝ) : ℝ :=
  Real.exp (((lognormalVar zetaSj : ℝ) - (lognormalVar zetaSi : ℝ)) / (2 * alphaSj))

/-- Inverse tier-association distance conversion factor `Δ_i` comparing gNB against IAB-node
tier `i` (`access.tex` Proposition 3, Eq. 20). -/
noncomputable def deltaGnbToIab (pM pS nTm nTs nM nS tM tS alphaSi zetaM zetaSi : ℝ) : ℝ :=
  (pS * nTs * nM ^ 2 * tS / (pM * nTm * nS ^ 2 * tM)) ^ (1 / alphaSi) *
    Real.exp (((lognormalVar zetaSi : ℝ) - (lognormalVar zetaM : ℝ)) / (2 * alphaSi))

/-- **Appendix B step `(b)` equivalence**: comparing long-term averaged biased received power
between a type-`i` IAB-node at distance `r_{s,i} > 0` and a gNB at distance `r_m > 0` is exact
equivalence to `r_{s,i} ^ (α_{s,i} / α_m) * Δ_{i,1} ≤ r_m` when all antenna/power/path-loss
parameters are positive. -/
theorem iab_ge_gnb_power_iff_dist
    {pM pS nTm nTs nRu nM nS tM tS alphaM alphaSi zetaM zetaSi beta rM rSi : ℝ}
    {kCount : ℕ} (hk : 0 < kCount) (hpM : 0 < pM) (hpS : 0 < pS) (hnTm : 0 < nTm)
    (hnTs : 0 < nTs) (hnRu : 0 < nRu) (hnM : 0 < nM) (hnS : 0 < nS) (htM : 0 < tM)
    (htS : 0 < tS) (haM : 0 < alphaM) (hrM : 0 < rM) (hrSi : 0 < rSi) :
    gnbBiasedMeanPower pM nTm nRu nM tM kCount beta zetaM alphaM rM ≤
      iabBiasedMeanPower pS nTs nRu nS tS kCount beta zetaSi alphaSi rSi ↔
    rSi ^ (alphaSi / alphaM) * deltaIabToGnb pM pS nTm nTs nM nS tM tS alphaM zetaM zetaSi ≤
      rM := by
  have hk' : (0 : ℝ) < (kCount : ℝ) := Nat.cast_pos.mpr hk
  rw [gnbBiasedMeanPower, iabBiasedMeanPower, deltaIabToGnb]
  set cM : ℝ := pM * nTm * nRu ^ 2 * tM / ((kCount : ℝ) * nM ^ 2)
  set cS : ℝ := pS * nTs * nRu ^ 2 * tS / ((kCount : ℝ) * nS ^ 2)
  have hcM : 0 < cM := by positivity
  have hcS : 0 < cS := by positivity
  have hRatio :
      cM / cS = pM * nTm * nS ^ 2 * tM / (pS * nTs * nM ^ 2 * tS) := by
    simp only [cM, cS]
    field_simp [hk'.ne', hnRu.ne', hnM.ne', hnS.ne', hpS.ne', hnTs.ne', htS.ne']
  have hL :
      cM * Real.exp (lognormalMu beta + (lognormalVar zetaM : ℝ) / 2) * rM ^ (-alphaM) ≤
        cS * Real.exp (lognormalMu beta + (lognormalVar zetaSi : ℝ) / 2) * rSi ^ (-alphaSi) ↔
      (cM / cS) * Real.exp (((lognormalVar zetaM : ℝ) - (lognormalVar zetaSi : ℝ)) / 2) *
          rSi ^ alphaSi ≤ rM ^ alphaM := by
    have h1 : rM ^ (-alphaM) = (rM ^ alphaM)⁻¹ := Real.rpow_neg hrM.le alphaM
    have h2 : rSi ^ (-alphaSi) = (rSi ^ alphaSi)⁻¹ := Real.rpow_neg hrSi.le alphaSi
    have hrM_pow : 0 < rM ^ alphaM := Real.rpow_pos_of_pos hrM alphaM
    have hrSi_pow : 0 < rSi ^ alphaSi := Real.rpow_pos_of_pos hrSi alphaSi
    have hexpDiff :
        Real.exp (lognormalMu beta + (lognormalVar zetaM : ℝ) / 2) /
          Real.exp (lognormalMu beta + (lognormalVar zetaSi : ℝ) / 2) =
        Real.exp (((lognormalVar zetaM : ℝ) - (lognormalVar zetaSi : ℝ)) / 2) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    rw [h1, h2]
    constructor
    · intro h
      have h' :
          cM * Real.exp (lognormalMu beta + (lognormalVar zetaM : ℝ) / 2) * rSi ^ alphaSi ≤
            cS * Real.exp (lognormalMu beta + (lognormalVar zetaSi : ℝ) / 2) * rM ^ alphaM := by
        have hpos :
            0 < rM ^ alphaM * rSi ^ alphaSi := mul_pos hrM_pow hrSi_pow
        have := mul_le_mul_of_nonneg_right h hpos.le
        have hleft :
            (cM * Real.exp (lognormalMu beta + (lognormalVar zetaM : ℝ) / 2) *
                (rM ^ alphaM)⁻¹) * (rM ^ alphaM * rSi ^ alphaSi) =
              cM * Real.exp (lognormalMu beta + (lognormalVar zetaM : ℝ) / 2) * rSi ^ alphaSi := by
          field_simp [hrM_pow.ne']
        have hright :
            (cS * Real.exp (lognormalMu beta + (lognormalVar zetaSi : ℝ) / 2) *
                (rSi ^ alphaSi)⁻¹) * (rM ^ alphaM * rSi ^ alphaSi) =
              cS * Real.exp (lognormalMu beta + (lognormalVar zetaSi : ℝ) / 2) * rM ^ alphaM := by
          field_simp [hrSi_pow.ne']
        rw [hleft, hright] at this
        exact this
      have hdiv := div_le_div_of_nonneg_right h'
        (mul_pos hcS (Real.exp_pos (lognormalMu beta + (lognormalVar zetaSi : ℝ) / 2))).le
      calc
        (cM / cS) * Real.exp (((lognormalVar zetaM : ℝ) - (lognormalVar zetaSi : ℝ)) / 2) *
            rSi ^ alphaSi
          = (cM * Real.exp (lognormalMu beta + (lognormalVar zetaM : ℝ) / 2) * rSi ^ alphaSi) /
              (cS * Real.exp (lognormalMu beta + (lognormalVar zetaSi : ℝ) / 2)) := by
            rw [← hexpDiff]
            ring
        _ ≤ (cS * Real.exp (lognormalMu beta + (lognormalVar zetaSi : ℝ) / 2) * rM ^ alphaM) /
              (cS * Real.exp (lognormalMu beta + (lognormalVar zetaSi : ℝ) / 2)) := hdiv
        _ = rM ^ alphaM := by
            have hd : cS * Real.exp (lognormalMu beta + (lognormalVar zetaSi : ℝ) / 2) ≠ 0 := by
              positivity
            field_simp [hd]
    · intro h
      have hdiv := mul_le_mul_of_nonneg_right h
        (mul_pos hcS (Real.exp_pos (lognormalMu beta + (lognormalVar zetaSi : ℝ) / 2))).le
      have hmul :
          cM * Real.exp (lognormalMu beta + (lognormalVar zetaM : ℝ) / 2) * rSi ^ alphaSi ≤
            cS * Real.exp (lognormalMu beta + (lognormalVar zetaSi : ℝ) / 2) * rM ^ alphaM := by
        calc
          cM * Real.exp (lognormalMu beta + (lognormalVar zetaM : ℝ) / 2) * rSi ^ alphaSi
            = ((cM / cS) * Real.exp (((lognormalVar zetaM : ℝ) - (lognormalVar zetaSi : ℝ)) / 2) *
                rSi ^ alphaSi) *
                (cS * Real.exp (lognormalMu beta + (lognormalVar zetaSi : ℝ) / 2)) := by
              rw [← hexpDiff]
              field_simp [hcS.ne']
          _ ≤ rM ^ alphaM * (cS * Real.exp (lognormalMu beta + (lognormalVar zetaSi : ℝ) / 2)) :=
              hdiv
          _ = cS * Real.exp (lognormalMu beta + (lognormalVar zetaSi : ℝ) / 2) * rM ^ alphaM := by
              ring
      have hinv := mul_le_mul_of_nonneg_right hmul
        (mul_pos (inv_pos.mpr hrM_pow) (inv_pos.mpr hrSi_pow)).le
      have hrM_ne : rM ^ alphaM ≠ 0 := hrM_pow.ne'
      have hrSi_ne : rSi ^ alphaSi ≠ 0 := hrSi_pow.ne'
      calc
        cM * Real.exp (lognormalMu beta + (lognormalVar zetaM : ℝ) / 2) * (rM ^ alphaM)⁻¹
          = (cM * Real.exp (lognormalMu beta + (lognormalVar zetaM : ℝ) / 2) * rSi ^ alphaSi) *
              ((rM ^ alphaM)⁻¹ * (rSi ^ alphaSi)⁻¹) := by
            field_simp [hrM_ne, hrSi_ne]
        _ ≤ (cS * Real.exp (lognormalMu beta + (lognormalVar zetaSi : ℝ) / 2) * rM ^ alphaM) *
              ((rM ^ alphaM)⁻¹ * (rSi ^ alphaSi)⁻¹) := hinv
        _ = cS * Real.exp (lognormalMu beta + (lognormalVar zetaSi : ℝ) / 2) *
              (rSi ^ alphaSi)⁻¹ := by
            field_simp [hrM_ne, hrSi_ne]
  rw [hL, hRatio]
  have hRHS_eq :
      (pM * nTm * nS ^ 2 * tM / (pS * nTs * nM ^ 2 * tS) *
          Real.exp (((lognormalVar zetaM : ℝ) - (lognormalVar zetaSi : ℝ)) / 2) *
          rSi ^ alphaSi) ^ (1 / alphaM) =
        rSi ^ (alphaSi / alphaM) *
          ((pM * nTm * nS ^ 2 * tM / (pS * nTs * nM ^ 2 * tS)) ^ (1 / alphaM) *
            Real.exp (((lognormalVar zetaM : ℝ) - (lognormalVar zetaSi : ℝ)) / (2 * alphaM))) := by
    have hpos1 : 0 ≤ pM * nTm * nS ^ 2 * tM / (pS * nTs * nM ^ 2 * tS) := by positivity
    have hpos2 : 0 ≤ Real.exp (((lognormalVar zetaM : ℝ) - (lognormalVar zetaSi : ℝ)) / 2) :=
      Real.exp_nonneg _
    have hpos3 : 0 ≤ rSi ^ alphaSi := (Real.rpow_pos_of_pos hrSi alphaSi).le
    rw [Real.mul_rpow (mul_nonneg hpos1 hpos2) hpos3, Real.mul_rpow hpos1 hpos2,
      ← Real.rpow_mul hrSi.le, ← Real.exp_mul]
    have hexp_eq :
        ((lognormalVar zetaM : ℝ) - (lognormalVar zetaSi : ℝ)) / 2 * (1 / alphaM) =
          ((lognormalVar zetaM : ℝ) - (lognormalVar zetaSi : ℝ)) / (2 * alphaM) := by
      field_simp [haM.ne']
    have halp_eq : alphaSi * (1 / alphaM) = alphaSi / alphaM := by field_simp [haM.ne']
    rw [hexp_eq, halp_eq]
    ring
  rw [← hRHS_eq]
  have hLHS_pos :
      0 ≤ pM * nTm * nS ^ 2 * tM / (pS * nTs * nM ^ 2 * tS) *
        Real.exp (((lognormalVar zetaM : ℝ) - (lognormalVar zetaSi : ℝ)) / 2) * rSi ^ alphaSi := by
    positivity
  constructor
  · intro h
    have h1 := Real.rpow_le_rpow hLHS_pos h (one_div_pos.mpr haM).le
    rw [← Real.rpow_mul hrM.le, mul_one_div_cancel haM.ne', Real.rpow_one] at h1
    exact h1
  · intro h
    have h1 := Real.rpow_le_rpow (by positivity) h haM.le
    rw [← Real.rpow_mul hLHS_pos, one_div_mul_cancel haM.ne', Real.rpow_one] at h1
    exact h1

/-- Exact equivalence for comparing LoS vs NLoS IAB-node biased mean power (`access.tex`
Appendix B). -/
theorem iab_ge_iab_power_iff_dist
    {pS nTs nRu nS tS alphaSi alphaSj zetaSi zetaSj beta rSi rSj : ℝ}
    {kCount : ℕ} (hk : 0 < kCount) (hpS : 0 < pS) (hnTs : 0 < nTs) (hnRu : 0 < nRu)
    (hnS : 0 < nS) (htS : 0 < tS) (haSj : 0 < alphaSj) (hrSi : 0 < rSi) (hrSj : 0 < rSj) :
    iabBiasedMeanPower pS nTs nRu nS tS kCount beta zetaSj alphaSj rSj ≤
      iabBiasedMeanPower pS nTs nRu nS tS kCount beta zetaSi alphaSi rSi ↔
    rSi ^ (alphaSi / alphaSj) * deltaIabCross alphaSj zetaSi zetaSj ≤ rSj := by
  have h := iab_ge_gnb_power_iff_dist
    (pM := pS) (pS := pS) (nTm := nTs) (nTs := nTs) (nRu := nRu) (nM := nS) (nS := nS)
    (tM := tS) (tS := tS) (alphaM := alphaSj) (alphaSi := alphaSi) (zetaM := zetaSj)
    (zetaSi := zetaSi) (beta := beta) (rM := rSj) (rSi := rSi)
    hk hpS hpS hnTs hnTs hnRu hnS hnS htS htS haSj hrSj hrSi
  rw [iabBiasedMeanPower]
  simpa only [gnbBiasedMeanPower, deltaIabToGnb, deltaIabCross, div_self (by positivity :
    pS * nTs * nS ^ 2 * tS ≠ 0), Real.one_rpow, one_mul] using h

/-- Reciprocal scaling identity connecting Proposition 2's `Δ_{i,1}` and Proposition 3's `Δ_i`:
`deltaIabToGnb ... ^ α_m * deltaGnbToIab ... ^ α_{s,i} = 1` under positive parameters. -/
theorem deltaIabToGnb_rpow_mul_deltaGnbToIab_rpow
    {pM pS nTm nTs nM nS tM tS alphaM alphaSi zetaM zetaSi : ℝ}
    (hpM : 0 < pM) (hpS : 0 < pS) (hnTm : 0 < nTm) (hnTs : 0 < nTs) (hnM : 0 < nM)
    (hnS : 0 < nS) (htM : 0 < tM) (htS : 0 < tS) (haM : 0 < alphaM) (haSi : 0 < alphaSi) :
    (deltaIabToGnb pM pS nTm nTs nM nS tM tS alphaM zetaM zetaSi) ^ alphaM *
      (deltaGnbToIab pM pS nTm nTs nM nS tM tS alphaSi zetaM zetaSi) ^ alphaSi = 1 := by
  rw [deltaIabToGnb, deltaGnbToIab]
  have h1 : 0 < pM * nTm * nS ^ 2 * tM / (pS * nTs * nM ^ 2 * tS) := by positivity
  have h2 : 0 < pS * nTs * nM ^ 2 * tS / (pM * nTm * nS ^ 2 * tM) := by positivity
  rw [Real.mul_rpow (Real.rpow_nonneg h1.le _) (Real.exp_nonneg _),
    Real.mul_rpow (Real.rpow_nonneg h2.le _) (Real.exp_nonneg _),
    ← Real.rpow_mul h1.le, ← Real.rpow_mul h2.le, ← Real.exp_mul, ← Real.exp_mul,
    one_div_mul_cancel haM.ne', one_div_mul_cancel haSi.ne', Real.rpow_one, Real.rpow_one]
  have hexp1 :
      (((lognormalVar zetaM : ℝ) - (lognormalVar zetaSi : ℝ)) / (2 * alphaM)) * alphaM =
        ((lognormalVar zetaM : ℝ) - (lognormalVar zetaSi : ℝ)) / 2 := by
    field_simp [haM.ne']
  have hexp2 :
      (((lognormalVar zetaSi : ℝ) - (lognormalVar zetaM : ℝ)) / (2 * alphaSi)) * alphaSi =
        ((lognormalVar zetaSi : ℝ) - (lognormalVar zetaM : ℝ)) / 2 := by
    field_simp [haSi.ne']
  rw [hexp1, hexp2]
  have hr :
      (pM * nTm * nS ^ 2 * tM / (pS * nTs * nM ^ 2 * tS)) *
        (pS * nTs * nM ^ 2 * tS / (pM * nTm * nS ^ 2 * tM)) = 1 := by
    field_simp [hpM.ne', hpS.ne', hnTm.ne', hnTs.ne', hnM.ne', hnS.ne', htM.ne', htS.ne']
  calc
    (pM * nTm * nS ^ 2 * tM / (pS * nTs * nM ^ 2 * tS)) *
        Real.exp (((lognormalVar zetaM : ℝ) - (lognormalVar zetaSi : ℝ)) / 2) *
      ((pS * nTs * nM ^ 2 * tS / (pM * nTm * nS ^ 2 * tM)) *
        Real.exp (((lognormalVar zetaSi : ℝ) - (lognormalVar zetaM : ℝ)) / 2))
      = ((pM * nTm * nS ^ 2 * tM / (pS * nTs * nM ^ 2 * tS)) *
          (pS * nTs * nM ^ 2 * tS / (pM * nTm * nS ^ 2 * tM))) *
          Real.exp (((lognormalVar zetaM : ℝ) - (lognormalVar zetaSi : ℝ)) / 2 +
            ((lognormalVar zetaSi : ℝ) - (lognormalVar zetaM : ℝ)) / 2) := by
          rw [Real.exp_add]; ring
    _ = 1 * Real.exp 0 := by rw [hr]; congr 2; ring
    _ = 1 := by simp

/-! ### Propositions 2, 3, and 4: Association Probabilities and Serving Distance PDFs -/

/-- Association probability `A_{s,i}` (`i = L, N`) that a typical UE is served by a type-`i`
IAB-node (`access.tex` Proposition 2, Eq. 19). -/
noncomputable def iabAssociationProb (lamM xi varrho alphaM alphaSi alphaSj : ℝ)
    (lamSi lamSj : ℝ → ℝ) (delta1 delta2 : ℝ) : ℝ :=
  let rSplit := (xi / (2 * delta1)) ^ (alphaM / alphaSi)
  (∫ r in (0 : ℝ)..rSplit,
    (1 - Real.pi * lamM * (r ^ (alphaSi / alphaM) * delta1) ^ 2) *
      (1 - pppContactCdf lamSj (r ^ (alphaSi / alphaSj) * delta2)) *
      pppContactPdf lamSi r) +
  (∫ r in Set.Ioi rSplit,
    (1 - mhcppContactCdf lamM xi varrho (r ^ (alphaSi / alphaM) * delta1)) *
      (1 - pppContactCdf lamSj (r ^ (alphaSi / alphaSj) * delta2)) *
      pppContactPdf lamSi r)

/-- Association probability `A_m` that a typical UE is served by a gNB (`access.tex`
Proposition 3, Eq. 20). -/
noncomputable def gnbAssociationProb (lamM xi varrho alphaM alphaL alphaN : ℝ)
    (lamL lamN : ℝ → ℝ) (deltaL deltaN : ℝ) : ℝ :=
  (∫ r in (0 : ℝ)..(xi / 2),
    (1 - pppContactCdf lamL (r ^ (alphaM / alphaL) * deltaL)) *
      (1 - pppContactCdf lamN (r ^ (alphaM / alphaN) * deltaN)) *
      (2 * Real.pi * lamM * r)) +
  (∫ r in Set.Ioi (xi / 2),
    (1 - pppContactCdf lamL (r ^ (alphaM / alphaL) * deltaL)) *
      (1 - pppContactCdf lamN (r ^ (alphaM / alphaN) * deltaN)) *
      mhcppContactPdf lamM xi varrho r)

/-- Conditional serving distance PDF `f̂_{R_{x_m, 0}}(r_m)` given the typical UE is served by
its nearest gNB (`access.tex` Proposition 4, Eq. 21). -/
noncomputable def gnbServingDistancePdf (assocM lamM xi varrho alphaM alphaL alphaN : ℝ)
    (lamL lamN : ℝ → ℝ) (deltaL deltaN rM : ℝ) : ℝ :=
  (1 / assocM) *
    (1 - pppContactCdf lamL (rM ^ (alphaM / alphaL) * deltaL)) *
    (1 - pppContactCdf lamN (rM ^ (alphaM / alphaN) * deltaN)) *
    mhcppContactPdf lamM xi varrho rM

/-- Conditional serving distance PDF `f̂_{R_{x_s^i, 0}}(r_{s,i})` given the typical UE is served
by its nearest type-`i` IAB-node (`access.tex` Proposition 4, Eq. 22). -/
noncomputable def iabServingDistancePdf (assocSi lamM xi varrho alphaM alphaSi alphaSj : ℝ)
    (lamSi lamSj : ℝ → ℝ) (delta1 delta2 rSi : ℝ) : ℝ :=
  (1 / assocSi) *
    (1 - mhcppContactCdf lamM xi varrho (rSi ^ (alphaSi / alphaM) * delta1)) *
    (1 - pppContactCdf lamSj (rSi ^ (alphaSi / alphaSj) * delta2)) *
    pppContactPdf lamSi rSi

/-- Conditional serving distance PDF `gnbServingDistancePdf` integrates to `1` over `(0, ∞)`
whenever `assocM ≠ 0` and the numerator integral equals `assocM` (`access.tex` Proposition 4,
Eq. 21). -/
theorem integral_gnbServingDistancePdf_eq_one
    {assocM lamM xi varrho alphaM alphaL alphaN : ℝ} {lamL lamN : ℝ → ℝ} {deltaL deltaN : ℝ}
    (hassoc : assocM ≠ 0)
    (hsplit :
      (∫ r in Set.Ioi (0 : ℝ),
        (1 - pppContactCdf lamL (r ^ (alphaM / alphaL) * deltaL)) *
        (1 - pppContactCdf lamN (r ^ (alphaM / alphaN) * deltaN)) *
        mhcppContactPdf lamM xi varrho r) = assocM) :
    ∫ r in Set.Ioi (0 : ℝ),
      gnbServingDistancePdf assocM lamM xi varrho alphaM alphaL alphaN lamL lamN deltaL deltaN r =
        1 := by
  have hrewrite :
      (fun r : ℝ ↦ gnbServingDistancePdf assocM lamM xi varrho alphaM alphaL alphaN
        lamL lamN deltaL deltaN r) =
      fun r : ℝ ↦ (1 / assocM) *
        ((1 - pppContactCdf lamL (r ^ (alphaM / alphaL) * deltaL)) *
         (1 - pppContactCdf lamN (r ^ (alphaM / alphaN) * deltaN)) *
         mhcppContactPdf lamM xi varrho r) := by
    ext r
    simp only [gnbServingDistancePdf]
    ring
  rw [hrewrite, integral_const_mul, hsplit, one_div_mul_cancel hassoc]

/-- Conditional serving distance PDF `iabServingDistancePdf` integrates to `1` over `(0, ∞)`
whenever `assocSi ≠ 0` and the numerator integral equals `assocSi` (`access.tex` Proposition 4,
Eq. 22). -/
theorem integral_iabServingDistancePdf_eq_one
    {assocSi lamM xi varrho alphaM alphaSi alphaSj : ℝ} {lamSi lamSj : ℝ → ℝ} {delta1 delta2 : ℝ}
    (hassoc : assocSi ≠ 0)
    (hsplit :
      (∫ r in Set.Ioi (0 : ℝ),
        (1 - mhcppContactCdf lamM xi varrho (r ^ (alphaSi / alphaM) * delta1)) *
        (1 - pppContactCdf lamSj (r ^ (alphaSi / alphaSj) * delta2)) *
        pppContactPdf lamSi r) = assocSi) :
    ∫ r in Set.Ioi (0 : ℝ),
      iabServingDistancePdf assocSi lamM xi varrho alphaM alphaSi alphaSj
        lamSi lamSj delta1 delta2 r = 1 := by
  have hrewrite :
      (fun r : ℝ ↦ iabServingDistancePdf assocSi lamM xi varrho alphaM alphaSi alphaSj
        lamSi lamSj delta1 delta2 r) =
      fun r : ℝ ↦ (1 / assocSi) *
        ((1 - mhcppContactCdf lamM xi varrho (r ^ (alphaSi / alphaM) * delta1)) *
         (1 - pppContactCdf lamSj (r ^ (alphaSi / alphaSj) * delta2)) *
         pppContactPdf lamSi r) := by
    ext r
    simp only [iabServingDistancePdf]
    ring
  rw [hrewrite, integral_const_mul, hsplit, one_div_mul_cancel hassoc]

end Papers.arxiv_2305_04615
