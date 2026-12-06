module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minoru Wakimoto, "On the characters of a
   certain series of N=4 superconformal modules", arXiv:2301.04028,
   https://arxiv.org/abs/2301.04028. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2301_04028.Examples
import Papers.arxiv_2301_04028.ExamplesAsymptotics
import PaperLib.NumberTheory.ModularForms.JacobiTheta.CharacteristicsModular

/-!
# Section 10 ($M = 2$, NS): Leading-Term $q$-Asymptotics

Formalizes **Proposition 10.1 `3)`** (`\label{n4:prop:2023-106a}`, `main.tex:4095–4115`) of Minoru
Wakimoto, *On the characters of a certain series of N=4 superconformal modules*
(`arXiv:2301.04028v1`): the leading-term $q$-asymptotics as $\mathrm{Im}\,\tau \to +\infty$ for
fixed $z \in \mathbb{C}$ with $\mathrm{Im}\,z < 0$ of the Neveu--Schwarz $M = 2$ characters
$\mathrm{ch}^{(\pm)}_{V^{[2, \pm 1/2]}}(\tau, z)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_04028

open Complex Filter Topology ModularForm PaperLib.Algebra.Vertex.SmallN4
open scoped Real ModularForm

/-! ### Proposition 10.1 `3)` (`\label{n4:prop:2023-106a}`, `main.tex:4095–4115`): $M = 2$ (NS) -/

/-- **Proposition 10.1 3) (`\label{n4:prop:2023-106a}`, `main.tex:4095–4113`)**: conditional on
`KacWakimotoA11AdmissibleConjecture`, leading-term $q$-asymptotics as
$\mathrm{Im}\,\tau \to +\infty$ for fixed $z \in \mathbb{C}$ with $\mathrm{Im}\,z < 0$ (both
`(i)` $j = 1/2$ and `(ii)` $j = -1/2$, for both `(+)` and `(-)`). -/
theorem prop_10_1_3_leading_terms
    (hKW : PaperLib.Algebra.Lie.AffineA11.KacWakimotoA11AdmissibleConjecture)
    {z : ℂ} (hz : z.im < 0) (sign : Bool) :
    (Tendsto
        (fun τ : ℂ ↦
          cexp (-2 * π * I * τ * (-centralChargeM 2 / 24 + weightHNS 2 (1 / 2))) *
            (moduleVNS 2 (1 / 2)).char sign τ z)
        (comap Complex.im atTop)
        (𝓝 (cexp (2 * π * I * chargeSNS 2 (1 / 2) * z) / (1 - cexp (-4 * π * I * z)))) ∧
      cexp (2 * π * I * chargeSNS 2 (1 / 2) * z) / (1 - cexp (-4 * π * I * z)) =
        cexp (-π * I * z) / (1 - cexp (-4 * π * I * z))) ∧
    (Tendsto
        (fun τ : ℂ ↦
          cexp (-2 * π * I * τ * (-centralChargeM 2 / 24 + weightHNS 2 (-1 / 2))) *
            (moduleVNS 2 (-1 / 2)).char sign τ z)
        (comap Complex.im atTop)
        (𝓝 (cexp (2 * π * I * chargeSNS 2 (-1 / 2) * z) / (1 - cexp (-4 * π * I * z)))) ∧
      cexp (2 * π * I * chargeSNS 2 (-1 / 2) * z) / (1 - cexp (-4 * π * I * z)) =
        cexp (-3 * π * I * z) / (1 - cexp (-4 * π * I * z))) := by
  obtain ⟨hc, hh_pos, hs_pos, hh_neg, hs_neg⟩ := prop_10_1_1_params
  have hden4 : 1 - cexp (-4 * π * I * z) ≠ 0 := by
    simpa [neg_mul] using one_sub_cexp_ne_zero_of_im_neg (by norm_num : (-4 : ℝ) ≠ 0) hz
  have hden_11_2z : -I * cexp (-π * I * (2 * z)) * (1 - cexp (2 * π * I * (2 * z))) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (Complex.exp_ne_zero _)) ?_
    simpa [show 2 * π * I * (2 * z) = ((4 : ℝ) : ℂ) * π * I * z by push_cast; ring] using
      one_sub_cexp_ne_zero_of_im_neg (by norm_num : (4 : ℝ) ≠ 0) hz
  have heta := tendsto_eta_two_div_eta_cube
  have ht00_1 : Tendsto (fun τ : ℂ ↦ jacobiTheta00 τ z) (comap Complex.im atTop) (𝓝 1) :=
    (tendsto_jacobiTheta00_scale one_pos z).congr fun τ ↦ by simp
  have ht01_1 : Tendsto (fun τ : ℂ ↦ jacobiTheta01 τ z) (comap Complex.im atTop) (𝓝 1) :=
    (tendsto_jacobiTheta01_scale one_pos z).congr fun τ ↦ by simp
  have ht11_2z : Tendsto (fun τ : ℂ ↦ cexp (-π * I * τ / 2) * jacobiTheta11 (2 * τ) (2 * z))
      (comap Complex.im atTop)
      (𝓝 (-I * cexp (-π * I * (2 * z)) * (1 - cexp (2 * π * I * (2 * z))))) := by
    refine (tendsto_jacobiTheta11_scale two_pos (2 * z)).congr fun τ ↦ ?_
    push_cast; congr 2; ring
  have hexp_2z : -I * cexp (-π * I * (2 * z)) * (1 - cexp (2 * π * I * (2 * z))) =
      I * cexp (2 * π * I * z) * (1 - cexp (-4 * π * I * z)) := by
    rw [show -π * I * (2 * z) = -2 * π * I * z by ring,
      show 2 * π * I * (2 * z) = 4 * π * I * z by ring,
      show -2 * π * I * z = -(2 * π * I * z) by ring,
      show -4 * π * I * z = -(4 * π * I * z) by ring,
      Complex.exp_neg, Complex.exp_neg,
      show cexp (4 * π * I * z) = cexp (2 * π * I * z) ^ 2 by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring]
    field_simp [Complex.exp_ne_zero (2 * π * I * z)]; ring
  have hs1 : cexp (2 * π * I * chargeSNS 2 (1 / 2) * z) = cexp (-π * I * z) := by
    rw [hs_pos]; congr 1; ring
  have hs2 : cexp (2 * π * I * chargeSNS 2 (-1 / 2) * z) = cexp (-3 * π * I * z) := by
    rw [hs_neg]; congr 1; ring
  refine ⟨⟨?_, by rw [hs1]⟩, ⟨?_, by rw [hs2]⟩⟩
  · rw [hc, hh_pos, hs1]
    cases sign
    · -- j = 1/2, sign = false
      have hnum := (heta.mul (tendsto_jacobiTheta01_two_add_half_tau z)).mul ht01_1
      have hden := (tendsto_jacobiTheta11_two_add_half_tau z).mul ht11_2z
      have hden_ne : (-I * cexp (-π * I * z)) *
          (-I * cexp (-π * I * (2 * z)) * (1 - cexp (2 * π * I * (2 * z)))) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (Complex.exp_ne_zero _)) hden_11_2z
      have hlim : (1 * 1 * 1) /
          ((-I * cexp (-π * I * z)) *
            (-I * cexp (-π * I * (2 * z)) * (1 - cexp (2 * π * I * (2 * z))))) =
          cexp (-π * I * z) / (1 - cexp (-4 * π * I * z)) := by
        rw [hexp_2z]
        have hprod : (-I * cexp (-π * I * z)) *
            (I * cexp (2 * π * I * z) * (1 - cexp (-4 * π * I * z))) =
            cexp (π * I * z) * (1 - cexp (-4 * π * I * z)) := by
          calc (-I * cexp (-π * I * z)) *
                (I * cexp (2 * π * I * z) * (1 - cexp (-4 * π * I * z)))
              = (-I * I) * (cexp (-π * I * z) * cexp (2 * π * I * z)) *
                  (1 - cexp (-4 * π * I * z)) := by ring
            _ = _ := by
                rw [show -I * I = (1 : ℂ) by linear_combination -I_sq, one_mul,
                  ← Complex.exp_add, show -π * I * z + 2 * π * I * z = π * I * z by ring]
        rw [hprod, show -π * I * z = -(π * I * z) by ring, Complex.exp_neg]
        field_simp [Complex.exp_ne_zero (π * I * z), hden4]
      rw [← hlim]
      refine (hnum.div hden hden_ne).congr' ?_
      filter_upwards [eventually_inSmallN4Strip hz] with τ hstrip
      rw [(prop_10_1_2_chars hKW hstrip).2.2.1]
      have hexp_τ : cexp (-2 * π * I * τ * (-(-3 : ℂ) / 24 + (-1 / 4))) =
          cexp (π * I * τ / 4) := by congr 1; ring
      have hexp_cancel : cexp (π * I * τ / 4) * cexp (-π * I * τ / 2) =
          cexp (-π * I * τ / 4) := by rw [← Complex.exp_add]; congr 1; ring
      rw [hexp_τ]
      have he_ne : cexp (-π * I * τ / 2) ≠ 0 := Complex.exp_ne_zero _
      calc (cexp (-π * I * τ / 4) * (η (2 * τ) / η τ) ^ 3 *
              jacobiTheta01 (2 * τ) (z + τ / 2) * jacobiTheta01 τ z) /
            (jacobiTheta11 (2 * τ) (z + τ / 2) *
              (cexp (-π * I * τ / 2) * jacobiTheta11 (2 * τ) (2 * z)))
          = ((cexp (π * I * τ / 4) * cexp (-π * I * τ / 2)) * (η (2 * τ) / η τ) ^ 3 *
              jacobiTheta01 (2 * τ) (z + τ / 2) * jacobiTheta01 τ z) /
            (cexp (-π * I * τ / 2) * (jacobiTheta11 (2 * τ) (z + τ / 2) *
              jacobiTheta11 (2 * τ) (2 * z))) := by rw [hexp_cancel]; ring_nf
        _ = _ := by field_simp [he_ne]
    · -- j = 1/2, sign = true
      have hnum := ((tendsto_const_nhds (x := I)).mul heta |>.mul
        (tendsto_jacobiTheta00_two_add_half_tau z)).mul ht00_1
      have hden := (tendsto_jacobiTheta10_two_add_half_tau z).mul ht11_2z
      have hden_ne : cexp (-π * I * z) *
          (-I * cexp (-π * I * (2 * z)) * (1 - cexp (2 * π * I * (2 * z)))) ≠ 0 :=
        mul_ne_zero (Complex.exp_ne_zero _) hden_11_2z
      have hlim : (I * 1 * 1 * 1) /
          (cexp (-π * I * z) *
            (-I * cexp (-π * I * (2 * z)) * (1 - cexp (2 * π * I * (2 * z))))) =
          cexp (-π * I * z) / (1 - cexp (-4 * π * I * z)) := by
        rw [hexp_2z]
        have hprod : cexp (-π * I * z) *
            (I * cexp (2 * π * I * z) * (1 - cexp (-4 * π * I * z))) =
            I * cexp (π * I * z) * (1 - cexp (-4 * π * I * z)) := by
          calc cexp (-π * I * z) * (I * cexp (2 * π * I * z) * (1 - cexp (-4 * π * I * z)))
              = I * (cexp (-π * I * z) * cexp (2 * π * I * z)) * (1 - cexp (-4 * π * I * z)) := by
                ring
            _ = _ := by
                rw [← Complex.exp_add, show -π * I * z + 2 * π * I * z = π * I * z by ring]
        rw [hprod, show -π * I * z = -(π * I * z) by ring, Complex.exp_neg]
        field_simp [I_ne_zero, Complex.exp_ne_zero (π * I * z), hden4]
      rw [← hlim]
      refine (hnum.div hden hden_ne).congr' ?_
      filter_upwards [eventually_inSmallN4Strip hz] with τ hstrip
      rw [(prop_10_1_2_chars hKW hstrip).1]
      have hexp_τ : cexp (-2 * π * I * τ * (-(-3 : ℂ) / 24 + (-1 / 4))) =
          cexp (π * I * τ / 4) := by congr 1; ring
      have hexp_cancel : cexp (π * I * τ / 4) * cexp (-π * I * τ / 2) =
          cexp (-π * I * τ / 4) := by rw [← Complex.exp_add]; congr 1; ring
      rw [hexp_τ]
      have he_ne : cexp (-π * I * τ / 2) ≠ 0 := Complex.exp_ne_zero _
      calc (I * (cexp (-π * I * τ / 4) * (η (2 * τ) / η τ) ^ 3) *
              jacobiTheta00 (2 * τ) (z + τ / 2) * jacobiTheta00 τ z) /
            (jacobiTheta10 (2 * τ) (z + τ / 2) *
              (cexp (-π * I * τ / 2) * jacobiTheta11 (2 * τ) (2 * z)))
          = (I * ((cexp (π * I * τ / 4) * cexp (-π * I * τ / 2)) * (η (2 * τ) / η τ) ^ 3) *
              jacobiTheta00 (2 * τ) (z + τ / 2) * jacobiTheta00 τ z) /
            (cexp (-π * I * τ / 2) * (jacobiTheta10 (2 * τ) (z + τ / 2) *
              jacobiTheta11 (2 * τ) (2 * z))) := by rw [hexp_cancel]; ring_nf
        _ = _ := by field_simp [he_ne]
  · rw [hc, hh_neg, hs2]
    have ht00_sub : Tendsto (fun τ : ℂ ↦ jacobiTheta00 (2 * τ) (z - τ / 2))
        (comap Complex.im atTop) (𝓝 1) :=
      (tendsto_jacobiTheta00_two_add_half_tau (-z)).congr fun τ ↦ by
        rw [show -z + τ / 2 = -(z - τ / 2) by ring, jacobiTheta00_neg]
    have ht01_sub : Tendsto (fun τ : ℂ ↦ jacobiTheta01 (2 * τ) (z - τ / 2))
        (comap Complex.im atTop) (𝓝 1) :=
      (tendsto_jacobiTheta01_two_add_half_tau (-z)).congr fun τ ↦ by
        rw [show -z + τ / 2 = -(z - τ / 2) by ring, jacobiTheta01_neg]
    have ht10_sub : Tendsto (fun τ : ℂ ↦ jacobiTheta10 (2 * τ) (z - τ / 2))
        (comap Complex.im atTop) (𝓝 (cexp (π * I * z))) :=
      (tendsto_jacobiTheta10_two_add_half_tau (-z)).congr (fun τ ↦ by
        rw [show -z + τ / 2 = -(z - τ / 2) by ring, jacobiTheta10_neg]) |>.trans
        (by rw [show -π * I * -z = π * I * z by ring])
    have ht11_sub : Tendsto (fun τ : ℂ ↦ jacobiTheta11 (2 * τ) (z - τ / 2))
        (comap Complex.im atTop) (𝓝 (I * cexp (π * I * z))) := by
      have h := (tendsto_jacobiTheta11_two_add_half_tau (-z)).neg
      rw [show -(-I * cexp (-π * I * -z)) = I * cexp (π * I * z) by
        rw [show -π * I * -z = π * I * z by ring]; ring] at h
      exact h.congr fun τ ↦ by
        rw [show -z + τ / 2 = -(z - τ / 2) by ring, jacobiTheta11_neg, neg_neg]
    cases sign
    · -- j = -1/2, sign = false
      have hnum := ((tendsto_const_nhds (x := (-1 : ℂ))).mul heta |>.mul ht01_sub).mul ht01_1
      have hden := ht11_sub.mul ht11_2z
      have hden_ne : (I * cexp (π * I * z)) *
          (-I * cexp (-π * I * (2 * z)) * (1 - cexp (2 * π * I * (2 * z)))) ≠ 0 :=
        mul_ne_zero (mul_ne_zero I_ne_zero (Complex.exp_ne_zero _)) hden_11_2z
      have hlim : ((-1 : ℂ) * 1 * 1 * 1) /
          ((I * cexp (π * I * z)) *
            (-I * cexp (-π * I * (2 * z)) * (1 - cexp (2 * π * I * (2 * z))))) =
          cexp (-3 * π * I * z) / (1 - cexp (-4 * π * I * z)) := by
        rw [hexp_2z]
        have hprod : (I * cexp (π * I * z)) *
            (I * cexp (2 * π * I * z) * (1 - cexp (-4 * π * I * z))) =
            -cexp (3 * π * I * z) * (1 - cexp (-4 * π * I * z)) := by
          calc (I * cexp (π * I * z)) *
                (I * cexp (2 * π * I * z) * (1 - cexp (-4 * π * I * z)))
              = (I ^ 2) * (cexp (π * I * z) * cexp (2 * π * I * z)) *
                  (1 - cexp (-4 * π * I * z)) := by ring
            _ = _ := by
                rw [I_sq, ← Complex.exp_add,
                  show π * I * z + 2 * π * I * z = 3 * π * I * z by ring]; ring
        rw [hprod, show -3 * π * I * z = -(3 * π * I * z) by ring, Complex.exp_neg]
        field_simp [Complex.exp_ne_zero (3 * π * I * z), hden4]
      rw [← hlim]
      refine (hnum.div hden hden_ne).congr' ?_
      filter_upwards [eventually_inSmallN4Strip hz] with τ hstrip
      rw [(prop_10_1_2_chars hKW hstrip).2.2.2]
      have hexp_τ : cexp (-2 * π * I * τ * (-(-3 : ℂ) / 24 + (-1 / 4))) =
          cexp (π * I * τ / 4) := by congr 1; ring
      have hexp_cancel : cexp (π * I * τ / 4) * cexp (-π * I * τ / 2) =
          cexp (-π * I * τ / 4) := by rw [← Complex.exp_add]; congr 1; ring
      rw [hexp_τ]
      have he_ne : cexp (-π * I * τ / 2) ≠ 0 := Complex.exp_ne_zero _
      calc (-1 * (cexp (-π * I * τ / 4) * (η (2 * τ) / η τ) ^ 3) *
              jacobiTheta01 (2 * τ) (z - τ / 2) * jacobiTheta01 τ z) /
            (jacobiTheta11 (2 * τ) (z - τ / 2) *
              (cexp (-π * I * τ / 2) * jacobiTheta11 (2 * τ) (2 * z)))
          = (-1 * ((cexp (π * I * τ / 4) * cexp (-π * I * τ / 2)) * (η (2 * τ) / η τ) ^ 3) *
              jacobiTheta01 (2 * τ) (z - τ / 2) * jacobiTheta01 τ z) /
            (cexp (-π * I * τ / 2) * (jacobiTheta11 (2 * τ) (z - τ / 2) *
              jacobiTheta11 (2 * τ) (2 * z))) := by rw [hexp_cancel]; ring_nf
        _ = _ := by field_simp [he_ne]
    · -- j = -1/2, sign = true
      have hnum := ((tendsto_const_nhds (x := I)).mul heta |>.mul ht00_sub).mul ht00_1
      have hden := ht10_sub.mul ht11_2z
      have hden_ne : cexp (π * I * z) *
          (-I * cexp (-π * I * (2 * z)) * (1 - cexp (2 * π * I * (2 * z)))) ≠ 0 :=
        mul_ne_zero (Complex.exp_ne_zero _) hden_11_2z
      have hlim : (I * 1 * 1 * 1) /
          (cexp (π * I * z) *
            (-I * cexp (-π * I * (2 * z)) * (1 - cexp (2 * π * I * (2 * z))))) =
          cexp (-3 * π * I * z) / (1 - cexp (-4 * π * I * z)) := by
        rw [hexp_2z]
        have hprod : cexp (π * I * z) *
            (I * cexp (2 * π * I * z) * (1 - cexp (-4 * π * I * z))) =
            I * cexp (3 * π * I * z) * (1 - cexp (-4 * π * I * z)) := by
          calc cexp (π * I * z) * (I * cexp (2 * π * I * z) * (1 - cexp (-4 * π * I * z)))
              = I * (cexp (π * I * z) * cexp (2 * π * I * z)) * (1 - cexp (-4 * π * I * z)) := by
                ring
            _ = _ := by
                rw [← Complex.exp_add, show π * I * z + 2 * π * I * z = 3 * π * I * z by ring]
        rw [hprod, show -3 * π * I * z = -(3 * π * I * z) by ring, Complex.exp_neg]
        field_simp [I_ne_zero, Complex.exp_ne_zero (3 * π * I * z), hden4]
      rw [← hlim]
      refine (hnum.div hden hden_ne).congr' ?_
      filter_upwards [eventually_inSmallN4Strip hz] with τ hstrip
      rw [(prop_10_1_2_chars hKW hstrip).2.1]
      have hexp_τ : cexp (-2 * π * I * τ * (-(-3 : ℂ) / 24 + (-1 / 4))) =
          cexp (π * I * τ / 4) := by congr 1; ring
      have hexp_cancel : cexp (π * I * τ / 4) * cexp (-π * I * τ / 2) =
          cexp (-π * I * τ / 4) := by rw [← Complex.exp_add]; congr 1; ring
      rw [hexp_τ]
      have he_ne : cexp (-π * I * τ / 2) ≠ 0 := Complex.exp_ne_zero _
      calc (I * (cexp (-π * I * τ / 4) * (η (2 * τ) / η τ) ^ 3) *
              jacobiTheta00 (2 * τ) (z - τ / 2) * jacobiTheta00 τ z) /
            (jacobiTheta10 (2 * τ) (z - τ / 2) *
              (cexp (-π * I * τ / 2) * jacobiTheta11 (2 * τ) (2 * z)))
          = (I * ((cexp (π * I * τ / 4) * cexp (-π * I * τ / 2)) * (η (2 * τ) / η τ) ^ 3) *
              jacobiTheta00 (2 * τ) (z - τ / 2) * jacobiTheta00 τ z) /
            (cexp (-π * I * τ / 2) * (jacobiTheta10 (2 * τ) (z - τ / 2) *
              jacobiTheta11 (2 * τ) (2 * z))) := by rw [hexp_cancel]; ring_nf
        _ = _ := by field_simp [he_ne]

end Papers.arxiv_2301_04028
