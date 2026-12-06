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

public import Papers.arxiv_2301_04028.NonIrreducibleAndNice
import Papers.arxiv_2301_04028.ExamplesAsymptotics
import PaperLib.NumberTheory.ModularForms.JacobiTheta.CharacteristicsModular
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# Section 10 ($M = 2$, Ramond): Parameters, 2-Isogeny Formulas, and Leading Asymptotics

Formalizes **Proposition 10.2 `1)`–`3)`** (`\label{n4:prop:2023-106b}`, `main.tex:4291–4360`) of
Minoru Wakimoto, *On the characters of a certain series of N=4 superconformal modules*
(`arXiv:2301.04028v1`):

- `indexIMR_two` ($I^{[2], R} = \{0, 1\}$),
- `prop_10_2_1_params` (central charge and Ramond highest-weight parameters),
- `prop_10_2_2_chars` ($(\eta(2\tau)/\eta(\tau))^3$ 2-isogeny formulas for $j \in \{0, 1\}$),
- `prop_10_2_3_leading_terms` (leading-term $q$-asymptotics as $\mathrm{Im}\,\tau \to +\infty$).
-/

public section

noncomputable section

namespace Papers.arxiv_2301_04028

open Complex Filter Topology ModularForm PaperLib.Algebra.Lie.AffineA11
  PaperLib.Algebra.Vertex.SmallN4
open scoped Real ModularForm

/-! ### Proposition 10.2 (`\label{n4:prop:2023-106b}`, `main.tex:4291–4360`): $M = 2$ (Ramond) -/

/-- The $M = 2$ Ramond index set is $I^{[2], R} = \{0, 1\}$ (`main.tex:4055, 4293`). -/
theorem indexIMR_two : indexIMR 2 = {0, 1} := by
  ext j
  simp only [indexIMR_def, Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff,
    Nat.cast_ofNat]
  constructor
  · rintro ⟨hlo, hhi⟩
    have h1 : -1 ≤ 2 * (j : ℝ) := by linarith
    have h2 : (j : ℝ) ≤ 1 := by linarith
    have hZ1 : -1 ≤ 2 * j := by exact_mod_cast h1
    have hZ2 : j ≤ 1 := by exact_mod_cast h2
    omega
  · rintro (rfl | rfl) <;> norm_num

/-- **Proposition 10.2 1) (`\label{n4:prop:2023-106b}`, `main.tex:4295–4304`)**: central charge and
Ramond highest-weight parameters for $M = 2$, $j \in I^{[2], R} = \{0, 1\}$. -/
theorem prop_10_2_1_params :
    centralChargeM 2 = -3 ∧
      weightHR 2 0 = -1 / 8 ∧ chargeSR 2 0 = 0 ∧
      weightHR 2 1 = 3 / 8 ∧ chargeSR 2 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [centralChargeM_def, weightHR_def, chargeSR_def] <;> norm_num

/-- **Proposition 10.2 2) (`\label{n4:prop:2023-106b}`, `main.tex:4305–4342`)**: conditional on
`KacWakimotoA11AdmissibleConjecture`, simplified $(\eta(2\tau)/\eta(\tau))^3$ 2-isogeny formulas for
$\mathrm{ch}^{(\pm)}_{V^{[2, j]R}}(\tau, z)$ ($j \in \{0, 1\}$) on $\mathcal{S}_{N=4}$. -/
theorem prop_10_2_2_chars (hKW : KacWakimotoA11AdmissibleConjecture)
    {τ z : ℂ} (hz : InSmallN4Strip τ z) :
    (moduleVR 2 0).char true τ z =
        (η (2 * τ) / η τ) ^ 3 *
          (jacobiTheta00 (2 * τ) z * jacobiTheta10 τ z) /
          (jacobiTheta10 (2 * τ) z * jacobiTheta01 (2 * τ) (2 * z)) ∧
      (moduleVR 2 0).char false τ z =
        (η (2 * τ) / η τ) ^ 3 *
          (jacobiTheta01 (2 * τ) z * jacobiTheta11 τ z) /
          (jacobiTheta11 (2 * τ) z * jacobiTheta01 (2 * τ) (2 * z)) ∧
      (moduleVR 2 1).char true τ z =
        (η (2 * τ) / η τ) ^ 3 *
          (jacobiTheta10 (2 * τ) z * jacobiTheta10 τ z) /
          (jacobiTheta00 (2 * τ) z * jacobiTheta01 (2 * τ) (2 * z)) ∧
      (moduleVR 2 1).char false τ z =
        -(η (2 * τ) / η τ) ^ 3 *
          (jacobiTheta11 (2 * τ) z * jacobiTheta11 τ z) /
          (jacobiTheta01 (2 * τ) z * jacobiTheta01 (2 * τ) (2 * z)) := by
  have hτ := hz.im_tau_pos
  have h2τ : 0 < (2 * τ).im := by
    simpa using im_natCast_mul_pos (by decide : 0 < 2) hτ
  have heta1 : η τ ≠ 0 := ModularForm.eta_ne_zero hτ
  have heta2 : η (2 * τ) ≠ 0 := ModularForm.eta_ne_zero h2τ
  obtain ⟨h00, h01, h10, h11⟩ := jacobiTheta_ne_zero_of_inSmallN4Strip hz
  have hj0 : (0 : ℤ) ∈ indexIMR 2 := by rw [indexIMR_two]; simp
  have hj1 : (1 : ℤ) ∈ indexIMR 2 := by rw [indexIMR_two]; simp
  obtain ⟨ht0_p, ht0_m⟩ := theorem_1_1_2_R hKW (by decide : 0 < 2) hj0 hz
  obtain ⟨ht1_p, ht1_m⟩ := theorem_1_1_2_R hKW (by decide : 0 < 2) hj1 hz
  have h00_01 := jacobiTheta00_mul_jacobiTheta01 hτ z
  have h2z_01 : jacobiTheta01 (2 * τ) (2 * z) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h00_01
    exact mul_ne_zero h00 h01 h00_01
  have h2_00_10 := jacobiTheta00_two_mul_jacobiTheta10_two hτ z
  have h2_01_11 := jacobiTheta01_two_mul_jacobiTheta11_two hτ z
  have h2_00 : jacobiTheta00 (2 * τ) z ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at h2_00_10
    exact mul_ne_zero (div_ne_zero (pow_ne_zero 2 heta2) heta1) h10 h2_00_10.symm
  have h2_10 : jacobiTheta10 (2 * τ) z ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at h2_00_10
    exact mul_ne_zero (div_ne_zero (pow_ne_zero 2 heta2) heta1) h10 h2_00_10.symm
  have h2_01 : jacobiTheta01 (2 * τ) z ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at h2_01_11
    exact mul_ne_zero (div_ne_zero (pow_ne_zero 2 heta2) heta1) h11 h2_01_11.symm
  have h2_11 : jacobiTheta11 (2 * τ) z ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at h2_01_11
    exact mul_ne_zero (div_ne_zero (pow_ne_zero 2 heta2) heta1) h11 h2_01_11.symm
  have hsgn0 : wakimotoSgn ((0 : ℤ) : ℝ) = -1 := by simp [wakimotoSgn_def]
  have hsgn1 : wakimotoSgn ((1 : ℤ) : ℝ) = 1 := by simp [wakimotoSgn_def]
  have hhalf2 : z + (1 : ℂ) * τ = z + (2 * τ) / 2 := by ring
  have hexp1 :
      cexp (2 * π * I * (1 : ℂ) ^ 2 * τ / 2) * cexp (4 * π * I * (1 : ℂ) * z / 2) =
        (cexp (-π * I * (2 * τ) / 4 - π * I * z) ^ 2)⁻¹ := by
    rw [← Complex.exp_add, ← Complex.exp_nat_mul, ← Complex.exp_neg]
    congr 1; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ht0_p, hsgn0]; simp only [Nat.cast_ofNat, Int.cast_zero, sq, mul_zero, zero_mul,
      zero_div, Complex.exp_zero, add_zero]
    rw [mul_assoc (jacobiTheta00 (2 * τ) z), h2_01_11,
      show jacobiTheta00 τ z * jacobiTheta01 τ z * jacobiTheta11 τ z =
        (jacobiTheta00 τ z * jacobiTheta01 τ z) * jacobiTheta11 τ z by ring, h00_01]
    field_simp [h2_10, h2z_01, h11, heta1, heta2]
  · rw [ht0_m, hsgn0]; simp only [Nat.cast_ofNat, Int.cast_zero, sq, mul_zero, zero_mul,
      zero_div, Complex.exp_zero, add_zero]
    rw [show jacobiTheta00 (2 * τ) z * jacobiTheta01 (2 * τ) z * jacobiTheta10 (2 * τ) z =
          jacobiTheta01 (2 * τ) z * (jacobiTheta00 (2 * τ) z * jacobiTheta10 (2 * τ) z) by ring,
      h2_00_10,
      show jacobiTheta00 τ z * jacobiTheta01 τ z * jacobiTheta10 τ z =
        (jacobiTheta00 τ z * jacobiTheta01 τ z) * jacobiTheta10 τ z by ring, h00_01]
    field_simp [h2_11, h2z_01, h10, heta1, heta2]
  · rw [ht1_p, hsgn1, Nat.cast_ofNat, Int.cast_one, mul_assoc (-1 : ℂ), hexp1, hhalf2,
      jacobiTheta00_add_half_tau, jacobiTheta01_add_half_tau,
      jacobiTheta10_add_half_tau, jacobiTheta11_add_half_tau,
      show jacobiTheta00 τ z * jacobiTheta01 τ z * jacobiTheta11 τ z =
        (jacobiTheta00 τ z * jacobiTheta01 τ z) * jacobiTheta11 τ z by ring, h00_01]
    have hE : cexp (-π * I * (2 * τ) / 4 - π * I * z) ≠ 0 := Complex.exp_ne_zero _
    generalize cexp (-π * I * (2 * τ) / 4 - π * I * z) = E at hE
    have hnum_id :
        (E * jacobiTheta10 (2 * τ) z) * (-I * E * jacobiTheta11 (2 * τ) z) *
            (-I * E * jacobiTheta01 (2 * τ) z) =
          -E ^ 3 * jacobiTheta10 (2 * τ) z * (jacobiTheta01 (2 * τ) z * jacobiTheta11 (2 * τ) z) :=
      by linear_combination E ^ 3 * jacobiTheta10 (2 * τ) z * jacobiTheta01 (2 * τ) z *
          jacobiTheta11 (2 * τ) z * I_sq
    rw [hnum_id, h2_01_11]
    field_simp [h2_00, h2z_01, h11, heta1, heta2, hE]
  · rw [ht1_m, hsgn1, Nat.cast_ofNat, Int.cast_one, mul_assoc (-1 : ℂ), hexp1, hhalf2,
      jacobiTheta00_add_half_tau, jacobiTheta01_add_half_tau,
      jacobiTheta10_add_half_tau, jacobiTheta11_add_half_tau,
      show jacobiTheta00 τ z * jacobiTheta01 τ z * jacobiTheta10 τ z =
        (jacobiTheta00 τ z * jacobiTheta01 τ z) * jacobiTheta10 τ z by ring, h00_01]
    have hE : cexp (-π * I * (2 * τ) / 4 - π * I * z) ≠ 0 := Complex.exp_ne_zero _
    generalize cexp (-π * I * (2 * τ) / 4 - π * I * z) = E at hE
    have hnum_id :
        (E * jacobiTheta10 (2 * τ) z) * (-I * E * jacobiTheta11 (2 * τ) z) *
            (E * jacobiTheta00 (2 * τ) z) =
          -I * E ^ 3 * jacobiTheta11 (2 * τ) z *
            (jacobiTheta00 (2 * τ) z * jacobiTheta10 (2 * τ) z) := by ring
    rw [hnum_id, h2_00_10]
    field_simp [h2_01, h2z_01, h10, heta1, heta2, hE, I_ne_zero]

/-- **Proposition 10.2 3) (`\label{n4:prop:2023-106b}`, `main.tex:4343–4358`)**: conditional on
`KacWakimotoA11AdmissibleConjecture`, leading-term $q$-asymptotics as
$\mathrm{Im}\,\tau \to +\infty$ for fixed $z \in \mathbb{C}$ with $\mathrm{Im}\,z < 0$ (both
`(i)` $j = 0$ and `(ii)` $j = 1$, for both `(+)` and `(-)`). -/
theorem prop_10_2_3_leading_terms (hKW : KacWakimotoA11AdmissibleConjecture)
    {z : ℂ} (hz : z.im < 0) (sign : Bool) :
    (Tendsto
        (fun τ : ℂ ↦
          cexp (-2 * π * I * τ * (-centralChargeM 2 / 24 + weightHR 2 0)) *
            (moduleVR 2 0).char sign τ z)
        (comap Complex.im atTop)
        (𝓝 (cexp (2 * π * I * chargeSR 2 0 * z))) ∧
      cexp (2 * π * I * chargeSR 2 0 * z) = 1) ∧
    (Tendsto
        (fun τ : ℂ ↦
          cexp (-2 * π * I * τ * (-centralChargeM 2 / 24 + weightHR 2 1)) *
            (moduleVR 2 1).char sign τ z)
        (comap Complex.im atTop)
        (𝓝 (cexp (2 * π * I * chargeSR 2 1 * z) *
          (1 + (if sign then 1 else -1) * cexp (-2 * π * I * z)) ^ 2)) ∧
      cexp (2 * π * I * chargeSR 2 1 * z) *
          (1 + (if sign then 1 else -1) * cexp (-2 * π * I * z)) ^ 2 =
        cexp (2 * π * I * z) * (1 + (if sign then 1 else -1) * cexp (-2 * π * I * z)) ^ 2) := by
  obtain ⟨hc, hh0, hs0, hh1, hs1⟩ := prop_10_2_1_params
  have heta := tendsto_eta_two_div_eta_cube
  have ht01_2z : Tendsto (fun τ : ℂ ↦ jacobiTheta01 (2 * τ) (2 * z))
      (comap Complex.im atTop) (𝓝 1) :=
    (tendsto_jacobiTheta01_scale two_pos (2 * z)).congr fun τ ↦ by push_cast; rfl
  have ht00_2 : Tendsto (fun τ : ℂ ↦ jacobiTheta00 (2 * τ) z) (comap Complex.im atTop) (𝓝 1) :=
    (tendsto_jacobiTheta00_scale two_pos z).congr fun τ ↦ by push_cast; rfl
  have ht01_2 : Tendsto (fun τ : ℂ ↦ jacobiTheta01 (2 * τ) z) (comap Complex.im atTop) (𝓝 1) :=
    (tendsto_jacobiTheta01_scale two_pos z).congr fun τ ↦ by push_cast; rfl
  have ht10_1 : Tendsto (fun τ : ℂ ↦ cexp (-π * I * τ / 4) * jacobiTheta10 τ z)
      (comap Complex.im atTop) (𝓝 (cexp (-π * I * z) * (1 + cexp (2 * π * I * z)))) :=
    (tendsto_jacobiTheta10_scale one_pos z).congr fun τ ↦ by push_cast; simp
  have ht11_1 : Tendsto (fun τ : ℂ ↦ cexp (-π * I * τ / 4) * jacobiTheta11 τ z)
      (comap Complex.im atTop) (𝓝 (-I * cexp (-π * I * z) * (1 - cexp (2 * π * I * z)))) :=
    (tendsto_jacobiTheta11_scale one_pos z).congr fun τ ↦ by push_cast; simp
  have ht10_2 : Tendsto (fun τ : ℂ ↦ cexp (-π * I * τ / 2) * jacobiTheta10 (2 * τ) z)
      (comap Complex.im atTop) (𝓝 (cexp (-π * I * z) * (1 + cexp (2 * π * I * z)))) :=
    (tendsto_jacobiTheta10_scale two_pos z).congr fun τ ↦ by push_cast; congr 2; ring
  have ht11_2 : Tendsto (fun τ : ℂ ↦ cexp (-π * I * τ / 2) * jacobiTheta11 (2 * τ) z)
      (comap Complex.im atTop) (𝓝 (-I * cexp (-π * I * z) * (1 - cexp (2 * π * I * z)))) :=
    (tendsto_jacobiTheta11_scale two_pos z).congr fun τ ↦ by push_cast; congr 2; ring
  have h10_lim_ne : cexp (-π * I * z) * (1 + cexp (2 * π * I * z)) ≠ 0 := by
    refine mul_ne_zero (Complex.exp_ne_zero _) ?_
    intro h
    have heq : cexp (2 * π * I * z) = -1 := eq_neg_of_add_eq_zero_right h
    have hnorm := congrArg norm heq
    rw [Complex.norm_exp, norm_neg, norm_one, Real.exp_eq_one_iff] at hnorm
    have hre : (2 * π * I * z).re = -2 * π * z.im := by simp [Complex.mul_re]
    rw [hre] at hnorm
    nlinarith [Real.pi_pos]
  have h11_lim_ne : -I * cexp (-π * I * z) * (1 - cexp (2 * π * I * z)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (Complex.exp_ne_zero _))
      (by simpa using one_sub_cexp_ne_zero_of_im_neg two_ne_zero hz)
  refine ⟨⟨?_, by rw [hs0]; simp⟩, ⟨?_, by rw [hs1]; simp⟩⟩
  · rw [hc, hh0, hs0, show -(-3 : ℂ) / 24 + (-1 / 8) = 0 by ring]
    simp only [mul_zero, zero_mul, Complex.exp_zero, one_mul]
    cases sign
    · -- j = 0, sign = false
      have hnum := (heta.mul ht01_2).mul ht11_1
      have hden := ht11_2.mul ht01_2z
      have hlim : (1 * 1 * (-I * cexp (-π * I * z) * (1 - cexp (2 * π * I * z)))) /
          ((-I * cexp (-π * I * z) * (1 - cexp (2 * π * I * z))) * 1) = 1 := by
        rw [one_mul, one_mul, mul_one, div_self h11_lim_ne]
      rw [← hlim]
      refine (hnum.div hden (mul_ne_zero h11_lim_ne one_ne_zero)).congr' ?_
      filter_upwards [eventually_inSmallN4Strip hz] with τ hstrip
      rw [(prop_10_2_2_chars hKW hstrip).2.1]
      have hexp : cexp (-π * I * τ / 4) * cexp (-π * I * τ / 4) = cexp (-π * I * τ / 2) := by
        rw [← Complex.exp_add]; congr 1; ring
      have he_ne : cexp (-π * I * τ / 2) ≠ 0 := Complex.exp_ne_zero _
      calc (cexp (-π * I * τ / 4) * (η (2 * τ) / η τ) ^ 3 * jacobiTheta01 (2 * τ) z *
              (cexp (-π * I * τ / 4) * jacobiTheta11 τ z)) /
            ((cexp (-π * I * τ / 2) * jacobiTheta11 (2 * τ) z) * jacobiTheta01 (2 * τ) (2 * z))
          = ((cexp (-π * I * τ / 4) * cexp (-π * I * τ / 4)) *
              ((η (2 * τ) / η τ) ^ 3 * jacobiTheta01 (2 * τ) z * jacobiTheta11 τ z)) /
            (cexp (-π * I * τ / 2) * (jacobiTheta11 (2 * τ) z * jacobiTheta01 (2 * τ) (2 * z))) :=
            by ring
        _ = _ := by rw [hexp, mul_div_mul_left _ _ he_ne]; ring
    · -- j = 0, sign = true
      have hnum := (heta.mul ht00_2).mul ht10_1
      have hden := ht10_2.mul ht01_2z
      have hlim : (1 * 1 * (cexp (-π * I * z) * (1 + cexp (2 * π * I * z)))) /
          ((cexp (-π * I * z) * (1 + cexp (2 * π * I * z))) * 1) = 1 := by
        rw [one_mul, one_mul, mul_one, div_self h10_lim_ne]
      rw [← hlim]
      refine (hnum.div hden (mul_ne_zero h10_lim_ne one_ne_zero)).congr' ?_
      filter_upwards [eventually_inSmallN4Strip hz] with τ hstrip
      rw [(prop_10_2_2_chars hKW hstrip).1]
      have hexp : cexp (-π * I * τ / 4) * cexp (-π * I * τ / 4) = cexp (-π * I * τ / 2) := by
        rw [← Complex.exp_add]; congr 1; ring
      have he_ne : cexp (-π * I * τ / 2) ≠ 0 := Complex.exp_ne_zero _
      calc (cexp (-π * I * τ / 4) * (η (2 * τ) / η τ) ^ 3 * jacobiTheta00 (2 * τ) z *
              (cexp (-π * I * τ / 4) * jacobiTheta10 τ z)) /
            ((cexp (-π * I * τ / 2) * jacobiTheta10 (2 * τ) z) * jacobiTheta01 (2 * τ) (2 * z))
          = ((cexp (-π * I * τ / 4) * cexp (-π * I * τ / 4)) *
              ((η (2 * τ) / η τ) ^ 3 * jacobiTheta00 (2 * τ) z * jacobiTheta10 τ z)) /
            (cexp (-π * I * τ / 2) * (jacobiTheta10 (2 * τ) z * jacobiTheta01 (2 * τ) (2 * z))) :=
            by ring
        _ = _ := by rw [hexp, mul_div_mul_left _ _ he_ne]; ring
  · rw [hc, hh1, hs1, mul_one]
    cases sign
    · -- j = 1, sign = false
      simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul]
      have hnum := ((tendsto_const_nhds (x := (-1 : ℂ))).mul heta |>.mul ht11_2).mul ht11_1
      have hden := ht01_2.mul ht01_2z
      have hlim : ((-1 : ℂ) * 1 * (-I * cexp (-π * I * z) * (1 - cexp (2 * π * I * z))) *
            (-I * cexp (-π * I * z) * (1 - cexp (2 * π * I * z)))) / (1 * 1) =
          cexp (2 * π * I * z) * (1 + -cexp (-2 * π * I * z)) ^ 2 := by
        rw [mul_one, mul_one, div_one,
          show -π * I * z = -(π * I * z) by ring, Complex.exp_neg,
          show -2 * π * I * z = -(2 * π * I * z) by ring, Complex.exp_neg,
          show cexp (2 * π * I * z) = cexp (π * I * z) ^ 2 by
            rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring]
        have hez : cexp (π * I * z) ≠ 0 := Complex.exp_ne_zero (π * I * z)
        generalize cexp (π * I * z) = ez at hez
        field_simp [hez]
        linear_combination -(ez ^ 2 - 1) ^ 2 * I_sq
      rw [← hlim]
      refine (hnum.div hden (mul_ne_zero one_ne_zero one_ne_zero)).congr' ?_
      filter_upwards [eventually_inSmallN4Strip hz] with τ hstrip
      rw [(prop_10_2_2_chars hKW hstrip).2.2.2]
      have hexp : cexp (-π * I * τ / 4) * cexp (-π * I * τ / 2) * cexp (-π * I * τ / 4) =
          cexp (-2 * π * I * τ * (-(-3 : ℂ) / 24 + 3 / 8)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      calc (-1 * (cexp (-π * I * τ / 4) * (η (2 * τ) / η τ) ^ 3) *
              (cexp (-π * I * τ / 2) * jacobiTheta11 (2 * τ) z) *
              (cexp (-π * I * τ / 4) * jacobiTheta11 τ z)) /
            (jacobiTheta01 (2 * τ) z * jacobiTheta01 (2 * τ) (2 * z))
          = (cexp (-π * I * τ / 4) * cexp (-π * I * τ / 2) * cexp (-π * I * τ / 4)) *
              (-(η (2 * τ) / η τ) ^ 3 * (jacobiTheta11 (2 * τ) z * jacobiTheta11 τ z) /
                (jacobiTheta01 (2 * τ) z * jacobiTheta01 (2 * τ) (2 * z))) := by ring
        _ = _ := by rw [hexp]
    · -- j = 1, sign = true
      simp only [↓reduceIte, one_mul]
      have hnum := (heta.mul ht10_2).mul ht10_1
      have hden := ht00_2.mul ht01_2z
      have hlim : (1 * (cexp (-π * I * z) * (1 + cexp (2 * π * I * z))) *
            (cexp (-π * I * z) * (1 + cexp (2 * π * I * z)))) / (1 * 1) =
          cexp (2 * π * I * z) * (1 + cexp (-2 * π * I * z)) ^ 2 := by
        rw [mul_one, div_one,
          show -π * I * z = -(π * I * z) by ring, Complex.exp_neg,
          show -2 * π * I * z = -(2 * π * I * z) by ring, Complex.exp_neg,
          show cexp (2 * π * I * z) = cexp (π * I * z) ^ 2 by
            rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring]
        field_simp [Complex.exp_ne_zero (π * I * z)]
        ring
      rw [← hlim]
      refine (hnum.div hden (mul_ne_zero one_ne_zero one_ne_zero)).congr' ?_
      filter_upwards [eventually_inSmallN4Strip hz] with τ hstrip
      rw [(prop_10_2_2_chars hKW hstrip).2.2.1]
      have hexp : cexp (-π * I * τ / 4) * cexp (-π * I * τ / 2) * cexp (-π * I * τ / 4) =
          cexp (-2 * π * I * τ * (-(-3 : ℂ) / 24 + 3 / 8)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      calc (cexp (-π * I * τ / 4) * (η (2 * τ) / η τ) ^ 3 *
              (cexp (-π * I * τ / 2) * jacobiTheta10 (2 * τ) z) *
              (cexp (-π * I * τ / 4) * jacobiTheta10 τ z)) /
            (jacobiTheta00 (2 * τ) z * jacobiTheta01 (2 * τ) (2 * z))
          = (cexp (-π * I * τ / 4) * cexp (-π * I * τ / 2) * cexp (-π * I * τ / 4)) *
              ((η (2 * τ) / η τ) ^ 3 * (jacobiTheta10 (2 * τ) z * jacobiTheta10 τ z) /
                (jacobiTheta00 (2 * τ) z * jacobiTheta01 (2 * τ) (2 * z))) := by ring
        _ = _ := by rw [hexp]

end Papers.arxiv_2301_04028
