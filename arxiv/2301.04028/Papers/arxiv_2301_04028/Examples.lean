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
import PaperLib.NumberTheory.ModularForms.JacobiTheta.CharacteristicsModular
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# Section 10: Examples — The Case $M = 1$ and $M = 2$ (NS Parameters & 2-Isogeny Formulas)

Formalizes Example 10.1 and Proposition 10.1 `1)`–`2)` of Minoru Wakimoto, *On the characters of a
certain series of N=4 superconformal modules* (`arXiv:2301.04028v1`, `main.tex:3938–4093`), with
Section 10 asymptotic helpers in `ExamplesAsymptotics.lean`, Proposition 10.1 `3)` in
`ExamplesNSLeading.lean`, and Proposition 10.2 `1)`–`3)` in `ExamplesRamond.lean`:

- **Example 10.1 (`\label{ex:2022-1216a}`, `main.tex:3948–4049`)**: `eq_10_1_theta_half_tau`,
  `example_10_1_M_eq_1` (via `theorem_1_1_1_NS`, `theorem_1_1_2_R`, and `eq_10_1_theta_half_tau`
  on `InSmallN4Strip`), and `example_10_1_trivial_consistency` (0-megatheorem consistency with
  trivial NS/Ramond representations via `char_irred_zero`), plus `section_10_strip_witness`.
- **Proposition 10.1 `1)`–`2)` (`\label{n4:prop:2023-106a}`, `main.tex:4061–4093`)**:
  `indexIM_two`, `prop_10_1_1_params`, and `prop_10_1_2_chars` (`(η(2τ)/η(τ))^3` 2-isogeny
  formulas for $j = \pm 1/2$).
-/

public section

noncomputable section

namespace Papers.arxiv_2301_04028

open Complex Filter Topology ModularForm PaperLib.Algebra.Lie.AffineA11
  PaperLib.Algebra.Vertex.SmallN4
open scoped Real ModularForm

/-! ### Example 10.1 (`\label{ex:2022-1216a}`, `main.tex:3948–4043`): The Case $M = 1$ -/

/-- **Equation (10.1) (`\label{n4:eqn:2023-107a}`, `main.tex:3998–4010`)**: half-period shifts
$\tau / 2$ of all four Mumford theta functions. -/
theorem eq_10_1_theta_half_tau (τ z : ℂ) :
    jacobiTheta00 τ (z + τ / 2) = cexp (-π * I * τ / 4 - π * I * z) * jacobiTheta10 τ z ∧
      jacobiTheta01 τ (z + τ / 2) = -I * cexp (-π * I * τ / 4 - π * I * z) * jacobiTheta11 τ z ∧
      jacobiTheta10 τ (z + τ / 2) = cexp (-π * I * τ / 4 - π * I * z) * jacobiTheta00 τ z ∧
      jacobiTheta11 τ (z + τ / 2) = -I * cexp (-π * I * τ / 4 - π * I * z) * jacobiTheta01 τ z :=
  ⟨jacobiTheta00_add_half_tau τ z, jacobiTheta01_add_half_tau τ z,
   jacobiTheta10_add_half_tau τ z, jacobiTheta11_add_half_tau τ z⟩

/-- **Example 10.1 (`\label{ex:2022-1216a}`, `main.tex:3948–4043`)**: conditional on
`KacWakimotoA11AdmissibleConjecture`, for $M = 1$, $I^{[1]} = \{1/2\}$, $I^{[1], R} = \{0\}$,
$c^{[1]} = h^{[1, 1/2]} = s^{[1, 1/2]} = h^{[1, 0]R} = s^{[1, 0]R} = 0$, and by `theorem_1_1_1_NS`,
`theorem_1_1_2_R`, and Equation (10.1) (`eq_10_1_theta_half_tau`), both $V^{[1, 1/2]}$ and
$V^{[1, 0]R}$ have `(±)` characters equal to $1$ on $\mathcal{S}_{N=4}$. -/
theorem example_10_1_M_eq_1 (hKW : KacWakimotoA11AdmissibleConjecture) :
    indexIM 1 = {1 / 2} ∧
      indexIMR 1 = {0} ∧
      centralChargeM 1 = 0 ∧
      weightHNS 1 (1 / 2) = 0 ∧
      chargeSNS 1 (1 / 2) = 0 ∧
      weightHR 1 0 = 0 ∧
      chargeSR 1 0 = 0 ∧
      ∀ {τ z : ℂ}, InSmallN4Strip τ z → ∀ sign : Bool,
        (moduleVNS 1 (1 / 2)).char sign τ z = 1 ∧ (moduleVR 1 0).char sign τ z = 1 := by
  have hI1 : indexIM 1 = {1 / 2} := by
    ext j; simp only [indexIM_def, Set.mem_ofPred, Set.mem_singleton_iff, Nat.cast_one]
    constructor
    · rintro ⟨⟨n, ⟨k, rfl⟩, rfl⟩, hlo, hhi⟩
      have hk1 : 0 ≤ 2 * (k : ℝ) + 1 := by push_cast at hlo ⊢; linarith
      have hk2 : 2 * (k : ℝ) + 1 ≤ 1 := by push_cast at hhi ⊢; linarith
      have hZ1 : 0 ≤ 2 * k + 1 := by exact_mod_cast hk1
      have hZ2 : 2 * k + 1 ≤ 1 := by exact_mod_cast hk2
      have hk0 : k = 0 := by omega
      subst hk0; norm_num
    · rintro rfl
      exact ⟨⟨1, odd_one, by norm_num⟩, by norm_num, by norm_num⟩
  have hIR1 : indexIMR 1 = {0} := by
    ext j; simp only [indexIMR_def, Set.mem_ofPred, Set.mem_singleton_iff, Nat.cast_one]
    constructor
    · rintro ⟨hlo, hhi⟩
      have hZ1 : 0 ≤ (j : ℝ) := by linarith
      have hZ2 : 2 * (j : ℝ) ≤ 1 := by linarith
      have hj1 : 0 ≤ j := by exact_mod_cast hZ1
      have hj2 : 2 * j ≤ 1 := by exact_mod_cast hZ2
      omega
    · rintro rfl; norm_num
  refine ⟨hI1, hIR1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [centralChargeM_def]
  · simp [weightHNS_def]; norm_num
  · simp [chargeSNS_def]
  · simp [weightHR_def]
  · simp [chargeSR_def]
  · intro τ z hz sign
    obtain ⟨h00, h01, h10, h11⟩ := jacobiTheta_ne_zero_of_inSmallN4Strip hz
    obtain ⟨ht00, ht01, ht10, ht11⟩ := eq_10_1_theta_half_tau τ z
    have hjNS : (1 / 2 : ℝ) ∈ indexIM 1 := by rw [hI1]; simp
    have hjR : (0 : ℤ) ∈ indexIMR 1 := by rw [hIR1]; simp
    obtain ⟨hNS_p, hNS_m⟩ := theorem_1_1_1_NS hKW one_pos hjNS hz
    obtain ⟨hR_p, hR_m⟩ := theorem_1_1_2_R hKW one_pos hjR hz
    have hsgnNS : wakimotoSgn (1 / 2) = 1 := by simp [wakimotoSgn_def]
    have hsgnR : wakimotoSgn ((0 : ℤ) : ℝ) = -1 := by simp [wakimotoSgn_def]
    have hshift : z + ((1 / 2 : ℝ) : ℂ) * τ = z + τ / 2 := by push_cast; ring
    set E : ℂ := cexp (-π * I * τ / 4 - π * I * z)
    have hE : E ≠ 0 := Complex.exp_ne_zero _
    have hexpNS :
        cexp (2 * π * I * ((1 / 2 : ℝ) : ℂ) ^ 2 * τ) *
            cexp (4 * π * I * ((1 / 2 : ℝ) : ℂ) * z) * E ^ 2 = 1 := by
      dsimp only [E]
      rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
      convert Complex.exp_zero using 2
      push_cast; ring
    have hcexp0 : cexp (2 * π * I * ((0 : ℤ) : ℂ) ^ 2 * τ / (1 : ℕ)) = 1 := by simp
    have hcexp1 : cexp (4 * π * I * ((0 : ℤ) : ℂ) * z / (1 : ℕ)) = 1 := by simp
    constructor
    · cases sign
      · rw [hNS_m, hsgnNS, Nat.cast_one, one_mul, one_mul, div_one, div_one, hshift,
          ht00, ht01, ht10, ht11]
        have hrat :
            ((E * jacobiTheta10 τ z * (-I * E * jacobiTheta11 τ z) * (E * jacobiTheta00 τ z)) /
                (-I * E * jacobiTheta01 τ z)) *
              (jacobiTheta01 τ z /
                (jacobiTheta00 τ z * jacobiTheta10 τ z * jacobiTheta11 τ z)) = E ^ 2 := by
          field_simp [I_ne_zero, hE, h00, h01, h10, h11]
        calc
          cexp (2 * π * I * ((1 / 2 : ℝ) : ℂ) ^ 2 * τ) *
              cexp (4 * π * I * ((1 / 2 : ℝ) : ℂ) * z) *
              (E * jacobiTheta10 τ z * (-I * E * jacobiTheta11 τ z) * (E * jacobiTheta00 τ z) /
                (-I * E * jacobiTheta01 τ z)) *
              (jacobiTheta01 τ z /
                (jacobiTheta00 τ z * jacobiTheta10 τ z * jacobiTheta11 τ z))
              = cexp (2 * π * I * ((1 / 2 : ℝ) : ℂ) ^ 2 * τ) *
                  cexp (4 * π * I * ((1 / 2 : ℝ) : ℂ) * z) *
                  (((E * jacobiTheta10 τ z * (-I * E * jacobiTheta11 τ z) *
                      (E * jacobiTheta00 τ z)) / (-I * E * jacobiTheta01 τ z)) *
                    (jacobiTheta01 τ z /
                      (jacobiTheta00 τ z * jacobiTheta10 τ z * jacobiTheta11 τ z))) := by ring
          _ = cexp (2 * π * I * ((1 / 2 : ℝ) : ℂ) ^ 2 * τ) *
                cexp (4 * π * I * ((1 / 2 : ℝ) : ℂ) * z) * E ^ 2 := by rw [hrat]
          _ = 1 := hexpNS
      · rw [hNS_p, hsgnNS, Nat.cast_one, one_mul, div_one, div_one, hshift,
          ht00, ht01, ht10, ht11]
        have hrat :
            (-1 : ℂ) *
                ((E * jacobiTheta10 τ z * (-I * E * jacobiTheta11 τ z) *
                    (-I * E * jacobiTheta01 τ z)) / (E * jacobiTheta00 τ z)) *
              (jacobiTheta00 τ z /
                (jacobiTheta01 τ z * jacobiTheta10 τ z * jacobiTheta11 τ z)) = E ^ 2 := by
          rw [show E * jacobiTheta10 τ z * (-I * E * jacobiTheta11 τ z) *
                (-I * E * jacobiTheta01 τ z) =
              E ^ 3 * jacobiTheta10 τ z * jacobiTheta11 τ z *
                jacobiTheta01 τ z * I ^ 2 by ring, I_sq]
          field_simp [hE, h00, h01, h10, h11]
        calc
          (-1 : ℂ) * cexp (2 * π * I * ((1 / 2 : ℝ) : ℂ) ^ 2 * τ) *
              cexp (4 * π * I * ((1 / 2 : ℝ) : ℂ) * z) *
              (E * jacobiTheta10 τ z * (-I * E * jacobiTheta11 τ z) *
                (-I * E * jacobiTheta01 τ z) / (E * jacobiTheta00 τ z)) *
              (jacobiTheta00 τ z /
                (jacobiTheta01 τ z * jacobiTheta10 τ z * jacobiTheta11 τ z))
              = cexp (2 * π * I * ((1 / 2 : ℝ) : ℂ) ^ 2 * τ) *
                  cexp (4 * π * I * ((1 / 2 : ℝ) : ℂ) * z) *
                  ((-1 : ℂ) *
                    ((E * jacobiTheta10 τ z * (-I * E * jacobiTheta11 τ z) *
                        (-I * E * jacobiTheta01 τ z)) / (E * jacobiTheta00 τ z)) *
                    (jacobiTheta00 τ z /
                      (jacobiTheta01 τ z * jacobiTheta10 τ z * jacobiTheta11 τ z))) := by ring
          _ = cexp (2 * π * I * ((1 / 2 : ℝ) : ℂ) ^ 2 * τ) *
                cexp (4 * π * I * ((1 / 2 : ℝ) : ℂ) * z) * E ^ 2 := by rw [hrat]
          _ = 1 := hexpNS
    · cases sign
      · rw [hR_m, hsgnR, neg_neg, one_mul, hcexp0, one_mul, hcexp1, one_mul]
        simp only [Nat.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero]
        field_simp [h00, h01, h10, h11]
      · rw [hR_p, hsgnR, neg_neg, one_mul, hcexp0, one_mul, hcexp1, one_mul]
        simp only [Nat.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero]
        field_simp [h00, h01, h10, h11]

/-- **Example 10.1 Consistency (`main.tex:4047–4049`)**: $V^{[1, 1/2]}$ and $V^{[1, 0]R}$ equal
the trivial $N=4$ superconformal representations $L^{\mathrm{NS}}(0, 0, 0; \bar{0})$ and
$L^{\mathrm{R}}(0, 0, 0; \bar{0})$, so their `(±)` characters are identically $1$ on all of
$\mathbb{C} \times \mathbb{C}$ directly under standard Lean axioms (`0` megatheorems). -/
theorem example_10_1_trivial_consistency :
    moduleVNS 1 (1 / 2) = SmallN4Supermodule.irred .NS 0 0 0 0 ∧
      moduleVR 1 0 = SmallN4Supermodule.irred .R 0 0 0 0 ∧
      ∀ (τ z : ℂ) (sign : Bool),
        (moduleVNS 1 (1 / 2)).char sign τ z = 1 ∧ (moduleVR 1 0).char sign τ z = 1 := by
  have hc : centralChargeM 1 = 0 := by simp [centralChargeM_def]
  have hhNS : weightHNS 1 (1 / 2) = 0 := by simp [weightHNS_def]; norm_num
  have hsNS : chargeSNS 1 (1 / 2) = 0 := by simp [chargeSNS_def]
  have hhR : weightHR 1 0 = 0 := by simp [weightHR_def]
  have hsR : chargeSR 1 0 = 0 := by simp [chargeSR_def]
  have hNS : moduleVNS 1 (1 / 2) = SmallN4Supermodule.irred .NS 0 0 0 0 := by
    rw [moduleVNS_def, hc, hhNS, hsNS]
  have hR : moduleVR 1 0 = SmallN4Supermodule.irred .R 0 0 0 0 := by
    rw [moduleVR_def, hc, hhR, hsR]
  refine ⟨hNS, hR, fun τ z sign ↦ ?_⟩
  rw [hNS, hR, SmallN4Supermodule.char_irred_zero, SmallN4Supermodule.char_irred_zero]
  simp

/-- Non-vacuity witness for Section 10: `(I, -I / 4)` lies in `InSmallN4Strip` (and satisfies
`(-I / 4).im < 0`), and `comap Complex.im atTop` is nontrivial (`NeBot`). -/
theorem section_10_strip_witness :
    InSmallN4Strip I (-I / 4) ∧ (-I / 4 : ℂ).im < 0 ∧ (comap Complex.im atTop).NeBot := by
  refine ⟨?_, ?_, ?_⟩
  · rw [inSmallN4Strip_iff]; simp; norm_num
  · simp; norm_num
  · exact Filter.comap_neBot fun {s} hs ↦
      let ⟨r, hr⟩ := Filter.mem_atTop_sets.mp hs
      ⟨(r : ℂ) * I, by simpa using hr r le_rfl⟩

/-! ### Proposition 10.1 (`\label{n4:prop:2023-106a}`, `main.tex:4061–4115`): $M = 2$ (NS) -/

/-- The $M = 2$ Neveu--Schwarz index set is $I^{[2]} = \{-1/2, 1 / 2\}$ (`main.tex:4054, 4063`). -/
theorem indexIM_two : indexIM 2 = {-1 / 2, 1 / 2} := by
  ext j
  simp only [indexIM_def, Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff,
    Nat.cast_ofNat]
  constructor
  · rintro ⟨⟨n, ⟨k, rfl⟩, rfl⟩, hlo, hhi⟩
    have h1 : -1 ≤ 2 * (k : ℝ) + 1 := by push_cast at hlo ⊢; linarith
    have h2 : 2 * (k : ℝ) + 1 ≤ 2 := by push_cast at hhi ⊢; linarith
    have hZ1 : -1 ≤ 2 * k + 1 := by exact_mod_cast h1
    have hZ2 : 2 * k + 1 ≤ 2 := by exact_mod_cast h2
    have hk : k = -1 ∨ k = 0 := by omega
    rcases hk with rfl | rfl
    · left; norm_num
    · right; norm_num
  · rintro (rfl | rfl)
    · exact ⟨⟨-1, Odd.neg odd_one, by norm_num⟩, by norm_num, by norm_num⟩
    · exact ⟨⟨1, odd_one, by norm_num⟩, by norm_num, by norm_num⟩

/-- **Proposition 10.1 1) (`\label{n4:prop:2023-106a}`, `main.tex:4065–4074`)**: central charge and
highest-weight parameters for $M = 2$, $j \in I^{[2]} = \{\pm 1/2\}$. -/
theorem prop_10_1_1_params :
    centralChargeM 2 = -3 ∧
      weightHNS 2 (1 / 2) = -1 / 4 ∧ chargeSNS 2 (1 / 2) = -1 / 2 ∧
      weightHNS 2 (-1 / 2) = -1 / 4 ∧ chargeSNS 2 (-1 / 2) = -3 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [centralChargeM_def, weightHNS_def, chargeSNS_def] <;> norm_num

/-- **Proposition 10.1 2) (`\label{n4:prop:2023-106a}`, `main.tex:4075–4093`)**: conditional on
`KacWakimotoA11AdmissibleConjecture`, simplified $(\eta(2\tau)/\eta(\tau))^3$ 2-isogeny formulas for
$\mathrm{ch}^{(\pm)}_{V^{[2, \pm 1/2]}}(\tau, z)$ on $\mathcal{S}_{N=4}$. -/
theorem prop_10_1_2_chars (hKW : KacWakimotoA11AdmissibleConjecture)
    {τ z : ℂ} (hz : InSmallN4Strip τ z) :
    (moduleVNS 2 (1 / 2)).char true τ z =
        I * (η (2 * τ) / η τ) ^ 3 *
          (jacobiTheta00 (2 * τ) (z + τ / 2) * jacobiTheta00 τ z) /
          (jacobiTheta10 (2 * τ) (z + τ / 2) * jacobiTheta11 (2 * τ) (2 * z)) ∧
      (moduleVNS 2 (-1 / 2)).char true τ z =
        I * (η (2 * τ) / η τ) ^ 3 *
          (jacobiTheta00 (2 * τ) (z - τ / 2) * jacobiTheta00 τ z) /
          (jacobiTheta10 (2 * τ) (z - τ / 2) * jacobiTheta11 (2 * τ) (2 * z)) ∧
      (moduleVNS 2 (1 / 2)).char false τ z =
        (η (2 * τ) / η τ) ^ 3 *
          (jacobiTheta01 (2 * τ) (z + τ / 2) * jacobiTheta01 τ z) /
          (jacobiTheta11 (2 * τ) (z + τ / 2) * jacobiTheta11 (2 * τ) (2 * z)) ∧
      (moduleVNS 2 (-1 / 2)).char false τ z =
        -(η (2 * τ) / η τ) ^ 3 *
          (jacobiTheta01 (2 * τ) (z - τ / 2) * jacobiTheta01 τ z) /
          (jacobiTheta11 (2 * τ) (z - τ / 2) * jacobiTheta11 (2 * τ) (2 * z)) := by
  have hτ := hz.im_tau_pos
  have h2τ : 0 < (2 * τ).im := by
    simpa using im_natCast_mul_pos (by decide : 0 < 2) hτ
  have heta1 : η τ ≠ 0 := ModularForm.eta_ne_zero hτ
  have heta2 : η (2 * τ) ≠ 0 := ModularForm.eta_ne_zero h2τ
  obtain ⟨h00, h01, h10, h11⟩ := jacobiTheta_ne_zero_of_inSmallN4Strip hz
  have hj_pos : (1 / 2 : ℝ) ∈ indexIM 2 := by rw [indexIM_two]; simp
  have hj_neg : (-1 / 2 : ℝ) ∈ indexIM 2 := by rw [indexIM_two]; simp
  obtain ⟨ht_pos_p, ht_pos_m⟩ := theorem_1_1_1_NS hKW (by decide : 0 < 2) hj_pos hz
  obtain ⟨ht_neg_p, ht_neg_m⟩ := theorem_1_1_1_NS hKW (by decide : 0 < 2) hj_neg hz
  have h10_11 := jacobiTheta10_mul_jacobiTheta11 hτ z
  have h2z_11 : jacobiTheta11 (2 * τ) (2 * z) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h10_11
    exact mul_ne_zero h10 h11 h10_11
  have hshift_pos : z + ((1 / 2 : ℝ) : ℂ) * τ = z + τ / 2 := by push_cast; ring
  have hshift_neg : z + ((-1 / 2 : ℝ) : ℂ) * τ = z - τ / 2 := by push_cast; ring
  have hw_pos10 : jacobiTheta10 (2 * τ) (z + τ / 2) ≠ 0 := by
    intro h0
    have h := jacobiTheta00_two_add_half_mul_jacobiTheta10 hτ z
    rw [h0, mul_zero] at h
    exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _)
      (div_ne_zero (pow_ne_zero 2 heta2) heta1)) h00 h.symm
  have hw_pos11 : jacobiTheta11 (2 * τ) (z + τ / 2) ≠ 0 := by
    intro h0
    have h := jacobiTheta01_two_add_half_mul_jacobiTheta11 hτ z
    rw [h0, mul_zero] at h
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero)
      (Complex.exp_ne_zero _)) (div_ne_zero (pow_ne_zero 2 heta2) heta1)) h01 h.symm
  have hw_neg10 : jacobiTheta10 (2 * τ) (z - τ / 2) ≠ 0 := by
    intro h0
    have h := jacobiTheta00_two_sub_half_mul_jacobiTheta10 hτ z
    rw [h0, mul_zero] at h
    exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _)
      (div_ne_zero (pow_ne_zero 2 heta2) heta1)) h00 h.symm
  have hw_neg11 : jacobiTheta11 (2 * τ) (z - τ / 2) ≠ 0 := by
    intro h0
    have h := jacobiTheta01_two_sub_half_mul_jacobiTheta11 hτ z
    rw [h0, mul_zero] at h
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero I_ne_zero
      (Complex.exp_ne_zero _)) (div_ne_zero (pow_ne_zero 2 heta2) heta1)) h01 h.symm
  have hexp_pos :
      cexp (2 * π * I * ((1 / 2 : ℝ) : ℂ) ^ 2 * τ / 2) *
          cexp (4 * π * I * ((1 / 2 : ℝ) : ℂ) * z / 2) =
        (cexp (-π * I * τ / 4 - π * I * z))⁻¹ := by
    rw [← Complex.exp_add, ← Complex.exp_neg]; congr 1; push_cast; ring
  have hexp_neg :
      cexp (2 * π * I * ((-1 / 2 : ℝ) : ℂ) ^ 2 * τ / 2) *
          cexp (4 * π * I * ((-1 / 2 : ℝ) : ℂ) * z / 2) =
        (cexp (-π * I * τ / 4 + π * I * z))⁻¹ := by
    rw [← Complex.exp_add, ← Complex.exp_neg]; congr 1; push_cast; ring
  have hsgn_pos : wakimotoSgn (1 / 2) = 1 := by simp [wakimotoSgn_def]
  have hsgn_neg : wakimotoSgn (-1 / 2) = -1 := by
    simp [wakimotoSgn_def, show ¬ (0 : ℝ) < -1 / 2 by norm_num]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ht_pos_p, hsgn_pos, Nat.cast_ofNat, mul_assoc (-1 : ℂ), hexp_pos, hshift_pos,
      mul_assoc (jacobiTheta00 (2 * τ) (z + τ / 2)),
      jacobiTheta01_two_add_half_mul_jacobiTheta11 hτ z,
      mul_assoc (jacobiTheta01 τ z), h10_11]
    have hep0 : cexp (-π * I * τ / 4 - π * I * z) ≠ 0 := Complex.exp_ne_zero _
    generalize cexp (-π * I * τ / 4 - π * I * z) = ep at hep0
    generalize z + τ / 2 = zp at hw_pos10
    field_simp [hep0, hw_pos10, h2z_11, h01, heta1, heta2]
  · rw [ht_neg_p, hsgn_neg, Nat.cast_ofNat, neg_neg, one_mul, hexp_neg, hshift_neg,
      mul_assoc (jacobiTheta00 (2 * τ) (z - τ / 2)),
      jacobiTheta01_two_sub_half_mul_jacobiTheta11 hτ z,
      mul_assoc (jacobiTheta01 τ z), h10_11]
    have hen0 : cexp (-π * I * τ / 4 + π * I * z) ≠ 0 := Complex.exp_ne_zero _
    generalize cexp (-π * I * τ / 4 + π * I * z) = en at hen0
    generalize z - τ / 2 = zm at hw_neg10
    field_simp [hen0, hw_neg10, h2z_11, h01, heta1, heta2]
  · rw [ht_pos_m, hsgn_pos, Nat.cast_ofNat, one_mul, hexp_pos, hshift_pos,
      show jacobiTheta00 (2 * τ) (z + τ / 2) * jacobiTheta01 (2 * τ) (z + τ / 2) *
          jacobiTheta10 (2 * τ) (z + τ / 2) =
        jacobiTheta01 (2 * τ) (z + τ / 2) *
          (jacobiTheta00 (2 * τ) (z + τ / 2) * jacobiTheta10 (2 * τ) (z + τ / 2)) by ring,
      jacobiTheta00_two_add_half_mul_jacobiTheta10 hτ z,
      mul_assoc (jacobiTheta00 τ z), h10_11]
    have hep0 : cexp (-π * I * τ / 4 - π * I * z) ≠ 0 := Complex.exp_ne_zero _
    generalize cexp (-π * I * τ / 4 - π * I * z) = ep at hep0
    generalize z + τ / 2 = zp at hw_pos11
    field_simp [hep0, hw_pos11, h2z_11, h00, heta1, heta2]
  · rw [ht_neg_m, hsgn_neg, Nat.cast_ofNat, mul_assoc (-1 : ℂ), hexp_neg, hshift_neg,
      show jacobiTheta00 (2 * τ) (z - τ / 2) * jacobiTheta01 (2 * τ) (z - τ / 2) *
          jacobiTheta10 (2 * τ) (z - τ / 2) =
        jacobiTheta01 (2 * τ) (z - τ / 2) *
          (jacobiTheta00 (2 * τ) (z - τ / 2) * jacobiTheta10 (2 * τ) (z - τ / 2)) by ring,
      jacobiTheta00_two_sub_half_mul_jacobiTheta10 hτ z,
      mul_assoc (jacobiTheta00 τ z), h10_11]
    have hen0 : cexp (-π * I * τ / 4 + π * I * z) ≠ 0 := Complex.exp_ne_zero _
    generalize cexp (-π * I * τ / 4 + π * I * z) = en at hen0
    generalize z - τ / 2 = zm at hw_neg11
    field_simp [hen0, hw_neg11, h2z_11, h00, heta1, heta2]

end Papers.arxiv_2301_04028
