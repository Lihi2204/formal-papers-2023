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

public import PaperLib.Algebra.Lie.AffineA11.MinimalQHR
public import Papers.arxiv_2301_04028.IntegrableAndAdmissible

/-!
# Sections 5 & 6: QHR Characters, Highest-Weight Parameters, and Module Equivalences

Formalizes 100% of Sections 5 and 6 of Minoru Wakimoto, *On the characters of a certain series of
N=4 superconformal modules* (`arXiv:2301.04028v1`, `main.tex:1628–2654`):

- **Section 5 (`main.tex:1628–2111`)**:
  - Untwisted and $w_0$-twisted quantum Hamiltonian reduction modules `qhrModule` ($H(\lambda)$)
    and `qhrModuleTw` ($H^{\mathrm{tw}}(\lambda)$) from `MinimalQHR`, Equations (5.1)--(5.6),
    including the Sugawara zero-Casimir normalized Euler--Poincaré limit
    `eq_5_2_qhr_euler_poincare` ($(\lambda \mid \lambda + 2\rho) = 0$).
  - **Proposition 5.1 (repaired)** (`prop_5_1_repaired`): all 8 untwisted `(±)` character
    numerators across `I`--`IV` (with the repaired `-` sign in `2)(i)–(iv)` and `[m, m₂ + 1]` in
    `2)(iv)`; see `not_prop_5_1_2_i_verbatim` and `not_prop_8_2_2_i_verbatim` in
    `Counterexamples.lean`, and `not_prop_5_1_2_iv_verbatim` in `CounterexamplesProp51.lean`).
  - **Proposition 5.2** (`prop_5_2_twisted_qhr_char`): all 8 Ramond-twisted `(±)` character
    numerators across `I`--`IV` verbatim.
- **Section 6 (`main.tex:2114–2654`)**:
  - **Lemma 6.1** (`lemma_6_1_jCharge`), **Lemma 6.2** (`lemma_6_2_conformalWeight`), and
    Equation (6.2) (`eq_6_2_centralCharge`).
  - **Proposition 6.1** (`prop_6_1_1_equiv_I_IV`, `prop_6_1_2_equiv_III_II`): genuine
    `SmallN4Supermodule.Equiv` isomorphisms $H(\Lambda^{(\mathrm{I})}_{k_1, k_2}) \cong
    H(\Lambda^{(\mathrm{IV})}_{k_1+1, k_2})$ and $H(\Lambda^{(\mathrm{III})}_{k_1, k_2}) \cong
    H(\Lambda^{(\mathrm{II})}_{k_1+1, k_2})$ in both `.NS` and `.R` when $2k_1 + k_2 \le M - 2$.
  - **Proposition 6.2** (`prop_6_2_nice_params`) and **Corollary 6.1** (`cor_6_1_nice_params_j`).
-/

public section

noncomputable section

namespace Papers.arxiv_2301_04028

open Superalgebra Complex Filter Topology ModularForm LieSuperalgebra
  PaperLib.Algebra.Lie.AffineA11 PaperLib.Algebra.Vertex.SmallN4
open scoped Real ModularForm

/-! ### Section 5: Characters of Quantum Hamiltonian Reduction (`main.tex:1628–2111`) -/

/-- Untwisted minimal QHR Neveu--Schwarz module $H(\lambda; p_0)$ (`main.tex:1661`). -/
abbrev qhrModule (lam : Cartan) (p₀ : ZMod 2 := 0) : SmallN4Supermodule .NS :=
  qhrReducedModule .NS lam p₀

/-- $w_0$-twisted minimal QHR Ramond module $H^{\mathrm{tw}}(\lambda; p_0)$ (`main.tex:1662`). -/
abbrev qhrModuleTw (lam : Cartan) (p₀ : ZMod 2 := 0) : SmallN4Supermodule .R :=
  qhrReducedModule .R lam p₀

/-- **Equation (5.1) (`\label{n4:eqn:2022-1212b}`, `main.tex:1640–1658`)**: QHR Cartan
specialization equals `coord τ (z + τ / 2) (z - τ / 2) (τ / 4)`. -/
theorem eq_5_1_qhrCoord (τ z : ℂ) :
    qhrCoord τ z = coord τ (z + τ / 2) (z - τ / 2) (τ / 4) :=
  qhrCoord_eq_coord τ z

/-- **Equations (5.2a–b) (`\label{n4:eqn:2022-1212c}`, `\label{n4:eqn:2022-1212c2}`,
`main.tex:1669–1701`)**: Euler--Poincaré character specialization along `qhrRegCoord` on
`InSmallN4Strip τ z` with the $\widehat{\mathfrak{psl}}(2\mid 2)$ Weyl--Kac denominator
`a11Denom`, for any non-critical, Sugawara zero-Casimir normalized weight `lam`
(`lam.lam0 ≠ 0` and `(lam | lam + 2ρ) = 0`). -/
theorem eq_5_2_qhr_euler_poincare (σ : SmallN4Sector) {lam : Cartan} (hlam : lam.lam0 ≠ 0)
    (hsug : bilinearForm lam (lam + (2 : ℂ) • rho) = 0) (p₀ : ZMod 2)
    {τ z : ℂ} (hz : InSmallN4Strip τ z) (sign : Bool) :
    Tendsto
      (fun r : ℝ ↦
        a11Denom sign τ (qhrRegZ1 σ τ z r) (qhrRegZ2 σ τ z) *
          a11Char sign (a11IrredGrading lam p₀) (qhrRegCoord σ τ z r))
      (𝓝[>] 0)
      (𝓝 ((if σ = .NS ∧ sign = false then -1 else 1) *
        smallN4Denom σ sign τ z * (qhrReducedModule σ lam p₀).char sign τ z)) := by
  have hnorm : bilinearForm (lam + rho) (lam + rho) = 0 := by
    simp only [map_add, LinearMap.add_apply]
    rw [bilinearForm_symm rho lam, bilinearForm_rho_rho]
    simp only [map_add, map_smul, smul_eq_mul] at hsug
    linear_combination hsug
  exact qhrReducedModule_tendsto_char σ hlam hnorm p₀ hz sign

/-- **Equations (5.3)–(5.4d) (`main.tex:1720–1776`)**: triple-theta quotient formulas for all four
$N=4$ denominators $\overset{N=4}{R}{}^{(\pm)}$ and $\overset{N=4}{R}{}^{(\pm)\mathrm{tw}}$. -/
theorem eq_5_4_smallN4Denom_theta {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    (jacobiTheta00 τ z ≠ 0 →
      smallN4Denom .NS true τ z =
        -I * (jacobiTheta01 τ z * jacobiTheta10 τ z * jacobiTheta11 τ z) / jacobiTheta00 τ z) ∧
    (jacobiTheta01 τ z ≠ 0 →
      smallN4Denom .NS false τ z =
        I * (jacobiTheta00 τ z * jacobiTheta10 τ z * jacobiTheta11 τ z) / jacobiTheta01 τ z) ∧
    (jacobiTheta10 τ z ≠ 0 →
      smallN4Denom .R true τ z =
        -I * (jacobiTheta00 τ z * jacobiTheta01 τ z * jacobiTheta11 τ z) / jacobiTheta10 τ z) ∧
    (jacobiTheta11 τ z ≠ 0 →
      smallN4Denom .R false τ z =
        I * (jacobiTheta00 τ z * jacobiTheta01 τ z * jacobiTheta10 τ z) / jacobiTheta11 τ z) :=
  smallN4Denom_eq_theta_quot hτ z

/-- **Equations (5.5a–b) (`\label{n4:eqn:2022-1210c1}`, `\label{n4:eqn:2022-1210c2}`,
`main.tex:1786–1800`)**: modular $S$- and $T$-transformation laws of the $N=4$ denominators. -/
theorem eq_5_5_smallN4Denom_modular {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    (smallN4Denom .NS true (-1 / τ) (z / τ) =
      -τ * cexp (2 * π * I * z ^ 2 / τ) * smallN4Denom .NS true τ z ∧
    smallN4Denom .NS false (-1 / τ) (z / τ) =
      τ * cexp (2 * π * I * z ^ 2 / τ) * smallN4Denom .R true τ z ∧
    smallN4Denom .R true (-1 / τ) (z / τ) =
      τ * cexp (2 * π * I * z ^ 2 / τ) * smallN4Denom .NS false τ z ∧
    smallN4Denom .R false (-1 / τ) (z / τ) =
      τ * cexp (2 * π * I * z ^ 2 / τ) * smallN4Denom .R false τ z) ∧
    ∀ (σ : SmallN4Sector) (sign : Bool),
      smallN4Denom σ sign (τ + 1) z =
        match σ with
        | .NS => -I * smallN4Denom .NS (!sign) τ z
        | .R => smallN4Denom .R sign τ z :=
  ⟨smallN4Denom_S_transform hτ z, fun σ sign ↦ smallN4Denom_T_transform σ sign τ z⟩

/-- **Equation (5.6) (`\label{n4:eqn:2023-111a}`, `main.tex:1802–1809`)**: half-period elliptic
shift $z \mapsto z + 1/2$ flips `(±)` on `smallN4Denom`. -/
theorem eq_5_6_smallN4Denom_add_half (σ : SmallN4Sector) (sign : Bool) (τ z : ℂ) :
    smallN4Denom σ sign τ (z + 1 / 2) = smallN4Denom σ (!sign) τ z :=
  smallN4Denom_add_half σ sign τ z

/-- Non-criticality `lam.lam0 ≠ 0` of `principalAdmissibleWeight tp M m m₂ k₁ k₂` when `0 < M` and
`0 < m`. -/
theorem principalAdmissibleWeight_lam0_ne_zero (tp : AdmissibleType) {M m : ℕ}
    (hM : 0 < M) (hm : 0 < m) (m₂ k₁ k₂ : ℂ) :
    (principalAdmissibleWeight tp M m m₂ k₁ k₂).lam0 ≠ 0 := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have heq : (principalAdmissibleWeight tp M m m₂ k₁ k₂).lam0 = -(m : ℂ) / M := by
    rw [principalAdmissibleWeight_eq tp hM0, ← neg_div]
    cases tp <;> simp [AdmissibleType.weylElem_def, AdmissibleType.shiftVec_def]
  rw [heq]
  exact div_ne_zero (neg_ne_zero.mpr hm0) hM0

/-- Master specialization theorem evaluating, conditional on `KacWakimotoA11AdmissibleConjecture`,
the `(±)` character numerator of
`qhrReducedModule σ (principalAdmissibleWeight tp M m m₂ k₁ k₂) p₀` on `InSmallN4Strip τ z` for
both sectors `σ ∈ {.NS, .R}` and both vacuum parities `p₀ : ZMod 2`. -/
theorem qhrReducedModule_admissible_numerator
    (hKW : KacWakimotoA11AdmissibleConjecture)
    (σ : SmallN4Sector) (tp : AdmissibleType) {M m m₂ : ℕ} {k₁ k₂ : ℤ}
    (hM : 0 < M) (hm : 0 < m) (hcop : Nat.Coprime M m) (hm₂ : m₂ ≤ m)
    (hrange : tp.paramRange M k₁ k₂) (p₀ : ZMod 2)
    {τ z : ℂ} (hz : InSmallN4Strip τ z) (sign : Bool) :
    let sh : ℝ := if sign then 1 / 2 else 0
    smallN4Denom σ sign τ z *
        (qhrReducedModule σ (principalAdmissibleWeight tp M m m₂ k₁ k₂) p₀).char sign τ z =
      (if sign ∨ p₀ = 0 then (1 : ℂ) else -1) *
        (if σ = .NS ∧ sign = false then -1 else 1) *
        (if sign then (-1 : ℂ) ^ (m₂ + 1) else 1) *
        appellA11Phi m (m₂ + 1) (M * τ)
          (tp.admissibleW1 k₁ τ (qhrRegZ1 σ τ z 0) (qhrRegZ2 σ τ z) + (sh : ℂ))
          (tp.admissibleW2 k₁ k₂ τ (qhrRegZ1 σ τ z 0) (qhrRegZ2 σ τ z) + (sh : ℂ))
          (tp.admissibleT M k₁ k₂ τ (qhrRegZ1 σ τ z 0) (qhrRegZ2 σ τ z) (qhrRegT σ τ z 0)) := by
  dsimp only
  set lam := principalAdmissibleWeight tp M m m₂ k₁ k₂
  set sh : ℝ := if sign then 1 / 2 else 0
  have hlam : lam.lam0 ≠ 0 := principalAdmissibleWeight_lam0_ne_zero tp hM hm m₂ k₁ k₂
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hMτ : 0 < ((M : ℂ) * τ).im := im_natCast_mul_pos hM hz.im_tau_pos
  obtain ⟨hw1_lat, hw2_lat⟩ := admissibleW_notMem_lattice_of_qhrStrip tp hM hrange σ hz sh
  set w₁₀ := tp.admissibleW1 k₁ τ (qhrRegZ1 σ τ z 0) (qhrRegZ2 σ τ z) + (sh : ℂ)
  set w₂₀ := tp.admissibleW2 k₁ k₂ τ (qhrRegZ1 σ τ z 0) (qhrRegZ2 σ τ z) + (sh : ℂ)
  set t₀ := tp.admissibleT M k₁ k₂ τ (qhrRegZ1 σ τ z 0) (qhrRegZ2 σ τ z) (qhrRegT σ τ z 0)
  have haff : ∃ a₁ a₂ a₃ : ℂ, ∀ r : ℝ,
      tp.admissibleW1 k₁ τ (qhrRegZ1 σ τ z r) (qhrRegZ2 σ τ z) + (sh : ℂ) = w₁₀ + a₁ * (r : ℂ) ∧
      tp.admissibleW2 k₁ k₂ τ (qhrRegZ1 σ τ z r) (qhrRegZ2 σ τ z) + (sh : ℂ) = w₂₀ + a₂ * (r : ℂ) ∧
      tp.admissibleT M k₁ k₂ τ (qhrRegZ1 σ τ z r) (qhrRegZ2 σ τ z) (qhrRegT σ τ z r) =
        t₀ + a₃ * (r : ℂ) := by
    cases σ <;> cases tp
    · refine ⟨-I, 0, -((k₁ : ℂ) + k₂) * I / M, fun r ↦ ?_⟩
      dsimp only [w₁₀, w₂₀, t₀]
      simp only [qhrRegZ1_def, qhrRegZ2_def, qhrRegT_def, AdmissibleType.admissibleW1_def,
        AdmissibleType.admissibleW2_def, AdmissibleType.admissibleT_def, Complex.ofReal_zero]
      exact ⟨by ring, by ring, by ring⟩
    · refine ⟨I, 0, ((k₁ : ℂ) + k₂) * I / M, fun r ↦ ?_⟩
      dsimp only [w₁₀, w₂₀, t₀]
      simp only [qhrRegZ1_def, qhrRegZ2_def, qhrRegT_def, AdmissibleType.admissibleW1_def,
        AdmissibleType.admissibleW2_def, AdmissibleType.admissibleT_def, Complex.ofReal_zero]
      exact ⟨by ring, by ring, by ring⟩
    · refine ⟨0, I, -(k₁ : ℂ) * I / M, fun r ↦ ?_⟩
      dsimp only [w₁₀, w₂₀, t₀]
      simp only [qhrRegZ1_def, qhrRegZ2_def, qhrRegT_def, AdmissibleType.admissibleW1_def,
        AdmissibleType.admissibleW2_def, AdmissibleType.admissibleT_def, Complex.ofReal_zero]
      exact ⟨by ring, by ring, by ring⟩
    · refine ⟨0, -I, (k₁ : ℂ) * I / M, fun r ↦ ?_⟩
      dsimp only [w₁₀, w₂₀, t₀]
      simp only [qhrRegZ1_def, qhrRegZ2_def, qhrRegT_def, AdmissibleType.admissibleW1_def,
        AdmissibleType.admissibleW2_def, AdmissibleType.admissibleT_def, Complex.ofReal_zero]
      exact ⟨by ring, by ring, by ring⟩
    · refine ⟨-I, 0, (-I / 2 - (k₁ + k₂) * I) / M, fun r ↦ ?_⟩
      dsimp only [w₁₀, w₂₀, t₀]
      simp only [qhrRegZ1_def, qhrRegZ2_def, qhrRegT_def, AdmissibleType.admissibleW1_def,
        AdmissibleType.admissibleW2_def, AdmissibleType.admissibleT_def, Complex.ofReal_zero]
      exact ⟨by ring, by ring, by ring⟩
    · refine ⟨I, 0, (-I / 2 + (k₁ + k₂) * I) / M, fun r ↦ ?_⟩
      dsimp only [w₁₀, w₂₀, t₀]
      simp only [qhrRegZ1_def, qhrRegZ2_def, qhrRegT_def, AdmissibleType.admissibleW1_def,
        AdmissibleType.admissibleW2_def, AdmissibleType.admissibleT_def, Complex.ofReal_zero]
      exact ⟨by ring, by ring, by ring⟩
    · refine ⟨0, I, (-I / 2 - k₁ * I) / M, fun r ↦ ?_⟩
      dsimp only [w₁₀, w₂₀, t₀]
      simp only [qhrRegZ1_def, qhrRegZ2_def, qhrRegT_def, AdmissibleType.admissibleW1_def,
        AdmissibleType.admissibleW2_def, AdmissibleType.admissibleT_def, Complex.ofReal_zero]
      exact ⟨by ring, by ring, by ring⟩
    · refine ⟨0, -I, (-I / 2 + k₁ * I) / M, fun r ↦ ?_⟩
      dsimp only [w₁₀, w₂₀, t₀]
      simp only [qhrRegZ1_def, qhrRegZ2_def, qhrRegT_def, AdmissibleType.admissibleW1_def,
        AdmissibleType.admissibleW2_def, AdmissibleType.admissibleT_def, Complex.ofReal_zero]
      exact ⟨by ring, by ring, by ring⟩
  obtain ⟨a₁, a₂, a₃, haff_eq⟩ := haff
  have htend_phi := (tendsto_appellA11Phi_affine_nhdsGT_zero hmR (m₂ + 1) hMτ hw1_lat hw2_lat
    a₁ a₂ a₃ t₀).const_mul
      ((if sign ∨ p₀ = 0 then (1 : ℂ) else -1) * (if sign then (-1 : ℂ) ^ (m₂ + 1) else 1))
  have hev : (fun r : ℝ ↦
        a11Denom sign τ (qhrRegZ1 σ τ z r) (qhrRegZ2 σ τ z) *
          a11Char sign (a11IrredGrading lam p₀) (qhrRegCoord σ τ z r)) =ᶠ[𝓝[>] 0]
      fun r : ℝ ↦
        ((if sign ∨ p₀ = 0 then (1 : ℂ) else -1) * (if sign then (-1 : ℂ) ^ (m₂ + 1) else 1)) *
          appellA11Phi m (m₂ + 1) (M * τ) (w₁₀ + a₁ * (r : ℂ)) (w₂₀ + a₂ * (r : ℂ))
            (t₀ + a₃ * (r : ℂ)) := by
    filter_upwards [eventually_inWeylKacCone_qhrReg σ hz] with r hcone
    have hkw := kacWakimotoA11AdmissibleConjecture_def.mp hKW tp m m₂ k₁ k₂ hM hm hcop hm₂
      hrange hcone (qhrRegT σ τ z r) sign
    have hp : a11Char sign (a11IrredGrading lam p₀) (qhrRegCoord σ τ z r) =
        (if sign ∨ p₀ = 0 then (1 : ℂ) else -1) *
          a11Char sign (a11IrredGrading lam 0) (qhrRegCoord σ τ z r) := by
      rcases eq_zero_or_eq_one p₀ with rfl | rfl
      · simp
      · rw [show (1 : ZMod 2) = 0 + 1 by decide, a11Char_def,
          signedCharacter_congr a11Triangular _ (a11IrredParityShiftEquiv lam 0),
          signedCharacter_parityShift, ← a11Char_def]
        cases sign <;> simp [(by decide : (1 : ZMod 2) ≠ 0)]
    rw [hp, qhrRegCoord_def,
      show a11Denom sign τ (qhrRegZ1 σ τ z r) (qhrRegZ2 σ τ z) *
          ((if sign ∨ p₀ = 0 then (1 : ℂ) else -1) *
            a11Char sign (a11IrredGrading lam 0) _) =
        (if sign ∨ p₀ = 0 then (1 : ℂ) else -1) *
          (a11Denom sign τ (qhrRegZ1 σ τ z r) (qhrRegZ2 σ τ z) *
            a11Char sign (a11IrredGrading lam 0) _) by ring,
      hkw]
    obtain ⟨hw1, hw2, ht⟩ := haff_eq r
    rw [← hw1, ← hw2, ← ht]
    cases sign <;> simp [sh]
  have hkrw := qhrReducedModule_tendsto_char σ hlam
    (bilinearForm_principalAdmissibleWeight_add_rho_self tp M m m₂ k₁ k₂) p₀ hz sign
  have heq := tendsto_nhds_unique hkrw (htend_phi.congr' hev.symm)
  by_cases hns : σ = .NS ∧ sign = false
  · simp only [hns, and_self, ↓reduceIte] at heq ⊢
    linear_combination -heq
  · simp only [hns, ↓reduceIte, one_mul] at heq ⊢
    linear_combination heq

/-- **Proposition 5.1 (Repaired, `\label{n4:prop:2022-1212c}`, `main.tex:1823–1920`)**: conditional
on `KacWakimotoA11AdmissibleConjecture`, untwisted Neveu--Schwarz `(±)` character numerators of
$H(\Lambda^{(M)[K(m), m_2](\heartsuit)}_{k_1, k_2})$ across all four admissible types
$\heartsuit \in \{\mathrm{I}, \mathrm{II}, \mathrm{III}, \mathrm{IV}\}$ on `InSmallN4Strip τ z`
(`1)(i)–(iv)` verbatim for `sign = true`; `2)(i)–(iv)` with the repaired overall `-` sign and
`[m, m₂ + 1]` in `2)(iv)` for `sign = false`). -/
theorem prop_5_1_repaired
    (hKW : KacWakimotoA11AdmissibleConjecture)
    (tp : AdmissibleType) {M m m₂ : ℕ} {k₁ k₂ : ℤ}
    (hM : 0 < M) (hm : 0 < m) (hcop : Nat.Coprime M m) (hm₂ : m₂ ≤ m)
    (hrange : tp.paramRange M k₁ k₂) {τ z : ℂ} (hz : InSmallN4Strip τ z) (sign : Bool) :
    let sh : ℂ := if sign then 1 / 2 else 0
    smallN4Denom .NS sign τ z *
        (qhrModule (principalAdmissibleWeight tp M m m₂ k₁ k₂)).char sign τ z =
      (if sign then (-1 : ℂ) ^ (m₂ + 1) else -1) *
        match tp with
        | .I =>
            cexp (-2 * π * I * m / M * k₂ * z) *
              cexp (-2 * π * I * τ * ((m : ℂ) / M * (k₁ + 1 / 2) * (k₁ + k₂ + 1 / 2))) *
              appellA11Phi m (m₂ + 1) (M * τ)
                (z + (k₁ + 1 / 2) * τ + sh) (z - (k₁ + k₂ + 1 / 2) * τ + sh) 0
        | .II =>
            cexp (2 * π * I * m / M * k₂ * z) *
              cexp (-2 * π * I * τ * ((m : ℂ) / M * (k₁ - 1 / 2) * (k₁ + k₂ - 1 / 2))) *
              appellA11Phi m (m₂ + 1) (M * τ)
                (-z + (k₁ - 1 / 2) * τ + sh) (-z - (k₁ + k₂ - 1 / 2) * τ + sh) 0
        | .III =>
            cexp (2 * π * I * m / M * k₂ * z) *
              cexp (-2 * π * I * τ * ((m : ℂ) / M * (k₁ + 1 / 2) * (k₁ + k₂ + 1 / 2))) *
              appellA11Phi m (m₂ + 1) (M * τ)
                (-z + (k₁ + 1 / 2) * τ + sh) (-z - (k₁ + k₂ + 1 / 2) * τ + sh) 0
        | .IV =>
            cexp (-2 * π * I * m / M * k₂ * z) *
              cexp (-2 * π * I * τ * ((m : ℂ) / M * (k₁ - 1 / 2) * (k₁ + k₂ - 1 / 2))) *
              appellA11Phi m (m₂ + 1) (M * τ)
                (z + (k₁ - 1 / 2) * τ + sh) (z - (k₁ + k₂ - 1 / 2) * τ + sh) 0 := by
  dsimp only
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [qhrReducedModule_admissible_numerator hKW .NS tp hM hm hcop hm₂ hrange 0 hz sign,
    appellA11Phi_eq_exp_mul_zero]
  have hsh : (((if sign then (1 / 2 : ℝ) else 0) : ℝ) : ℂ) = if sign then 1 / 2 else 0 := by
    cases sign <;> norm_num
  rw [hsh]
  have hsign : (if sign = true ∨ (0 : ZMod 2) = 0 then (1 : ℂ) else -1) *
      (if SmallN4Sector.NS = .NS ∧ sign = false then -1 else 1) *
      (if sign = true then (-1 : ℂ) ^ (m₂ + 1) else 1) =
      if sign = true then (-1 : ℂ) ^ (m₂ + 1) else -1 := by
    cases sign <;> simp
  rw [hsign]
  congr 1
  cases tp <;>
    simp only [qhrRegZ1_def, qhrRegZ2_def, qhrRegT_def, AdmissibleType.admissibleW1_def,
      AdmissibleType.admissibleW2_def, AdmissibleType.admissibleT_def, Complex.ofReal_zero,
      zero_mul, sub_zero] <;>
    (refine congrArg₂ (· * ·) ?_ ?_;
     · rw [← Complex.exp_add]; congr 1; push_cast; field_simp [hM0]; ring
     · congr 1 <;> ring)

/-- **Proposition 5.2 (`\label{n4:prop:2022-1212d}`, `main.tex:1973–2066`)**: conditional on
`KacWakimotoA11AdmissibleConjecture`, Ramond $w_0$-twisted `(±)` character numerators of
$H^{\mathrm{tw}}(\Lambda^{(M)[K(m), m_2](\heartsuit)}_{k_1, k_2})$ across all four admissible types
$\heartsuit \in \{\mathrm{I}, \mathrm{II}, \mathrm{III}, \mathrm{IV}\}$ on `InSmallN4Strip τ z`
(`1)(i)–(iv)` and `2)(i)–(iv)` verbatim). -/
theorem prop_5_2_twisted_qhr_char
    (hKW : KacWakimotoA11AdmissibleConjecture)
    (tp : AdmissibleType) {M m m₂ : ℕ} {k₁ k₂ : ℤ}
    (hM : 0 < M) (hm : 0 < m) (hcop : Nat.Coprime M m) (hm₂ : m₂ ≤ m)
    (hrange : tp.paramRange M k₁ k₂) {τ z : ℂ} (hz : InSmallN4Strip τ z) (sign : Bool) :
    let sh : ℂ := if sign then 1 / 2 else 0
    smallN4Denom .R sign τ z *
        (qhrModuleTw (principalAdmissibleWeight tp M m m₂ k₁ k₂)).char sign τ z =
      (if sign then (-1 : ℂ) ^ (m₂ + 1) else 1) *
        match tp with
        | .I =>
            cexp (2 * π * I * m / M * (k₂ + 1) * z) *
              cexp (-2 * π * I * τ * ((m : ℂ) / M * k₁ * (k₁ + k₂ + 1))) *
              appellA11Phi m (m₂ + 1) (M * τ)
                (-z + k₁ * τ + sh) (-z - (k₁ + k₂ + 1) * τ + sh) 0
        | .II =>
            cexp (-2 * π * I * m / M * (k₂ - 1) * z) *
              cexp (-2 * π * I * τ * ((m : ℂ) / M * k₁ * (k₁ + k₂ - 1))) *
              appellA11Phi m (m₂ + 1) (M * τ)
                (z + k₁ * τ + sh) (z - (k₁ + k₂ - 1) * τ + sh) 0
        | .III =>
            cexp (-2 * π * I * m / M * (k₂ - 1) * z) *
              cexp (-2 * π * I * τ * ((m : ℂ) / M * (k₁ + 1) * (k₁ + k₂))) *
              appellA11Phi m (m₂ + 1) (M * τ)
                (z + (k₁ + 1) * τ + sh) (z - (k₁ + k₂) * τ + sh) 0
        | .IV =>
            cexp (2 * π * I * m / M * (k₂ + 1) * z) *
              cexp (-2 * π * I * τ * ((m : ℂ) / M * (k₁ - 1) * (k₁ + k₂))) *
              appellA11Phi m (m₂ + 1) (M * τ)
                (-z + (k₁ - 1) * τ + sh) (-z - (k₁ + k₂) * τ + sh) 0 := by
  dsimp only
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [qhrReducedModule_admissible_numerator hKW .R tp hM hm hcop hm₂ hrange 0 hz sign,
    appellA11Phi_eq_exp_mul_zero]
  have hsh : (((if sign then (1 / 2 : ℝ) else 0) : ℝ) : ℂ) = if sign then 1 / 2 else 0 := by
    cases sign <;> norm_num
  rw [hsh]
  have hsign : (if sign = true ∨ (0 : ZMod 2) = 0 then (1 : ℂ) else -1) *
      (if SmallN4Sector.R = .NS ∧ sign = false then -1 else 1) *
      (if sign = true then (-1 : ℂ) ^ (m₂ + 1) else 1) =
      if sign = true then (-1 : ℂ) ^ (m₂ + 1) else 1 := by
    cases sign <;> simp
  rw [hsign]
  congr 1
  cases tp <;>
    simp only [qhrRegZ1_def, qhrRegZ2_def, qhrRegT_def, AdmissibleType.admissibleW1_def,
      AdmissibleType.admissibleW2_def, AdmissibleType.admissibleT_def, Complex.ofReal_zero,
      zero_mul, sub_zero, zero_div] <;>
    (refine congrArg₂ (· * ·) ?_ ?_;
     · rw [← Complex.exp_add]; congr 1; push_cast; field_simp [hM0]; ring
     · congr 1 <;> ring)

/-! ### Section 6: $(h_\lambda, s_\lambda)$ and $(h_\lambda^{\mathrm{tw}}, s_\lambda^{\mathrm{tw}})$
(`main.tex:2114–2654`) -/

/-- **Lemma 6.1 (`\label{n4:lemma:2022-1229a}`, `main.tex:2156–2182`)**: untwisted and twisted
$J_0$-charges $s_\lambda$ and $s_\lambda^{\mathrm{tw}}$ for
$\lambda = \Lambda^{(M)[K(m), m_2](\heartsuit)}_{k_1, k_2}$. -/
theorem lemma_6_1_jCharge (tp : AdmissibleType) {M : ℂ} (hM : M ≠ 0) (m m₂ k₁ k₂ : ℂ) :
    let lam := principalAdmissibleWeight tp M m m₂ k₁ k₂
    jCharge lam =
        (if tp = .I ∨ tp = .IV then -(m * k₂ / M) + m₂ else m * k₂ / M - m₂ - 2) ∧
      jChargeTw lam =
        (if tp = .I ∨ tp = .IV then m * (k₂ + 1) / M - m₂ - 1 else -(m * (k₂ - 1) / M) + m₂ + 1) :=
  ⟨jCharge_principalAdmissibleWeight tp hM m m₂ k₁ k₂,
   jChargeTw_principalAdmissibleWeight tp hM m m₂ k₁ k₂⟩

/-- **Lemma 6.2 (`\label{n4:lemma:2022-1214a}`, `main.tex:2288–2325`)**: untwisted and twisted
conformal weights $h_\lambda$ and $h_\lambda^{\mathrm{tw}}$ for
$\lambda = \Lambda^{(M)[K(m), m_2](\heartsuit)}_{k_1, k_2}$. -/
theorem lemma_6_2_conformalWeight (tp : AdmissibleType) {M m : ℂ} (hM : M ≠ 0) (hm : m ≠ 0)
    (m₂ k₁ k₂ : ℂ) :
    let lam := principalAdmissibleWeight tp M m m₂ k₁ k₂
    conformalWeight lam =
        (if tp = .I ∨ tp = .III then
          -(m / M) * (k₁ + 1 / 2) * (k₁ + k₂ + 1 / 2) + (m₂ + 1) * (k₁ + 1 / 2) -
            (-(m / M) + 2) / 4
        else
          -(m / M) * (k₁ - 1 / 2) * (k₁ + k₂ - 1 / 2) + (m₂ + 1) * (k₁ - 1 / 2) -
            (-(m / M) + 2) / 4) ∧
      conformalWeightTw lam =
        (match tp with
          | .I => -(m / M) * k₁ * (k₁ + k₂ + 1) + (m₂ + 1) * k₁ - (-(m / M) + 1) / 4
          | .II => -(m / M) * k₁ * (k₁ + k₂ - 1) + (m₂ + 1) * k₁ - (-(m / M) + 1) / 4
          | .III => -(m / M) * (k₁ + 1) * (k₁ + k₂) + (m₂ + 1) * (k₁ + 1) - (-(m / M) + 1) / 4
          | .IV => -(m / M) * (k₁ - 1) * (k₁ + k₂) + (m₂ + 1) * (k₁ - 1) - (-(m / M) + 1) / 4) :=
  ⟨conformalWeight_principalAdmissibleWeight tp hM hm m₂ k₁ k₂,
   conformalWeightTw_principalAdmissibleWeight tp hM hm m₂ k₁ k₂⟩

/-- **Equation (6.2) (`\label{n4:eqn:2023-102a}`, `main.tex:2336–2344`)**: central charge
$c_{H(\Lambda^{(M)[K(m), m_2](\heartsuit)}_{k_1, k_2})} = 6(\frac{m}{M} - 1)$. -/
theorem eq_6_2_centralCharge (tp : AdmissibleType) {M : ℂ} (hM : M ≠ 0) (m m₂ k₁ k₂ : ℂ) :
    centralCharge (principalAdmissibleWeight tp M m m₂ k₁ k₂) = 6 * (m / M - 1) :=
  centralCharge_principalAdmissibleWeight tp hM m m₂ k₁ k₂

/-- **Proposition 6.1 1) (`\label{n4:prop:2023-102a}`, `main.tex:2361–2371`)**: for coprime
positive integers $M, m$, $0 \le m_2 \le m$, $k_1, k_2 \ge 0$, and $2k_1 + k_2 \le M - 2$, both the
untwisted (`.NS`) and Ramond-twisted (`.R`) QHR modules satisfy the graded module isomorphism
$H^{(\mathrm{tw})}(\Lambda^{(M)[K(m), m_2](\mathrm{I})}_{k_1, k_2}) \cong
H^{(\mathrm{tw})}(\Lambda^{(M)[K(m), m_2](\mathrm{IV})}_{k_1 + 1, k_2})$. -/
theorem prop_6_1_1_equiv_I_IV
    (σ : SmallN4Sector) {M m m₂ : ℕ} {k₁ k₂ : ℤ}
    (hM : 0 < M) (hm : 0 < m) (hcop : Nat.Coprime M m) (hm₂ : m₂ ≤ m)
    (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hsum : 2 * k₁ + k₂ ≤ (M : ℤ) - 2) (p₀ : ZMod 2 := 0) :
    Nonempty ((qhrReducedModule σ (principalAdmissibleWeight .I M m m₂ k₁ k₂) p₀).Equiv
      (qhrReducedModule σ (principalAdmissibleWeight .IV M m m₂ ((k₁ + 1 : ℤ)) k₂) p₀)) := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hr1 : AdmissibleType.I.paramRange M k₁ k₂ := ⟨hk₁, hk₂, by omega⟩
  have hr4 : AdmissibleType.IV.paramRange M (k₁ + 1) k₂ := ⟨by omega, hk₂, by omega⟩
  have hnot1 : ¬ IsIntegrableAt (principalAdmissibleWeight .I M m m₂ k₁ k₂) alpha0 := by
    rw [isIntegrableAt_alpha0_iff,
      exists_pos_nat_eq_bilinearForm_principalAdmissibleWeight_add_rho_alpha0_iff
        .I hM hm hcop hm₂ hr1]
    omega
  have hnot4 :
      ¬ IsIntegrableAt (principalAdmissibleWeight .IV M m m₂ ((k₁ + 1 : ℤ)) k₂) alpha0 := by
    rw [isIntegrableAt_alpha0_iff]
    have hiff := exists_pos_nat_eq_bilinearForm_principalAdmissibleWeight_add_rho_alpha0_iff
      .IV hM hm hcop hm₂ hr4
    intro h
    obtain ⟨ht, _⟩ := hiff.mp h
    rcases ht with h' | h' <;> cases h'
  obtain ⟨e₁⟩ := qhrReducedModule_irred_equiv_of_not_isIntegrableAt_alpha0
    σ .I hM hm hcop hm₂ hr1 hnot1 p₀
  obtain ⟨e₄⟩ := qhrReducedModule_irred_equiv_of_not_isIntegrableAt_alpha0
    σ .IV hM hm hcop hm₂ hr4 hnot4 p₀
  set lam₁ := principalAdmissibleWeight .I M m m₂ k₁ k₂
  set lam₄ := principalAdmissibleWeight .IV M m m₂ ((k₁ + 1 : ℤ)) k₂
  have hc : centralCharge lam₁ = centralCharge lam₄ := by
    dsimp [lam₁, lam₄]
    rw [centralCharge_principalAdmissibleWeight .I hM0,
      centralCharge_principalAdmissibleWeight .IV hM0]
  have hh : (if σ = .NS then conformalWeight lam₁ else conformalWeightTw lam₁) =
      (if σ = .NS then conformalWeight lam₄ else conformalWeightTw lam₄) := by
    dsimp [lam₁, lam₄]
    cases σ
    · simp only [↓reduceIte]
      rw [conformalWeight_principalAdmissibleWeight .I hM0 hm0,
        conformalWeight_principalAdmissibleWeight .IV hM0 hm0]
      simp only [reduceCtorEq, true_or, or_self, ↓reduceIte]
      push_cast; ring
    · simp only [show SmallN4Sector.R ≠ .NS by decide, ↓reduceIte]
      rw [conformalWeightTw_principalAdmissibleWeight .I hM0 hm0,
        conformalWeightTw_principalAdmissibleWeight .IV hM0 hm0]
      push_cast; ring
  have hs : (if σ = .NS then jCharge lam₁ else jChargeTw lam₁) =
      (if σ = .NS then jCharge lam₄ else jChargeTw lam₄) := by
    dsimp [lam₁, lam₄]
    cases σ
    · simp only [↓reduceIte]
      rw [jCharge_principalAdmissibleWeight .I hM0, jCharge_principalAdmissibleWeight .IV hM0]
      simp
    · simp only [show SmallN4Sector.R ≠ .NS by decide, ↓reduceIte]
      rw [jChargeTw_principalAdmissibleWeight .I hM0, jChargeTw_principalAdmissibleWeight .IV hM0]
      simp
  rw [hc, hh, hs] at e₁
  exact ⟨e₁.trans e₄.symm⟩

/-- **Proposition 6.1 2) (`\label{n4:prop:2023-102a}`, `main.tex:2373–2389`)**: for coprime
positive integers $M, m$, $0 \le m_2 \le m$, $k_1 \ge 0$, $k_2 \ge 1$, and $2k_1 + k_2 \le M - 2$,
both the untwisted (`.NS`) and Ramond-twisted (`.R`) QHR modules satisfy the graded module
isomorphism $H^{(\mathrm{tw})}(\Lambda^{(M)[K(m), m_2](\mathrm{III})}_{k_1, k_2}) \cong
H^{(\mathrm{tw})}(\Lambda^{(M)[K(m), m_2](\mathrm{II})}_{k_1 + 1, k_2})$. -/
theorem prop_6_1_2_equiv_III_II
    (σ : SmallN4Sector) {M m m₂ : ℕ} {k₁ k₂ : ℤ}
    (hM : 0 < M) (hm : 0 < m) (hcop : Nat.Coprime M m) (hm₂ : m₂ ≤ m)
    (hk₁ : 0 ≤ k₁) (hk₂ : 1 ≤ k₂) (hsum : 2 * k₁ + k₂ ≤ (M : ℤ) - 2) (p₀ : ZMod 2 := 0) :
    Nonempty ((qhrReducedModule σ (principalAdmissibleWeight .III M m m₂ k₁ k₂) p₀).Equiv
      (qhrReducedModule σ (principalAdmissibleWeight .II M m m₂ ((k₁ + 1 : ℤ)) k₂) p₀)) := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hr3 : AdmissibleType.III.paramRange M k₁ k₂ := ⟨hk₁, hk₂, by omega⟩
  have hr2 : AdmissibleType.II.paramRange M (k₁ + 1) k₂ := ⟨by omega, hk₂, by omega⟩
  have hnot3 : ¬ IsIntegrableAt (principalAdmissibleWeight .III M m m₂ k₁ k₂) alpha0 := by
    rw [isIntegrableAt_alpha0_iff,
      exists_pos_nat_eq_bilinearForm_principalAdmissibleWeight_add_rho_alpha0_iff
        .III hM hm hcop hm₂ hr3]
    omega
  have hnot2 :
      ¬ IsIntegrableAt (principalAdmissibleWeight .II M m m₂ ((k₁ + 1 : ℤ)) k₂) alpha0 := by
    rw [isIntegrableAt_alpha0_iff]
    have hiff := exists_pos_nat_eq_bilinearForm_principalAdmissibleWeight_add_rho_alpha0_iff
      .II hM hm hcop hm₂ hr2
    intro h
    obtain ⟨ht, _⟩ := hiff.mp h
    rcases ht with h' | h' <;> cases h'
  obtain ⟨e₃⟩ := qhrReducedModule_irred_equiv_of_not_isIntegrableAt_alpha0
    σ .III hM hm hcop hm₂ hr3 hnot3 p₀
  obtain ⟨e₂⟩ := qhrReducedModule_irred_equiv_of_not_isIntegrableAt_alpha0
    σ .II hM hm hcop hm₂ hr2 hnot2 p₀
  set lam₃ := principalAdmissibleWeight .III M m m₂ k₁ k₂
  set lam₂ := principalAdmissibleWeight .II M m m₂ ((k₁ + 1 : ℤ)) k₂
  have hc : centralCharge lam₃ = centralCharge lam₂ := by
    dsimp [lam₃, lam₂]
    rw [centralCharge_principalAdmissibleWeight .III hM0,
      centralCharge_principalAdmissibleWeight .II hM0]
  have hh : (if σ = .NS then conformalWeight lam₃ else conformalWeightTw lam₃) =
      (if σ = .NS then conformalWeight lam₂ else conformalWeightTw lam₂) := by
    dsimp [lam₃, lam₂]
    cases σ
    · simp only [↓reduceIte]
      rw [conformalWeight_principalAdmissibleWeight .III hM0 hm0,
        conformalWeight_principalAdmissibleWeight .II hM0 hm0]
      simp only [reduceCtorEq, or_true, or_self, ↓reduceIte]
      push_cast; ring
    · simp only [show SmallN4Sector.R ≠ .NS by decide, ↓reduceIte]
      rw [conformalWeightTw_principalAdmissibleWeight .III hM0 hm0,
        conformalWeightTw_principalAdmissibleWeight .II hM0 hm0]
      push_cast; ring
  have hs : (if σ = .NS then jCharge lam₃ else jChargeTw lam₃) =
      (if σ = .NS then jCharge lam₂ else jChargeTw lam₂) := by
    dsimp [lam₃, lam₂]
    cases σ
    · simp only [↓reduceIte]
      rw [jCharge_principalAdmissibleWeight .III hM0, jCharge_principalAdmissibleWeight .II hM0]
      simp
    · simp only [show SmallN4Sector.R ≠ .NS by decide, ↓reduceIte]
      rw [jChargeTw_principalAdmissibleWeight .III hM0, jChargeTw_principalAdmissibleWeight .II hM0]
      simp
  rw [hc, hh, hs] at e₃
  exact ⟨e₃.trans e₂.symm⟩

/-- **Proposition 6.2 (`\label{prop:2022-1204a}`, `main.tex:2405–2438`)**: explicit highest-weight
parameters $(h_\lambda, s_\lambda)$ and $(h_\lambda^{\mathrm{tw}}, s_\lambda^{\mathrm{tw}})$ in the
nice boundary cases $\lambda = \Lambda^{(M)[K(1), 0](\heartsuit)}_{k_1, k_2}$ with
$\heartsuit \in \{\mathrm{I}, \mathrm{III}\}$ and $2k_1 + k_2 = M - 1$. -/
theorem prop_6_2_nice_params
    (tp : AdmissibleType) (htp : tp = .I ∨ tp = .III) {M : ℕ} (hM : 0 < M)
    {k₁ k₂ : ℤ} (hsum : 2 * k₁ + k₂ = (M : ℤ) - 1) :
    let lam := principalAdmissibleWeight tp M 1 0 k₁ k₂
    conformalWeight lam = ((k₁ : ℂ) + 1 / 2) ^ 2 / M + 1 / (4 * (M : ℂ)) - 1 / 2 ∧
      jCharge lam =
        (if tp = .I then (2 * (k₁ : ℂ) + 1) / M - 1 else -(2 * (k₁ : ℂ) + 1) / M - 1) ∧
      conformalWeightTw lam =
        (if tp = .I then (k₁ : ℂ) ^ 2 / M + 1 / (4 * (M : ℂ)) - 1 / 4
         else ((k₁ : ℂ) + 1) ^ 2 / M + 1 / (4 * (M : ℂ)) - 1 / 4) ∧
      jChargeTw lam =
        (if tp = .I then -(2 * (k₁ : ℂ)) / M else 2 * ((k₁ : ℂ) + 1) / M) := by
  dsimp only
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hk₂C : (k₂ : ℂ) = (M : ℂ) - 1 - 2 * k₁ := by
    have hk₂Z : k₂ = (M : ℤ) - 1 - 2 * k₁ := by omega
    exact_mod_cast hk₂Z
  rw [conformalWeight_principalAdmissibleWeight tp hM0 one_ne_zero,
    jCharge_principalAdmissibleWeight tp hM0,
    conformalWeightTw_principalAdmissibleWeight tp hM0 one_ne_zero,
    jChargeTw_principalAdmissibleWeight tp hM0, hk₂C]
  rcases htp with rfl | rfl <;>
    simp only [reduceCtorEq, or_true, or_false, or_self, ↓reduceIte, zero_add] <;>
    refine ⟨by field_simp [hM0]; ring, by field_simp [hM0]; ring,
      by field_simp [hM0]; ring, by field_simp [hM0]; ring⟩

/-- Half-integer parameter $j$ for Neveu--Schwarz nice modules (`Eq. 6.3a`, `main.tex:2567`). -/
@[expose] def niceJNS (tp : AdmissibleType) (k₁ : ℤ) : ℝ :=
  if tp = .I then (k₁ : ℝ) + 1 / 2 else -((k₁ : ℝ) + 1 / 2)

theorem niceJNS_def (tp : AdmissibleType) (k₁ : ℤ) :
    niceJNS tp k₁ = if tp = .I then (k₁ : ℝ) + 1 / 2 else -((k₁ : ℝ) + 1 / 2) := rfl

/-- Integer parameter $j$ for Ramond nice modules (`Eq. 6.4a`, `main.tex:2611`). -/
@[expose] def niceJR (tp : AdmissibleType) (k₁ : ℤ) : ℤ :=
  if tp = .I then -k₁ else k₁ + 1

theorem niceJR_def (tp : AdmissibleType) (k₁ : ℤ) :
    niceJR tp k₁ = if tp = .I then -k₁ else k₁ + 1 := rfl

/-- **Corollary 6.1 (`\label{cor:2022-1222a}`, `main.tex:2557–2647`)**: unified parameterization of
$(h_\lambda, s_\lambda)$ by $j \in \frac{1}{2}\mathbb{Z}_{\mathrm{odd}}$ and of
$(h_\lambda^{\mathrm{tw}}, s_\lambda^{\mathrm{tw}})$ by $j \in \mathbb{Z}$ for
$\lambda = \Lambda^{(M)[K(1), 0](\heartsuit)}_{k_1, k_2}$ ($\heartsuit \in \{\mathrm{I},
\mathrm{III}\}$, $2k_1 + k_2 = M - 1$). -/
theorem cor_6_1_nice_params_j
    (tp : AdmissibleType) (htp : tp = .I ∨ tp = .III) {M : ℕ} (hM : 0 < M)
    {k₁ k₂ : ℤ} (hrange : tp.paramRange M k₁ k₂) (hsum : 2 * k₁ + k₂ = (M : ℤ) - 1) :
    let lam := principalAdmissibleWeight tp M 1 0 k₁ k₂
    let jNS : ℝ := niceJNS tp k₁
    let jR : ℤ := niceJR tp k₁
    ((∃ n : ℤ, Odd n ∧ jNS = (n : ℝ) / 2) ∧
      (if tp = .I then (1 / 2 : ℝ) ≤ jNS ∧ jNS ≤ (M : ℝ) / 2
       else -(((M : ℝ) - 1) / 2) ≤ jNS ∧ jNS ≤ -(1 / 2 : ℝ)) ∧
      conformalWeight lam = (jNS : ℂ) ^ 2 / M + 1 / (4 * (M : ℂ)) - 1 / 2 ∧
      jCharge lam = 2 * (jNS : ℂ) / M - 1) ∧
    ((if tp = .I then -(((M : ℝ) - 1) / 2) ≤ (jR : ℝ) ∧ (jR : ℝ) ≤ 0
      else (1 : ℝ) ≤ (jR : ℝ) ∧ (jR : ℝ) ≤ (M : ℝ) / 2) ∧
      conformalWeightTw lam = (jR : ℂ) ^ 2 / M + 1 / (4 * (M : ℂ)) - 1 / 4 ∧
      jChargeTw lam = 2 * (jR : ℂ) / M) := by
  dsimp only
  obtain ⟨hh, hs, hhtw, hstw⟩ := prop_6_2_nice_params tp htp hM hsum
  rw [hh, hs, hhtw, hstw]
  rw [AdmissibleType.paramRange_def] at hrange
  rcases htp with rfl | rfl
  · simp only [niceJNS, niceJR, ↓reduceIte]
    have hk1_nn : (0 : ℝ) ≤ k₁ := by exact_mod_cast hrange.1
    have h2k1_le : 2 * (k₁ : ℝ) ≤ (M : ℝ) - 1 := by
      have : 2 * k₁ ≤ (M : ℤ) - 1 := by omega
      exact_mod_cast this
    refine ⟨⟨⟨2 * k₁ + 1, ⟨k₁, rfl⟩, by push_cast; ring⟩, ⟨by linarith, by linarith⟩,
      by push_cast; ring, by push_cast; ring⟩,
      ⟨⟨by push_cast; linarith, by push_cast; linarith⟩, by push_cast; ring, by push_cast; ring⟩⟩
  · simp only [niceJNS, niceJR, show AdmissibleType.III ≠ .I by decide, ↓reduceIte]
    have hk1_nn : (0 : ℝ) ≤ k₁ := by exact_mod_cast hrange.1
    have h2k1_le : 2 * (k₁ : ℝ) ≤ (M : ℝ) - 2 := by
      have : 2 * k₁ ≤ (M : ℤ) - 2 := by omega
      exact_mod_cast this
    refine ⟨⟨⟨-(2 * k₁ + 1), Odd.neg ⟨k₁, rfl⟩, by push_cast; ring⟩, ⟨by linarith, by linarith⟩,
      by push_cast; ring, by push_cast; ring⟩,
      ⟨⟨by push_cast; linarith, by push_cast; linarith⟩, by push_cast; ring, by push_cast; ring⟩⟩

end Papers.arxiv_2301_04028
