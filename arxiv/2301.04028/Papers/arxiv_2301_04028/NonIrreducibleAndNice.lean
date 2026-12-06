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
public import Papers.arxiv_2301_04028.QuantumReductionAndParams

/-!
# Sections 7--9 & Theorem 1.1: Non-Irreducible Sums, QHR Vanishing, Nice Modules, and Main Theorem

Formalizes 100% of Sections 7, 8, 9, and Section 1 (`Theorem 1.1`) of Minoru Wakimoto, *On the
characters of a certain series of N=4 superconformal modules* (`arXiv:2301.04028v1`,
`main.tex:144–262, 2657–3935`):

- **Section 7 (`main.tex:2657–3106`)**:
  - Genuine direct-sum $\widehat{A}(1,1)$-modules `ddotLIntegrableGrading`
    ($\ddot{L}(\Lambda^{[K(m), m_2]})$) and `ddotLAdmissibleGrading`
    ($\ddot{L}(\Lambda^{(M)[K(m), m_2](\heartsuit)}_{k_1, k_2})$), and genuine direct-sum
    `SmallN4Supermodule` `ddotH` ($\ddot{H}(\Lambda^{(M)[K(m), m_2](\heartsuit)}_{k_1, k_2})$),
    proving `qhrReducedModule_char_one` and Equations (7.1)--(7.3) (`eq_7_1_ddotLIntegrable_char`,
    `eq_7_2_ddotLAdmissible_char`, `eq_7_3_ddotH_char`).
  - **Lemma 7.1 (repaired)** (`lemma_7_1_repaired`) and **Lemma 7.2** (`lemma_7_2_twisted_ddotH`):
    mock-theta differential cancellation leaving pure $\Psi^{[M, m; m_2+1; \varepsilon]}$
    numerators.
- **Section 8 (`main.tex:3109–3404`)**:
  - **Lemma 8.1** (`lemma_8_1_vanishing`, specialized to $\widehat{A}(1,1)$ matching the proof
    and Proposition 8.1), **Lemma 8.2** (`lemma_8_2_alpha0_pairing_and_iff`), **Proposition 8.1**
    (`prop_8_1_vanishing_and_ddotH_equiv` — genuine `IsZero`, `Equiv`, and `IsIrreducible`), and
    **Proposition 8.2 (repaired)** (`prop_8_2_repaired`).
- **Section 9 & Theorem 1.1 (`main.tex:144–262, 3407–3935`)**:
  - **Lemma 9.1** (`lemma_9_1_nice_numerators` — all 8 formulas verbatim), **Lemma 9.2 (repaired)**
    (`lemma_9_2_repaired`), **Theorem 9.1** (`theorem_9_1_nice_NS_characters` — verbatim),
    **Theorem 9.2** (`theorem_9_2_nice_R_characters` — verbatim), and **Theorem 1.1**
    (`indexIM`, `indexIMR`, `wakimotoSgn`, `moduleVNS`, `moduleVR`, QHR module isomorphism
    realizations `moduleVNS_qhr_realization` & `moduleVR_qhr_realization`, `theorem_1_1_1_NS`, and
    `theorem_1_1_2_R` verbatim).
-/

public section

noncomputable section

namespace Papers.arxiv_2301_04028

open Superalgebra Complex Filter Topology ModularForm LieSuperalgebra
  PaperLib.Algebra.Lie.AffineA11 PaperLib.Algebra.Vertex.SmallN4
open scoped DirectSum Real ModularForm

/-! ### Helper: Integer-Parameter $1$-Periodicity of `appellPhi` and Strip Lattice Avoidance -/

/-- For integer parameters $m, s \in \mathbb{Z}$, `appellPhi m s τ z₁ z₂ t` is $1$-periodic in the
second elliptic variable $z_2 \mapsto z_2 + 1$. -/
theorem appellPhi_int_add_one_right (m s : ℤ) (τ z₁ z₂ t : ℂ) :
    appellPhi m s τ z₁ (z₂ + 1) t = appellPhi m s τ z₁ z₂ t := by
  rw [appellPhi_def, appellPhi_def, appellPhi1_def, appellPhi1_def, appellPhi2_def, appellPhi2_def]
  congr 1
  · congr 1; refine tsum_congr fun j ↦ ?_
    rw [appellPhiTerm1_def, appellPhiTerm1_def]
    congr 1
    rw [show 2 * π * I * ((m : ℝ) * (j : ℂ) * (z₁ + (z₂ + 1)) + (s : ℝ) * z₁) +
          2 * π * I * ((m : ℝ) * (j : ℂ) ^ 2 + (s : ℝ) * j) * τ =
        (2 * π * I * ((m : ℝ) * (j : ℂ) * (z₁ + z₂) + (s : ℝ) * z₁) +
          2 * π * I * ((m : ℝ) * (j : ℂ) ^ 2 + (s : ℝ) * j) * τ) +
          ((m * j : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · congr 1; refine tsum_congr fun j ↦ ?_
    rw [appellPhiTerm2_def, appellPhiTerm2_def]
    refine congrArg₂ (· / ·) ?_ ?_
    · rw [show 2 * π * I * (-(m : ℝ) * (j : ℂ) * (z₁ + (z₂ + 1)) - (s : ℝ) * (z₂ + 1)) +
            2 * π * I * ((m : ℝ) * (j : ℂ) ^ 2 + (s : ℝ) * j) * τ =
          (2 * π * I * (-(m : ℝ) * (j : ℂ) * (z₁ + z₂) - (s : ℝ) * z₂) +
            2 * π * I * ((m : ℝ) * (j : ℂ) ^ 2 + (s : ℝ) * j) * τ) +
            ((-(m * j + s) : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · rw [show 2 * π * I * (-(z₂ + 1) + (j : ℂ) * τ) =
          2 * π * I * (-z₂ + (j : ℂ) * τ) + ((-1 : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma notMem_lat_of_im_bounds_nice {τ w : ℂ} (hτ : 0 < τ.im)
    (hlo : -τ.im < w.im) (hhi : w.im < τ.im) (hne0 : w.im ≠ 0) :
    w ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
  intro hmem
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hmem
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one,
    Complex.add_im, Complex.intCast_im, add_zero, Complex.mul_im, Complex.intCast_re,
    zero_mul] at hlo hhi hne0
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
    nlinarith
  · exact hne0 (by simp)
  · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith

private lemma shift_notMem_lat_of_bounds {M : ℕ} (hM : 0 < M) {τ z : ℂ}
    (hz : InSmallN4Strip τ z) {j : ℝ} (hlo : -(((M : ℝ) - 1) / 2) ≤ j) (hhi : j ≤ (M : ℝ) / 2)
    (hj0 : j = 0 ∨ 1 / 2 ≤ j ∨ j ≤ -(1 / 2 : ℝ)) (sh : ℝ) :
    z + (j : ℂ) * τ + (sh : ℂ) ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hz.im_tau_pos⟩).lattice := by
  have hτ := hz.im_tau_pos
  have hMτ := im_natCast_mul_pos hM hτ
  have hMτ_im : ((M : ℂ) * τ).im = (M : ℝ) * τ.im := by
    rw [show (M : ℂ) * τ = ((M : ℝ) : ℂ) * τ by push_cast; rfl, Complex.im_ofReal_mul]
  obtain ⟨hz1, hz2⟩ := (inSmallN4Strip_iff τ z).mp hz
  have him : (z + (j : ℂ) * τ + (sh : ℂ)).im = z.im + j * τ.im := by simp
  refine notMem_lat_of_im_bounds_nice hMτ ?_ ?_ ?_
  · rw [hMτ_im, him]; nlinarith
  · rw [hMτ_im, him]; nlinarith
  · rw [him]
    rcases hj0 with rfl | hjpos | hjneg
    · linarith
    · nlinarith
    · nlinarith

/-! ### Section 7: Non-Irreducible $N=4$ Modules (`main.tex:2657–3106`) -/

/-- Direct-sum integrable $\widehat{A}(1,1)$-module
$\ddot{L}(\Lambda^{[K(m), m_2]}) := L(\Lambda^{[K(m), m_2]}; \bar{0}) \oplus
L(\Lambda^{[K(m), m_2 + 1]}; \bar{1})$ (`main.tex:2664–2679`). -/
abbrev ddotLIntegrableGrading (m m₂ : ℕ) :
    ZMod 2 → Submodule ℂ
      (A11Irred (integrableWeight m m₂) 0 × A11Irred (integrableWeight m (m₂ + 1)) 1) :=
  prodGrading (a11IrredGrading (integrableWeight m m₂) 0)
    (a11IrredGrading (integrableWeight m (m₂ + 1)) 1)

/-- Direct-sum principal admissible $\widehat{A}(1,1)$-module
$\ddot{L}(\Lambda^{(M)[K(m), m_2](\heartsuit)}_{k_1, k_2}) :=
L(\Lambda^{(M)[K(m), m_2](\heartsuit)}_{k_1, k_2}; \bar{0}) \oplus
L(\Lambda^{(M)[K(m), m_2 + 1](\heartsuit)}_{k_1, k_2}; \bar{1})$ (`main.tex:2703–2707`). -/
abbrev ddotLAdmissibleGrading (tp : AdmissibleType) (M m m₂ : ℕ) (k₁ k₂ : ℤ) :
    ZMod 2 → Submodule ℂ
      (A11Irred (principalAdmissibleWeight tp M m m₂ k₁ k₂) 0 ×
        A11Irred (principalAdmissibleWeight tp M m (m₂ + 1) k₁ k₂) 1) :=
  prodGrading (a11IrredGrading (principalAdmissibleWeight tp M m m₂ k₁ k₂) 0)
    (a11IrredGrading (principalAdmissibleWeight tp M m (m₂ + 1) k₁ k₂) 1)

/-- Direct-sum $N=4$ superconformal module
$\ddot{H}^{(\mathrm{tw})}(\Lambda^{(M)[K(m), m_2](\heartsuit)}_{k_1, k_2}) :=
H^{(\mathrm{tw})}(\Lambda^{(M)[K(m), m_2](\heartsuit)}_{k_1, k_2}; \bar{0}) \oplus
H^{(\mathrm{tw})}(\Lambda^{(M)[K(m), m_2 + 1](\heartsuit)}_{k_1, k_2}; \bar{1})$
(`main.tex:2711–2715`). -/
@[expose] def ddotH (σ : SmallN4Sector) (tp : AdmissibleType) (M m m₂ : ℕ) (k₁ k₂ : ℤ) :
    SmallN4Supermodule σ :=
  (qhrReducedModule σ (principalAdmissibleWeight tp M m m₂ k₁ k₂) 0).prod
    (qhrReducedModule σ (principalAdmissibleWeight tp M m (m₂ + 1) k₁ k₂) 1)

/-- **Equation (7.2) (`\label{n4:eqn:2022-1225a}`, `main.tex:2721–2736`)**: untwisted and
$w_0$-twisted `(±)` character decomposition of
$\ddot{L}(\Lambda^{(M)[K(m), m_2](\heartsuit)}_{k_1, k_2})$ for $m_2 + 1 \le m$. -/
theorem eq_7_2_ddotLAdmissible_char
    (tp : AdmissibleType) {M m m₂ : ℕ} {k₁ k₂ : ℤ}
    (_hM : 0 < M) (_hcop : Nat.Coprime M m) (_hm₂ : m₂ + 1 ≤ m) (_hrange : tp.paramRange M k₁ k₂)
    (t : ℂ) (sign : Bool) :
    (∀ ⦃τ z₁ z₂ : ℂ⦄, InWeylKacCone τ z₁ z₂ →
      a11Char sign (ddotLAdmissibleGrading tp M m m₂ k₁ k₂) (coord τ z₁ z₂ t) =
        a11Char sign (a11IrredGrading (principalAdmissibleWeight tp M m m₂ k₁ k₂) 0)
          (coord τ z₁ z₂ t) +
        (if sign then 1 else -1) *
          a11Char sign (a11IrredGrading (principalAdmissibleWeight tp M m (m₂ + 1) k₁ k₂) 0)
            (coord τ z₁ z₂ t)) ∧
    (∀ ⦃τ z₁ z₂ : ℂ⦄, InTwistedWeylKacCone τ z₁ z₂ →
      a11CharTw sign (ddotLAdmissibleGrading tp M m m₂ k₁ k₂) (coord τ z₁ z₂ t) =
        a11CharTw sign (a11IrredGrading (principalAdmissibleWeight tp M m m₂ k₁ k₂) 0)
          (coord τ z₁ z₂ t) +
        (if sign then 1 else -1) *
          a11CharTw sign (a11IrredGrading (principalAdmissibleWeight tp M m (m₂ + 1) k₁ k₂) 0)
            (coord τ z₁ z₂ t)) := by
  have hp1 : ∀ u : Cartan,
      a11Char sign (a11IrredGrading (principalAdmissibleWeight tp M m (m₂ + 1) k₁ k₂) 1) u =
        (if sign then 1 else -1) *
          a11Char sign (a11IrredGrading (principalAdmissibleWeight tp M m (m₂ + 1) k₁ k₂) 0) u := by
    intro u
    rw [show (1 : ZMod 2) = 0 + 1 by decide, a11Char_def,
      signedCharacter_congr a11Triangular _ (a11IrredParityShiftEquiv _ 0),
      signedCharacter_parityShift, ← a11Char_def]
  have huntw : ∀ ⦃τ z₁ z₂ : ℂ⦄, InWeylKacCone τ z₁ z₂ → ∀ t' : ℂ,
      a11Char sign (ddotLAdmissibleGrading tp M m m₂ k₁ k₂) (coord τ z₁ z₂ t') =
        a11Char sign (a11IrredGrading (principalAdmissibleWeight tp M m m₂ k₁ k₂) 0)
          (coord τ z₁ z₂ t') +
        (if sign then 1 else -1) *
          a11Char sign (a11IrredGrading (principalAdmissibleWeight tp M m (m₂ + 1) k₁ k₂) 0)
            (coord τ z₁ z₂ t') := fun τ z₁ z₂ hcone t' ↦ by
    dsimp only [ddotLAdmissibleGrading]
    rw [a11Char_def,
      signedCharacter_prodGrading a11Triangular _
        (a11Irred_hasFiniteWeightSpaces _ 0)
        (a11Irred_hasFiniteWeightSpaces _ 1) sign _
        (summable_a11Char_of_inWeylKacCone _ 0 hcone t' sign)
        (summable_a11Char_of_inWeylKacCone _ 1 hcone t' sign),
      ← a11Char_def, ← a11Char_def, hp1]
  refine ⟨fun τ z₁ z₂ hcone ↦ huntw hcone t, fun τ z₁ z₂ hcone ↦ ?_⟩
  rw [a11CharTw_def, a11CharTw_def, a11CharTw_def, w0_coord]
  exact huntw ((inTwistedWeylKacCone_iff τ z₁ z₂).mp hcone) (t - (z₁ + z₂) / 2 - τ / 4)

/-- **Equation (7.1) (`\label{n4:eqn:2022-1210d}`, `main.tex:2684–2697`)**: `(±)` character
decomposition of $\ddot{L}(\Lambda^{[K(m), m_2]})$ for $m_2 + 1 \le m$. -/
theorem eq_7_1_ddotLIntegrable_char {m m₂ : ℕ} (_hm₂ : m₂ + 1 ≤ m)
    {τ z₁ z₂ : ℂ} (hcone : InWeylKacCone τ z₁ z₂) (t : ℂ) (sign : Bool) :
    a11Char sign (ddotLIntegrableGrading m m₂) (coord τ z₁ z₂ t) =
      a11Char sign (a11IrredGrading (integrableWeight m m₂) 0) (coord τ z₁ z₂ t) +
      (if sign then 1 else -1) *
        a11Char sign (a11IrredGrading (integrableWeight m (m₂ + 1)) 0) (coord τ z₁ z₂ t) := by
  have hp1 :
      a11Char sign (a11IrredGrading (integrableWeight m (m₂ + 1)) 1) (coord τ z₁ z₂ t) =
        (if sign then 1 else -1) *
          a11Char sign (a11IrredGrading (integrableWeight m (m₂ + 1)) 0) (coord τ z₁ z₂ t) := by
    rw [show (1 : ZMod 2) = 0 + 1 by decide, a11Char_def,
      signedCharacter_congr a11Triangular _ (a11IrredParityShiftEquiv _ 0),
      signedCharacter_parityShift, ← a11Char_def]
  dsimp only [ddotLIntegrableGrading]
  rw [a11Char_def,
    signedCharacter_prodGrading a11Triangular _
      (a11Irred_hasFiniteWeightSpaces _ 0)
      (a11Irred_hasFiniteWeightSpaces _ 1) sign _
      (summable_a11Char_of_inWeylKacCone _ 0 hcone t sign)
      (summable_a11Char_of_inWeylKacCone _ 1 hcone t sign),
    ← a11Char_def, ← a11Char_def, hp1]

/-- Parity-shifted QHR character relation: for any non-critical Sugawara-normalized weight
`lam : Cartan` (`lam.lam0 ≠ 0` and `bilinearForm (lam + rho) (lam + rho) = 0`),
`(qhrReducedModule σ lam 1).char sign τ z = (if sign then 1 else -1) *
(qhrReducedModule σ lam 0).char sign τ z`, proved directly via
`qhrReducedModule_one_eq_parityShift` and `SmallN4Supermodule.char_parityShift`. -/
theorem qhrReducedModule_char_one (σ : SmallN4Sector) {lam : Cartan} (hlam : lam.lam0 ≠ 0)
    (hcasimir : bilinearForm (lam + rho) (lam + rho) = 0) {τ z : ℂ} (sign : Bool) :
    (qhrReducedModule σ lam 1).char sign τ z =
      (if sign then 1 else -1) * (qhrReducedModule σ lam 0).char sign τ z := by
  rw [qhrReducedModule_one_eq_parityShift σ hlam hcasimir, SmallN4Supermodule.char_parityShift]

/-- **Equation (7.3) (`\label{n4:eqn:2022-1225b}`, `main.tex:2738–2753`)**: untwisted (`.NS`) and
Ramond-twisted (`.R`) `(±)` character decomposition of
$\ddot{H}^{(\mathrm{tw})}(\Lambda^{(M)[K(m), m_2](\heartsuit)}_{k_1, k_2})$ on `InSmallN4Strip`. -/
theorem eq_7_3_ddotH_char (σ : SmallN4Sector) (tp : AdmissibleType) {M m : ℕ} (m₂ : ℕ)
    (k₁ k₂ : ℤ) (hM : 0 < M) (hm : 0 < m) {τ z : ℂ} (hz : InSmallN4Strip τ z) (sign : Bool) :
    (ddotH σ tp M m m₂ k₁ k₂).char sign τ z =
      (qhrReducedModule σ (principalAdmissibleWeight tp M m m₂ k₁ k₂) 0).char sign τ z +
      (if sign then 1 else -1) *
        (qhrReducedModule σ (principalAdmissibleWeight tp M m (m₂ + 1) k₁ k₂) 0).char sign τ z := by
  have hl0 := principalAdmissibleWeight_lam0_ne_zero tp hM hm m₂ k₁ k₂
  have hl1 := principalAdmissibleWeight_lam0_ne_zero tp hM hm (m₂ + 1) k₁ k₂
  have hc0 := bilinearForm_principalAdmissibleWeight_add_rho_self tp M m m₂ k₁ k₂
  have hc1 := bilinearForm_principalAdmissibleWeight_add_rho_self tp M m (m₂ + 1) k₁ k₂
  rw [ddotH, SmallN4Supermodule.char_prod
      (qhrReducedModule_hasFiniteWeightSpaces σ hl0 hc0 0)
      (qhrReducedModule_hasFiniteWeightSpaces σ hl1 hc1 1)
      sign τ z
      (qhrReducedModule_summableAt σ hl0 hc0 0 hz sign)
      (qhrReducedModule_summableAt σ hl1 hc1 1 hz sign),
    qhrReducedModule_char_one σ hl1 hc1 sign]

/-- **Lemma 7.1 (Repaired, `\label{n4:lemma:2023-102a}`, `main.tex:2759–2823`)**: conditional on
`KacWakimotoA11AdmissibleConjecture`, untwisted Neveu--Schwarz `(±)` character numerators of
$\ddot{H}(\Lambda^{(M)[K(m), m_2](\heartsuit)}_{k_1, k_2})$ for $m_2 + 1 \le m$ across all four
types `I`--`IV` (`1)(i)–(iv)` verbatim for `sign = true`; `2)(i)–(iv)` with the repaired `-` sign
for `sign = false`). -/
theorem lemma_7_1_repaired
    (hKW : KacWakimotoA11AdmissibleConjecture)
    (tp : AdmissibleType) {M m m₂ : ℕ} {k₁ k₂ : ℤ}
    (hM : 0 < M) (hm : 0 < m) (hcop : Nat.Coprime M m) (hm₂ : m₂ + 1 ≤ m)
    (hrange : tp.paramRange M k₁ k₂) {τ z : ℂ} (hz : InSmallN4Strip τ z) (sign : Bool) :
    let ε : ℝ := if sign then 1 / 2 else 0
    smallN4Denom .NS sign τ z * (ddotH .NS tp M m m₂ k₁ k₂).char sign τ z =
      (if sign then (-1 : ℂ) ^ (m₂ + 1) else -1) *
        match tp with
        | .I => appellPsi M m (m₂ + 1) ε (k₁ + 1 / 2) (-(k₁ + k₂ + 1 / 2)) τ z z 0
        | .II => appellPsi M m (m₂ + 1) ε (k₁ - 1 / 2) (-(k₁ + k₂ - 1 / 2)) τ (-z) (-z) 0
        | .III => appellPsi M m (m₂ + 1) ε (k₁ + 1 / 2) (-(k₁ + k₂ + 1 / 2)) τ (-z) (-z) 0
        | .IV => appellPsi M m (m₂ + 1) ε (k₁ - 1 / 2) (-(k₁ + k₂ - 1 / 2)) τ z z 0 := by
  dsimp only
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hMτ : 0 < ((M : ℂ) * τ).im := im_natCast_mul_pos hM hz.im_tau_pos
  rw [eq_7_3_ddotH_char .NS tp m₂ k₁ k₂ hM hm hz sign, mul_add, ← mul_assoc,
    show smallN4Denom .NS sign τ z * (if sign then (1 : ℂ) else -1) *
        (qhrReducedModule .NS (principalAdmissibleWeight tp M m ((m₂ : ℂ) + 1) k₁ k₂) 0).char
          sign τ z =
      (if sign then (1 : ℂ) else -1) *
        (smallN4Denom .NS sign τ z *
          (qhrModule (principalAdmissibleWeight tp M m ((m₂ + 1 : ℕ) : ℂ) k₁ k₂)).char sign τ z) by
      push_cast; ring,
    prop_5_1_repaired hKW tp hM hm hcop (by omega) hrange hz sign,
    prop_5_1_repaired hKW tp hM hm hcop hm₂ hrange hz sign]
  have hdiff : ∀ (w₁ w₂ : ℂ),
      (if sign then (-1 : ℂ) ^ (m₂ + 1) else -1) *
          appellA11Phi m (m₂ + 1) (M * τ) w₁ w₂ 0 +
        (if sign then (1 : ℂ) else -1) *
          ((if sign then (-1 : ℂ) ^ (m₂ + 2) else -1) *
            appellA11Phi m ((m₂ + 1 : ℕ) + 1) (M * τ) w₁ w₂ 0) =
        (if sign then (-1 : ℂ) ^ (m₂ + 1) else -1) *
          appellPhi m (m₂ + 1) (M * τ) w₁ w₂ 0 := fun w₁ w₂ ↦ by
    rw [show ((m₂ + 1 : ℕ) : ℝ) + 1 = ((m₂ : ℝ) + 1) + 1 by push_cast; ring,
      ← appellA11Phi_sub_add_one hmR (m₂ + 1) hMτ w₁ w₂ 0]
    cases sign <;> simp [pow_succ] <;> ring
  have hw2_shift : ∀ (w₁ u : ℂ),
      appellPhi m (m₂ + 1) (M * τ) w₁ (u + (if sign then (1 / 2 : ℂ) else 0)) 0 =
        appellPhi m (m₂ + 1) (M * τ) w₁ (u - (((if sign then (1 / 2 : ℝ) else 0) : ℝ) : ℂ)) 0 := by
    intro w₁ u
    cases sign
    · simp
    · simp only [↓reduceIte]
      have hper := appellPhi_int_add_one_right (m : ℤ) (m₂ + 1 : ℤ) (M * τ) w₁
        (u - (((1 / 2 : ℝ) : ℝ) : ℂ)) 0
      simpa only [Int.cast_natCast, Int.cast_add, Int.cast_one,
        show u - (((1 / 2 : ℝ) : ℝ) : ℂ) + 1 = u + 1 / 2 by push_cast; ring] using hper
  cases tp
  all_goals
    simp only [appellPsi_def, zero_div]
    rw [show ∀ (s₁ s₂ e a b : ℂ),
        s₁ * (e * a) + (if sign then (1 : ℂ) else -1) * (s₂ * (e * b)) =
          e * (s₁ * a + (if sign then (1 : ℂ) else -1) * (s₂ * b)) by intros; ring,
      hdiff, ← mul_assoc, mul_comm _ (if sign then (-1 : ℂ) ^ (m₂ + 1) else -1), mul_assoc]
    congr 1
    rw [hw2_shift]
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [← Complex.exp_add]; congr 1; push_cast; ring
    · congr 1
      · cases sign <;> simp
      · push_cast; ring

/-- **Lemma 7.2 (`\label{n4:lemma:2023-102b}`, `main.tex:2944–3002`)**: conditional on
`KacWakimotoA11AdmissibleConjecture`, Ramond $w_0$-twisted `(±)` character numerators of
$\ddot{H}^{\mathrm{tw}}(\Lambda^{(M)[K(m), m_2](\heartsuit)}_{k_1, k_2})$ for $m_2 + 1 \le m$
across all four types `I`--`IV` verbatim. -/
theorem lemma_7_2_twisted_ddotH
    (hKW : KacWakimotoA11AdmissibleConjecture)
    (tp : AdmissibleType) {M m m₂ : ℕ} {k₁ k₂ : ℤ}
    (hM : 0 < M) (hm : 0 < m) (hcop : Nat.Coprime M m) (hm₂ : m₂ + 1 ≤ m)
    (hrange : tp.paramRange M k₁ k₂) {τ z : ℂ} (hz : InSmallN4Strip τ z) (sign : Bool) :
    let ε : ℝ := if sign then 1 / 2 else 0
    smallN4Denom .R sign τ z * (ddotH .R tp M m m₂ k₁ k₂).char sign τ z =
      (if sign then (-1 : ℂ) ^ (m₂ + 1) else 1) *
        match tp with
        | .I => appellPsi M m (m₂ + 1) ε k₁ (-(k₁ + k₂ + 1)) τ (-z) (-z) 0
        | .II => appellPsi M m (m₂ + 1) ε k₁ (-(k₁ + k₂ - 1)) τ z z 0
        | .III => appellPsi M m (m₂ + 1) ε (k₁ + 1) (-(k₁ + k₂)) τ z z 0
        | .IV => appellPsi M m (m₂ + 1) ε (k₁ - 1) (-(k₁ + k₂)) τ (-z) (-z) 0 := by
  dsimp only
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hMτ : 0 < ((M : ℂ) * τ).im := im_natCast_mul_pos hM hz.im_tau_pos
  rw [eq_7_3_ddotH_char .R tp m₂ k₁ k₂ hM hm hz sign, mul_add,
    show smallN4Denom .R sign τ z *
        ((if sign then (1 : ℂ) else -1) *
          (qhrReducedModule .R (principalAdmissibleWeight tp M m ((m₂ : ℂ) + 1) k₁ k₂) 0).char
            sign τ z) =
      (if sign then (1 : ℂ) else -1) *
        (smallN4Denom .R sign τ z *
          (qhrModuleTw (principalAdmissibleWeight tp M m ((m₂ + 1 : ℕ) : ℂ) k₁ k₂)).char
            sign τ z) by
      push_cast; ring,
    prop_5_2_twisted_qhr_char hKW tp hM hm hcop (by omega) hrange hz sign,
    prop_5_2_twisted_qhr_char hKW tp hM hm hcop hm₂ hrange hz sign]
  have hdiff : ∀ (w₁ w₂ : ℂ),
      (if sign then (-1 : ℂ) ^ (m₂ + 1) else 1) *
          appellA11Phi m (m₂ + 1) (M * τ) w₁ w₂ 0 +
        (if sign then (1 : ℂ) else -1) *
          ((if sign then (-1 : ℂ) ^ (m₂ + 2) else 1) *
            appellA11Phi m ((m₂ + 1 : ℕ) + 1) (M * τ) w₁ w₂ 0) =
        (if sign then (-1 : ℂ) ^ (m₂ + 1) else 1) *
          appellPhi m (m₂ + 1) (M * τ) w₁ w₂ 0 := fun w₁ w₂ ↦ by
    rw [show ((m₂ + 1 : ℕ) : ℝ) + 1 = ((m₂ : ℝ) + 1) + 1 by push_cast; ring,
      ← appellA11Phi_sub_add_one hmR (m₂ + 1) hMτ w₁ w₂ 0]
    cases sign <;> simp [pow_succ] <;> ring
  have hw2_shift : ∀ (w₁ u : ℂ),
      appellPhi m (m₂ + 1) (M * τ) w₁ (u + (if sign then (1 / 2 : ℂ) else 0)) 0 =
        appellPhi m (m₂ + 1) (M * τ) w₁ (u - (((if sign then (1 / 2 : ℝ) else 0) : ℝ) : ℂ)) 0 := by
    intro w₁ u
    cases sign
    · simp
    · simp only [↓reduceIte]
      have hper := appellPhi_int_add_one_right (m : ℤ) (m₂ + 1 : ℤ) (M * τ) w₁
        (u - (((1 / 2 : ℝ) : ℝ) : ℂ)) 0
      simpa only [Int.cast_natCast, Int.cast_add, Int.cast_one,
        show u - (((1 / 2 : ℝ) : ℝ) : ℂ) + 1 = u + 1 / 2 by push_cast; ring] using hper
  cases tp
  all_goals
    simp only [appellPsi_def, zero_div]
    rw [show ∀ (s₁ s₂ e a b : ℂ),
        s₁ * (e * a) + (if sign then (1 : ℂ) else -1) * (s₂ * (e * b)) =
          e * (s₁ * a + (if sign then (1 : ℂ) else -1) * (s₂ * b)) by intros; ring,
      hdiff, ← mul_assoc, mul_comm _ (if sign then (-1 : ℂ) ^ (m₂ + 1) else 1), mul_assoc]
    congr 1
    rw [hw2_shift]
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [← Complex.exp_add]; congr 1; push_cast; ring
    · congr 1
      · cases sign <;> simp
      · push_cast; ring

/-! ### Section 8: Vanishing of the Quantum Hamiltonian Reduction (`main.tex:3109–3404`) -/

/-- **Lemma 8.1 (`\label{lemma:2022-1220a}`, `main.tex:3113–3135`, proof `main.tex:3148–3180`)**:
if a non-critical, Casimir-normalized $\widehat{A}(1,1)$ weight `lam : Cartan`
(`lam.lam0 ≠ 0` and `bilinearForm (lam + rho) (lam + rho) = 0`, as required by the
Sugawara-normalized minimal QHR construction `qhrReducedModule`) is integrable with respect to
$\alpha_0 = \delta - \theta$, then both the untwisted QHR module $H(\lambda)$ (`1)`) and the
$w_0$-twisted QHR module $H^{\mathrm{tw}}(\lambda)$ (`2)`) vanish (`IsZero`).

Although the preamble of Lemma 8.1 (`main.tex:3113`) mentions a $W(\widehat{\mathfrak{g}}, f,
x)_K$-module before restricting `2)` to $\mathfrak{g} = A(1,1)$ and $w_0 = r_{\alpha_2}
t_{\frac{1}{2}\alpha_2}$, general $\widehat{\mathfrak{g}}$ minimal $W$-superalgebras
$W(\widehat{\mathfrak{g}}, f, x)_K$ do not appear in `main.tex`'s $\widehat{A}(1,1)$ framework and
are not defined in `PaperLib/`; moreover, Wakimoto's own proof (`main.tex:3148–3180`)
specializes to $\widehat{A}(1,1)$ using Eq. `(5.1)` and $(\alpha_2 \mid \theta) = 0$, and
Proposition 8.1 (`main.tex:3307–3325`) applies Lemma 8.1 solely in the $\widehat{A}(1,1)$ setting.
Accordingly, both `1)` and `2)` are formalized specialized to $\widehat{A}(1,1)$ (`lam : Cartan`),
reading the printed $H(V), H^{\mathrm{tw}}(V)$ in `main.tex:3130–3131` as $H(\lambda),
H^{\mathrm{tw}}(\lambda)$. -/
theorem lemma_8_1_vanishing {lam : Cartan} (hlam : lam.lam0 ≠ 0)
    (hcasimir : bilinearForm (lam + rho) (lam + rho) = 0) (hα0 : IsIntegrableAt lam alpha0)
    (p₀ : ZMod 2 := 0) :
    (qhrModule lam p₀).IsZero ∧ (qhrModuleTw lam p₀).IsZero :=
  ⟨qhrReducedModule_isZero_of_isIntegrableAt_alpha0 .NS hlam hcasimir hα0 p₀,
   qhrReducedModule_isZero_of_isIntegrableAt_alpha0 .R hlam hcasimir hα0 p₀⟩

/-- **Lemma 8.2 (`\label{lemma:2022-1221a}`, `main.tex:3187–3215`)**: explicit value of
$(\Lambda^{(M)[K(m), m_2](\heartsuit)}_{k_1, k_2} + \rho \mid \alpha_0)$ (`1)`) and exact
integrability criterion $(\Lambda + \rho \mid \alpha_0) \in \mathbb{Z}_{>0} \iff
\heartsuit \in \{\mathrm{I}, \mathrm{III}\} \wedge 2k_1 + k_2 + 1 = M \wedge m_2 = m$ (`2)`). -/
theorem lemma_8_2_alpha0_pairing_and_iff
    (tp : AdmissibleType) {M m m₂ : ℕ} {k₁ k₂ : ℤ}
    (hM : 0 < M) (hm : 0 < m) (hcop : Nat.Coprime M m) (hm₂ : m₂ ≤ m)
    (hrange : tp.paramRange M k₁ k₂) :
    let lam := principalAdmissibleWeight tp M m m₂ k₁ k₂
    bilinearForm (lam + rho) alpha0 =
        (if tp = .I ∨ tp = .III then -(m * (2 * k₁ + k₂ + 1 : ℂ)) / M + m₂ + 1
         else m * (2 * k₁ + k₂ - 1 : ℂ) / M - m₂ - 1) ∧
      (IsIntegrableAt lam alpha0 ↔ (tp = .I ∨ tp = .III) ∧ 2 * k₁ + k₂ + 1 = M ∧ m₂ = m) := by
  dsimp only
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  exact ⟨bilinearForm_principalAdmissibleWeight_add_rho_alpha0 tp hM0 m m₂ k₁ k₂,
    (isIntegrableAt_alpha0_iff _).trans
      (exists_pos_nat_eq_bilinearForm_principalAdmissibleWeight_add_rho_alpha0_iff
        tp hM hm hcop hm₂ hrange)⟩

/-- **Proposition 8.1 (`\label{n4:prop:2022-1231a}`, `main.tex:3307–3325`)**: for
$\heartsuit \in \{\mathrm{I}, \mathrm{III}\}$ and $2k_1 + k_2 = M - 1$,
`1)` both $H(\Lambda^{(M)[K(m), m](\heartsuit)}_{k_1, k_2})$ and
$H^{\mathrm{tw}}(\Lambda^{(M)[K(m), m](\heartsuit)}_{k_1, k_2})$ are zero (`IsZero`), and
`2)` $\ddot{H}^{(\mathrm{tw})}(\Lambda^{(M)[K(m), m-1](\heartsuit)}_{k_1, k_2})$ is
graded-isomorphic to the irreducible module
$H^{(\mathrm{tw})}(\Lambda^{(M)[K(m), m-1](\heartsuit)}_{k_1, k_2})$. -/
theorem prop_8_1_vanishing_and_ddotH_equiv
    (tp : AdmissibleType) (htp : tp = .I ∨ tp = .III) {M m : ℕ} {k₁ k₂ : ℤ}
    (hM : 0 < M) (hm : 0 < m) (hcop : Nat.Coprime M m)
    (hrange : tp.paramRange M k₁ k₂) (hsum : 2 * k₁ + k₂ = (M : ℤ) - 1) :
    (∀ p₀ : ZMod 2,
      (qhrModule (principalAdmissibleWeight tp M m m k₁ k₂) p₀).IsZero ∧
        (qhrModuleTw (principalAdmissibleWeight tp M m m k₁ k₂) p₀).IsZero) ∧
    (∀ σ : SmallN4Sector,
      Nonempty ((ddotH σ tp M m (m - 1) k₁ k₂).Equiv
        (qhrReducedModule σ (principalAdmissibleWeight tp M m ((m - 1 : ℕ) : ℂ) k₁ k₂) 0)) ∧
      (qhrReducedModule σ
        (principalAdmissibleWeight tp M m ((m - 1 : ℕ) : ℂ) k₁ k₂) 0).IsIrreducible ∧
      (ddotH σ tp M m (m - 1) k₁ k₂).IsIrreducible) := by
  have hα0 : IsIntegrableAt (principalAdmissibleWeight tp M m m k₁ k₂) alpha0 :=
    (lemma_8_2_alpha0_pairing_and_iff tp hM hm hcop le_rfl hrange).2.mpr ⟨htp, by omega, rfl⟩
  have hvan : ∀ p₀ : ZMod 2,
      (qhrModule (principalAdmissibleWeight tp M m m k₁ k₂) p₀).IsZero ∧
        (qhrModuleTw (principalAdmissibleWeight tp M m m k₁ k₂) p₀).IsZero := fun p₀ ↦
    lemma_8_1_vanishing (principalAdmissibleWeight_lam0_ne_zero tp hM hm m k₁ k₂)
      (bilinearForm_principalAdmissibleWeight_add_rho_self tp M m m k₁ k₂) hα0 p₀
  refine ⟨hvan, fun σ ↦ ?_⟩
  have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hm_cast : ((m - 1 : ℕ) : ℂ) + 1 = (m : ℂ) := by exact_mod_cast hm_sub
  have hW0 :
      (qhrReducedModule σ
        (principalAdmissibleWeight tp M m (((m - 1 : ℕ) : ℂ) + 1) k₁ k₂) 1).IsZero := by
    rw [hm_cast]
    cases σ
    · exact (hvan 1).1
    · exact (hvan 1).2
  set V := qhrReducedModule σ (principalAdmissibleWeight tp M m ((m - 1 : ℕ) : ℂ) k₁ k₂) 0
  set W := qhrReducedModule σ
    (principalAdmissibleWeight tp M m (((m - 1 : ℕ) : ℂ) + 1) k₁ k₂) 1
  have hWsub : Subsingleton W.Carrier := W.isZero_iff.mp hW0
  let e : (ddotH σ tp M m (m - 1) k₁ k₂).Equiv V :=
    { toFun := Prod.fst
      invFun := fun v ↦ (v, 0)
      left_inv := fun ⟨_, w⟩ ↦ Prod.ext rfl (@Subsingleton.elim W.Carrier hWsub 0 w)
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_mem' := fun {_ _} h ↦ h.1
      map_act' := fun _ _ ↦ rfl }
  have hnot_α0 : ¬ IsIntegrableAt
      (principalAdmissibleWeight tp M m ((m - 1 : ℕ) : ℂ) k₁ k₂) alpha0 := by
    rw [(lemma_8_2_alpha0_pairing_and_iff tp hM hm hcop (Nat.sub_le m 1) hrange).2]
    omega
  obtain ⟨e_irr⟩ := qhrReducedModule_irred_equiv_of_not_isIntegrableAt_alpha0
    σ tp hM hm hcop (Nat.sub_le m 1) hrange hnot_α0 0
  have hV_irr : V.IsIrreducible :=
    (SmallN4Supermodule.isIrreducible_congr e_irr).mpr
      (SmallN4Supermodule.isIrreducible_irred σ _ _ _ 0)
  exact ⟨⟨e⟩, hV_irr, (SmallN4Supermodule.isIrreducible_congr e).mpr hV_irr⟩

/-- **Proposition 8.2 (Repaired, `\label{n4:prop:2023-103a}`, `main.tex:3335–3403`)**: conditional
on `KacWakimotoA11AdmissibleConjecture`, for $\heartsuit \in \{\mathrm{I}, \mathrm{III}\}$ and
$2k_1 + k_2 = M - 1$, untwisted and Ramond-twisted `(±)` character numerators of the irreducible
module $H^{(\mathrm{tw})}(\Lambda^{(M)[K(m), m-1](\heartsuit)}_{k_1, k_2})$ (`1)`, `1)^tw`,
`2)^tw` verbatim; `2)` with the repaired `-` sign and `[M, m, m; 0]` in `2)(i)`). -/
theorem prop_8_2_repaired
    (hKW : KacWakimotoA11AdmissibleConjecture)
    (tp : AdmissibleType) (htp : tp = .I ∨ tp = .III) {M m : ℕ} {k₁ k₂ : ℤ}
    (hM : 0 < M) (hm : 0 < m) (hcop : Nat.Coprime M m)
    (hrange : tp.paramRange M k₁ k₂) (hsum : 2 * k₁ + k₂ = (M : ℤ) - 1)
    {τ z : ℂ} (hz : InSmallN4Strip τ z) (sign : Bool) :
    let ε : ℝ := if sign then 1 / 2 else 0
    let w : ℂ := if tp = .I then z else -z
    (smallN4Denom .NS sign τ z *
        (qhrModule (principalAdmissibleWeight tp M m ((m - 1 : ℕ) : ℂ) k₁ k₂)).char sign τ z =
      (if sign then (-1 : ℂ) ^ m else -1) *
        appellPsi M m m ε (k₁ + 1 / 2) (-(k₁ + k₂ + 1 / 2)) τ w w 0) ∧
    (smallN4Denom .R sign τ z *
        (qhrModuleTw (principalAdmissibleWeight tp M m ((m - 1 : ℕ) : ℂ) k₁ k₂)).char sign τ z =
      (if sign then (-1 : ℂ) ^ m else 1) *
        if tp = .I then appellPsi M m m ε k₁ (-(k₁ + k₂ + 1)) τ (-z) (-z) 0
        else appellPsi M m m ε (k₁ + 1) (-(k₁ + k₂)) τ z z 0) := by
  dsimp only
  have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hm_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hm_sub
  obtain ⟨_, h81⟩ := prop_8_1_vanishing_and_ddotH_equiv tp htp hM hm hcop hrange hsum
  obtain ⟨⟨eNS⟩, _⟩ := h81 .NS
  obtain ⟨⟨eR⟩, _⟩ := h81 .R
  rw [← SmallN4Supermodule.char_congr eNS sign τ z,
    ← SmallN4Supermodule.char_congr eR sign τ z,
    lemma_7_1_repaired hKW tp hM hm hcop (by omega) hrange hz sign,
    lemma_7_2_twisted_ddotH hKW tp hM hm hcop (by omega) hrange hz sign,
    hm_sub, hm_cast]
  rcases htp with rfl | rfl <;> simp

/-! ### Section 9 & Theorem 1.1: Nice Cases and Main Theorem (`main.tex:144–262, 3407–3935`) -/

private lemma nice_expr_notMem_lat {M : ℕ} (hM : 0 < M) {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ)
    (hlo : -(M : ℝ) * τ.im < w.im) (hhi : w.im < (M : ℝ) * τ.im) (hne0 : w.im ≠ 0) :
    w ∉ (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice := by
  have hMτ_im : ((M : ℂ) * τ).im = (M : ℝ) * τ.im := by
    rw [show (M : ℂ) * τ = ((M : ℝ) : ℂ) * τ by push_cast; rfl, Complex.im_ofReal_mul]
  exact notMem_lat_of_im_bounds_nice (im_natCast_mul_pos hM hτ)
    (by rw [hMτ_im]; linarith) (by rw [hMτ_im]; exact hhi) hne0

private lemma neg_z_shift_notMem_lat_of_bounds {M : ℕ} (hM : 0 < M) {τ z : ℂ}
    (hz : InSmallN4Strip τ z) {u : ℝ} (hu0 : 0 ≤ u) (hu_hi : u ≤ ((M : ℝ) - 1) / 2) (s : ℝ) :
    -z + (u : ℂ) * τ + (s : ℂ) ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hz.im_tau_pos⟩).lattice := by
  obtain ⟨hz1, hz2⟩ := (inSmallN4Strip_iff τ z).mp hz
  exact nice_expr_notMem_lat hM hz.im_tau_pos _ (by simp; nlinarith) (by simp; nlinarith)
    (by simp; nlinarith)

private lemma z_shift_sub_notMem_lat_of_neg_bounds {M : ℕ} (hM : 0 < M) {τ z : ℂ}
    (hz : InSmallN4Strip τ z) {u : ℝ} (hlo : -(M : ℝ) + 1 / 2 ≤ u) (hhi : u ≤ -(1 / 2 : ℝ))
    (s : ℝ) :
    z + (u : ℂ) * τ - (s : ℂ) ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hz.im_tau_pos⟩).lattice := by
  obtain ⟨hz1, hz2⟩ := (inSmallN4Strip_iff τ z).mp hz
  exact nice_expr_notMem_lat hM hz.im_tau_pos _ (by simp; nlinarith) (by simp; nlinarith)
    (by simp; nlinarith)

private lemma neg_z_shift_sub_notMem_lat_of_neg_bounds {M : ℕ} (hM : 0 < M) {τ z : ℂ}
    (hz : InSmallN4Strip τ z) {u : ℝ} (hlo : -(M : ℝ) ≤ u) (hhi : u ≤ -1) (s : ℝ) :
    -z + (u : ℂ) * τ - (s : ℂ) ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hz.im_tau_pos⟩).lattice := by
  obtain ⟨hz1, hz2⟩ := (inSmallN4Strip_iff τ z).mp hz
  exact nice_expr_notMem_lat hM hz.im_tau_pos _ (by simp; nlinarith) (by simp; nlinarith)
    (by simp; nlinarith)

/-- **Lemma 9.1 (`\label{lemma:2022-1227a}`, `main.tex:3433–3497`)**: conditional on
`KacWakimotoA11AdmissibleConjecture`, all 8 untwisted (`1)`, `2)`) and Ramond-twisted
(`1)^tw`, `2)^tw`) character numerators in the nice case $m = 1, m_2 = 0$, $2k_1 + k_2 = M - 1$,
holding **100% verbatim** on `InSmallN4Strip τ z`. -/
theorem lemma_9_1_nice_numerators
    (hKW : KacWakimotoA11AdmissibleConjecture)
    (tp : AdmissibleType) (htp : tp = .I ∨ tp = .III) {M : ℕ} {k₁ k₂ : ℤ}
    (hM : 0 < M) (hrange : tp.paramRange M k₁ k₂) (hsum : 2 * k₁ + k₂ = (M : ℤ) - 1)
    {τ z : ℂ} (hz : InSmallN4Strip τ z) (sign : Bool) :
    let ε : ℝ := if sign then 1 / 2 else 0
    let jNS : ℝ := niceJNS tp k₁
    let jR : ℤ := niceJR tp k₁
    (smallN4Denom .NS sign τ z *
        (qhrModule (principalAdmissibleWeight tp M 1 0 k₁ k₂)).char sign τ z =
      (if tp = .I then (if sign then 1 else -1) else (if sign then -1 else 1)) *
        appellPsi M 1 0 ε jNS jNS τ z z 0) ∧
    (smallN4Denom .R sign τ z *
        (qhrModuleTw (principalAdmissibleWeight tp M 1 0 k₁ k₂)).char sign τ z =
      (if tp = .I then -1 else 1) * appellPsi M 1 0 ε jR jR τ z z 0) := by
  dsimp only
  have hτ := hz.im_tau_pos
  have hMτ := im_natCast_mul_pos hM hτ
  have hε : (if sign then (1 / 2 : ℝ) else 0) = 0 ∨ (if sign then (1 / 2 : ℝ) else 0) = 1 / 2 := by
    cases sign <;> simp
  have hp82 := prop_8_2_repaired hKW tp htp hM Nat.one_pos (Nat.coprime_one_right M) hrange hsum
    hz sign
  simp only [Nat.sub_self, CharP.cast_eq_zero, Nat.cast_one, pow_one] at hp82
  have hcor := cor_6_1_nice_params_j tp htp hM hrange hsum
  have hZ : 2 * (k₁ : ℝ) + k₂ = (M : ℝ) - 1 := by exact_mod_cast hsum
  have hk2_eq : -((k₁ : ℝ) + k₂ + 1 / 2) = ((k₁ : ℝ) + 1 / 2) + (-1 : ℤ) * (M : ℝ) := by
    push_cast; linarith
  have hk2_R1 : -((k₁ : ℝ) + k₂ + 1) = (k₁ : ℝ) + (-1 : ℤ) * (M : ℝ) := by
    push_cast; linarith
  have hk2_R3 : -((k₁ : ℝ) + k₂) = ((k₁ : ℝ) + 1) + (-1 : ℤ) * (M : ℝ) := by
    push_cast; linarith
  have hphase_shift : cexp (2 * π * I * (((0 : ℤ) : ℂ) - (-1 : ℤ)) *
      (((if sign then (1 / 2 : ℝ) else 0) : ℝ) : ℂ)) = if sign then -1 else 1 := by
    cases sign
    · simp
    · simp only [↓reduceIte, Int.cast_zero, Int.cast_neg, Int.cast_one, sub_neg_eq_add, zero_add]
      rw [show 2 * π * I * (1 : ℂ) * (((1 / 2 : ℝ) : ℝ) : ℂ) = π * I by push_cast; ring,
        Complex.exp_pi_mul_I]
  have hpsi10 : ∀ (j k : ℝ) (w : ℂ),
      w + (j : ℂ) * τ + Complex.ofReal (if sign then 1 / 2 else 0) ∉
        (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, hMτ⟩).lattice →
      w + (k : ℂ) * τ - Complex.ofReal (if sign then 1 / 2 else 0) ∉
        (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, hMτ⟩).lattice →
      appellPsi M 1 1 (if sign then 1 / 2 else 0) j k τ w w 0 =
        appellPsi M 1 0 (if sign then 1 / 2 else 0) j k τ w w 0 :=
    fun j k w h1 h2 ↦ by
      simpa only [Int.cast_one] using
        appellPsi_one_int_eq_zero hM 1 (if sign then 1 / 2 else 0) j k hτ w w 0 h1 h2
  have hshift_neg1 : ∀ (u : ℝ) (w : ℂ),
      w + (u : ℂ) * τ + Complex.ofReal (if sign then 1 / 2 else 0) ∉
        (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, hMτ⟩).lattice →
      w + (u : ℂ) * τ - Complex.ofReal (if sign then 1 / 2 else 0) ∉
        (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, hMτ⟩).lattice →
      appellPsi M 1 0 (if sign then 1 / 2 else 0) u (u + (-1 : ℤ) * (M : ℝ)) τ w w 0 =
        (if sign then -1 else 1) *
          appellPsi M 1 0 (if sign then 1 / 2 else 0) u u τ w w 0 :=
    fun u w h1 h2 ↦ by
      have h := lemma_2_2_1_lattice_shift hM (if sign then 1 / 2 else 0) u u 0 (-1) hτ w w h1 h2
      rw [hphase_shift] at h
      simpa only [Int.cast_zero, zero_mul, add_zero] using h
  rcases htp with rfl | rfl
  · -- Case tp = .I
    obtain ⟨⟨_, ⟨hjNS_lo, hjNS_hi⟩, _, _⟩, ⟨⟨hjR_lo, hjR_hi⟩, _, _⟩⟩ := hcor
    simp only [↓reduceIte, niceJNS_def, niceJR_def] at hp82 hjNS_lo hjNS_hi hjR_lo hjR_hi ⊢
    set ε : ℝ := if sign then 1 / 2 else 0
    have hk1_nn : (0 : ℝ) ≤ k₁ := by linarith
    have hk1_hi : (k₁ : ℝ) ≤ ((M : ℝ) - 1) / 2 := by push_cast at hjR_lo; linarith
    have hz_ns1 := shift_notMem_lat_of_bounds hM hz
      (by linarith) hjNS_hi (Or.inr (Or.inl hjNS_lo)) ε
    have hz_ns2 := shift_notMem_lat_of_bounds hM hz
      (by linarith) hjNS_hi (Or.inr (Or.inl hjNS_lo)) (-ε)
    rw [Complex.ofReal_neg, ← sub_eq_add_neg] at hz_ns2
    have hz_ns2_raw := z_shift_sub_notMem_lat_of_neg_bounds hM hz
      (u := -((k₁ : ℝ) + k₂ + 1 / 2)) (by linarith) (by linarith) ε
    have hz_r1 := neg_z_shift_notMem_lat_of_bounds hM hz hk1_nn hk1_hi ε
    have hz_r2 := neg_z_shift_notMem_lat_of_bounds hM hz hk1_nn hk1_hi (-ε)
    rw [Complex.ofReal_neg, ← sub_eq_add_neg] at hz_r2
    have hz_r2_raw := neg_z_shift_sub_notMem_lat_of_neg_bounds hM hz
      (u := -((k₁ : ℝ) + k₂ + 1)) (by linarith) (by linarith) ε
    constructor
    · rw [hp82.1, hpsi10 _ _ z hz_ns1 hz_ns2_raw, hk2_eq,
        hshift_neg1 ((k₁ : ℝ) + 1 / 2) z hz_ns1 hz_ns2, ← mul_assoc]
      cases sign <;> simp
    · rw [hp82.2, hpsi10 _ _ (-z) hz_r1 hz_r2_raw, hk2_R1,
        hshift_neg1 k₁ (-z) hz_r1 hz_r2,
        lemma_2_2_4_neg_pair hM ε k₁ k₁ hε hτ z z hz_r1 hz_r2, ← mul_assoc]
      push_cast
      cases sign <;> simp
  · -- Case tp = .III
    obtain ⟨⟨_, ⟨hjNS_lo, hjNS_hi⟩, _, _⟩, ⟨⟨hjR_lo, hjR_hi⟩, _, _⟩⟩ := hcor
    simp only [show AdmissibleType.III ≠ .I by decide, ↓reduceIte, niceJNS_def, niceJR_def]
      at hp82 hjNS_lo hjNS_hi hjR_lo hjR_hi ⊢
    set ε : ℝ := if sign then 1 / 2 else 0
    have hk1_hi : (k₁ : ℝ) + 1 ≤ (M : ℝ) / 2 := by push_cast at hjR_hi; linarith
    have hz_ns1 := neg_z_shift_notMem_lat_of_bounds hM hz (u := (k₁ : ℝ) + 1 / 2)
      (by linarith) (by linarith) ε
    have hz_ns2 := neg_z_shift_notMem_lat_of_bounds hM hz (u := (k₁ : ℝ) + 1 / 2)
      (by linarith) (by linarith) (-ε)
    rw [Complex.ofReal_neg, ← sub_eq_add_neg] at hz_ns2
    have hz_ns2_raw := neg_z_shift_sub_notMem_lat_of_neg_bounds hM hz
      (u := -((k₁ : ℝ) + k₂ + 1 / 2)) (by linarith) (by linarith) ε
    have hz_r1 := shift_notMem_lat_of_bounds hM hz
      (j := (k₁ : ℝ) + 1) (by linarith) hk1_hi (Or.inr (Or.inl (by linarith))) ε
    have hz_r2 := shift_notMem_lat_of_bounds hM hz
      (j := (k₁ : ℝ) + 1) (by linarith) hk1_hi (Or.inr (Or.inl (by linarith))) (-ε)
    rw [Complex.ofReal_neg, ← sub_eq_add_neg] at hz_r2
    have hz_r2_raw := z_shift_sub_notMem_lat_of_neg_bounds hM hz
      (u := -((k₁ : ℝ) + k₂)) (by linarith) (by linarith) ε
    constructor
    · rw [hp82.1, hpsi10 _ _ (-z) hz_ns1 hz_ns2_raw, hk2_eq,
        hshift_neg1 ((k₁ : ℝ) + 1 / 2) (-z) hz_ns1 hz_ns2,
        lemma_2_2_4_neg_pair hM ε ((k₁ : ℝ) + 1 / 2) ((k₁ : ℝ) + 1 / 2) hε hτ z z
          hz_ns1 hz_ns2, ← mul_assoc]
      cases sign <;> simp
    · rw [hp82.2, hpsi10 _ _ z hz_r1 hz_r2_raw, hk2_R3,
        hshift_neg1 ((k₁ : ℝ) + 1) z hz_r1 hz_r2, ← mul_assoc]
      push_cast
      cases sign <;> simp

/-- Wakimoto's explicit triple-theta quotient template (`main.tex:184–254, 3539–3598`). -/
@[expose] def wakimotoThetaRatio
    (σ : SmallN4Sector) (sign : Bool) (M : ℕ) (j : ℝ) (τ z : ℂ) : ℂ :=
  cexp (2 * π * I * (j : ℂ) ^ 2 * τ / M) * cexp (4 * π * I * j * z / M) *
    (if sign then
      (jacobiTheta00 (M * τ) (z + j * τ) * jacobiTheta01 (M * τ) (z + j * τ) *
        jacobiTheta11 (M * τ) (z + j * τ)) / jacobiTheta10 (M * τ) (z + j * τ)
     else
      (jacobiTheta00 (M * τ) (z + j * τ) * jacobiTheta01 (M * τ) (z + j * τ) *
        jacobiTheta10 (M * τ) (z + j * τ)) / jacobiTheta11 (M * τ) (z + j * τ)) *
    match σ, sign with
    | .NS, true => jacobiTheta00 τ z / (jacobiTheta01 τ z * jacobiTheta10 τ z * jacobiTheta11 τ z)
    | .NS, false => jacobiTheta01 τ z / (jacobiTheta00 τ z * jacobiTheta10 τ z * jacobiTheta11 τ z)
    | .R, true => jacobiTheta10 τ z / (jacobiTheta00 τ z * jacobiTheta01 τ z * jacobiTheta11 τ z)
    | .R, false => jacobiTheta11 τ z / (jacobiTheta00 τ z * jacobiTheta01 τ z * jacobiTheta10 τ z)

/-- **Lemma 9.2 (Repaired, `\label{n4:lemma:2022-1219a}`, `main.tex:3528–3601`)**: for $M > 0$,
$(\tau, z) \in \mathcal{S}_{N=4}$, and $z + j\tau + \varepsilon \notin \mathbb{Z}(M\tau) +
\mathbb{Z}$, dividing $\Psi^{[M, 1; 0; \varepsilon]}_{j, j}(\tau, z, z, 0)$ by
$\overset{N=4}{R}{}^{(\varepsilon)}_{\varepsilon'}(\tau, z)$ yields `-wakimotoThetaRatio` in all
four cases (`1)(i)`, `1)(ii)`, `2)(i)` with the repaired `-` sign, and `2)(ii)`; see
`not_lemma_9_2_2_i_verbatim` in `Counterexamples.lean`). -/
theorem lemma_9_2_repaired
    (σ : SmallN4Sector) (sign : Bool) {M : ℕ} (hM : 0 < M) (j : ℝ)
    {τ z : ℂ} (hz : InSmallN4Strip τ z)
    (hz_lat : z + (j : ℂ) * τ + Complex.ofReal (if sign then 1 / 2 else 0) ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hz.im_tau_pos⟩).lattice) :
    appellPsi M 1 0 (if sign then 1 / 2 else 0) j j τ z z 0 / smallN4Denom σ sign τ z =
      -wakimotoThetaRatio σ sign M j τ z := by
  have hτ := hz.im_tau_pos
  have hMτ := im_natCast_mul_pos hM hτ
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  obtain ⟨h00, h01, h10, h11⟩ := jacobiTheta_ne_zero_of_inSmallN4Strip hz
  obtain ⟨e1, e2, e3, e4⟩ := smallN4Denom_eq_theta_quot hτ z
  set ε : ℝ := if sign then 1 / 2 else 0
  have hz_lat2 : z + (j : ℂ) * τ - (ε : ℂ) ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, hMτ⟩).lattice := by
    cases sign
    · simpa [ε] using hz_lat
    · intro hmem
      obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hmem
      refine hz_lat (PeriodPair.mem_lattice.mpr ⟨a, b + 1, ?_⟩)
      simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one, ε,
        ↓reduceIte] at hab ⊢
      push_cast at hab ⊢
      linear_combination hab
  have hpsi := appellPsi_one_int_eq hM 0 ε j j hτ z z 0 hz_lat hz_lat2
  rw [Int.cast_zero, show z + z + ((j : ℂ) + j) * τ = 2 * (z + j * τ) by ring,
    eta_cube_mul_jacobiTheta11_two_mul hMτ (z + j * τ)] at hpsi
  have hexp : cexp (2 * π * I * ((j : ℂ) * j * τ + j * z + j * z - 0) / M) =
      cexp (2 * π * I * (j : ℂ) ^ 2 * τ / M) * cexp (4 * π * I * j * z / M) := by
    rw [← Complex.exp_add]; congr 1; field_simp [hM0]; ring
  rw [hpsi, hexp]
  cases sign
  · simp only [ε, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_zero, add_zero, sub_zero,
      wakimotoThetaRatio]
    have hw11 : jacobiTheta11 (M * τ) (z + j * τ) ≠ 0 :=
      jacobiTheta11_ne_zero hMτ (by simpa [ε] using hz_lat)
    cases σ
    · rw [e2 h01]; field_simp [hw11, h00, h01, h10, h11, I_ne_zero]
    · rw [e4 h11]; field_simp [hw11, h00, h01, h10, h11, I_ne_zero]
  · simp only [ε, ↓reduceIte, wakimotoThetaRatio]
    rw [show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; ring,
      jacobiTheta11_add_half, jacobiTheta11_sub_half]
    have hw10 : jacobiTheta10 (M * τ) (z + j * τ) ≠ 0 := by
      have hne := jacobiTheta11_ne_zero hMτ hz_lat
      simp only [ε, ↓reduceIte] at hne
      rw [show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; ring, jacobiTheta11_add_half] at hne
      exact neg_ne_zero.mp hne
    cases σ
    · rw [e1 h00]; field_simp [hw10, h00, h01, h10, h11, I_ne_zero]
    · rw [e3 h10]; field_simp [hw10, h00, h01, h10, h11, I_ne_zero]

/-- **Theorem 9.1 (`\label{thm:2022-1217a}`, `main.tex:3663–3736`)**: conditional on
`KacWakimotoA11AdmissibleConjecture`, explicit Mumford-theta character and supercharacter formulas
for the nice Neveu--Schwarz modules $H(\Lambda^{(M)[K(1), 0](\heartsuit)}_{k_1, k_2})$
($\heartsuit \in \{\mathrm{I}, \mathrm{III}\}$, $2k_1 + k_2 = M - 1$), holding **100% verbatim** on
`InSmallN4Strip τ z`. -/
theorem theorem_9_1_nice_NS_characters
    (hKW : KacWakimotoA11AdmissibleConjecture)
    (tp : AdmissibleType) (htp : tp = .I ∨ tp = .III) {M : ℕ} {k₁ k₂ : ℤ}
    (hM : 0 < M) (hrange : tp.paramRange M k₁ k₂) (hsum : 2 * k₁ + k₂ = (M : ℤ) - 1)
    {τ z : ℂ} (hz : InSmallN4Strip τ z) (sign : Bool) :
    let j : ℝ := niceJNS tp k₁
    (qhrModule (principalAdmissibleWeight tp M 1 0 k₁ k₂)).char sign τ z =
      (if tp = .I then (if sign then -1 else 1) else (if sign then 1 else -1)) *
        wakimotoThetaRatio .NS sign M j τ z := by
  dsimp only
  have hden := smallN4Denom_ne_zero_of_inSmallN4Strip .NS sign hz
  have hl91 := (lemma_9_1_nice_numerators hKW tp htp hM hrange hsum hz sign).1
  have hcor := (cor_6_1_nice_params_j tp htp hM hrange hsum).1.2.1
  have hlat : z + (niceJNS tp k₁ : ℂ) * τ + Complex.ofReal (if sign then 1 / 2 else 0) ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hz.im_tau_pos⟩).lattice := by
    have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
    rcases htp with rfl | rfl
    · simp only [↓reduceIte] at hcor
      exact shift_notMem_lat_of_bounds hM hz (by linarith) hcor.2 (Or.inr (Or.inl hcor.1)) _
    · simp only [show AdmissibleType.III ≠ .I by decide, ↓reduceIte] at hcor
      exact shift_notMem_lat_of_bounds hM hz hcor.1 (by linarith) (Or.inr (Or.inr hcor.2)) _
  have hdiv : (qhrModule (principalAdmissibleWeight tp M 1 0 k₁ k₂)).char sign τ z =
      ((if tp = .I then (if sign then (1 : ℂ) else -1) else (if sign then -1 else 1)) *
        appellPsi M 1 0 (if sign then 1 / 2 else 0) (niceJNS tp k₁) (niceJNS tp k₁) τ z z 0) /
      smallN4Denom .NS sign τ z := by
    rw [← hl91, mul_div_cancel_left₀ _ hden]
  rw [hdiv, mul_div_assoc, lemma_9_2_repaired .NS sign hM (niceJNS tp k₁) hz hlat]
  rcases htp with rfl | rfl <;> cases sign <;> simp

/-- **Theorem 9.2 (`\label{thm:2022-1217b}`, `main.tex:3799–3872`)**: conditional on
`KacWakimotoA11AdmissibleConjecture`, explicit Mumford-theta twisted character and supercharacter
formulas for the nice Ramond modules
$H^{\mathrm{tw}}(\Lambda^{(M)[K(1), 0](\heartsuit)}_{k_1, k_2})$ ($\heartsuit \in \{\mathrm{I},
\mathrm{III}\}$, $2k_1 + k_2 = M - 1$), holding **100% verbatim** on `InSmallN4Strip τ z`. -/
theorem theorem_9_2_nice_R_characters
    (hKW : KacWakimotoA11AdmissibleConjecture)
    (tp : AdmissibleType) (htp : tp = .I ∨ tp = .III) {M : ℕ} {k₁ k₂ : ℤ}
    (hM : 0 < M) (hrange : tp.paramRange M k₁ k₂) (hsum : 2 * k₁ + k₂ = (M : ℤ) - 1)
    {τ z : ℂ} (hz : InSmallN4Strip τ z) (sign : Bool) :
    let j : ℤ := niceJR tp k₁
    (qhrModuleTw (principalAdmissibleWeight tp M 1 0 k₁ k₂)).char sign τ z =
      (if tp = .I then 1 else -1) * wakimotoThetaRatio .R sign M j τ z := by
  dsimp only
  have hden := smallN4Denom_ne_zero_of_inSmallN4Strip .R sign hz
  have hl91 := (lemma_9_1_nice_numerators hKW tp htp hM hrange hsum hz sign).2
  have hcor := (cor_6_1_nice_params_j tp htp hM hrange hsum).2.1
  have hlat : z + ((niceJR tp k₁ : ℝ) : ℂ) * τ + Complex.ofReal (if sign then 1 / 2 else 0) ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hz.im_tau_pos⟩).lattice := by
    have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
    rcases htp with rfl | rfl
    · simp only [↓reduceIte] at hcor
      have hj0 : ((niceJR .I k₁ : ℤ) : ℝ) = 0 ∨
          1 / 2 ≤ ((niceJR .I k₁ : ℤ) : ℝ) ∨ ((niceJR .I k₁ : ℤ) : ℝ) ≤ -(1 / 2 : ℝ) := by
        rcases eq_or_ne (niceJR .I k₁) 0 with h0 | hne
        · exact Or.inl (by exact_mod_cast h0)
        · refine Or.inr (Or.inr ?_)
          have hle1 : niceJR .I k₁ ≤ -1 := by
            have : (niceJR .I k₁ : ℝ) ≤ 0 := hcor.2
            have hZ : niceJR .I k₁ ≤ 0 := by exact_mod_cast this
            omega
          have hR : ((niceJR .I k₁ : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hle1
          linarith
      exact shift_notMem_lat_of_bounds hM hz hcor.1 (by linarith) hj0 _
    · simp only [show AdmissibleType.III ≠ .I by decide, ↓reduceIte] at hcor
      exact shift_notMem_lat_of_bounds hM hz (by linarith) hcor.2
        (Or.inr (Or.inl (by linarith))) _
  have hdiv : (qhrModuleTw (principalAdmissibleWeight tp M 1 0 k₁ k₂)).char sign τ z =
      ((if tp = .I then (-1 : ℂ) else 1) *
        appellPsi M 1 0 (if sign then 1 / 2 else 0) (niceJR tp k₁) (niceJR tp k₁) τ z z 0) /
      smallN4Denom .R sign τ z := by
    rw [← hl91, mul_div_cancel_left₀ _ hden]
  rw [hdiv, mul_div_assoc, lemma_9_2_repaired .R sign hM (niceJR tp k₁) hz hlat]
  rcases htp with rfl | rfl <;> simp

/-- Neveu--Schwarz index set $I^{[M]} := \{j \in \frac{1}{2}\mathbb{Z}_{\mathrm{odd}} \mid
-\frac{M-1}{2} \le j \le \frac{M}{2}\}$ (`Eq. 1.1a`, `main.tex:148–150`). -/
@[expose] def indexIM (M : ℕ) : Set ℝ :=
  {j : ℝ | (∃ n : ℤ, Odd n ∧ j = (n : ℝ) / 2) ∧ -(((M : ℝ) - 1) / 2) ≤ j ∧ j ≤ (M : ℝ) / 2}

theorem indexIM_def (M : ℕ) :
    indexIM M =
      {j : ℝ |
        (∃ n : ℤ, Odd n ∧ j = (n : ℝ) / 2) ∧ -(((M : ℝ) - 1) / 2) ≤ j ∧ j ≤ (M : ℝ) / 2} := rfl

/-- Ramond index set $I^{[M], R} := \{j \in \mathbb{Z} \mid -\frac{M-1}{2} \le j \le \frac{M}{2}\}$
(`Eq. 1.1b`, `main.tex:152–155`). -/
@[expose] def indexIMR (M : ℕ) : Set ℤ :=
  {j : ℤ | -(((M : ℝ) - 1) / 2) ≤ (j : ℝ) ∧ (j : ℝ) ≤ (M : ℝ) / 2}

theorem indexIMR_def (M : ℕ) :
    indexIMR M = {j : ℤ | -(((M : ℝ) - 1) / 2) ≤ (j : ℝ) ∧ (j : ℝ) ≤ (M : ℝ) / 2} := rfl

/-- Wakimoto's asymmetric sign function $\mathrm{sgn}(j) := 1$ if $j > 0$, $-1$ if $j \le 0$
(`main.tex:257–261`). -/
@[expose] def wakimotoSgn (j : ℝ) : ℂ :=
  if 0 < j then 1 else -1

theorem wakimotoSgn_def (j : ℝ) : wakimotoSgn j = if 0 < j then 1 else -1 := rfl

/-- Central charge $c^{[M]} := \frac{6(1 - M)}{M}$ (`Eq. 1.2–1.3`, `main.tex:168, 215`). -/
@[expose] def centralChargeM (M : ℕ) : ℂ :=
  6 * (1 - (M : ℂ)) / M

theorem centralChargeM_def (M : ℕ) : centralChargeM M = 6 * (1 - (M : ℂ)) / M := rfl

/-- Neveu--Schwarz conformal weight $h^{[M, j]} := \frac{j^2}{M} + \frac{1}{4M} - \frac{1}{2}$
(`Eq. 1.2`, `main.tex:171`). -/
@[expose] def weightHNS (M : ℕ) (j : ℝ) : ℂ :=
  (j : ℂ) ^ 2 / M + 1 / (4 * (M : ℂ)) - 1 / 2

theorem weightHNS_def (M : ℕ) (j : ℝ) :
    weightHNS M j = (j : ℂ) ^ 2 / M + 1 / (4 * (M : ℂ)) - 1 / 2 := rfl

/-- Neveu--Schwarz $J_0$-charge $s^{[M, j]} := \frac{2j}{M} - 1$ (`Eq. 1.2`, `main.tex:173`). -/
@[expose] def chargeSNS (M : ℕ) (j : ℝ) : ℂ :=
  2 * (j : ℂ) / M - 1

theorem chargeSNS_def (M : ℕ) (j : ℝ) : chargeSNS M j = 2 * (j : ℂ) / M - 1 := rfl

/-- Ramond conformal weight $h^{[M, j]R} := \frac{j^2}{M} + \frac{1}{4M} - \frac{1}{4}$
(`Eq. 1.3`, `main.tex:218`). -/
@[expose] def weightHR (M : ℕ) (j : ℤ) : ℂ :=
  (j : ℂ) ^ 2 / M + 1 / (4 * (M : ℂ)) - 1 / 4

theorem weightHR_def (M : ℕ) (j : ℤ) :
    weightHR M j = (j : ℂ) ^ 2 / M + 1 / (4 * (M : ℂ)) - 1 / 4 := rfl

/-- Ramond $J_0$-charge $s^{[M, j]R} := \frac{2j}{M}$ (`Eq. 1.3`, `main.tex:220`). -/
@[expose] def chargeSR (M : ℕ) (j : ℤ) : ℂ :=
  2 * (j : ℂ) / M

theorem chargeSR_def (M : ℕ) (j : ℤ) : chargeSR M j = 2 * (j : ℂ) / M := rfl

/-- Irreducible highest-weight Neveu--Schwarz $N=4$ module
$V^{[M, j]} := L^{\mathrm{NS}}(c^{[M]}, h^{[M, j]}, s^{[M, j]}; \bar{0})$ (`main.tex:165–175`). -/
@[expose] def moduleVNS (M : ℕ) (j : ℝ) : SmallN4Supermodule .NS :=
  .irred .NS (centralChargeM M) (weightHNS M j) (chargeSNS M j) 0

theorem moduleVNS_def (M : ℕ) (j : ℝ) :
    moduleVNS M j = .irred .NS (centralChargeM M) (weightHNS M j) (chargeSNS M j) 0 := rfl

/-- Irreducible highest-weight Ramond $N=4$ module
$V^{[M, j]R} := L^{\mathrm{R}}(c^{[M]}, h^{[M, j]R}, s^{[M, j]R}; \bar{0})$ (`main.tex:212–222`).
-/
@[expose] def moduleVR (M : ℕ) (j : ℤ) : SmallN4Supermodule .R :=
  .irred .R (centralChargeM M) (weightHR M j) (chargeSR M j) 0

theorem moduleVR_def (M : ℕ) (j : ℤ) :
    moduleVR M j = .irred .R (centralChargeM M) (weightHR M j) (chargeSR M j) 0 := rfl

/-- QHR realization of $V^{[M, j]}$ for every $j \in I^{[M]}$: exhibits $(tp, k_1, k_2)$ with
$2k_1 + k_2 = M - 1$ such that $H(\Lambda^{(M)[K(1), 0](tp)}_{k_1, k_2}) \cong V^{[M, j]}$. -/
theorem moduleVNS_qhr_realization {M : ℕ} (hM : 0 < M) {j : ℝ} (hj : j ∈ indexIM M) :
    ∃ (tp : AdmissibleType) (k₁ k₂ : ℤ),
      (tp = .I ∨ tp = .III) ∧ tp.paramRange M k₁ k₂ ∧ 2 * k₁ + k₂ = (M : ℤ) - 1 ∧
      j = niceJNS tp k₁ ∧
      Nonempty ((qhrModule (principalAdmissibleWeight tp M 1 0 k₁ k₂)).Equiv (moduleVNS M j)) := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  obtain ⟨⟨n, ⟨k, rfl⟩, rfl⟩, hlo, hhi⟩ := hj
  rcases le_or_gt 0 k with hk0 | hk_neg
  · let k₂ : ℤ := (M : ℤ) - 1 - 2 * k
    have h2k : 2 * k ≤ (M : ℤ) - 1 := by
      have hR : 2 * (k : ℝ) + 1 ≤ M := by push_cast at hhi; linarith
      have hZ : 2 * k + 1 ≤ (M : ℤ) := by exact_mod_cast hR
      omega
    have hrange : AdmissibleType.I.paramRange M k k₂ := ⟨hk0, by omega, by omega⟩
    have hsum : 2 * k + k₂ = (M : ℤ) - 1 := by omega
    have hj_eq : ((2 * k + 1 : ℤ) : ℝ) / 2 = niceJNS .I k := by simp [niceJNS_def]; ring
    have hnot : ¬ IsIntegrableAt (principalAdmissibleWeight .I M (1 : ℕ) (0 : ℕ) k k₂) alpha0 := by
      rw [(lemma_8_2_alpha0_pairing_and_iff .I hM Nat.one_pos (Nat.coprime_one_right M)
        (Nat.zero_le 1) hrange).2]
      omega
    obtain ⟨e⟩ := qhrReducedModule_irred_equiv_of_not_isIntegrableAt_alpha0
      .NS .I hM Nat.one_pos (Nat.coprime_one_right M) (Nat.zero_le 1) hrange hnot 0
    have hcor := (cor_6_1_nice_params_j .I (Or.inl rfl) hM hrange hsum).1
    have hc : centralCharge (principalAdmissibleWeight .I M 1 0 k k₂) = centralChargeM M := by
      rw [centralCharge_principalAdmissibleWeight .I hM0, centralChargeM]
      field_simp [hM0]
    simp only [Nat.cast_one, Nat.cast_zero, ↓reduceIte] at e
    rw [hc, hcor.2.2.1, hcor.2.2.2, ← hj_eq] at e
    exact ⟨.I, k, k₂, Or.inl rfl, hrange, hsum, hj_eq, ⟨e⟩⟩
  · let k₁ : ℤ := -k - 1
    let k₂ : ℤ := (M : ℤ) - 1 - 2 * k₁
    have hk₁_nn : 0 ≤ k₁ := by omega
    have h2k₁ : 2 * k₁ ≤ (M : ℤ) - 2 := by
      have hR : -((M : ℝ) - 1) ≤ 2 * (k : ℝ) + 1 := by push_cast at hlo; linarith
      have hZ : -((M : ℤ) - 1) ≤ 2 * k + 1 := by exact_mod_cast hR
      omega
    have hrange : AdmissibleType.III.paramRange M k₁ k₂ := ⟨hk₁_nn, by omega, by omega⟩
    have hsum : 2 * k₁ + k₂ = (M : ℤ) - 1 := by omega
    have hj_eq : ((2 * k + 1 : ℤ) : ℝ) / 2 = niceJNS .III k₁ := by
      simp [niceJNS_def, k₁]; ring
    have hnot :
        ¬ IsIntegrableAt (principalAdmissibleWeight .III M (1 : ℕ) (0 : ℕ) k₁ k₂) alpha0 := by
      rw [(lemma_8_2_alpha0_pairing_and_iff .III hM Nat.one_pos (Nat.coprime_one_right M)
        (Nat.zero_le 1) hrange).2]
      omega
    obtain ⟨e⟩ := qhrReducedModule_irred_equiv_of_not_isIntegrableAt_alpha0
      .NS .III hM Nat.one_pos (Nat.coprime_one_right M) (Nat.zero_le 1) hrange hnot 0
    have hcor := (cor_6_1_nice_params_j .III (Or.inr rfl) hM hrange hsum).1
    have hc : centralCharge (principalAdmissibleWeight .III M 1 0 k₁ k₂) = centralChargeM M := by
      rw [centralCharge_principalAdmissibleWeight .III hM0, centralChargeM]
      field_simp [hM0]
    simp only [Nat.cast_one, Nat.cast_zero, ↓reduceIte] at e
    rw [hc, hcor.2.2.1, hcor.2.2.2, ← hj_eq] at e
    exact ⟨.III, k₁, k₂, Or.inr rfl, hrange, hsum, hj_eq, ⟨e⟩⟩

/-- QHR realization of $V^{[M, j]R}$ for every $j \in I^{[M], R}$: exhibits $(tp, k_1, k_2)$ with
$2k_1 + k_2 = M - 1$ such that $H^{\mathrm{tw}}(\Lambda^{(M)[K(1), 0](tp)}_{k_1, k_2}) \cong
V^{[M, j]R}$. -/
theorem moduleVR_qhr_realization {M : ℕ} (hM : 0 < M) {j : ℤ} (hj : j ∈ indexIMR M) :
    ∃ (tp : AdmissibleType) (k₁ k₂ : ℤ),
      (tp = .I ∨ tp = .III) ∧ tp.paramRange M k₁ k₂ ∧ 2 * k₁ + k₂ = (M : ℤ) - 1 ∧
      j = niceJR tp k₁ ∧
      Nonempty
        ((qhrModuleTw (principalAdmissibleWeight tp M 1 0 k₁ k₂)).Equiv (moduleVR M j)) := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  obtain ⟨hlo, hhi⟩ := hj
  rcases le_or_gt j 0 with hj0 | hj_pos
  · let k₁ : ℤ := -j
    let k₂ : ℤ := (M : ℤ) - 1 - 2 * k₁
    have h2k₁ : 2 * k₁ ≤ (M : ℤ) - 1 := by
      have hR : 2 * (k₁ : ℝ) ≤ (M : ℝ) - 1 := by dsimp [k₁]; push_cast; linarith
      exact_mod_cast hR
    have hrange : AdmissibleType.I.paramRange M k₁ k₂ := ⟨by omega, by omega, by omega⟩
    have hsum : 2 * k₁ + k₂ = (M : ℤ) - 1 := by omega
    have hj_eq : j = niceJR .I k₁ := by simp [niceJR_def, k₁]
    have hnot :
        ¬ IsIntegrableAt (principalAdmissibleWeight .I M (1 : ℕ) (0 : ℕ) k₁ k₂) alpha0 := by
      rw [(lemma_8_2_alpha0_pairing_and_iff .I hM Nat.one_pos (Nat.coprime_one_right M)
        (Nat.zero_le 1) hrange).2]
      omega
    obtain ⟨e⟩ := qhrReducedModule_irred_equiv_of_not_isIntegrableAt_alpha0
      .R .I hM Nat.one_pos (Nat.coprime_one_right M) (Nat.zero_le 1) hrange hnot 0
    have hcor := (cor_6_1_nice_params_j .I (Or.inl rfl) hM hrange hsum).2
    have hc : centralCharge (principalAdmissibleWeight .I M 1 0 k₁ k₂) = centralChargeM M := by
      rw [centralCharge_principalAdmissibleWeight .I hM0, centralChargeM]
      field_simp [hM0]
    simp only [Nat.cast_one, Nat.cast_zero, show SmallN4Sector.R ≠ .NS by decide, ↓reduceIte] at e
    rw [hc, hcor.2.1, hcor.2.2, ← hj_eq] at e
    exact ⟨.I, k₁, k₂, Or.inl rfl, hrange, hsum, hj_eq, ⟨e⟩⟩
  · let k₁ : ℤ := j - 1
    let k₂ : ℤ := (M : ℤ) - 1 - 2 * k₁
    have h2j : 2 * j ≤ (M : ℤ) := by
      have hR : 2 * (j : ℝ) ≤ M := by linarith
      exact_mod_cast hR
    have hrange : AdmissibleType.III.paramRange M k₁ k₂ := ⟨by omega, by omega, by omega⟩
    have hsum : 2 * k₁ + k₂ = (M : ℤ) - 1 := by omega
    have hj_eq : j = niceJR .III k₁ := by simp [niceJR_def, k₁]
    have hnot :
        ¬ IsIntegrableAt (principalAdmissibleWeight .III M (1 : ℕ) (0 : ℕ) k₁ k₂) alpha0 := by
      rw [(lemma_8_2_alpha0_pairing_and_iff .III hM Nat.one_pos (Nat.coprime_one_right M)
        (Nat.zero_le 1) hrange).2]
      omega
    obtain ⟨e⟩ := qhrReducedModule_irred_equiv_of_not_isIntegrableAt_alpha0
      .R .III hM Nat.one_pos (Nat.coprime_one_right M) (Nat.zero_le 1) hrange hnot 0
    have hcor := (cor_6_1_nice_params_j .III (Or.inr rfl) hM hrange hsum).2
    have hc : centralCharge (principalAdmissibleWeight .III M 1 0 k₁ k₂) = centralChargeM M := by
      rw [centralCharge_principalAdmissibleWeight .III hM0, centralChargeM]
      field_simp [hM0]
    simp only [Nat.cast_one, Nat.cast_zero, show SmallN4Sector.R ≠ .NS by decide, ↓reduceIte] at e
    rw [hc, hcor.2.1, hcor.2.2, ← hj_eq] at e
    exact ⟨.III, k₁, k₂, Or.inr rfl, hrange, hsum, hj_eq, ⟨e⟩⟩

/-- **Theorem 1.1 1) (`\label{n4:thm:2022-1203a}`, `main.tex:164–210`)**: conditional on
`KacWakimotoA11AdmissibleConjecture`, for every positive integer $M > 0$, every $j \in I^{[M]}$,
and every $(\tau, z) \in \mathcal{S}_{N=4}$, the character and supercharacter of the irreducible
highest-weight Neveu--Schwarz $N=4$ module $V^{[M, j]}$ equal Wakimoto's Mumford-theta formulas
verbatim. -/
theorem theorem_1_1_1_NS
    (hKW : KacWakimotoA11AdmissibleConjecture)
    {M : ℕ} (hM : 0 < M) {j : ℝ} (hj : j ∈ indexIM M)
    {τ z : ℂ} (hz : InSmallN4Strip τ z) :
    (moduleVNS M j).char true τ z =
        -wakimotoSgn j * cexp (2 * π * I * (j : ℂ) ^ 2 * τ / M) * cexp (4 * π * I * j * z / M) *
          ((jacobiTheta00 (M * τ) (z + j * τ) * jacobiTheta01 (M * τ) (z + j * τ) *
            jacobiTheta11 (M * τ) (z + j * τ)) / jacobiTheta10 (M * τ) (z + j * τ)) *
          (jacobiTheta00 τ z /
            (jacobiTheta01 τ z * jacobiTheta10 τ z * jacobiTheta11 τ z)) ∧
      (moduleVNS M j).char false τ z =
        wakimotoSgn j * cexp (2 * π * I * (j : ℂ) ^ 2 * τ / M) * cexp (4 * π * I * j * z / M) *
          ((jacobiTheta00 (M * τ) (z + j * τ) * jacobiTheta01 (M * τ) (z + j * τ) *
            jacobiTheta10 (M * τ) (z + j * τ)) / jacobiTheta11 (M * τ) (z + j * τ)) *
          (jacobiTheta01 τ z /
            (jacobiTheta00 τ z * jacobiTheta10 τ z * jacobiTheta11 τ z)) := by
  obtain ⟨tp, k₁, k₂, htp, hrange, hsum, rfl, ⟨e⟩⟩ := moduleVNS_qhr_realization hM hj
  rw [← SmallN4Supermodule.char_congr e true τ z, ← SmallN4Supermodule.char_congr e false τ z,
    theorem_9_1_nice_NS_characters hKW tp htp hM hrange hsum hz true,
    theorem_9_1_nice_NS_characters hKW tp htp hM hrange hsum hz false]
  have hcor := (cor_6_1_nice_params_j tp htp hM hrange hsum).1.2.1
  rcases htp with rfl | rfl
  · simp only [↓reduceIte] at hcor
    have hj_pos : 0 < niceJNS .I k₁ := by linarith
    simp only [wakimotoSgn, hj_pos, ↓reduceIte, Bool.false_eq_true, wakimotoThetaRatio]
    exact ⟨by ring, by ring⟩
  · simp only [show AdmissibleType.III ≠ .I by decide, ↓reduceIte] at hcor
    have hj_not_pos : ¬ (0 < niceJNS .III k₁) := by linarith
    simp only [show AdmissibleType.III ≠ .I by decide, wakimotoSgn, hj_not_pos, ↓reduceIte,
      Bool.false_eq_true, wakimotoThetaRatio]
    exact ⟨by ring, by ring⟩

/-- **Theorem 1.1 2) (`\label{n4:thm:2022-1203a}`, `main.tex:211–262`)**: conditional on
`KacWakimotoA11AdmissibleConjecture`, for every positive integer $M > 0$, every
$j \in I^{[M], R}$, and every $(\tau, z) \in \mathcal{S}_{N=4}$, the character and supercharacter
of the irreducible highest-weight Ramond $N=4$ module $V^{[M, j]R}$ equal Wakimoto's Mumford-theta
formulas verbatim. -/
theorem theorem_1_1_2_R
    (hKW : KacWakimotoA11AdmissibleConjecture)
    {M : ℕ} (hM : 0 < M) {j : ℤ} (hj : j ∈ indexIMR M)
    {τ z : ℂ} (hz : InSmallN4Strip τ z) :
    (moduleVR M j).char true τ z =
        -wakimotoSgn j * cexp (2 * π * I * (j : ℂ) ^ 2 * τ / M) * cexp (4 * π * I * j * z / M) *
          ((jacobiTheta00 (M * τ) (z + j * τ) * jacobiTheta01 (M * τ) (z + j * τ) *
            jacobiTheta11 (M * τ) (z + j * τ)) / jacobiTheta10 (M * τ) (z + j * τ)) *
          (jacobiTheta10 τ z /
            (jacobiTheta00 τ z * jacobiTheta01 τ z * jacobiTheta11 τ z)) ∧
      (moduleVR M j).char false τ z =
        -wakimotoSgn j * cexp (2 * π * I * (j : ℂ) ^ 2 * τ / M) * cexp (4 * π * I * j * z / M) *
          ((jacobiTheta00 (M * τ) (z + j * τ) * jacobiTheta01 (M * τ) (z + j * τ) *
            jacobiTheta10 (M * τ) (z + j * τ)) / jacobiTheta11 (M * τ) (z + j * τ)) *
          (jacobiTheta11 τ z /
            (jacobiTheta00 τ z * jacobiTheta01 τ z * jacobiTheta10 τ z)) := by
  obtain ⟨tp, k₁, k₂, htp, hrange, hsum, rfl, ⟨e⟩⟩ := moduleVR_qhr_realization hM hj
  rw [← SmallN4Supermodule.char_congr e true τ z, ← SmallN4Supermodule.char_congr e false τ z,
    theorem_9_2_nice_R_characters hKW tp htp hM hrange hsum hz true,
    theorem_9_2_nice_R_characters hKW tp htp hM hrange hsum hz false]
  have hcor := (cor_6_1_nice_params_j tp htp hM hrange hsum).2.1
  rcases htp with rfl | rfl
  · simp only [↓reduceIte] at hcor
    have hj_not_pos : ¬ (0 < ((niceJR .I k₁ : ℤ) : ℝ)) := by linarith
    simp only [↓reduceIte, wakimotoSgn, hj_not_pos, Bool.false_eq_true, wakimotoThetaRatio]
    exact ⟨by push_cast; ring, by push_cast; ring⟩
  · simp only [show AdmissibleType.III ≠ .I by decide, ↓reduceIte] at hcor
    have hj_pos : 0 < ((niceJR .III k₁ : ℤ) : ℝ) := by linarith
    simp only [show AdmissibleType.III ≠ .I by decide, wakimotoSgn, hj_pos, ↓reduceIte,
      Bool.false_eq_true, wakimotoThetaRatio]
    exact ⟨by push_cast; ring, by push_cast; ring⟩

end Papers.arxiv_2301_04028
