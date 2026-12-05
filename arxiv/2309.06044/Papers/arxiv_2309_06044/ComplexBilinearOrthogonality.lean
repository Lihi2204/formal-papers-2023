module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiğit Can Acar, Lorena Acevedo, Şengül
   Kuru, "Unusual isospectral factorizations of shape invariant Hamiltonians with Scarf II
   potential", arXiv:2309.06044, https://arxiv.org/abs/2309.06044v2, DOI:
   https://doi.org/10.1088/1402-4896/ad081c. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06044.ComplexHierarchy

import Mathlib.MeasureTheory.Function.L2Space

/-!
# Scarf II Hermitian Non-Orthogonality, Complex Bilinear Orthogonality, and Erratum 5

Formalization of the orthogonality theory for complex-hierarchy bound states in Section 2.2
(`\label{prod1}`–`\label{prod5}`, lines 304–344) and the Section 2 benchmark witness at
$(\alpha, \beta) = (3, 34/5 = 6.8)$ of Acar, Acevedo, and Kuru (`arXiv:2309.06044v2`).

## Main declarations

* **Hermitian non-orthogonality & complex bilinear orthogonality**:
  `integral_star_scarfEigenfun_sub_two_I_zero_one_ne_zero`, `complexBilinearPairing_symm`,
  `complexBilinearPairing_complexShiftMinus_scarfEigenfun`,
  `complexBilinearPairing_complexShiftMinus_scarfEigenfun_right`,
  `complexBilinearPairing_scarfEigenfun_eq_zero_of_ne`.
* **Self-pairing & Erratum 5**: `complexBilinearPairing_complexShiftMinus_scarfEigenfun_self`,
  `scarfEigenvalue_sub_complexFactorEnergy`,
  `complexBilinearPairing_complexShiftMinus_zero_at_critical`,
  `complexBilinearPairing_scarfEigenfun_sub_two_I_zero_at_critical`,
  `complexBilinearPairing_complexShiftMinus_self_ne_zero_iff`,
  `complexBilinearPairing_scarfEigenfun_sub_two_I_self_ne_zero_iff`.
* **Section 2 benchmark witness**: `scarf_benchmark_section2`.

## Source correspondence

- `scarf2_arxiv_23v2.tex`, `\label{prod1}`–`\label{prod5}` (lines
  304–344): failure of Hermitian $L^2(\mathbb{R})$ orthogonality, complex bilinear orthogonality
  for $n_1 \neq n_2$, and self-pairing identity
  (`integral_star_scarfEigenfun_sub_two_I_zero_one_ne_zero`,
  `complexBilinearPairing_complexShiftMinus_scarfEigenfun`,
  `complexBilinearPairing_scarfEigenfun_eq_zero_of_ne`,
  `complexBilinearPairing_complexShiftMinus_scarfEigenfun_self`).
- Figures 2 & 4 (`\label{figuras4}`, line 299): benchmark hierarchy at $\alpha = 3, \beta = 6.8$
  (`scarf_benchmark_section2`).

## Formalization Notes

1. **Erratum 5 (Eq. `\label{prod5}`, lines 339–343)**: the strict nonvanishing claim
   $\langle C_{\alpha,\beta}^- \psi_{\alpha,\beta}^n, C_{\alpha,\beta}^- \psi_{\alpha,\beta}^n
   \rangle \neq 0$ fails along the critical bound-state locus $(\alpha, \beta) = (0, 2n + 2)$ where
   $E_{0,2n+2}^n = \mu_0 = -1$ and $C_{0,2n+2}^+ \psi_{-2i,2n+2}^n = 0$; for real $(\alpha, \beta)$
   with $0 < \beta - 2n - 1$ and $N \neq 0$, nonvanishing holds iff
   $\alpha \neq 0 \vee \beta \neq 2n + 2$
   (`complexBilinearPairing_complexShiftMinus_zero_at_critical`,
   `complexBilinearPairing_complexShiftMinus_self_ne_zero_iff`).
-/

public section

open MeasureTheory Polynomial

namespace Papers.arxiv_2309_06044

/-! ### 1. Hermitian Non-Orthogonality vs. Complex Bilinear Orthogonality & Erratum 5 -/

/-- Universal failure of Hermitian $L^2(\mathbb{R})$ orthogonality in sector $\alpha - 2i$: for
every $\alpha \in \mathbb{R}$, $3 < \beta$, and $N_0, N_1 \neq 0$,
$\int_{\mathbb{R}} \overline{\psi_{\alpha-2i,\beta}^0(x)} \psi_{\alpha-2i,\beta}^1(x)\,dx
\neq 0$. -/
theorem integral_star_scarfEigenfun_sub_two_I_zero_one_ne_zero (α : ℝ) {β : ℝ}
    {N₀ N₁ : ℂ} (hβ : 3 < β) (hN₀ : N₀ ≠ 0) (hN₁ : N₁ ≠ 0) :
    ∫ x : ℝ, star ((scarfEigenfun ((α : ℂ) - 2 * Complex.I) β 0 N₀).val x) *
      (scarfEigenfun ((α : ℂ) - 2 * Complex.I) β 1 N₁).val x ≠ 0 := by
  let γ : ℂ := (α : ℂ) - 2 * Complex.I
  let ψ₀ : SmoothFun := scarfEigenfun γ (β : ℂ) 0 1
  let ψ₁ : SmoothFun := scarfEigenfun γ (β : ℂ) 1 1
  have hs0 : scarfEigenfun γ (β : ℂ) 0 N₀ = N₀ • ψ₀ := by rw [scarfEigenfun_smul, mul_one]
  have hs1 : scarfEigenfun γ (β : ℂ) 1 N₁ = N₁ • ψ₁ := by rw [scarfEigenfun_smul, mul_one]
  have hpull : (fun x : ℝ ↦
      star ((scarfEigenfun γ (β : ℂ) 0 N₀).val x) * (scarfEigenfun γ (β : ℂ) 1 N₁).val x) =
      fun x : ℝ ↦ (star N₀ * N₁) * (star (ψ₀.val x) * ψ₁.val x) := by
    ext x; rw [hs0, hs1]
    change star (N₀ * ψ₀.val x) * (N₁ * ψ₁.val x) = _
    rw [star_mul]; ring
  rw [hpull, integral_const_mul]
  refine mul_ne_zero (mul_ne_zero (star_ne_zero.mpr hN₀) hN₁) ?_
  have hrel : ∀ x : ℝ, ψ₁.val x =
      ψ₀.val x * ((((β - 2) / 2 * Real.sinh (2 * x) + α / 2 : ℝ) : ℂ) - Complex.I) := fun x ↦ by
    have hv1 := val_scarfEigenfun_eq_ground_mul_poly γ (β : ℂ) 1 1 x
    have hv0 : ψ₀ = scarfGroundState γ (β : ℂ) 1 := scarfEigenfun_zero γ (β : ℂ) 1
    have hsm : scarfGroundState γ (β : ℂ) (1 * Complex.I ^ 1) = Complex.I • ψ₀ := by
      rw [hv0, scarfGroundState_smul, pow_one, one_mul, mul_one]
    rw [hsm] at hv1
    change ψ₁.val x = (Complex.I * ψ₀.val x) * _ at hv1
    rw [hv1, Polynomial.jacobiPoly_one]
    simp only [eval_add, eval_mul, eval_C, eval_X, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_ofNat]
    dsimp [γ]
    linear_combination ψ₀.val x *
      (-(((β : ℂ) - 2) / 2) * (Real.sinh (2 * x) : ℂ) - (α : ℂ) / 2 + Complex.I) * Complex.I_sq
  have him_pt : ∀ x : ℝ, (star (ψ₀.val x) * ψ₁.val x).im = -‖ψ₀.val x‖ ^ 2 := fun x ↦ by
    rw [hrel x, ← mul_assoc]
    have hnorm : star (ψ₀.val x) * ψ₀.val x = ((‖ψ₀.val x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnorm]
    simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hψ₀ := memLp_scarfEigenfun γ (β := β) (n := 0) 1 (by simp; linarith)
  have hψ₁ := memLp_scarfEigenfun γ (β := β) (n := 1) 1 (by simp; linarith)
  have hint : Integrable (fun x : ℝ ↦ star (ψ₀.val x) * ψ₁.val x) volume :=
    hψ₀.star.integrable_mul hψ₁
  intro hz
  have him_int : (∫ x : ℝ, star (ψ₀.val x) * ψ₁.val x).im =
      -∫ x : ℝ, ‖ψ₀.val x‖ ^ 2 := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
    simp only [Complex.imCLM_apply, him_pt, integral_neg]
  rw [hz, Complex.zero_im] at him_int
  linarith [integral_norm_sq_scarfEigenfun_pos γ (β := β) (n := 0) one_ne_zero
    (by simp; linarith)]

/-- Symmetry $\langle f, g \rangle = \langle g, f \rangle$ of `complexBilinearPairing`. -/
theorem complexBilinearPairing_symm (f g : ℝ → ℂ) :
    complexBilinearPairing f g = complexBilinearPairing g f := by
  simp only [complexBilinearPairing_def, mul_comm]

private lemma memLp_and_deriv_complexShiftMinus_scarfEigenfun (α : ℂ) {β : ℝ} {n : ℕ} (N : ℂ)
    (hβ : 0 < β - 2 * (n : ℝ) - 1) :
    MemLp (complexShiftMinus α β (scarfEigenfun α β n N)).val 2 volume ∧
      MemLp (deriv (complexShiftMinus α β (scarfEigenfun α β n N)).val) 2 volume := by
  rw [complexShiftMinus_scarfEigenfun]
  set c : ℂ := -α + Complex.I * ((β : ℂ) - 2 * (n : ℂ))
  have hm := memLp_scarfEigenfun (α - 2 * Complex.I) N hβ
  have hdm := memLp_deriv_scarfEigenfun (α - 2 * Complex.I) N hβ
  have hval : (c • scarfEigenfun (α - 2 * Complex.I) (β : ℂ) n N).val =
      c • (scarfEigenfun (α - 2 * Complex.I) (β : ℂ) n N).val :=
    funext fun x ↦ by rw [Submodule.coe_smul_of_tower, Pi.smul_apply]
  have hder : deriv (c • (scarfEigenfun (α - 2 * Complex.I) (β : ℂ) n N).val) =
      c • deriv (scarfEigenfun (α - 2 * Complex.I) (β : ℂ) n N).val := by
    ext x; exact deriv_const_mul c (differentiable_val _ x)
  rw [hval, hder]
  exact ⟨hm.const_smul c, hdm.const_smul c⟩

/-- Complex bilinear pairing identity for $C_{\alpha,\beta}^-$ on bound states:
$\langle C_{\alpha,\beta}^- \psi_{\alpha,\beta}^{n_1}, C_{\alpha,\beta}^- \psi_{\alpha,\beta}^{n_2}
\rangle = (E_{\alpha,\beta}^{n_1} - \mu_\alpha) \langle \psi_{\alpha,\beta}^{n_1},
\psi_{\alpha,\beta}^{n_2} \rangle$ for all $\alpha \in \mathbb{C}$, $\beta \in \mathbb{R}$, and
bound-state indices $0 < \beta - 2n_1 - 1$, $0 < \beta - 2n_2 - 1$. -/
theorem complexBilinearPairing_complexShiftMinus_scarfEigenfun (α : ℂ) {β : ℝ} {n₁ n₂ : ℕ}
    (N₁ N₂ : ℂ) (h₁ : 0 < β - 2 * (n₁ : ℝ) - 1) (h₂ : 0 < β - 2 * (n₂ : ℝ) - 1) :
    complexBilinearPairing
        (complexShiftMinus α β (scarfEigenfun α β n₁ N₁)).val
        (complexShiftMinus α β (scarfEigenfun α β n₂ N₂)).val =
      (scarfEigenvalue β n₁ - complexFactorEnergy α) *
        complexBilinearPairing (scarfEigenfun α β n₁ N₁).val (scarfEigenfun α β n₂ N₂).val := by
  obtain ⟨hc₁, hdc₁⟩ := memLp_and_deriv_complexShiftMinus_scarfEigenfun α N₁ h₁
  have hψ₂ := memLp_scarfEigenfun α N₂ h₂
  have hdψ₂ := memLp_deriv_scarfEigenfun α N₂ h₂
  rw [← complexBilinearPairing_complexShiftPlus_left α (β : ℂ) hc₁ hdc₁ hψ₂ hdψ₂]
  have hfact : complexShiftPlus α (β : ℂ) (complexShiftMinus α (β : ℂ)
      (scarfEigenfun α (β : ℂ) n₁ N₁)) =
      (scarfEigenvalue (β : ℂ) n₁ - complexFactorEnergy α) • scarfEigenfun α (β : ℂ) n₁ N₁ := by
    have hH := LinearMap.congr_fun (scarfHamiltonian_eq_complexShift α (β : ℂ))
      (scarfEigenfun α (β : ℂ) n₁ N₁)
    rw [scarfHamiltonian_scarfEigenfun, LinearMap.add_apply, mul_apply_eq_comp,
      Module.algebraMap_end_apply] at hH
    rw [sub_smul]
    exact eq_sub_of_add_eq hH.symm
  rw [hfact, complexBilinearPairing_def, complexBilinearPairing_def]
  have hpull : (fun x : ℝ ↦
      (((scarfEigenvalue (β : ℂ) n₁ - complexFactorEnergy α) •
        scarfEigenfun α (β : ℂ) n₁ N₁).val x) * (scarfEigenfun α (β : ℂ) n₂ N₂).val x) =
      fun x : ℝ ↦ (scarfEigenvalue (β : ℂ) n₁ - complexFactorEnergy α) *
        ((scarfEigenfun α (β : ℂ) n₁ N₁).val x * (scarfEigenfun α (β : ℂ) n₂ N₂).val x) := by
    ext x
    rw [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]; ring
  rw [hpull, integral_const_mul]

/-- Symmetric right-hand form of `complexBilinearPairing_complexShiftMinus_scarfEigenfun` with
factor $(E_{\alpha,\beta}^{n_2} - \mu_\alpha)$. -/
theorem complexBilinearPairing_complexShiftMinus_scarfEigenfun_right (α : ℂ) {β : ℝ} {n₁ n₂ : ℕ}
    (N₁ N₂ : ℂ) (h₁ : 0 < β - 2 * (n₁ : ℝ) - 1) (h₂ : 0 < β - 2 * (n₂ : ℝ) - 1) :
    complexBilinearPairing
        (complexShiftMinus α β (scarfEigenfun α β n₁ N₁)).val
        (complexShiftMinus α β (scarfEigenfun α β n₂ N₂)).val =
      (scarfEigenvalue β n₂ - complexFactorEnergy α) *
        complexBilinearPairing (scarfEigenfun α β n₁ N₁).val (scarfEigenfun α β n₂ N₂).val := by
  rw [complexBilinearPairing_symm,
    complexBilinearPairing_complexShiftMinus_scarfEigenfun α N₂ N₁ h₂ h₁,
    complexBilinearPairing_symm (scarfEigenfun α β n₂ N₂).val]

/-- Universal complex bilinear orthogonality of distinct Scarf II bound states across all
$\alpha \in \mathbb{C}$: for $0 < \beta - 2n_1 - 1$, $0 < \beta - 2n_2 - 1$, and $n_1 \neq n_2$,
$\langle \psi_{\alpha,\beta}^{n_1}, \psi_{\alpha,\beta}^{n_2} \rangle = 0$. -/
theorem complexBilinearPairing_scarfEigenfun_eq_zero_of_ne (α : ℂ) {β : ℝ} {n₁ n₂ : ℕ}
    (N₁ N₂ : ℂ) (h₁ : 0 < β - 2 * (n₁ : ℝ) - 1) (h₂ : 0 < β - 2 * (n₂ : ℝ) - 1)
    (hne : n₁ ≠ n₂) :
    complexBilinearPairing (scarfEigenfun α β n₁ N₁).val (scarfEigenfun α β n₂ N₂).val = 0 := by
  have hL := complexBilinearPairing_complexShiftMinus_scarfEigenfun α N₁ N₂ h₁ h₂
  have hR := complexBilinearPairing_complexShiftMinus_scarfEigenfun_right α N₁ N₂ h₁ h₂
  have hsub : (scarfEigenvalue (β : ℂ) n₁ - scarfEigenvalue (β : ℂ) n₂) *
      complexBilinearPairing (scarfEigenfun α β n₁ N₁).val (scarfEigenfun α β n₂ N₂).val = 0 := by
    linear_combination hL.symm.trans hR
  have hEne : scarfEigenvalue (β : ℂ) n₁ - scarfEigenvalue (β : ℂ) n₂ ≠ 0 := fun h0 ↦
    hne (scarfEigenvalue_inj_of_bound h₁ h₂ (sub_eq_zero.mp h0))
  exact (mul_eq_zero.mp hsub).resolve_left hEne

/-- Self-pairing identity
$\langle C_{\alpha,\beta}^- \psi_{\alpha,\beta}^n, C_{\alpha,\beta}^- \psi_{\alpha,\beta}^n \rangle
= (E_{\alpha,\beta}^n - \mu_\alpha) \langle \psi_{\alpha,\beta}^n, \psi_{\alpha,\beta}^n \rangle$
for all $\alpha \in \mathbb{C}$, $0 < \beta - 2n - 1$, and $N \in \mathbb{C}$. -/
theorem complexBilinearPairing_complexShiftMinus_scarfEigenfun_self (α : ℂ) {β : ℝ} {n : ℕ}
    (N : ℂ) (hβ : 0 < β - 2 * (n : ℝ) - 1) :
    complexBilinearPairing
        (complexShiftMinus α β (scarfEigenfun α β n N)).val
        (complexShiftMinus α β (scarfEigenfun α β n N)).val =
      (scarfEigenvalue β n - complexFactorEnergy α) *
        complexBilinearPairing (scarfEigenfun α β n N).val (scarfEigenfun α β n N).val :=
  complexBilinearPairing_complexShiftMinus_scarfEigenfun α N N hβ hβ

/-- Exact algebraic factorization
$E_{\alpha,\beta}^n - \mu_\alpha = (-\alpha + i(\beta - 2n))(\alpha + i(\beta - 2n - 2))$ into the
product of the lowering and raising proportionality scalars. -/
theorem scarfEigenvalue_sub_complexFactorEnergy (α β : ℂ) (n : ℕ) :
    scarfEigenvalue β n - complexFactorEnergy α =
      (-α + Complex.I * (β - 2 * (n : ℂ))) * (α + Complex.I * (β - 2 * (n : ℂ) - 2)) := by
  rw [scarfEigenvalue_def, complexFactorEnergy_def]
  linear_combination (-(β - 2 * (n : ℂ)) * (β - 2 * (n : ℂ) - 2) - 1) * Complex.I_sq

/-- **Erratum 5 disproof**: for every $n \in \mathbb{N}$ at $(\alpha, \beta) = (0, 2n + 2)$, the
bound-state condition $0 < \beta - 2n - 1$ holds and $C_{0, 2n+2}^- \psi_{0, 2n+2}^n \neq 0$, yet
its complex bilinear self-pairing vanishes identically. -/
theorem complexBilinearPairing_complexShiftMinus_zero_at_critical (n : ℕ) :
    0 < (2 * (n : ℝ) + 2) - 2 * (n : ℝ) - 1 ∧
      complexShiftMinus 0 (2 * (n : ℂ) + 2) (scarfEigenfun 0 (2 * (n : ℂ) + 2) n 1) ≠ 0 ∧
      complexBilinearPairing
        (complexShiftMinus 0 (2 * (n : ℂ) + 2) (scarfEigenfun 0 (2 * (n : ℂ) + 2) n 1)).val
        (complexShiftMinus 0 (2 * (n : ℂ) + 2) (scarfEigenfun 0 (2 * (n : ℂ) + 2) n 1)).val =
          0 := by
  have hβ : 0 < (2 * (n : ℝ) + 2) - 2 * (n : ℝ) - 1 := by linarith
  have hcast : ((2 * (n : ℝ) + 2 : ℝ) : ℂ) = 2 * (n : ℂ) + 2 := by push_cast; ring
  refine ⟨hβ, ?_, ?_⟩
  · rw [complexShiftMinus_scarfEigenfun]
    have hψ : scarfEigenfun ((0 : ℂ) - 2 * Complex.I) (2 * (n : ℂ) + 2) n 1 ≠ 0 := by
      rw [← hcast]
      exact scarfEigenfun_ne_zero _ one_ne_zero hβ
    have hc : -(0 : ℂ) + Complex.I * (2 * (n : ℂ) + 2 - 2 * (n : ℂ)) ≠ 0 := by
      rw [show -(0 : ℂ) + Complex.I * (2 * (n : ℂ) + 2 - 2 * (n : ℂ)) = 2 * Complex.I by ring]
      exact mul_ne_zero two_ne_zero Complex.I_ne_zero
    exact smul_ne_zero hc hψ
  · have hself := complexBilinearPairing_complexShiftMinus_scarfEigenfun_self (0 : ℂ)
      (β := 2 * (n : ℝ) + 2) (n := n) 1 hβ
    rw [hcast] at hself
    rw [hself, scarfEigenvalue_sub_complexFactorEnergy,
      show (0 : ℂ) + Complex.I * (2 * (n : ℂ) + 2 - 2 * (n : ℂ) - 2) = 0 by ring,
      mul_zero, zero_mul]

/-- **Erratum 5 disproof (sector $-2i$)**: for every $n \in \mathbb{N}$, $\psi_{-2i, 2n+2}^n$ is a
nonzero $L^2(\mathbb{R})$ eigenstate whose complex bilinear self-pairing vanishes. -/
theorem complexBilinearPairing_scarfEigenfun_sub_two_I_zero_at_critical (n : ℕ) :
    scarfEigenfun (-2 * Complex.I) (2 * (n : ℂ) + 2) n 1 ≠ 0 ∧
      complexBilinearPairing
        (scarfEigenfun (-2 * Complex.I) (2 * (n : ℂ) + 2) n 1).val
        (scarfEigenfun (-2 * Complex.I) (2 * (n : ℂ) + 2) n 1).val = 0 := by
  obtain ⟨hβ, _, hzero⟩ := complexBilinearPairing_complexShiftMinus_zero_at_critical n
  have hcast : ((2 * (n : ℝ) + 2 : ℝ) : ℂ) = 2 * (n : ℂ) + 2 := by push_cast; ring
  refine ⟨by rw [← hcast]; exact scarfEigenfun_ne_zero _ one_ne_zero hβ, ?_⟩
  rw [complexShiftMinus_scarfEigenfun,
    show (0 : ℂ) - 2 * Complex.I = -2 * Complex.I by ring,
    show -(0 : ℂ) + Complex.I * (2 * (n : ℂ) + 2 - 2 * (n : ℂ)) = 2 * Complex.I by ring] at hzero
  have hpull : complexBilinearPairing
      (((2 * Complex.I) • scarfEigenfun (-2 * Complex.I) (2 * (n : ℂ) + 2) n 1).val)
      (((2 * Complex.I) • scarfEigenfun (-2 * Complex.I) (2 * (n : ℂ) + 2) n 1).val) =
      (2 * Complex.I) ^ 2 * complexBilinearPairing
        (scarfEigenfun (-2 * Complex.I) (2 * (n : ℂ) + 2) n 1).val
        (scarfEigenfun (-2 * Complex.I) (2 * (n : ℂ) + 2) n 1).val := by
    rw [complexBilinearPairing_def, complexBilinearPairing_def, ← integral_const_mul]
    congr 1; ext x
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]; ring
  rw [hpull] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left
    (pow_ne_zero 2 (mul_ne_zero two_ne_zero Complex.I_ne_zero))

/-- **Erratum 5 sharp repair**: for real parameters $\alpha, \beta \in \mathbb{R}$ with
$0 < \beta - 2n - 1$ and $N \neq 0$, the complex bilinear self-pairing of
$C_{\alpha,\beta}^- \psi_{\alpha,\beta}^n$ is nonzero if and only if
$\alpha \neq 0 \vee \beta \neq 2n + 2$. -/
theorem complexBilinearPairing_complexShiftMinus_self_ne_zero_iff (α : ℝ) {β : ℝ} {n : ℕ}
    {N : ℂ} (hN : N ≠ 0) (hβ : 0 < β - 2 * (n : ℝ) - 1) :
    complexBilinearPairing
        (complexShiftMinus α β (scarfEigenfun α β n N)).val
        (complexShiftMinus α β (scarfEigenfun α β n N)).val ≠ 0 ↔
      α ≠ 0 ∨ β ≠ 2 * (n : ℝ) + 2 := by
  rw [complexBilinearPairing_complexShiftMinus_scarfEigenfun_self (α : ℂ) N hβ,
    scarfEigenvalue_sub_complexFactorEnergy]
  have hpair := complexBilinearPairing_scarfEigenfun_ofReal_ne_zero α hN hβ
  have hc1 := complexShiftMinus_coeff_ne_zero α hβ
  rw [mul_ne_zero_iff, mul_ne_zero_iff, and_iff_left hpair, and_iff_right hc1, ne_eq,
    complexShiftPlus_sub_two_I_coeff_eq_zero_iff, not_and_or]

/-- **Erratum 5 sharp repair (sector $\alpha - 2i$)**: for $\alpha, \beta \in \mathbb{R}$ with
$0 < \beta - 2n - 1$ and $N \neq 0$, the complex bilinear self-pairing of $\psi_{\alpha-2i,\beta}^n$
is nonzero if and only if $\alpha \neq 0 \vee \beta \neq 2n + 2$. -/
theorem complexBilinearPairing_scarfEigenfun_sub_two_I_self_ne_zero_iff (α : ℝ) {β : ℝ} {n : ℕ}
    {N : ℂ} (hN : N ≠ 0) (hβ : 0 < β - 2 * (n : ℝ) - 1) :
    complexBilinearPairing
        (scarfEigenfun ((α : ℂ) - 2 * Complex.I) β n N).val
        (scarfEigenfun ((α : ℂ) - 2 * Complex.I) β n N).val ≠ 0 ↔
      α ≠ 0 ∨ β ≠ 2 * (n : ℝ) + 2 := by
  have hc1 := complexShiftMinus_coeff_ne_zero α hβ
  have hpull : complexBilinearPairing
      (complexShiftMinus (α : ℂ) (β : ℂ) (scarfEigenfun (α : ℂ) (β : ℂ) n N)).val
      (complexShiftMinus (α : ℂ) (β : ℂ) (scarfEigenfun (α : ℂ) (β : ℂ) n N)).val =
      (-(α : ℂ) + Complex.I * ((β : ℂ) - 2 * (n : ℂ))) ^ 2 *
        complexBilinearPairing
          (scarfEigenfun ((α : ℂ) - 2 * Complex.I) β n N).val
          (scarfEigenfun ((α : ℂ) - 2 * Complex.I) β n N).val := by
    rw [complexShiftMinus_scarfEigenfun, complexBilinearPairing_def, complexBilinearPairing_def,
      ← integral_const_mul]
    congr 1; ext x
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]; ring
  rw [← complexBilinearPairing_complexShiftMinus_self_ne_zero_iff α hN hβ, hpull,
    mul_ne_zero_iff, and_iff_right (pow_ne_zero 2 hc1)]

/-! ### 2. Benchmark Intended-Domain Witness ($\alpha = 3, \beta = 34/5 = 6.8$) -/

/-- Complete Section 2 benchmark witness at $(\alpha, \beta) = (3, 34/5 = 6.8)$:
1. Both upper-index formulas agree: $\lceil (\beta - 1)/2 \rceil - 1 = \lfloor (\beta - 1)/2
   \rfloor = 2$, yielding exactly three bound-state levels $n \in \{0, 1, 2\}$.
2. The $k$-independent real eigenvalues are $-841/25, -361/25, -81/25$.
3. Every complex-hierarchy state $\psi_{3 + 2ki, 34/5}^n$ ($k \in \mathbb{Z}, n \le 2$) is a
   nonzero smooth $L^2(\mathbb{R}) \cap H^1(\mathbb{R})$ eigenstate of $H_{3 + 2ki, 34/5}$.
4. Distinct levels $n_1 \neq n_2 \le 2$ are orthogonal under `complexBilinearPairing` across
   all $k \in \mathbb{Z}$, with nonzero self-pairings at $3 - 2i$, while $n = 0$ and $n = 1$ at
   $3 - 2i$ fail standard Hermitian $L^2(\mathbb{R})$ orthogonality. -/
theorem scarf_benchmark_section2 :
    ⌈((34 / 5 : ℝ) - 1) / 2⌉ - 1 = 2 ∧
    ⌊((34 / 5 : ℝ) - 1) / 2⌋ = 2 ∧
    (∀ n : ℕ, 0 < (34 / 5 : ℝ) - 2 * (n : ℝ) - 1 ↔ n ≤ 2) ∧
    scarfEigenvalue (34 / 5 : ℂ) 0 = -841 / 25 ∧
    scarfEigenvalue (34 / 5 : ℂ) 1 = -361 / 25 ∧
    scarfEigenvalue (34 / 5 : ℂ) 2 = -81 / 25 ∧
    (∀ (k : ℤ), ∀ n ≤ 2,
      let ψ := scarfEigenfun (3 + 2 * (k : ℂ) * Complex.I) (34 / 5 : ℝ) n 1
      ψ ≠ 0 ∧ MemLp ψ.val 2 volume ∧ MemLp (deriv ψ.val) 2 volume ∧
        scarfHamiltonian (3 + 2 * (k : ℂ) * Complex.I) (34 / 5 : ℝ) ψ =
          scarfEigenvalue (34 / 5 : ℝ) n • ψ) ∧
    (∀ (k : ℤ), ∀ n₁ ≤ 2, ∀ n₂ ≤ 2, n₁ ≠ n₂ →
      complexBilinearPairing
        (scarfEigenfun (3 + 2 * (k : ℂ) * Complex.I) (34 / 5 : ℝ) n₁ 1).val
        (scarfEigenfun (3 + 2 * (k : ℂ) * Complex.I) (34 / 5 : ℝ) n₂ 1).val = 0) ∧
    (∀ n ≤ 2,
      complexBilinearPairing
        (scarfEigenfun (3 - 2 * Complex.I) (34 / 5 : ℝ) n 1).val
        (scarfEigenfun (3 - 2 * Complex.I) (34 / 5 : ℝ) n 1).val ≠ 0) ∧
    ∫ x : ℝ, star ((scarfEigenfun (3 - 2 * Complex.I) (34 / 5 : ℝ) 0 1).val x) *
      (scarfEigenfun (3 - 2 * Complex.I) (34 / 5 : ℝ) 1 1).val x ≠ 0 := by
  have hceil : ⌈((34 / 5 : ℝ) - 1) / 2⌉ - 1 = 2 := by norm_num
  have hfloor : ⌊((34 / 5 : ℝ) - 1) / 2⌋ = 2 := by norm_num
  have hbound : ∀ n : ℕ, 0 < (34 / 5 : ℝ) - 2 * (n : ℝ) - 1 ↔ n ≤ 2 := fun n ↦ by
    rw [boundState_index_iff_le_ceil_sub_one, hceil]; omega
  refine ⟨hceil, hfloor, hbound,
    by rw [scarfEigenvalue_def]; norm_num,
    by rw [scarfEigenvalue_def]; norm_num,
    by rw [scarfEigenvalue_def]; norm_num,
    fun k n hn ↦ ?_,
    fun k n₁ hn₁ n₂ hn₂ hne ↦
      complexBilinearPairing_scarfEigenfun_eq_zero_of_ne _ 1 1
        ((hbound n₁).mpr hn₁) ((hbound n₂).mpr hn₂) hne,
    fun n hn ↦ ?_, ?_⟩
  · dsimp only
    obtain ⟨h1, h2, h3, h4, _⟩ :=
      scarfEigenfun_lattice_boundState 3 k (N := 1) one_ne_zero ((hbound n).mpr hn)
    rw [show ((3 : ℝ) : ℂ) = 3 by norm_num] at h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  · simpa using (complexBilinearPairing_scarfEigenfun_sub_two_I_self_ne_zero_iff 3
      (β := (34 / 5 : ℝ)) (n := n) one_ne_zero ((hbound n).mpr hn)).mpr
      (Or.inl (by norm_num))
  · simpa using (integral_star_scarfEigenfun_sub_two_I_zero_one_ne_zero 3
      (β := (34 / 5 : ℝ)) (by norm_num) one_ne_zero one_ne_zero)

end Papers.arxiv_2309_06044
