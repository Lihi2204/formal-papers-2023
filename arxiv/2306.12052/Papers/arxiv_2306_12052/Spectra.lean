module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cailing Yao, Bingzhe Hou, Xiaoqi Feng,
   "Some invariants of $U(1,1;\mathbb{H})$ and diagonalization", arXiv:2306.12052 (v1),
   https://arxiv.org/abs/2306.12052. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2306_12052.SpectraInvariance
public import Papers.arxiv_2306_12052.SpectraPalindromic

/-!
# Spectral Invariants and Unified Right Spectrum in $U(1,1;\mathbb{H})$

This module completes Section 2.2 of Cailing Yao, Bingzhe Hou, and Xiaoqi Feng, *Some invariants of
$U(1,1;\mathbb{H})$ and diagonalization* (`arXiv:2306.12052v1`), under standard Lean axioms,
and re-exports `SpectraInvariance` and `SpectraPalindromic`:

1. **Off-diagonal Cao–Parker–Wang right-spectrum branches**:
   Proves `rightEigenvalues_u11h_branch_III` ($b \neq \overline{c}$, $c \neq 0$) and
   `rightEigenvalues_u11h_branch_II` ($b = \overline{c} \neq 0$) across all discriminant /
   diagonal-trace regimes.
2. **Unified right-spectrum formula on $U(1,1;\mathbb{H})$**:
   Defines the spectral parameter `u11hSpecX` ($X'(T)$) and proves `rightEigenvalues_u11h_unified`
   for arbitrary $T \in U(1,1;\mathbb{H})$ in terms of $a_0 + d_0$, $\triangle(T)$, and $X'(T)$.
3. **Sign-correlation errata counterexamples**:
   Constructs genuine $U(1,1;\mathbb{H})$ counterexamples when $a_0 + d_0 < 0$ for both
   $\triangle(T) > 0$ (`u11h_unified_sign_erratum_witness`) and $b = \overline{c} \neq 0$,
   $\triangle(T) = 0$ (`u11h_unified_caseII_sign_erratum_witness`).

## Main declarations

* `Papers.arxiv_2306_12052.u11hSpecX`, `Papers.arxiv_2306_12052.u11hSpecX_def`
* `Papers.arxiv_2306_12052.rightEigenvalues_u11h_branch_III`
* `Papers.arxiv_2306_12052.rightEigenvalues_u11h_unified`
* `Papers.arxiv_2306_12052.rightEigenvalues_u11h_branch_II`
* `Papers.arxiv_2306_12052.u11h_unified_sign_erratum_witness`
* `Papers.arxiv_2306_12052.u11h_unified_caseII_sign_erratum_witness`

## Source correspondence

* `main.tex`, Section 2.2 (lines 586–628):
  - Lines 586–604 (Cao–Parker–Wang Cases II and III): `rightEigenvalues_u11h_branch_II`,
    `rightEigenvalues_u11h_branch_III`.
  - Theorem 2.12 (lines 608–627): `u11hSpecX`, `rightEigenvalues_u11h_unified`.

## Formalization Notes

* In `arXiv:2306.12052v1`, Section 2.2, Case (III.3) (lines 600–603) and Theorem 2.12
  (lines 608–627) omit the sign of $\mathrm{Re}(u) = a_0 + d_0$ in the real-part branch:
  the source pairs $s_0 = \frac{1}{2}((a_0 + d_0) + \sqrt{2X' - 2 - \triangle(T)})$ with
  $\|s\|^2 = X' + \sqrt{(X')^2 - 1}$ and $s_0 = \frac{1}{2}((a_0 + d_0) - \sqrt{2X' - 2 -
  \triangle(T)})$ with $\|s\|^2 = X' - \sqrt{(X')^2 - 1}$. When $a_0 + d_0 < 0$ and $X' > 1$,
  the larger norm pairs with the sign opposite to that of $a_0 + d_0$:
  $s_0 = \frac{1}{2}((a_0 + d_0) \pm \mathrm{sgn}(a_0 + d_0)\sqrt{2X' - 2 - \triangle(T)})$
  pairs with $\|s\|^2 = X' \pm \sqrt{(X')^2 - 1}$, as demonstrated by
  `u11h_unified_sign_erratum_witness` and `u11h_unified_caseII_sign_erratum_witness`.
-/

@[expose] public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2306_12052

section Section22Spectra

private theorem quat_norm_sq_eq' (q : ℍ[ℝ]) :
    ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']

private theorem quat_norm_eq_one_iff (q : ℍ[ℝ]) : ‖q‖ = 1 ↔ ‖q‖ ^ 2 = 1 :=
  ⟨fun h ↦ by rw [h, one_pow],
   fun h ↦ (sq_eq_sq₀ (norm_nonneg q) zero_le_one).mp (by simpa using h)⟩


/-- The auxiliary spectral parameter
$X'(T) = \frac{(a_0 + d_0)^2 + \triangle(T) + \sqrt{((a_0 + d_0)^2 + \triangle(T) - 4)^2
+ 8\triangle(T)(\mathrm{sgn}(\triangle(T)) + 1)}}{4}$ governing the unified right-spectrum
formula on $U(1,1;\mathbb{H})$. -/
noncomputable def u11hSpecX (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) : ℝ :=
  (((T 0 0).re + (T 1 1).re) ^ 2 + deltaExt T +
    Real.sqrt ((((T 0 0).re + (T 1 1).re) ^ 2 + deltaExt T - 4) ^ 2 +
      8 * deltaExt T * (Real.sign (deltaExt T) + 1))) / 4

/-- Definitional expansion of `u11hSpecX`. -/
theorem u11hSpecX_def (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    u11hSpecX T =
      (((T 0 0).re + (T 1 1).re) ^ 2 + deltaExt T +
        Real.sqrt ((((T 0 0).re + (T 1 1).re) ^ 2 + deltaExt T - 4) ^ 2 +
          8 * deltaExt T * (Real.sign (deltaExt T) + 1))) / 4 := rfl


/-- Right eigenvalue set in the generic off-diagonal Cao–Parker–Wang branch ($b \neq \overline{c}$
and $c \neq 0$): setting $u = \overline{c}^{-1} b \overline{d} + d$ (with
$\mathrm{Re}(u) = a_0 + d_0$) and $\triangle = \triangle(T)$:
* if $\triangle = 0$,
  $\sigma_R(T) = \{s \in \mathbb{H} \mid s_0 = \frac{1}{2}\mathrm{Re}(u) \wedge \|s\| = 1\}$;
* if $\triangle < 0$,
  $\sigma_R(T) = \{s \in \mathbb{H} \mid
  (s_0 = \frac{1}{2}(\mathrm{Re}(u) + \sqrt{-\triangle}) \vee
  s_0 = \frac{1}{2}(\mathrm{Re}(u) - \sqrt{-\triangle})) \wedge \|s\| = 1\}$;
* if $\triangle > 0$, $\sigma_R(T)$ is the union of the two axial spheres with squared norms
  $X \pm \sqrt{X^2 - 1}$ and real parts
  $\frac{1}{2}(\mathrm{Re}(u) \pm \mathrm{sgn}(\mathrm{Re}(u)) \sqrt{2X - 2 - \triangle})$,
  where $\mathrm{sgn}(\mathrm{Re}(u)) = 1$ for $\mathrm{Re}(u) \ge 0$ and $-1$ for
  $\mathrm{Re}(u) < 0$. -/
theorem rightEigenvalues_u11h_branch_III {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsJUnitaryQuat T) (hbc : T 0 1 ≠ star (T 1 0)) (hc : T 1 0 ≠ 0) :
    let u : ℍ[ℝ] := (star (T 1 0))⁻¹ * T 0 1 * star (T 1 1) + T 1 1
    let Δ : ℝ := deltaExt T
    let X : ℝ := (u.re ^ 2 + Δ + Real.sqrt ((u.re ^ 2 + Δ - 4) ^ 2 + 16 * Δ)) / 4
    let sg : ℝ := if 0 ≤ u.re then 1 else -1
    (Δ = 0 → T.rightEigenvalues =
      { s : ℍ[ℝ] | s.re = u.re / 2 ∧ ‖s‖ = 1 }) ∧
    (Δ < 0 → T.rightEigenvalues =
      { s : ℍ[ℝ] | (s.re = (u.re + Real.sqrt (-Δ)) / 2 ∨
          s.re = (u.re - Real.sqrt (-Δ)) / 2) ∧ ‖s‖ = 1 }) ∧
    (0 < Δ → T.rightEigenvalues =
      { s : ℍ[ℝ] | ‖s‖ ^ 2 = X + Real.sqrt (X ^ 2 - 1) ∧
          s.re = (u.re + sg * Real.sqrt (2 * X - 2 - Δ)) / 2 } ∪
        { s : ℍ[ℝ] | ‖s‖ ^ 2 = X - Real.sqrt (X ^ 2 - 1) ∧
          s.re = (u.re - sg * Real.sqrt (2 * X - 2 - Δ)) / 2 }) := by
  intro u Δ X sg
  obtain ⟨_, _, _, _, h5⟩ := (isJUnitaryQuat_iff_entry_conditions T).mp hT
  have hu_re : u.re = (T 0 0).re + (T 1 1).re := by
    have hstar_c : star (T 1 0) ≠ 0 := by simpa using hc
    have ha_id : T 0 0 = T 0 1 * star (T 1 1) * (star (T 1 0))⁻¹ := by
      simpa [mul_assoc, hstar_c] using congrArg (fun q ↦ q * (star (T 1 0))⁻¹) h5
    have ha_re : (T 0 0).re = ((star (T 1 0))⁻¹ * T 0 1 * star (T 1 1)).re := by
      rw [ha_id]
      calc
        (T 0 1 * star (T 1 1) * (star (T 1 0))⁻¹).re
          = ((star (T 1 0))⁻¹ * (T 0 1 * star (T 1 1))).re := by
              simp only [Quaternion.re_mul]; ring
        _ = ((star (T 1 0))⁻¹ * T 0 1 * star (T 1 1)).re := by rw [mul_assoc]
    change ((star (T 1 0))⁻¹ * T 0 1 * star (T 1 1) + T 1 1).re = (T 0 0).re + (T 1 1).re
    rw [Quaternion.re_add, ← ha_re]
  obtain ⟨_, _, hneg_bd, hzero_bd⟩ := deltaExt_u11h_real_bounds hT
  have hsim_z : ∀ s : ℍ[ℝ],
      (Quaternion.stdUpperHalfRep s).re = s.re ∧
        ‖Quaternion.stdUpperHalfRep s‖ = ‖s‖ ∧
        0 ≤ (Quaternion.stdUpperHalfRep s).im := fun s ↦ by
    have hsim := Quaternion.isQuatSimilar_coeComplex_stdUpperHalfRep s
    obtain ⟨hre, hns⟩ := (Quaternion.isQuatSimilar_iff_re_eq_and_normSq_eq _ _).mp hsim
    have hnorm : ‖Quaternion.stdUpperHalfRep s‖ = ‖s‖ := by
      have hsq : ‖Quaternion.stdUpperHalfRep s‖ ^ 2 = ‖s‖ ^ 2 := by
        have hn1 : Quaternion.normSq ((Quaternion.stdUpperHalfRep s : ℂ) : ℍ[ℝ]) =
            ‖Quaternion.stdUpperHalfRep s‖ ^ 2 := by
          rw [Quaternion.normSq_def', ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp [sq]
        have hn2 : Quaternion.normSq s = ‖s‖ ^ 2 := by
          rw [Quaternion.normSq_eq_norm_mul_self, sq]
        linarith [hns]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    exact ⟨Quaternion.re_stdUpperHalfRep s, hnorm, Quaternion.im_stdUpperHalfRep_nonneg s⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hΔ0
    have hα_lt : |u.re| < 2 := by rw [hu_re]; exact hzero_bd hΔ0 hbc
    have hα_sq : u.re ^ 2 ≤ 4 := by nlinarith [abs_lt.mp hα_lt]
    ext s
    rw [mem_rightEigenvalues_iff_root_palindromic_u11h hT s, Set.mem_ofPred_eq]
    obtain ⟨hre_z, hnorm_z, _⟩ := hsim_z s
    have hΔC : ((deltaExt T : ℝ) : ℂ) = 0 := by simp [show deltaExt T = 0 from hΔ0]
    simp only [hΔC, add_zero, sq_eq_zero_iff, sub_eq_zero, ← hu_re]
    constructor
    · rintro ⟨hz0, hz⟩
      obtain ⟨_, hz1, hzre⟩ | hbad := (complex_inv_add_self_eq_real_iff hz0 u.re).mp hz
      · exact ⟨by linarith, by linarith⟩
      · exfalso; linarith [hbad.1, hα_sq]
    · rintro ⟨hsre, hs1⟩
      have hz1 : ‖Quaternion.stdUpperHalfRep s‖ = 1 := by linarith
      have hz0 : Quaternion.stdUpperHalfRep s ≠ 0 := norm_ne_zero_iff.mp (by rw [hz1]; norm_num)
      exact ⟨hz0, (complex_inv_add_self_eq_real_iff hz0 u.re).mpr
        (Or.inl ⟨hα_sq, hz1, by linarith⟩)⟩
  · intro hΔneg
    have hbd : |u.re| + Real.sqrt (-Δ) ≤ 2 := by rw [hu_re]; exact hneg_bd hΔneg
    have hu_pos_sq : (u.re + Real.sqrt (-Δ)) ^ 2 ≤ 4 := by
      have h1 : |u.re + Real.sqrt (-Δ)| ≤ 2 :=
        (abs_add_le _ _).trans (by rwa [abs_of_nonneg (Real.sqrt_nonneg _)])
      nlinarith [abs_le.mp h1]
    have hu_neg_sq : (u.re - Real.sqrt (-Δ)) ^ 2 ≤ 4 := by
      have h1 : |u.re - Real.sqrt (-Δ)| ≤ 2 := by
        have htri : |u.re - Real.sqrt (-Δ)| ≤ |u.re| + |Real.sqrt (-Δ)| := abs_sub _ _
        have hsqn : |Real.sqrt (-Δ)| = Real.sqrt (-Δ) := abs_of_nonneg (Real.sqrt_nonneg _)
        linarith
      nlinarith [abs_le.mp h1]
    ext s
    rw [mem_rightEigenvalues_iff_root_palindromic_u11h hT s, Set.mem_ofPred_eq]
    obtain ⟨hre_z, hnorm_z, _⟩ := hsim_z s
    have h_fac : ∀ z : ℂ, (z + z⁻¹ - (u.re : ℂ)) ^ 2 + (Δ : ℂ) = 0 ↔
        (z + z⁻¹ = ((u.re + Real.sqrt (-Δ) : ℝ) : ℂ) ∨
          z + z⁻¹ = ((u.re - Real.sqrt (-Δ) : ℝ) : ℂ)) := fun z ↦ by
      have hsq : ((Real.sqrt (-Δ) : ℝ) : ℂ) ^ 2 = -(Δ : ℂ) := by
        exact_mod_cast Real.sq_sqrt (by linarith : 0 ≤ -Δ)
      have heq : (z + z⁻¹ - (u.re : ℂ)) ^ 2 + (Δ : ℂ) =
          (z + z⁻¹ - ((u.re + Real.sqrt (-Δ) : ℝ) : ℂ)) *
            (z + z⁻¹ - ((u.re - Real.sqrt (-Δ) : ℝ) : ℂ)) := by
        push_cast; linear_combination hsq
      rw [heq, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    simp only [← hu_re]
    change (Quaternion.stdUpperHalfRep s ≠ 0 ∧
        (Quaternion.stdUpperHalfRep s + (Quaternion.stdUpperHalfRep s)⁻¹ - (u.re : ℂ)) ^ 2 +
          (Δ : ℂ) = 0) ↔ _
    rw [h_fac]
    constructor
    · rintro ⟨hz0, hz | hz⟩
      · obtain ⟨_, hz1, hzre⟩ | hbad :=
            (complex_inv_add_self_eq_real_iff hz0 (u.re + Real.sqrt (-Δ))).mp hz
        · exact ⟨Or.inl (by linarith), by linarith⟩
        · exfalso; linarith [hbad.1, hu_pos_sq]
      · obtain ⟨_, hz1, hzre⟩ | hbad :=
            (complex_inv_add_self_eq_real_iff hz0 (u.re - Real.sqrt (-Δ))).mp hz
        · exact ⟨Or.inr (by linarith), by linarith⟩
        · exfalso; linarith [hbad.1, hu_neg_sq]
    · rintro ⟨hsre | hsre, hs1⟩
      · have hz1 : ‖Quaternion.stdUpperHalfRep s‖ = 1 := by linarith
        have hz0 : Quaternion.stdUpperHalfRep s ≠ 0 := norm_ne_zero_iff.mp (by rw [hz1]; norm_num)
        exact ⟨hz0, Or.inl ((complex_inv_add_self_eq_real_iff hz0 _).mpr
          (Or.inl ⟨hu_pos_sq, hz1, by linarith⟩))⟩
      · have hz1 : ‖Quaternion.stdUpperHalfRep s‖ = 1 := by linarith
        have hz0 : Quaternion.stdUpperHalfRep s ≠ 0 := norm_ne_zero_iff.mp (by rw [hz1]; norm_num)
        exact ⟨hz0, Or.inr ((complex_inv_add_self_eq_real_iff hz0 _).mpr
          (Or.inl ⟨hu_neg_sq, hz1, by linarith⟩))⟩
  · intro hΔpos
    ext s
    rw [mem_rightEigenvalues_iff_root_palindromic_u11h hT s, Set.mem_union, Set.mem_ofPred_eq,
      Set.mem_ofPred_eq]
    obtain ⟨hre_z, hnorm_z, _⟩ := hsim_z s
    simp only [← hu_re]
    have hiff := complex_inv_add_self_sq_add_pos_iff (z := Quaternion.stdUpperHalfRep s)
    constructor
    · rintro ⟨hz0, hz⟩
      obtain ⟨hn, hr⟩ | ⟨hn, hr⟩ := (hiff hz0 u.re Δ hΔpos).mp hz
      · refine Or.inl ⟨by simpa [hnorm_z] using hn, ?_⟩
        simpa [X, sg, hre_z] using hr
      · refine Or.inr ⟨by simpa [hnorm_z] using hn, ?_⟩
        simpa [X, sg, hre_z] using hr
    · rintro (⟨hn, hr⟩ | ⟨hn, hr⟩)
      · have hz_ne : Quaternion.stdUpperHalfRep s ≠ 0 := by
          intro h0
          have hX1 : 1 < X := by
            have hrad : 0 < (u.re ^ 2 + Δ - 4) ^ 2 + 16 * Δ := by
              nlinarith [sq_nonneg (u.re ^ 2 + Δ - 4), hΔpos]
            have hgt : 4 - (u.re ^ 2 + Δ) < Real.sqrt ((u.re ^ 2 + Δ - 4) ^ 2 + 16 * Δ) := by
              by_cases h4 : 4 - (u.re ^ 2 + Δ) < 0
              · exact h4.trans (Real.sqrt_pos.mpr hrad)
              · apply Real.lt_sqrt_of_sq_lt; nlinarith [hΔpos]
            dsimp [X]; linarith
          have hpos : 0 < X + Real.sqrt (X ^ 2 - 1) := by linarith [Real.sqrt_nonneg (X ^ 2 - 1)]
          rw [← hnorm_z, h0, norm_zero, zero_pow two_ne_zero] at hn
          linarith
        have hnr : ‖Quaternion.stdUpperHalfRep s‖ ^ 2 = X + Real.sqrt (X ^ 2 - 1) := by
          simpa [hnorm_z] using hn
        have hrr : (Quaternion.stdUpperHalfRep s).re =
            (u.re + sg * Real.sqrt (2 * X - 2 - Δ)) / 2 := by
          simpa [hre_z] using hr
        exact ⟨hz_ne, (hiff hz_ne u.re Δ hΔpos).mpr (Or.inl ⟨hnr, hrr⟩)⟩
      · have hz_ne : Quaternion.stdUpperHalfRep s ≠ 0 := by
          intro h0
          have hX1 : 1 < X := by
            have hrad : 0 < (u.re ^ 2 + Δ - 4) ^ 2 + 16 * Δ := by
              nlinarith [sq_nonneg (u.re ^ 2 + Δ - 4), hΔpos]
            have hgt : 4 - (u.re ^ 2 + Δ) < Real.sqrt ((u.re ^ 2 + Δ - 4) ^ 2 + 16 * Δ) := by
              by_cases h4 : 4 - (u.re ^ 2 + Δ) < 0
              · exact h4.trans (Real.sqrt_pos.mpr hrad)
              · apply Real.lt_sqrt_of_sq_lt; nlinarith [hΔpos]
            dsimp [X]; linarith
          have hlt : Real.sqrt (X ^ 2 - 1) < X := by
            have hlt_sq : X ^ 2 - 1 < X ^ 2 := by linarith
            calc Real.sqrt (X ^ 2 - 1) < Real.sqrt (X ^ 2) :=
                Real.sqrt_lt_sqrt (by nlinarith [hX1]) hlt_sq
              _ = X := Real.sqrt_sq (by linarith : 0 ≤ X)
          rw [← hnorm_z, h0, norm_zero, zero_pow two_ne_zero] at hn
          linarith
        have hnr : ‖Quaternion.stdUpperHalfRep s‖ ^ 2 = X - Real.sqrt (X ^ 2 - 1) := by
          simpa [hnorm_z] using hn
        have hrr : (Quaternion.stdUpperHalfRep s).re =
            (u.re - sg * Real.sqrt (2 * X - 2 - Δ)) / 2 := by
          simpa [hre_z] using hr
        exact ⟨hz_ne, (hiff hz_ne u.re Δ hΔpos).mpr (Or.inr ⟨hnr, hrr⟩)⟩

/-- Unified formula for $\sigma_R(T)$ across all $T \in U(1,1;\mathbb{H})$, with the sign factor
$\mathrm{sgn}(a_0 + d_0)$ correlating the `±` choices in $s_0$ and $\|s\|^2$:
for $X' = \mathrm{u11hSpecX}(T)$,
$\sigma_R(T) = \bigl\{s \in \mathbb{H} \mid
(s_0 = \tfrac{1}{2}((a_0+d_0) + \mathrm{sgn}(a_0+d_0)\sqrt{2X'-2-\triangle(T)})
\wedge \|s\|^2 = X' + \sqrt{(X')^2 - 1}) \;\vee\;
(s_0 = \tfrac{1}{2}((a_0+d_0) - \mathrm{sgn}(a_0+d_0)\sqrt{2X'-2-\triangle(T)})
\wedge \|s\|^2 = X' - \sqrt{(X')^2 - 1})\bigr\}$. -/
theorem rightEigenvalues_u11h_unified {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsJUnitaryQuat T) :
    let α : ℝ := (T 0 0).re + (T 1 1).re
    let Δ : ℝ := deltaExt T
    let X' : ℝ := u11hSpecX T
    let sg : ℝ := if 0 ≤ α then 1 else -1
    T.rightEigenvalues =
      { s : ℍ[ℝ] |
        (s.re = (α + sg * Real.sqrt (2 * X' - 2 - Δ)) / 2 ∧
            ‖s‖ ^ 2 = X' + Real.sqrt (X' ^ 2 - 1)) ∨
          (s.re = (α - sg * Real.sqrt (2 * X' - 2 - Δ)) / 2 ∧
            ‖s‖ ^ 2 = X' - Real.sqrt (X' ^ 2 - 1)) } := by
  intro α Δ X' sg
  obtain ⟨_, _, hneg_bd, hzero_bd⟩ := deltaExt_u11h_real_bounds hT
  have hsim_z : ∀ s : ℍ[ℝ],
      (Quaternion.stdUpperHalfRep s).re = s.re ∧
        ‖Quaternion.stdUpperHalfRep s‖ = ‖s‖ ∧
        0 ≤ (Quaternion.stdUpperHalfRep s).im := fun s ↦ by
    have hsim := Quaternion.isQuatSimilar_coeComplex_stdUpperHalfRep s
    obtain ⟨hre, hns⟩ := (Quaternion.isQuatSimilar_iff_re_eq_and_normSq_eq _ _).mp hsim
    have hnorm : ‖Quaternion.stdUpperHalfRep s‖ = ‖s‖ := by
      have hsq : ‖Quaternion.stdUpperHalfRep s‖ ^ 2 = ‖s‖ ^ 2 := by
        have hn1 : Quaternion.normSq ((Quaternion.stdUpperHalfRep s : ℂ) : ℍ[ℝ]) =
            ‖Quaternion.stdUpperHalfRep s‖ ^ 2 := by
          rw [Quaternion.normSq_def', ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp [sq]
        have hn2 : Quaternion.normSq s = ‖s‖ ^ 2 := by
          rw [Quaternion.normSq_eq_norm_mul_self, sq]
        linarith [hns]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    exact ⟨Quaternion.re_stdUpperHalfRep s, hnorm, Quaternion.im_stdUpperHalfRep_nonneg s⟩
  rcases lt_trichotomy Δ 0 with hΔ_neg | hΔ_zero | hΔ_pos
  · have hsgn_del : Real.sign Δ = -1 := Real.sign_of_neg hΔ_neg
    have hbd : |α| + Real.sqrt (-Δ) ≤ 2 := hneg_bd hΔ_neg
    have h4_le : α ^ 2 + Δ ≤ 4 := by
      have hα_le : |α| ≤ 2 := by linarith [Real.sqrt_nonneg (-Δ)]
      have hα_sq : α ^ 2 ≤ 4 := by nlinarith [sq_abs α, abs_le.mp hα_le]
      linarith
    have hX'_eq : X' = 1 := by
      have hrad : ((α ^ 2 + Δ - 4) ^ 2 + 8 * Δ * (Real.sign Δ + 1)) = (4 - (α ^ 2 + Δ)) ^ 2 := by
        rw [hsgn_del]; ring
      dsimp [X', u11hSpecX, α, Δ]
      rw [hrad, Real.sqrt_sq (by linarith)]
      ring
    have hV_eq : Real.sqrt (2 * X' - 2 - Δ) = Real.sqrt (-Δ) := by
      rw [hX'_eq]; ring_nf
    have hU_eq : Real.sqrt (X' ^ 2 - 1) = 0 := by
      rw [hX'_eq]; norm_num
    have h_sg_or : ∀ r : ℝ,
        (r = (α + sg * Real.sqrt (-Δ)) / 2 ∨ r = (α - sg * Real.sqrt (-Δ)) / 2) ↔
          (r = (α + Real.sqrt (-Δ)) / 2 ∨ r = (α - Real.sqrt (-Δ)) / 2) := fun r ↦ by
      dsimp [sg]; split_ifs
      · simp
      · simp only [neg_one_mul, sub_neg_eq_add]; exact or_comm
    ext s
    rw [mem_rightEigenvalues_iff_root_palindromic_u11h hT s, Set.mem_ofPred_eq, hV_eq, hU_eq,
      hX'_eq, add_zero, sub_zero]
    have h_lhs_rw :
        ((s.re = (α + sg * Real.sqrt (-Δ)) / 2 ∧ ‖s‖ ^ 2 = 1) ∨
          (s.re = (α - sg * Real.sqrt (-Δ)) / 2 ∧ ‖s‖ ^ 2 = 1)) ↔
        ((s.re = (α + Real.sqrt (-Δ)) / 2 ∨ s.re = (α - Real.sqrt (-Δ)) / 2) ∧ ‖s‖ ^ 2 = 1) := by
      rw [or_and_right.symm, h_sg_or s.re]
    rw [h_lhs_rw]
    obtain ⟨hre_z, hnorm_z, _⟩ := hsim_z s
    have h_fac : ∀ z : ℂ, (z + z⁻¹ - (α : ℂ)) ^ 2 + (Δ : ℂ) = 0 ↔
        (z + z⁻¹ = ((α + Real.sqrt (-Δ) : ℝ) : ℂ) ∨
          z + z⁻¹ = ((α - Real.sqrt (-Δ) : ℝ) : ℂ)) := fun z ↦ by
      have hsq : ((Real.sqrt (-Δ) : ℝ) : ℂ) ^ 2 = -(Δ : ℂ) := by
        exact_mod_cast Real.sq_sqrt (by linarith : 0 ≤ -Δ)
      have heq : (z + z⁻¹ - (α : ℂ)) ^ 2 + (Δ : ℂ) =
          (z + z⁻¹ - ((α + Real.sqrt (-Δ) : ℝ) : ℂ)) *
            (z + z⁻¹ - ((α - Real.sqrt (-Δ) : ℝ) : ℂ)) := by
        push_cast; linear_combination hsq
      rw [heq, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    have hu_pos_sq : (α + Real.sqrt (-Δ)) ^ 2 ≤ 4 := by
      have h1 : |α + Real.sqrt (-Δ)| ≤ 2 :=
        (abs_add_le _ _).trans (by rwa [abs_of_nonneg (Real.sqrt_nonneg _)])
      nlinarith [abs_le.mp h1]
    have hu_neg_sq : (α - Real.sqrt (-Δ)) ^ 2 ≤ 4 := by
      have h1 : |α - Real.sqrt (-Δ)| ≤ 2 := by
        have htri : |α - Real.sqrt (-Δ)| ≤ |α| + |Real.sqrt (-Δ)| := abs_sub _ _
        have hsqn : |Real.sqrt (-Δ)| = Real.sqrt (-Δ) := abs_of_nonneg (Real.sqrt_nonneg _)
        linarith
      nlinarith [abs_le.mp h1]
    change (Quaternion.stdUpperHalfRep s ≠ 0 ∧
        (Quaternion.stdUpperHalfRep s + (Quaternion.stdUpperHalfRep s)⁻¹ - (α : ℂ)) ^ 2 +
          (Δ : ℂ) = 0) ↔ _
    rw [h_fac]
    constructor
    · rintro ⟨hz0, hz | hz⟩
      · obtain ⟨_, hz1, hzre⟩ | hbad :=
            (complex_inv_add_self_eq_real_iff hz0 (α + Real.sqrt (-Δ))).mp hz
        · exact ⟨Or.inl (by linarith), by rw [← hnorm_z, hz1, one_pow]⟩
        · exfalso; linarith [hbad.1, hu_pos_sq]
      · obtain ⟨_, hz1, hzre⟩ | hbad :=
            (complex_inv_add_self_eq_real_iff hz0 (α - Real.sqrt (-Δ))).mp hz
        · exact ⟨Or.inr (by linarith), by rw [← hnorm_z, hz1, one_pow]⟩
        · exfalso; linarith [hbad.1, hu_neg_sq]
    · rintro ⟨hsre | hsre, hs1⟩
      · have hz1 : ‖Quaternion.stdUpperHalfRep s‖ = 1 := by
          rw [hnorm_z]; exact (quat_norm_eq_one_iff s).mpr hs1
        have hz0 : Quaternion.stdUpperHalfRep s ≠ 0 := norm_ne_zero_iff.mp (by rw [hz1]; norm_num)
        exact ⟨hz0, Or.inl ((complex_inv_add_self_eq_real_iff hz0 _).mpr
          (Or.inl ⟨hu_pos_sq, hz1, by linarith⟩))⟩
      · have hz1 : ‖Quaternion.stdUpperHalfRep s‖ = 1 := by
          rw [hnorm_z]; exact (quat_norm_eq_one_iff s).mpr hs1
        have hz0 : Quaternion.stdUpperHalfRep s ≠ 0 := norm_ne_zero_iff.mp (by rw [hz1]; norm_num)
        exact ⟨hz0, Or.inr ((complex_inv_add_self_eq_real_iff hz0 _).mpr
          (Or.inl ⟨hu_neg_sq, hz1, by linarith⟩))⟩
  · have hrad : ((α ^ 2 + Δ - 4) ^ 2 + 8 * Δ * (Real.sign Δ + 1)) = (α ^ 2 - 4) ^ 2 := by
      change ((α ^ 2 + deltaExt T - 4) ^ 2 + 8 * deltaExt T * (Real.sign (deltaExt T) + 1)) =
        (α ^ 2 - 4) ^ 2
      rw [show deltaExt T = 0 from hΔ_zero]; ring
    rcases le_or_gt (α ^ 2) 4 with hα4 | hα4
    · have hX'_eq : X' = 1 := by
        dsimp [X', u11hSpecX, α]
        have h4 : |α ^ 2 - 4| = 4 - α ^ 2 := by
          rw [abs_of_nonpos (sub_nonpos.mpr hα4)]; ring
        rw [hrad, Real.sqrt_sq_eq_abs, h4, show deltaExt T = 0 from hΔ_zero]
        ring
      have hV_eq : Real.sqrt (2 * X' - 2 - Δ) = 0 := by
        rw [hX'_eq, hΔ_zero]; norm_num
      have hU_eq : Real.sqrt (X' ^ 2 - 1) = 0 := by
        rw [hX'_eq]; norm_num
      ext s
      rw [mem_rightEigenvalues_iff_root_palindromic_u11h hT s, Set.mem_ofPred_eq, hV_eq, hU_eq,
        hX'_eq, mul_zero, add_zero, sub_zero]
      simp only [add_zero, sub_zero, or_self]
      obtain ⟨hre_z, hnorm_z, _⟩ := hsim_z s
      have hΔC : ((deltaExt T : ℝ) : ℂ) = 0 := by simp [show deltaExt T = 0 from hΔ_zero]
      change (Quaternion.stdUpperHalfRep s ≠ 0 ∧
          (Quaternion.stdUpperHalfRep s + (Quaternion.stdUpperHalfRep s)⁻¹ - (α : ℂ)) ^ 2 +
            ((deltaExt T : ℝ) : ℂ) = 0) ↔ _
      rw [hΔC, add_zero, sq_eq_zero_iff, sub_eq_zero]
      constructor
      · rintro ⟨hz0, hz⟩
        obtain ⟨_, hz1, hzre⟩ | hbad := (complex_inv_add_self_eq_real_iff hz0 α).mp hz
        · exact ⟨by linarith, by rw [← hnorm_z, hz1, one_pow]⟩
        · exfalso; linarith [hbad.1, hα4]
      · rintro ⟨hsre, hs1⟩
        have hz1 : ‖Quaternion.stdUpperHalfRep s‖ = 1 := by
          rw [hnorm_z]; exact (quat_norm_eq_one_iff s).mpr hs1
        have hz0 : Quaternion.stdUpperHalfRep s ≠ 0 := norm_ne_zero_iff.mp (by rw [hz1]; norm_num)
        exact ⟨hz0, (complex_inv_add_self_eq_real_iff hz0 α).mpr
          (Or.inl ⟨hα4, hz1, by linarith⟩)⟩
    · have hX'_eq : X' = α ^ 2 / 2 - 1 := by
        dsimp [X', u11hSpecX, α]
        have h4 : |α ^ 2 - 4| = α ^ 2 - 4 := abs_of_nonneg (sub_nonneg.mpr hα4.le)
        rw [hrad, Real.sqrt_sq_eq_abs, h4, show deltaExt T = 0 from hΔ_zero]
        ring
      have hV_eq : Real.sqrt (2 * X' - 2 - Δ) = Real.sqrt (α ^ 2 - 4) := by
        rw [hX'_eq, hΔ_zero]; ring_nf
      have hU_eq : Real.sqrt (X' ^ 2 - 1) = (|α| / 2) * Real.sqrt (α ^ 2 - 4) := by
        have h1 : X' ^ 2 - 1 = (|α| / 2) ^ 2 * (α ^ 2 - 4) := by
          rw [hX'_eq, div_pow, sq_abs]; ring
        rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      let R : ℝ := Real.sqrt (α ^ 2 - 4)
      have hR_sq : R ^ 2 = α ^ 2 - 4 := Real.sq_sqrt (by linarith)
      have hX_plus_U : X' + Real.sqrt (X' ^ 2 - 1) = ((|α| + R) / 2) ^ 2 := by
        have h1 : α ^ 2 / 2 - 1 + |α| / 2 * R = ((|α| + R) / 2) ^ 2 := by
          calc
            α ^ 2 / 2 - 1 + |α| / 2 * R
              = (α ^ 2 + 2 * |α| * R + (α ^ 2 - 4)) / 4 := by ring
            _ = (|α| ^ 2 + 2 * |α| * R + R ^ 2) / 4 := by rw [sq_abs, hR_sq]
            _ = ((|α| + R) / 2) ^ 2 := by ring
        rw [hU_eq, hX'_eq]
        exact h1
      have hX_minus_U : X' - Real.sqrt (X' ^ 2 - 1) = ((|α| - R) / 2) ^ 2 := by
        have h1 : α ^ 2 / 2 - 1 - |α| / 2 * R = ((|α| - R) / 2) ^ 2 := by
          calc
            α ^ 2 / 2 - 1 - |α| / 2 * R
              = (α ^ 2 - 2 * |α| * R + (α ^ 2 - 4)) / 4 := by ring
            _ = (|α| ^ 2 - 2 * |α| * R + R ^ 2) / 4 := by rw [sq_abs, hR_sq]
            _ = ((|α| - R) / 2) ^ 2 := by ring
        rw [hU_eq, hX'_eq]
        exact h1
      have h_plus_val : (α + sg * R) / 2 =
          if 0 ≤ α then (α + R) / 2 else (α - R) / 2 := by
        dsimp [sg]; split_ifs <;> ring
      have h_minus_val : (α - sg * R) / 2 =
          if 0 ≤ α then (α - R) / 2 else (α + R) / 2 := by
        dsimp [sg]; split_ifs <;> ring
      have h_plus_norm : ((|α| + R) / 2) ^ 2 =
          (if 0 ≤ α then ((α + R) / 2) ^ 2 else ((α - R) / 2) ^ 2) := by
        split_ifs with hα
        · rw [abs_of_nonneg hα]
        · rw [abs_of_neg (not_le.mp hα)]; ring
      have h_minus_norm : ((|α| - R) / 2) ^ 2 =
          (if 0 ≤ α then ((α - R) / 2) ^ 2 else ((α + R) / 2) ^ 2) := by
        split_ifs with hα
        · rw [abs_of_nonneg hα]
        · rw [abs_of_neg (not_le.mp hα)]; ring
      ext s
      rw [mem_rightEigenvalues_iff_root_palindromic_u11h hT s, Set.mem_ofPred_eq, hV_eq]
      obtain ⟨hre_z, hnorm_z, _⟩ := hsim_z s
      have hΔC : ((deltaExt T : ℝ) : ℂ) = 0 := by simp [show deltaExt T = 0 from hΔ_zero]
      change (Quaternion.stdUpperHalfRep s ≠ 0 ∧
          (Quaternion.stdUpperHalfRep s + (Quaternion.stdUpperHalfRep s)⁻¹ - (α : ℂ)) ^ 2 +
            ((deltaExt T : ℝ) : ℂ) = 0) ↔ _
      rw [hΔC, add_zero, sq_eq_zero_iff, sub_eq_zero]
      have h_re_only : ∀ (z : ℂ) (r : ℝ),
          (z.im = 0 ∧ z.re = r) ↔ (z.re = r ∧ ‖z‖ ^ 2 = r ^ 2) := fun z r ↦ by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
        constructor
        · rintro ⟨hi, hr⟩; rw [hi, hr]; simp
        · rintro ⟨hr, hn⟩
          have h1 : z.im ^ 2 = 0 := by rw [hr] at hn; linarith
          exact ⟨sq_eq_zero_iff.mp h1, hr⟩
      rw [hX_plus_U, hX_minus_U]
      have h_lhs_rw :
          ((s.re = (α + sg * R) / 2 ∧ ‖s‖ ^ 2 = ((|α| + R) / 2) ^ 2) ∨
            (s.re = (α - sg * R) / 2 ∧ ‖s‖ ^ 2 = ((|α| - R) / 2) ^ 2)) ↔
          ((s.re = (α + R) / 2 ∧ ‖s‖ ^ 2 = ((α + R) / 2) ^ 2) ∨
            (s.re = (α - R) / 2 ∧ ‖s‖ ^ 2 = ((α - R) / 2) ^ 2)) := by
        rw [h_plus_val, h_minus_val, h_plus_norm, h_minus_norm]
        split_ifs
        · rfl
        · exact or_comm
      change _ ↔ ((s.re = (α + sg * R) / 2 ∧ ‖s‖ ^ 2 = ((|α| + R) / 2) ^ 2) ∨
        (s.re = (α - sg * R) / 2 ∧ ‖s‖ ^ 2 = ((|α| - R) / 2) ^ 2))
      rw [h_lhs_rw]
      constructor
      · rintro ⟨hz0, hz⟩
        have hcomp := (complex_inv_add_self_eq_real_iff hz0 α).mp hz
        rcases hcomp with hbad | ⟨hα4', him, hzre | hzre⟩
        · exfalso; linarith [hbad.1, hα4]
        · refine Or.inl ?_
          have h1 := (h_re_only (Quaternion.stdUpperHalfRep s) ((α + R) / 2)).mp ⟨him, hzre⟩
          exact ⟨by linarith, by rw [← hnorm_z]; exact h1.2⟩
        · refine Or.inr ?_
          have h1 := (h_re_only (Quaternion.stdUpperHalfRep s) ((α - R) / 2)).mp ⟨him, hzre⟩
          exact ⟨by linarith, by rw [← hnorm_z]; exact h1.2⟩
      · rintro (⟨hr, hn⟩ | ⟨hr, hn⟩)
        · have hz_eq : (Quaternion.stdUpperHalfRep s).im = 0 ∧
              (Quaternion.stdUpperHalfRep s).re = (α + R) / 2 :=
            (h_re_only _ _).mpr ⟨by linarith, by rw [hnorm_z]; exact hn⟩
          have hz_ne : Quaternion.stdUpperHalfRep s ≠ 0 := by
            intro h0
            have hzero : (α + R) / 2 = 0 := by rw [← hz_eq.2, h0, Complex.zero_re]
            have hprod : (α + R) * (α - R) = 4 := by
              calc (α + R) * (α - R) = α ^ 2 - R ^ 2 := by ring
              _ = 4 := by rw [hR_sq]; ring
            rw [show α + R = 0 by linarith, zero_mul] at hprod
            norm_num at hprod
          exact ⟨hz_ne, (complex_inv_add_self_eq_real_iff hz_ne α).mpr
            (Or.inr ⟨hα4, hz_eq.1, Or.inl hz_eq.2⟩)⟩
        · have hz_eq : (Quaternion.stdUpperHalfRep s).im = 0 ∧
              (Quaternion.stdUpperHalfRep s).re = (α - R) / 2 :=
            (h_re_only _ _).mpr ⟨by linarith, by rw [hnorm_z]; exact hn⟩
          have hz_ne : Quaternion.stdUpperHalfRep s ≠ 0 := by
            intro h0
            have hzero : (α - R) / 2 = 0 := by rw [← hz_eq.2, h0, Complex.zero_re]
            have hprod : (α + R) * (α - R) = 4 := by
              calc (α + R) * (α - R) = α ^ 2 - R ^ 2 := by ring
              _ = 4 := by rw [hR_sq]; ring
            rw [show α - R = 0 by linarith, mul_zero] at hprod
            norm_num at hprod
          exact ⟨hz_ne, (complex_inv_add_self_eq_real_iff hz_ne α).mpr
            (Or.inr ⟨hα4, hz_eq.1, Or.inr hz_eq.2⟩)⟩
  · have hsgn_del : Real.sign Δ = 1 := Real.sign_of_pos hΔ_pos
    have hX'_eq : X' = (α ^ 2 + Δ + Real.sqrt ((α ^ 2 + Δ - 4) ^ 2 + 16 * Δ)) / 4 := by
      dsimp [X', u11hSpecX, α, Δ]
      rw [hsgn_del]
      ring_nf
    ext s
    rw [mem_rightEigenvalues_iff_root_palindromic_u11h hT s, Set.mem_ofPred_eq, hX'_eq]
    obtain ⟨hre_z, hnorm_z, _⟩ := hsim_z s
    have hiff := complex_inv_add_self_sq_add_pos_iff (z := Quaternion.stdUpperHalfRep s)
    constructor
    · rintro ⟨hz0, hz⟩
      obtain ⟨hn, hr⟩ | ⟨hn, hr⟩ := (hiff hz0 α Δ hΔ_pos).mp hz
      · refine Or.inl ⟨?_, by simpa [hnorm_z] using hn⟩
        simpa [sg, hre_z] using hr
      · refine Or.inr ⟨?_, by simpa [hnorm_z] using hn⟩
        simpa [sg, hre_z] using hr
    · rintro (⟨hr, hn⟩ | ⟨hr, hn⟩)
      · have hz_ne : Quaternion.stdUpperHalfRep s ≠ 0 := by
          intro h0
          set X0 := (α ^ 2 + Δ + Real.sqrt ((α ^ 2 + Δ - 4) ^ 2 + 16 * Δ)) / 4
          have hrad : 0 < (α ^ 2 + Δ - 4) ^ 2 + 16 * Δ := by
            nlinarith [sq_nonneg (α ^ 2 + Δ - 4), hΔ_pos]
          have hX1 : 1 < X0 := by
            have hgt : 4 - (α ^ 2 + Δ) < Real.sqrt ((α ^ 2 + Δ - 4) ^ 2 + 16 * Δ) := by
              by_cases h4 : 4 - (α ^ 2 + Δ) < 0
              · exact h4.trans (Real.sqrt_pos.mpr hrad)
              · apply Real.lt_sqrt_of_sq_lt; nlinarith [hΔ_pos]
            dsimp [X0]; linarith
          have hpos : 0 < X0 + Real.sqrt (X0 ^ 2 - 1) := by
            linarith [Real.sqrt_nonneg (X0 ^ 2 - 1)]
          rw [← hnorm_z, h0, norm_zero, zero_pow two_ne_zero] at hn
          linarith
        have hnr : ‖Quaternion.stdUpperHalfRep s‖ ^ 2 =
            (α ^ 2 + Δ + Real.sqrt ((α ^ 2 + Δ - 4) ^ 2 + 16 * Δ)) / 4 +
              Real.sqrt (((α ^ 2 + Δ + Real.sqrt ((α ^ 2 + Δ - 4) ^ 2 + 16 * Δ)) / 4) ^ 2 - 1) := by
          simpa [hnorm_z] using hn
        have hrr : (Quaternion.stdUpperHalfRep s).re =
            (α + (if 0 ≤ α then 1 else -1) * Real.sqrt
              (2 * ((α ^ 2 + Δ + Real.sqrt ((α ^ 2 + Δ - 4) ^ 2 + 16 * Δ)) / 4) - 2 - Δ)) / 2 := by
          simpa [sg, hre_z] using hr
        exact ⟨hz_ne, (hiff hz_ne α Δ hΔ_pos).mpr (Or.inl ⟨hnr, hrr⟩)⟩
      · have hz_ne : Quaternion.stdUpperHalfRep s ≠ 0 := by
          intro h0
          set X0 := (α ^ 2 + Δ + Real.sqrt ((α ^ 2 + Δ - 4) ^ 2 + 16 * Δ)) / 4
          have hrad : 0 < (α ^ 2 + Δ - 4) ^ 2 + 16 * Δ := by
            nlinarith [sq_nonneg (α ^ 2 + Δ - 4), hΔ_pos]
          have hX1 : 1 < X0 := by
            have hgt : 4 - (α ^ 2 + Δ) < Real.sqrt ((α ^ 2 + Δ - 4) ^ 2 + 16 * Δ) := by
              by_cases h4 : 4 - (α ^ 2 + Δ) < 0
              · exact h4.trans (Real.sqrt_pos.mpr hrad)
              · apply Real.lt_sqrt_of_sq_lt; nlinarith [hΔ_pos]
            dsimp [X0]; linarith
          have hlt : Real.sqrt (X0 ^ 2 - 1) < X0 := by
            have hlt_sq : X0 ^ 2 - 1 < X0 ^ 2 := by linarith
            calc Real.sqrt (X0 ^ 2 - 1) < Real.sqrt (X0 ^ 2) :=
                Real.sqrt_lt_sqrt (by nlinarith [hX1]) hlt_sq
              _ = X0 := Real.sqrt_sq (by linarith : 0 ≤ X0)
          rw [← hnorm_z, h0, norm_zero, zero_pow two_ne_zero] at hn
          linarith
        have hnr : ‖Quaternion.stdUpperHalfRep s‖ ^ 2 =
            (α ^ 2 + Δ + Real.sqrt ((α ^ 2 + Δ - 4) ^ 2 + 16 * Δ)) / 4 -
              Real.sqrt (((α ^ 2 + Δ + Real.sqrt ((α ^ 2 + Δ - 4) ^ 2 + 16 * Δ)) / 4) ^ 2 - 1) := by
          simpa [hnorm_z] using hn
        have hrr : (Quaternion.stdUpperHalfRep s).re =
            (α - (if 0 ≤ α then 1 else -1) * Real.sqrt
              (2 * ((α ^ 2 + Δ + Real.sqrt ((α ^ 2 + Δ - 4) ^ 2 + 16 * Δ)) / 4) - 2 - Δ)) / 2 := by
          simpa [sg, hre_z] using hr
        exact ⟨hz_ne, (hiff hz_ne α Δ hΔ_pos).mpr (Or.inr ⟨hnr, hrr⟩)⟩

/-- Right eigenvalue set in the conjugate-symmetric off-diagonal Cao–Parker–Wang branch
($b = \overline{c}$ and $c \neq 0$) for
$T = \begin{bmatrix} a & \overline{c} \\ c & d \end{bmatrix} \in U(1,1;\mathbb{H})$:
* if $d_0^2 = 1$, $\sigma_R(T) = \{s \in \mathbb{H} \mid s = d_0\}$;
* if $d_0^2 > 1$, $\sigma_R(T) = \{s \in \mathbb{H} \mid s = d_0 + \sqrt{d_0^2 - 1} \vee
  s = d_0 - \sqrt{d_0^2 - 1}\}$;
* if $d_0^2 < 1$, $\sigma_R(T) = \{s \in \mathbb{H} \mid s_0 = d_0 \wedge \|s\| = 1\}$. -/
theorem rightEigenvalues_u11h_branch_II {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsJUnitaryQuat T) (hbc : T 0 1 = star (T 1 0)) (hc : T 1 0 ≠ 0) :
    ((T 1 1).re ^ 2 = 1 →
      T.rightEigenvalues = { s : ℍ[ℝ] | s = (((T 1 1).re : ℝ) : ℍ[ℝ]) }) ∧
    (1 < (T 1 1).re ^ 2 →
      T.rightEigenvalues =
        { s : ℍ[ℝ] |
          s = (((T 1 1).re + Real.sqrt ((T 1 1).re ^ 2 - 1) : ℝ) : ℍ[ℝ]) ∨
            s = (((T 1 1).re - Real.sqrt ((T 1 1).re ^ 2 - 1) : ℝ) : ℍ[ℝ]) }) ∧
    ((T 1 1).re ^ 2 < 1 →
      T.rightEigenvalues = { s : ℍ[ℝ] | s.re = (T 1 1).re ∧ ‖s‖ = 1 }) := by
  have ha_eq_d : (T 0 0).re = (T 1 1).re :=
    re_diag_eq_of_isJUnitaryQuat_of_eq_star hT hbc hc
  have hΔ0 : deltaExt T = 0 := (deltaExt_four_cases hT).2.2.1 ⟨hbc, hc⟩
  have hα : (T 0 0).re + (T 1 1).re = 2 * (T 1 1).re := by linarith
  have hsgn0 : Real.sign (deltaExt T) = 0 := by rw [hΔ0, Real.sign_zero]
  have huniv := rightEigenvalues_u11h_unified hT
  have h_real_of_norm_sq : ∀ (s : ℍ[ℝ]) (r : ℝ),
      s.re = r ∧ ‖s‖ ^ 2 = r ^ 2 ↔ s = (r : ℍ[ℝ]) := fun s r ↦ by
    constructor
    · rintro ⟨hre, hns⟩
      rw [quat_norm_sq_eq', hre] at hns
      have hi : s.imI = 0 := by nlinarith [sq_nonneg s.imI, sq_nonneg s.imJ, sq_nonneg s.imK]
      have hj : s.imJ = 0 := by nlinarith [sq_nonneg s.imI, sq_nonneg s.imJ, sq_nonneg s.imK]
      have hk : s.imK = 0 := by nlinarith [sq_nonneg s.imI, sq_nonneg s.imJ, sq_nonneg s.imK]
      ext <;> simp [hre, hi, hj, hk]
    · rintro rfl
      refine ⟨by simp, ?_⟩
      rw [quat_norm_sq_eq']; simp
  refine ⟨?_, ?_, ?_⟩
  · intro hd1
    have hX' : u11hSpecX T = 1 := by
      rw [u11hSpecX_def, hα, show deltaExt T = 0 from hΔ0, Real.sign_zero]
      have hsq : (2 * (T 1 1).re) ^ 2 = 4 := by nlinarith [hd1]
      rw [hsq]
      norm_num
    rw [huniv]
    ext s
    simp only [Set.mem_ofPred_eq, hα, hΔ0, hX']
    simp only [show (2 * 1 - 2 - 0 : ℝ) = 0 by norm_num, Real.sqrt_zero, mul_zero, add_zero,
      sub_zero, show (1 : ℝ) ^ 2 - 1 = 0 by norm_num, or_self]
    rw [show 2 * (T 1 1).re / 2 = (T 1 1).re by ring]
    have hfin : (s.re = (T 1 1).re ∧ ‖s‖ ^ 2 = 1) ↔
        (s.re = (T 1 1).re ∧ ‖s‖ ^ 2 = (T 1 1).re ^ 2) := by
      simp only [hd1]
    exact hfin.trans (h_real_of_norm_sq s (T 1 1).re)
  · intro hd1
    set d0 : ℝ := (T 1 1).re
    set R : ℝ := Real.sqrt (d0 ^ 2 - 1)
    have hR_sq : R ^ 2 = d0 ^ 2 - 1 := Real.sq_sqrt (by linarith)
    have hX' : u11hSpecX T = 2 * d0 ^ 2 - 1 := by
      rw [u11hSpecX_def, hα, show deltaExt T = 0 from hΔ0, Real.sign_zero]
      have hsq : Real.sqrt (((2 * d0) ^ 2 + 0 - 4) ^ 2 + 8 * 0 * (0 + 1)) = 4 * (d0 ^ 2 - 1) := by
        rw [show ((2 * d0) ^ 2 + 0 - 4) ^ 2 + 8 * 0 * (0 + 1) = (4 * (d0 ^ 2 - 1)) ^ 2 by ring,
          Real.sqrt_sq (by linarith)]
      rw [hsq]
      ring
    have hV : Real.sqrt (2 * (2 * d0 ^ 2 - 1) - 2 - 0) = 2 * R := by
      rw [show 2 * (2 * d0 ^ 2 - 1) - 2 - 0 = 2 ^ 2 * (d0 ^ 2 - 1) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hU : Real.sqrt ((2 * d0 ^ 2 - 1) ^ 2 - 1) = 2 * |d0| * R := by
      rw [show (2 * d0 ^ 2 - 1) ^ 2 - 1 = (2 * |d0|) ^ 2 * (d0 ^ 2 - 1) by
        rw [mul_pow, sq_abs]; ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hplus : 2 * d0 ^ 2 - 1 + 2 * |d0| * R = (|d0| + R) ^ 2 := by
      calc
        2 * d0 ^ 2 - 1 + 2 * |d0| * R = d0 ^ 2 + 2 * |d0| * R + (d0 ^ 2 - 1) := by ring
        _ = |d0| ^ 2 + 2 * |d0| * R + R ^ 2 := by rw [sq_abs, hR_sq]
        _ = (|d0| + R) ^ 2 := by ring
    have hminus : 2 * d0 ^ 2 - 1 - 2 * |d0| * R = (|d0| - R) ^ 2 := by
      calc
        2 * d0 ^ 2 - 1 - 2 * |d0| * R = d0 ^ 2 - 2 * |d0| * R + (d0 ^ 2 - 1) := by ring
        _ = |d0| ^ 2 - 2 * |d0| * R + R ^ 2 := by rw [sq_abs, hR_sq]
        _ = (|d0| - R) ^ 2 := by ring
    rw [huniv]
    ext s
    simp only [Set.mem_ofPred_eq, hα, hΔ0, hX']
    rw [hV, hU, hplus, hminus]
    by_cases hd0 : 0 ≤ d0
    · have h2d0 : 0 ≤ 2 * d0 := by linarith
      simp only [h2d0, ↓reduceIte, abs_of_nonneg hd0, one_mul]
      rw [show (2 * d0 + 2 * R) / 2 = d0 + R by ring,
        show (2 * d0 - 2 * R) / 2 = d0 - R by ring]
      rw [h_real_of_norm_sq s (d0 + R), h_real_of_norm_sq s (d0 - R)]
    · have h2d0 : ¬ 0 ≤ 2 * d0 := by linarith
      simp only [h2d0, ↓reduceIte, abs_of_neg (not_le.mp hd0), neg_one_mul]
      rw [show (2 * d0 + -(2 * R)) / 2 = d0 - R by ring,
        show (2 * d0 - -(2 * R)) / 2 = d0 + R by ring,
        show (-d0 + R) ^ 2 = (d0 - R) ^ 2 by ring,
        show (-d0 - R) ^ 2 = (d0 + R) ^ 2 by ring]
      rw [h_real_of_norm_sq s (d0 - R), h_real_of_norm_sq s (d0 + R)]
      exact or_comm
  · intro hd1
    have hX' : u11hSpecX T = 1 := by
      rw [u11hSpecX_def, hα, show deltaExt T = 0 from hΔ0, Real.sign_zero]
      have hsq : Real.sqrt (((2 * (T 1 1).re) ^ 2 + 0 - 4) ^ 2 + 8 * 0 * (0 + 1)) =
          4 - (2 * (T 1 1).re) ^ 2 := by
        rw [show ((2 * (T 1 1).re) ^ 2 + 0 - 4) ^ 2 + 8 * 0 * (0 + 1) =
          (4 - (2 * (T 1 1).re) ^ 2) ^ 2 by ring, Real.sqrt_sq (by nlinarith)]
      rw [hsq]
      ring
    rw [huniv]
    ext s
    simp only [Set.mem_ofPred_eq, hα, hΔ0, hX']
    simp only [show (2 * 1 - 2 - 0 : ℝ) = 0 by norm_num, Real.sqrt_zero, mul_zero, add_zero,
      sub_zero, show (1 : ℝ) ^ 2 - 1 = 0 by norm_num, or_self]
    rw [show 2 * (T 1 1).re / 2 = (T 1 1).re by ring, quat_norm_eq_one_iff s]

/-- Compound loxodromic counterexample ($\triangle(T) > 0$, $a_0 + d_0 < 0$) showing that omitting
$\mathrm{sgn}(a_0 + d_0)$ in the real-part pairing fails:
for $T = \begin{bmatrix} -2\mathbf{i} & \sqrt{3} \\ \sqrt{3}\mathbf{i} & -2 \end{bmatrix}
\in U(1,1;\mathbb{H})$, we have $b \neq \overline{c} \neq 0$, $\triangle(T) = 2 > 0$,
$a_0 + d_0 = -2 < 0$, and $X'(T) = 3$, yet the element
$s_+ = (-1 + 1/\sqrt{2}) + \mathbf{i}\,\sqrt{(3 + 2\sqrt{2}) - (-1 + 1/\sqrt{2})^2}$ satisfying
$s_0 = \frac{1}{2}((a_0+d_0) + \sqrt{2X'-2-\triangle})$ and $\|s\|^2 = X' + \sqrt{(X')^2 - 1}$
is **not** in $\sigma_R(T)$ (the actual eigenvalue with $s_0 = -1 + 1/\sqrt{2}$ has
$\|s\|^2 = 3 - 2\sqrt{2} = X' - \sqrt{(X')^2 - 1}$). -/
theorem u11h_unified_sign_erratum_witness :
    let qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
    let r3 : ℝ := Real.sqrt 3
    let r2 : ℝ := Real.sqrt 2
    let T : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
      !![(-2 : ℝ) • qi, (r3 : ℍ[ℝ]); r3 • qi, (-2 : ℍ[ℝ])]
    let sBad : ℍ[ℝ] :=
      ⟨-1 + r2 / 2, Real.sqrt (3 + 2 * r2 - (-1 + r2 / 2) ^ 2), 0, 0⟩
    IsJUnitaryQuat T ∧ T 0 1 ≠ star (T 1 0) ∧ T 1 0 ≠ 0 ∧
      (T 0 0).re + (T 1 1).re = -2 ∧ deltaExt T = 2 ∧ u11hSpecX T = 3 ∧
      sBad.re = (((T 0 0).re + (T 1 1).re) + Real.sqrt (2 * u11hSpecX T - 2 - deltaExt T)) / 2 ∧
      ‖sBad‖ ^ 2 = u11hSpecX T + Real.sqrt (u11hSpecX T ^ 2 - 1) ∧
      sBad ∉ T.rightEigenvalues := by
  intro qi r3 r2 T sBad
  have hsq3 : r3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq2 : r2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr2_pos : 0 < r2 := Real.sqrt_pos.mpr (by norm_num)
  have hr3_pos : 0 < r3 := Real.sqrt_pos.mpr (by norm_num)
  have htwo : (2 : ℍ[ℝ]) = ((2 : ℝ) : ℍ[ℝ]) := rfl
  have hT_unit : IsJUnitaryQuat T := by
    rw [isJUnitaryQuat_iff_entry_conditions]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), quat_norm_sq_eq', quat_norm_sq_eq']
      simp [T, qi, htwo]
    · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), quat_norm_sq_eq', quat_norm_sq_eq']
      simp [T, qi, hsq3]
    · rw [quat_norm_sq_eq', quat_norm_sq_eq']
      simp [T, qi, hsq3]; norm_num
    · (ext <;> simp [T, qi, htwo]); ring
    · (ext <;> simp [T, qi, htwo]); ring
  have hbc : T 0 1 ≠ star (T 1 0) := by
    intro h0
    have hbad : r3 = 0 := by simpa [T, qi] using congrArg QuaternionAlgebra.re h0
    linarith [hr3_pos]
  have hc : T 1 0 ≠ 0 := by
    intro h0
    have hbad : r3 = 0 := by simpa [T, qi] using congrArg QuaternionAlgebra.imI h0
    linarith [hr3_pos]
  have htr : (T 0 0).re + (T 1 1).re = -2 := by simp [T, qi, htwo]
  have hdel : deltaExt T = 2 := by
    rw [deltaExt_def]
    have hnorm_diff : ‖T 0 1 - star (T 1 0)‖ ^ 2 = 6 := by
      rw [quat_norm_sq_eq']
      simp [T, qi]
      linarith [hsq3]
    have hdiff_re : ((T 0 0).re - (T 1 1).re) ^ 2 = 4 := by
      simp [T, qi, htwo]; norm_num
    linarith
  have hX : u11hSpecX T = 3 := by
    rw [u11hSpecX_def, htr, hdel, Real.sign_of_pos (by norm_num)]
    have hsq36 : Real.sqrt 36 = 6 := by
      rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [show ((-2 : ℝ) ^ 2 + 2 - 4) ^ 2 + 8 * 2 * (1 + 1) = 36 by norm_num, hsq36]
    norm_num
  have hrad_pos : 0 ≤ 3 + 2 * r2 - (-1 + r2 / 2) ^ 2 := by
    nlinarith [hsq2, hr2_pos]
  have hs_re : sBad.re = (((T 0 0).re + (T 1 1).re) +
      Real.sqrt (2 * u11hSpecX T - 2 - deltaExt T)) / 2 := by
    rw [htr, hdel, hX]
    dsimp [sBad, r2]
    ring_nf
  have hs_norm : ‖sBad‖ ^ 2 = u11hSpecX T + Real.sqrt (u11hSpecX T ^ 2 - 1) := by
    rw [quat_norm_sq_eq', hX]
    simp only [sBad, Real.sq_sqrt hrad_pos, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    have h8 : Real.sqrt (3 ^ 2 - 1) = 2 * r2 := by
      rw [show (3 : ℝ) ^ 2 - 1 = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [h8]
    ring
  have hs_not : sBad ∉ T.rightEigenvalues := by
    rw [rightEigenvalues_u11h_unified hT_unit]
    simp only [Set.mem_ofPred_eq, htr, hdel, hX]
    have hsg : (if 0 ≤ (-2 : ℝ) then (1 : ℝ) else -1) = -1 := by norm_num
    have h8 : Real.sqrt (3 ^ 2 - 1) = 2 * r2 := by
      rw [show (3 : ℝ) ^ 2 - 1 = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [hsg]
    simp only [show (2 * 3 - 2 - 2 : ℝ) = 2 by norm_num, h8, hs_norm, hX]
    dsimp [sBad]
    rintro (⟨hre, _⟩ | ⟨_, hnorm⟩)
    · linarith [hr2_pos]
    · linarith [hr2_pos]
  exact ⟨hT_unit, hbc, hc, htr, hdel, hX, hs_re, hs_norm, hs_not⟩

/-- Conjugate-symmetric loxodromic counterexample ($b = \overline{c} \neq 0$, $\triangle(T) = 0$,
$a_0 + d_0 < -2$) showing that omitting $\mathrm{sgn}(a_0 + d_0)$ in the unified right-spectrum
formula fails:
for $T = \begin{bmatrix} -\sqrt{2} & 1 \\ 1 & -\sqrt{2} \end{bmatrix} \in U(1,1;\mathbb{H})$,
we have $b = \overline{c} \neq 0$, $a_0 + d_0 = -2\sqrt{2} < 0$, $\triangle(T) = 0$, $X'(T) = 3$,
and $\sigma_R(T) = \{-\sqrt{2} + 1,\; -\sqrt{2} - 1\}$; yet the `(+, +)` element
$s_+ = (-\sqrt{2} + 1) + \mathbf{i}\sqrt{(3 + 2\sqrt{2}) - (-\sqrt{2} + 1)^2}$ satisfying
$s_0 = \frac{1}{2}((a_0 + d_0) + \sqrt{2X' - 2 - \triangle(T)})$ and
$\|s\|^2 = X' + \sqrt{(X')^2 - 1}$ is **not** in $\sigma_R(T)$ (the eigenvalue with
$s_0 = -\sqrt{2} + 1$ has norm squared $3 - 2\sqrt{2} = X' - \sqrt{(X')^2 - 1}$). -/
theorem u11h_unified_caseII_sign_erratum_witness :
    let r2 : ℝ := Real.sqrt 2
    let T : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
      !![((-r2 : ℝ) : ℍ[ℝ]), 1; 1, ((-r2 : ℝ) : ℍ[ℝ])]
    let sBad : ℍ[ℝ] :=
      ⟨-r2 + 1, Real.sqrt ((3 + 2 * r2) - (-r2 + 1) ^ 2), 0, 0⟩
    IsJUnitaryQuat T ∧ T 0 1 = star (T 1 0) ∧ T 1 0 ≠ 0 ∧
      (T 0 0).re + (T 1 1).re = -(2 * r2) ∧ deltaExt T = 0 ∧ u11hSpecX T = 3 ∧
      T.rightEigenvalues =
        ({(((-r2 + 1 : ℝ) : ℍ[ℝ])), (((-r2 - 1 : ℝ) : ℍ[ℝ]))} : Set ℍ[ℝ]) ∧
      sBad.re =
        (((T 0 0).re + (T 1 1).re) + Real.sqrt (2 * u11hSpecX T - 2 - deltaExt T)) / 2 ∧
      ‖sBad‖ ^ 2 = u11hSpecX T + Real.sqrt (u11hSpecX T ^ 2 - 1) ∧
      sBad ∉ T.rightEigenvalues := by
  intro r2 T sBad
  have hsq2 : r2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr2_pos : 0 < r2 := Real.sqrt_pos.mpr (by norm_num)
  have hT_unit : IsJUnitaryQuat T := by
    rw [isJUnitaryQuat_iff_entry_conditions]
    refine ⟨rfl, by simp [T], ?_, by simp [T], by simp [T]⟩
    rw [quat_norm_sq_eq', quat_norm_sq_eq']
    simp [T, hsq2]
    norm_num
  have hbc : T 0 1 = star (T 1 0) := by simp [T]
  have hc : T 1 0 ≠ 0 := by simp [T]
  have htr : (T 0 0).re + (T 1 1).re = -(2 * r2) := by simp [T]; ring
  have hdel : deltaExt T = 0 := (deltaExt_four_cases hT_unit).2.2.1 ⟨hbc, hc⟩
  have hX : u11hSpecX T = 3 := by
    rw [u11hSpecX_def, htr, hdel, Real.sign_zero]
    have h4 : (-(2 * r2)) ^ 2 = 8 := by nlinarith [hsq2]
    rw [h4]
    have hsq16 : Real.sqrt ((8 + 0 - 4) ^ 2 + 8 * 0 * (0 + 1)) = 4 := by
      rw [show ((8 : ℝ) + 0 - 4) ^ 2 + 8 * 0 * (0 + 1) = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsq16]
    norm_num
  have hSpec : T.rightEigenvalues =
      ({(((-r2 + 1 : ℝ) : ℍ[ℝ])), (((-r2 - 1 : ℝ) : ℍ[ℝ]))} : Set ℍ[ℝ]) := by
    have hd1 : 1 < (T 1 1).re ^ 2 := by simp [T, hsq2]
    rw [(rightEigenvalues_u11h_branch_II hT_unit hbc hc).2.1 hd1]
    have hre11 : (T 1 1).re = -r2 := by simp [T]
    have hsq1 : Real.sqrt ((T 1 1).re ^ 2 - 1) = 1 := by
      rw [hre11]; simp [hsq2]; norm_num
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, hre11]
    rw [hre11] at hsq1
    rw [hsq1]
  have hrad_pos : 0 ≤ (3 + 2 * r2) - (-r2 + 1) ^ 2 := by nlinarith [hsq2, hr2_pos]
  have hs_re : sBad.re =
      (((T 0 0).re + (T 1 1).re) + Real.sqrt (2 * u11hSpecX T - 2 - deltaExt T)) / 2 := by
    rw [htr, hdel, hX]
    have h4 : Real.sqrt (2 * 3 - 2 - 0) = 2 := by
      rw [show (2 * 3 - 2 - 0 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    dsimp [sBad]
    ring
  have hs_norm : ‖sBad‖ ^ 2 = u11hSpecX T + Real.sqrt (u11hSpecX T ^ 2 - 1) := by
    rw [quat_norm_sq_eq', hX]
    simp only [sBad, Real.sq_sqrt hrad_pos, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    have h8 : Real.sqrt (3 ^ 2 - 1) = 2 * r2 := by
      rw [show (3 : ℝ) ^ 2 - 1 = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [h8]
    ring
  have hs_not : sBad ∉ T.rightEigenvalues := by
    rw [hSpec]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h1 | h2)
    · have him := congrArg QuaternionAlgebra.imI h1
      simp only [sBad, Quaternion.imI_coe] at him
      have hpos : 0 < (3 + 2 * r2) - (-r2 + 1) ^ 2 := by nlinarith [hsq2, hr2_pos]
      have hsq_pos : 0 < Real.sqrt ((3 + 2 * r2) - (-r2 + 1) ^ 2) := Real.sqrt_pos.mpr hpos
      linarith
    · have hre := congrArg QuaternionAlgebra.re h2
      have hre2 : (-r2 + 1 : ℝ) = -r2 - 1 := by
        simpa [sBad] using hre
      linarith
  exact ⟨hT_unit, hbc, hc, htr, hdel, hX, hSpec, hs_re, hs_norm, hs_not⟩

end Section22Spectra

end Papers.arxiv_2306_12052
