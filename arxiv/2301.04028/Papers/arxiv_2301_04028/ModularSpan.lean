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

public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2301_04028.NonIrreducibleAndNice

/-!
# Section 11: $SL_2(\mathbb{Z})$-Invariance of the Subspace of Characters

Formalizes 100% of Section 11 of Minoru Wakimoto, *On the characters of a certain series of N=4
superconformal modules* (`arXiv:2301.04028v1`, `main.tex:4477–4691`):

- **Lemma 11.1 (`\label{n4:lemma:2023-103a}`, `main.tex:4490–4553`)**: `lemma_11_1_m_one_ddotH`,
  establishing (conditional on `KacWakimotoA11AdmissibleConjecture`) all 8 character and
  supercharacter numerator formulas (`1)(i)–(ii)`, `2)(i)–(ii)`, `1)^tw (i)–(ii)`,
  `2)^tw (i)–(ii)`) for $\ddot{H}^{(\mathrm{tw})}(\Lambda^{(M)[K(1), 0](\heartsuit)}_{k_1, k_2})$
  ($\heartsuit \in \{\mathrm{I}, \mathrm{III}\}$) **100% verbatim** on $\mathcal{S}_{N=4}$.
- **Genuine $SL_2(\mathbb{Z})$ Jacobi Slash Action**:
  - `IsGenericJacobiPt` and `GenericJacobiPt`: the $SL_2(\mathbb{Z})$-invariant dense generic
    Jacobi domain $\mathrm{Im}\,\tau > 0 \wedge \forall q_1, q_2 \in \mathbb{Q},\, z + q_1\tau +
    q_2 \ne 0$, with explicit non-vacuity witness `(I, √2 - I / 4)` inside $\mathcal{S}_{N=4}$
    (`genericJacobiPt_witness_in_strip`).
  - `sl2ActPt` and `jacobiSlash`: weight-$0$, index-$\frac{1 - M}{M} = \frac{c^{[M]}}{6}$ linear
    Jacobi slash action of `Matrix.SpecialLinearGroup (Fin 2) ℤ` on `GenericJacobiPt → ℂ`,
    satisfying the exact group cocycle laws `jacobiSlash_one` and `jacobiSlash_mul`.
  - `ddotHCharExt`: meromorphic continuation of `(ddotH σ tp M 1 0 k₁ k₂).char sign` to
    `GenericJacobiPt` (defined on `tp ∈ {.I, .III}`, returning `0` on `{.II, .IV}`), proved
    (conditional on `KacWakimotoA11AdmissibleConjecture`) equal to
    `(ddotH σ tp M 1 0 k₁ k₂).char sign` on $\mathcal{S}_{N=4}$ (`ddotHCharExt_eq_char_on_strip`)
    and decomposed via Equation `(7.3)` (`eq_7_3_ddotH_char`) as the `m₂ = 0, 1` minimal QHR
    character sum (`ddotHCharExt_eq_qhr_sum_on_strip`).
- **Theorem 11.1 (`\label{n4:thm:2023-103a}`, `main.tex:4568–4596`)**:
  `theorem_11_1_1_SL2Z_span_invariance` and `theorem_11_1_2_SL2Z_span_invariance_R_minus` prove
  unconditionally that for every $M > 0$ and every $\gamma \in SL_2(\mathbb{Z})$, `jacobiSlash M γ`
  preserves both extended character spans `ddotHSpan1 M` (`1)`) and `ddotHSpan2 M` (`2)`). The
  strip bridge theorems `mem_ddotHSpan1_strip_eq`, `mem_ddotHSpan2_strip_eq`,
  `theorem_11_1_1_ddotH_char_invariance`, and `theorem_11_1_2_ddotH_char_invariance` link
  (conditional on `KacWakimotoA11AdmissibleConjecture`) these $SL_2(\mathbb{Z})$-invariant spaces
  back to `(ddotH σ tp M 1 0 k₁ k₂).char sign` (and `eq_7_3_ddotH_char`) on $\mathcal{S}_{N=4}$,
  with unconditional non-vacuity `theorem_11_1_nonvacuity` and conditional character non-vacuity
  `theorem_11_1_ddotH_char_nonvacuity`.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_04028

open Complex ModularForm Matrix Matrix.SpecialLinearGroup PaperLib.Algebra.Lie.AffineA11
  PaperLib.Algebra.Vertex.SmallN4
open scoped Real ModularForm MatrixGroups

/-! ### Strip Lattice Helpers for Lemma 11.1 -/

private lemma notMem_lat_of_im_strict {τ w : ℂ} (hτ : 0 < τ.im)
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

private lemma strip_expr_notMem_lat {M : ℕ} (hM : 0 < M) {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ)
    (hlo : -(M : ℝ) * τ.im < w.im) (hhi : w.im < (M : ℝ) * τ.im) (hne0 : w.im ≠ 0) :
    w ∉ (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice := by
  have hMτ_im : ((M : ℂ) * τ).im = (M : ℝ) * τ.im := by
    rw [show (M : ℂ) * τ = ((M : ℝ) : ℂ) * τ by push_cast; rfl, Complex.im_ofReal_mul]
  exact notMem_lat_of_im_strict (im_natCast_mul_pos hM hτ)
    (by rw [hMτ_im]; linarith) (by rw [hMτ_im]; exact hhi) hne0

private lemma z_pos_notMem_lat {M : ℕ} (hM : 0 < M) {τ z : ℂ} (hz : InSmallN4Strip τ z)
    {u : ℝ} (hlo : 1 / 2 ≤ u) (hhi : u ≤ M) (s : ℝ) :
    z + (u : ℂ) * τ + (s : ℂ) ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hz.im_tau_pos⟩).lattice := by
  obtain ⟨hz1, hz2⟩ := (inSmallN4Strip_iff τ z).mp hz
  exact strip_expr_notMem_lat hM hz.im_tau_pos _
    (by simp; nlinarith) (by simp; nlinarith) (by simp; nlinarith)

private lemma z_neg_notMem_lat {M : ℕ} (hM : 0 < M) {τ z : ℂ} (hz : InSmallN4Strip τ z)
    {u : ℝ} (hlo : -(M : ℝ) + 1 / 2 ≤ u) (hhi : u ≤ 0) (s : ℝ) :
    z + (u : ℂ) * τ + (s : ℂ) ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hz.im_tau_pos⟩).lattice := by
  obtain ⟨hz1, hz2⟩ := (inSmallN4Strip_iff τ z).mp hz
  exact strip_expr_notMem_lat hM hz.im_tau_pos _
    (by simp; nlinarith) (by simp; nlinarith) (by simp; nlinarith)

private lemma neg_z_pos_notMem_lat {M : ℕ} (hM : 0 < M) {τ z : ℂ} (hz : InSmallN4Strip τ z)
    {u : ℝ} (hlo : 0 ≤ u) (hhi : u ≤ (M : ℝ) - 1 / 2) (s : ℝ) :
    -z + (u : ℂ) * τ + (s : ℂ) ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hz.im_tau_pos⟩).lattice := by
  obtain ⟨hz1, hz2⟩ := (inSmallN4Strip_iff τ z).mp hz
  exact strip_expr_notMem_lat hM hz.im_tau_pos _
    (by simp; nlinarith) (by simp; nlinarith) (by simp; nlinarith)

private lemma neg_z_neg_notMem_lat {M : ℕ} (hM : 0 < M) {τ z : ℂ} (hz : InSmallN4Strip τ z)
    {u : ℝ} (hlo : -(M : ℝ) ≤ u) (hhi : u ≤ -(1 / 2 : ℝ)) (s : ℝ) :
    -z + (u : ℂ) * τ + (s : ℂ) ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hz.im_tau_pos⟩).lattice := by
  obtain ⟨hz1, hz2⟩ := (inSmallN4Strip_iff τ z).mp hz
  exact strip_expr_notMem_lat hM hz.im_tau_pos _
    (by simp; nlinarith) (by simp; nlinarith) (by simp; nlinarith)

/-! ### Lemma 11.1 (`\label{n4:lemma:2023-103a}`, `main.tex:4490–4553`) -/

/-- **Lemma 11.1 (`\label{n4:lemma:2023-103a}`, `main.tex:4490–4553`)**: conditional on
`KacWakimotoA11AdmissibleConjecture`, all 8 untwisted (`1)`, `2)`) and Ramond-twisted (`1)^tw`,
`2)^tw`) character numerators of
$\ddot{H}^{(\mathrm{tw})}(\Lambda^{(M)[K(1), 0](\heartsuit)}_{k_1, k_2})$ for
$\heartsuit \in \{\mathrm{I}, \mathrm{III}\}$ and $(k_1, k_2)$ satisfying `tp.paramRange M k₁ k₂`,
holding **100% verbatim** on `InSmallN4Strip τ z`. -/
theorem lemma_11_1_m_one_ddotH
    (hKW : KacWakimotoA11AdmissibleConjecture)
    (tp : AdmissibleType) (htp : tp = .I ∨ tp = .III) {M : ℕ} {k₁ k₂ : ℤ}
    (hM : 0 < M) (hrange : tp.paramRange M k₁ k₂) {τ z : ℂ} (hz : InSmallN4Strip τ z)
    (sign : Bool) :
    let ε : ℝ := if sign then 1 / 2 else 0
    (smallN4Denom .NS sign τ z * (ddotH .NS tp M 1 0 k₁ k₂).char sign τ z =
      if tp = .I then
        (if sign then 1 else -1) *
          appellPsi M 1 0 ε ((k₁ : ℝ) + 1 / 2) ((M : ℝ) - ((k₁ : ℝ) + k₂ + 1 / 2)) τ z z 0
      else
        (if sign then -1 else 1) *
          appellPsi M 1 0 ε ((M : ℝ) - ((k₁ : ℝ) + 1 / 2)) ((k₁ : ℝ) + k₂ + 1 / 2) τ z z 0) ∧
    (smallN4Denom .R sign τ z * (ddotH .R tp M 1 0 k₁ k₂).char sign τ z =
      if tp = .I then
        -appellPsi M 1 0 ε ((M : ℝ) - k₁) ((k₁ : ℝ) + k₂ + 1) τ z z 0
      else
        appellPsi M 1 0 ε ((k₁ : ℝ) + 1) ((M : ℝ) - ((k₁ : ℝ) + k₂)) τ z z 0) := by
  dsimp only
  have hτ := hz.im_tau_pos
  have hMτ := im_natCast_mul_pos hM hτ
  have hε : (if sign then (1 / 2 : ℝ) else 0) = 0 ∨ (if sign then (1 / 2 : ℝ) else 0) = 1 / 2 := by
    cases sign <;> simp
  have hl71 := lemma_7_1_repaired hKW tp hM Nat.one_pos (Nat.coprime_one_right M) le_rfl hrange hz
    sign
  have hl72 := lemma_7_2_twisted_ddotH hKW tp hM Nat.one_pos (Nat.coprime_one_right M) le_rfl hrange
    hz sign
  simp only [Nat.cast_one, Nat.cast_zero, zero_add, pow_one] at hl71 hl72
  have hphase_r : cexp (2 * π * I * (((0 : ℤ) : ℂ) - (-1 : ℤ)) *
      (((if sign then (1 / 2 : ℝ) else 0) : ℝ) : ℂ)) = if sign then -1 else 1 := by
    cases sign
    · simp
    · simp only [↓reduceIte, Int.cast_zero, Int.cast_neg, Int.cast_one, sub_neg_eq_add, zero_add]
      rw [show 2 * π * I * (1 : ℂ) * (((1 / 2 : ℝ) : ℝ) : ℂ) = π * I by push_cast; ring,
        Complex.exp_pi_mul_I]
  have hphase_l : cexp (2 * π * I * (((-1 : ℤ) : ℂ) - (0 : ℤ)) *
      (((if sign then (1 / 2 : ℝ) else 0) : ℝ) : ℂ)) = if sign then -1 else 1 := by
    cases sign
    · simp
    · simp only [↓reduceIte, Int.cast_zero, Int.cast_neg, Int.cast_one, sub_zero]
      rw [show 2 * π * I * (-1 : ℂ) * (((1 / 2 : ℝ) : ℝ) : ℂ) = -(π * I) by push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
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
  set ε : ℝ := if sign then 1 / 2 else 0
  rw [AdmissibleType.paramRange_def] at hrange
  rcases htp with rfl | rfl
  · -- Case tp = .I
    obtain ⟨hk1Z, hk2Z, hsumZ⟩ := hrange
    have hk1 : (0 : ℝ) ≤ k₁ := by exact_mod_cast hk1Z
    have hk2 : (0 : ℝ) ≤ k₂ := by exact_mod_cast hk2Z
    have hsum : 2 * (k₁ : ℝ) + k₂ ≤ (M : ℝ) - 1 := by exact_mod_cast hsumZ
    simp only [↓reduceIte] at hl71 hl72 ⊢
    constructor
    · -- NS, .I
      have h1 := z_pos_notMem_lat hM hz (u := (k₁ : ℝ) + 1 / 2) (by linarith) (by linarith) ε
      have h2 := z_neg_notMem_lat hM hz (u := -((k₁ : ℝ) + k₂ + 1 / 2))
        (by linarith) (by linarith) (-ε)
      rw [Complex.ofReal_neg ε, ← sub_eq_add_neg] at h2
      have h2' := z_pos_notMem_lat hM hz (u := (M : ℝ) - ((k₁ : ℝ) + k₂ + 1 / 2))
        (by linarith) (by linarith) (-ε)
      rw [Complex.ofReal_neg ε, ← sub_eq_add_neg] at h2'
      have hsh := lemma_2_2_1_lattice_shift hM ε ((k₁ : ℝ) + 1 / 2)
        ((M : ℝ) - ((k₁ : ℝ) + k₂ + 1 / 2)) 0 (-1) hτ z z h1 h2'
      rw [hphase_r] at hsh
      simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_neg, Int.cast_one] at hsh
      rw [hl71, hpsi10 _ _ z h1 h2,
        show -((k₁ : ℝ) + k₂ + 1 / 2) = (M : ℝ) - ((k₁ : ℝ) + k₂ + 1 / 2) + -1 * (M : ℝ) by ring,
        hsh, ← mul_assoc]
      cases sign <;> simp
    · -- R, .I
      have h1 := neg_z_pos_notMem_lat hM hz (u := (k₁ : ℝ)) (by linarith) (by linarith) ε
      have h2 := neg_z_neg_notMem_lat hM hz (u := -((k₁ : ℝ) + k₂ + 1))
        (by linarith) (by linarith) (-ε)
      rw [Complex.ofReal_neg ε, ← sub_eq_add_neg] at h2
      have h_sw1 := z_pos_notMem_lat hM hz (u := (k₁ : ℝ) + k₂ + 1)
        (by linarith) (by linarith) ε
      have h_sw2 := z_neg_notMem_lat hM hz (u := -(k₁ : ℝ))
        (by linarith) (by linarith) (-ε)
      rw [Complex.ofReal_neg ε, ← sub_eq_add_neg] at h_sw2
      have h_sh1 := z_pos_notMem_lat hM hz (u := (M : ℝ) - k₁) (by linarith) (by linarith) ε
      have h_sh2 := z_pos_notMem_lat hM hz (u := (k₁ : ℝ) + k₂ + 1)
        (by linarith) (by linarith) (-ε)
      rw [Complex.ofReal_neg ε, ← sub_eq_add_neg] at h_sh2
      have hsh := lemma_2_2_1_lattice_shift hM ε ((M : ℝ) - k₁) ((k₁ : ℝ) + k₂ + 1) (-1) 0 hτ z z
        h_sh1 h_sh2
      rw [hphase_l] at hsh
      simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_neg, Int.cast_one] at hsh
      rw [hl72, hpsi10 _ _ (-z) h1 h2, lemma_2_2_2_neg_swap hM ε _ _ hτ z z h1 h2, neg_neg,
        lemma_2_2_3_swap hM ε _ _ hε hτ z z h_sw1 h_sw2,
        show -(k₁ : ℝ) = (M : ℝ) - k₁ + -1 * (M : ℝ) by ring, hsh]
      cases sign <;> simp
  · -- Case tp = .III
    obtain ⟨hk1Z, hk2Z, hsumZ⟩ := hrange
    have hk1 : (0 : ℝ) ≤ k₁ := by exact_mod_cast hk1Z
    have hk2 : (1 : ℝ) ≤ k₂ := by exact_mod_cast hk2Z
    have hsum : 2 * (k₁ : ℝ) + k₂ ≤ (M : ℝ) - 1 := by exact_mod_cast hsumZ
    simp only [show AdmissibleType.III ≠ .I by decide, ↓reduceIte] at hl71 hl72 ⊢
    constructor
    · -- NS, .III
      have h1 := neg_z_pos_notMem_lat hM hz (u := (k₁ : ℝ) + 1 / 2)
        (by linarith) (by linarith) ε
      have h2 := neg_z_neg_notMem_lat hM hz (u := -((k₁ : ℝ) + k₂ + 1 / 2))
        (by linarith) (by linarith) (-ε)
      rw [Complex.ofReal_neg ε, ← sub_eq_add_neg] at h2
      have h_sw1 := z_pos_notMem_lat hM hz (u := (k₁ : ℝ) + k₂ + 1 / 2)
        (by linarith) (by linarith) ε
      have h_sw2 := z_neg_notMem_lat hM hz (u := -((k₁ : ℝ) + 1 / 2))
        (by linarith) (by linarith) (-ε)
      rw [Complex.ofReal_neg ε, ← sub_eq_add_neg] at h_sw2
      have h_sh1 := z_pos_notMem_lat hM hz (u := (M : ℝ) - ((k₁ : ℝ) + 1 / 2))
        (by linarith) (by linarith) ε
      have h_sh2 := z_pos_notMem_lat hM hz (u := (k₁ : ℝ) + k₂ + 1 / 2)
        (by linarith) (by linarith) (-ε)
      rw [Complex.ofReal_neg ε, ← sub_eq_add_neg] at h_sh2
      have hsh := lemma_2_2_1_lattice_shift hM ε ((M : ℝ) - ((k₁ : ℝ) + 1 / 2))
        ((k₁ : ℝ) + k₂ + 1 / 2) (-1) 0 hτ z z h_sh1 h_sh2
      rw [hphase_l] at hsh
      simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_neg, Int.cast_one] at hsh
      rw [hl71, hpsi10 _ _ (-z) h1 h2, lemma_2_2_2_neg_swap hM ε _ _ hτ z z h1 h2, neg_neg,
        lemma_2_2_3_swap hM ε _ _ hε hτ z z h_sw1 h_sw2,
        show -((k₁ : ℝ) + 1 / 2) = (M : ℝ) - ((k₁ : ℝ) + 1 / 2) + -1 * (M : ℝ) by ring, hsh]
      cases sign <;> simp
    · -- R, .III
      have h1 := z_pos_notMem_lat hM hz (u := (k₁ : ℝ) + 1) (by linarith) (by linarith) ε
      have h2 := z_neg_notMem_lat hM hz (u := -((k₁ : ℝ) + k₂)) (by linarith) (by linarith) (-ε)
      rw [Complex.ofReal_neg ε, ← sub_eq_add_neg] at h2
      have h2' := z_pos_notMem_lat hM hz (u := (M : ℝ) - ((k₁ : ℝ) + k₂))
        (by linarith) (by linarith) (-ε)
      rw [Complex.ofReal_neg ε, ← sub_eq_add_neg] at h2'
      have hsh := lemma_2_2_1_lattice_shift hM ε ((k₁ : ℝ) + 1) ((M : ℝ) - ((k₁ : ℝ) + k₂))
        0 (-1) hτ z z h1 h2'
      rw [hphase_r] at hsh
      simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_neg, Int.cast_one] at hsh
      rw [hl72, hpsi10 _ _ z h1 h2,
        show -((k₁ : ℝ) + k₂) = (M : ℝ) - ((k₁ : ℝ) + k₂) + -1 * (M : ℝ) by ring, hsh, ← mul_assoc]
      cases sign <;> simp

/-! ### Generic $SL_2(\mathbb{Z})$-Invariant Jacobi Domain & Slash Representation -/

/-- A point $(\tau, z) \in \mathbb{C} \times \mathbb{C}$ lies in the generic Jacobi domain when
$\mathrm{Im}\,\tau > 0$ and $z + q_1 \tau + q_2 \ne 0$ for all $q_1, q_2 \in \mathbb{Q}$ (avoiding
all rational division-point poles of Jacobi/Appell--Lerch ratios across every $SL_2(\mathbb{Z})$
image). -/
def IsGenericJacobiPt (τ z : ℂ) : Prop :=
  0 < τ.im ∧ ∀ q₁ q₂ : ℚ, z + (q₁ : ℂ) * τ + (q₂ : ℂ) ≠ 0

/-- Definitional characterization of `IsGenericJacobiPt`. -/
theorem isGenericJacobiPt_iff (τ z : ℂ) :
    IsGenericJacobiPt τ z ↔ 0 < τ.im ∧ ∀ q₁ q₂ : ℚ, z + (q₁ : ℂ) * τ + (q₂ : ℂ) ≠ 0 :=
  Iff.rfl

/-- Bundled point of the $SL_2(\mathbb{Z})$-invariant generic Jacobi domain. -/
@[ext]
structure GenericJacobiPt where
  /-- Modular parameter $\tau \in \mathbb{H}$. -/
  τ : ℂ
  /-- Elliptic variable $z \in \mathbb{C}$. -/
  z : ℂ
  /-- Strict upper half-plane condition $\mathrm{Im}\,\tau > 0$. -/
  im_pos : 0 < τ.im
  /-- Rational lattice avoidance $z + q_1 \tau + q_2 \ne 0$ for all $q_1, q_2 \in \mathbb{Q}$. -/
  not_rat_lattice : ∀ q₁ q₂ : ℚ, z + (q₁ : ℂ) * τ + (q₂ : ℂ) ≠ 0

/-- Explicit witness `(I, √2 - I / 4)` lying simultaneously in `IsGenericJacobiPt` and in the
convergence strip `InSmallN4Strip`. -/
theorem genericJacobiPt_witness_in_strip :
    IsGenericJacobiPt I ((Real.sqrt 2 : ℝ) - I / 4) ∧
      InSmallN4Strip I ((Real.sqrt 2 : ℝ) - I / 4) := by
  refine ⟨⟨by simp, fun q₁ q₂ h ↦ ?_⟩, ?_⟩
  · have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.div_ofNat_re,
      Complex.I_re, zero_div, sub_zero, Complex.mul_re, Complex.ratCast_re, mul_zero,
      Complex.ratCast_im, Complex.I_im, mul_one, add_zero, Complex.zero_re] at hre
    exact irrational_sqrt_two ⟨-q₂, by push_cast; linarith⟩
  · rw [inSmallN4Strip_iff]; simp; norm_num

private lemma isGenericJacobiPt_notMem_lat {M : ℕ} (hM : 0 < M) {p : GenericJacobiPt}
    (q₁ q₂ : ℚ) :
    p.z + (q₁ : ℂ) * p.τ + (q₂ : ℂ) ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * p.τ, im_natCast_mul_pos hM p.im_pos⟩).lattice := by
  intro hmem
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hmem
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one] at hab
  refine p.not_rat_lattice (q₁ - a * M) (q₂ - b) ?_
  push_cast
  linear_combination -hab

private lemma isGenericJacobiPt_jacobiTheta_ne_zero (p : GenericJacobiPt) :
    jacobiTheta00 p.τ p.z ≠ 0 ∧ jacobiTheta01 p.τ p.z ≠ 0 ∧
      jacobiTheta10 p.τ p.z ≠ 0 ∧ jacobiTheta11 p.τ p.z ≠ 0 := by
  have hlat := fun q₁ q₂ ↦ isGenericJacobiPt_notMem_lat Nat.one_pos (p := p) q₁ q₂
  simp only [Nat.cast_one, one_mul] at hlat
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Ne, jacobiTheta00_eq_zero_iff p.im_pos]
    exact fun h ↦ hlat (1 / 2) (1 / 2)
      (by convert h using 1; push_cast; ring)
  · rw [Ne, jacobiTheta01_eq_zero_iff p.im_pos]
    exact fun h ↦ hlat (1 / 2) 0 (by convert h using 1; push_cast; ring)
  · rw [Ne, jacobiTheta10_eq_zero_iff p.im_pos]
    exact fun h ↦ hlat 0 (1 / 2) (by convert h using 1; push_cast; ring)
  · rw [Ne, jacobiTheta11_eq_zero_iff p.im_pos]
    exact fun h ↦ hlat 0 0 (by convert h using 1; push_cast; ring)

private lemma isGenericJacobiPt_smallN4Denom_ne_zero (σ : SmallN4Sector) (sign : Bool)
    (p : GenericJacobiPt) : smallN4Denom σ sign p.τ p.z ≠ 0 := by
  obtain ⟨h00, h01, h10, h11⟩ := isGenericJacobiPt_jacobiTheta_ne_zero p
  obtain ⟨e1, e2, e3, e4⟩ := smallN4Denom_eq_theta_quot p.im_pos p.z
  cases σ <;> cases sign
  · rw [e2 h01]
    exact div_ne_zero (mul_ne_zero I_ne_zero (mul_ne_zero (mul_ne_zero h00 h10) h11)) h01
  · rw [e1 h00]
    exact div_ne_zero
      (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (mul_ne_zero (mul_ne_zero h01 h10) h11)) h00
  · rw [e4 h11]
    exact div_ne_zero (mul_ne_zero I_ne_zero (mul_ne_zero (mul_ne_zero h00 h01) h10)) h11
  · rw [e3 h10]
    exact div_ne_zero
      (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (mul_ne_zero (mul_ne_zero h00 h01) h11)) h10

private lemma sl2_denom_ne_zero (γ : SL(2, ℤ)) {τ : ℂ} (hτ : 0 < τ.im) :
    (γ.1 1 0 : ℂ) * τ + (γ.1 1 1 : ℂ) ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at him
  have hc0 : (γ.1 1 0 : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right hτ.ne'
  have hcZ : γ.1 1 0 = 0 := by exact_mod_cast hc0
  rw [hcZ, Int.cast_zero, zero_mul, zero_add] at h0
  have hdZ : γ.1 1 1 = 0 := by exact_mod_cast h0
  have hdet := γ.2
  rw [Matrix.det_fin_two, hcZ, hdZ, mul_zero, mul_zero, sub_self] at hdet
  exact zero_ne_one hdet

private lemma sl2_im_pos (γ : SL(2, ℤ)) {τ : ℂ} (hτ : 0 < τ.im) :
    0 < (((γ.1 0 0 : ℂ) * τ + (γ.1 0 1 : ℂ)) / ((γ.1 1 0 : ℂ) * τ + (γ.1 1 1 : ℂ))).im := by
  have hden := sl2_denom_ne_zero γ hτ
  have hns : 0 < Complex.normSq ((γ.1 1 0 : ℂ) * τ + (γ.1 1 1 : ℂ)) :=
    Complex.normSq_pos.mpr hden
  have hdetR : (γ.1 0 0 : ℝ) * (γ.1 1 1 : ℝ) - (γ.1 0 1 : ℝ) * (γ.1 1 0 : ℝ) = 1 := by
    have hdet := γ.2
    rw [Matrix.det_fin_two] at hdet
    exact_mod_cast hdet
  rw [Complex.div_im]
  have hnum :
      ((γ.1 0 0 : ℂ) * τ + (γ.1 0 1 : ℂ)).im * ((γ.1 1 0 : ℂ) * τ + (γ.1 1 1 : ℂ)).re -
        ((γ.1 0 0 : ℂ) * τ + (γ.1 0 1 : ℂ)).re * ((γ.1 1 0 : ℂ) * τ + (γ.1 1 1 : ℂ)).im =
      τ.im := by
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, sub_zero]
    linear_combination τ.im * hdetR
  rw [← sub_div, hnum]
  exact div_pos hτ hns

/-- Action of $\gamma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in SL_2(\mathbb{Z})$ on
`GenericJacobiPt`: $(\tau, z) \mapsto \left(\frac{a\tau + b}{c\tau + d}, \frac{z}{c\tau +
d}\right)$. -/
def sl2ActPt (γ : SL(2, ℤ)) (p : GenericJacobiPt) : GenericJacobiPt where
  τ := ((γ.1 0 0 : ℂ) * p.τ + (γ.1 0 1 : ℂ)) / ((γ.1 1 0 : ℂ) * p.τ + (γ.1 1 1 : ℂ))
  z := p.z / ((γ.1 1 0 : ℂ) * p.τ + (γ.1 1 1 : ℂ))
  im_pos := sl2_im_pos γ p.im_pos
  not_rat_lattice q₁ q₂ h := by
    have hden := sl2_denom_ne_zero γ p.im_pos
    refine p.not_rat_lattice (q₁ * γ.1 0 0 + q₂ * γ.1 1 0) (q₁ * γ.1 0 1 + q₂ * γ.1 1 1) ?_
    have hmul := congrArg (· * ((γ.1 1 0 : ℂ) * p.τ + (γ.1 1 1 : ℂ))) h
    simp only [zero_mul] at hmul
    push_cast
    have heq :
        (p.z / ((γ.1 1 0 : ℂ) * p.τ + (γ.1 1 1 : ℂ)) +
            (q₁ : ℂ) *
              (((γ.1 0 0 : ℂ) * p.τ + (γ.1 0 1 : ℂ)) /
                ((γ.1 1 0 : ℂ) * p.τ + (γ.1 1 1 : ℂ))) +
            (q₂ : ℂ)) *
          ((γ.1 1 0 : ℂ) * p.τ + (γ.1 1 1 : ℂ)) =
        p.z + ((q₁ : ℂ) * γ.1 0 0 + (q₂ : ℂ) * γ.1 1 0) * p.τ +
          ((q₁ : ℂ) * γ.1 0 1 + (q₂ : ℂ) * γ.1 1 1) := by
      field_simp [hden]; ring
    rw [← heq, hmul]

/-- Coordinate formula for `sl2ActPt`. -/
theorem sl2ActPt_apply (γ : SL(2, ℤ)) (p : GenericJacobiPt) :
    (sl2ActPt γ p).τ =
      ((γ.1 0 0 : ℂ) * p.τ + (γ.1 0 1 : ℂ)) / ((γ.1 1 0 : ℂ) * p.τ + (γ.1 1 1 : ℂ)) ∧
    (sl2ActPt γ p).z = p.z / ((γ.1 1 0 : ℂ) * p.τ + (γ.1 1 1 : ℂ)) :=
  ⟨rfl, rfl⟩

/-- Identity action of `1 : SL(2, ℤ)` on `GenericJacobiPt`. -/
@[simp]
theorem sl2ActPt_one (p : GenericJacobiPt) : sl2ActPt 1 p = p := by
  apply GenericJacobiPt.ext <;>
    simp [sl2ActPt_apply, Matrix.one_apply_ne zero_ne_one, Matrix.one_apply_ne one_ne_zero]

private lemma sl2ActPt_mul_aux (γ₁ γ₂ : SL(2, ℤ)) (τ : ℂ) (hτ : 0 < τ.im) :
    ((γ₂.1 1 0 : ℂ) * τ + (γ₂.1 1 1 : ℂ)) ≠ 0 ∧
    ((((γ₁ * γ₂).1 1 0 : ℤ) : ℂ) * τ + (((γ₁ * γ₂).1 1 1 : ℤ) : ℂ)) ≠ 0 ∧
    (γ₁.1 1 0 : ℂ) * (((γ₂.1 0 0 : ℂ) * τ + (γ₂.1 0 1 : ℂ)) /
        ((γ₂.1 1 0 : ℂ) * τ + (γ₂.1 1 1 : ℂ))) + (γ₁.1 1 1 : ℂ) =
      ((((γ₁ * γ₂).1 1 0 : ℤ) : ℂ) * τ + (((γ₁ * γ₂).1 1 1 : ℤ) : ℂ)) /
        ((γ₂.1 1 0 : ℂ) * τ + (γ₂.1 1 1 : ℂ)) := by
  have hd2 := sl2_denom_ne_zero γ₂ hτ
  have hd12 := sl2_denom_ne_zero (γ₁ * γ₂) hτ
  refine ⟨hd2, hd12, ?_⟩
  rw [eq_div_iff hd2, add_mul, mul_assoc, div_mul_cancel₀ _ hd2]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Int.cast_add, Int.cast_mul]
  ring

/-- Multiplicative group action law for `sl2ActPt`. -/
theorem sl2ActPt_mul (γ₁ γ₂ : SL(2, ℤ)) (p : GenericJacobiPt) :
    sl2ActPt (γ₁ * γ₂) p = sl2ActPt γ₁ (sl2ActPt γ₂ p) := by
  obtain ⟨hd2, _, hden⟩ := sl2ActPt_mul_aux γ₁ γ₂ p.τ p.im_pos
  have hnum : (γ₁.1 0 0 : ℂ) * (((γ₂.1 0 0 : ℂ) * p.τ + (γ₂.1 0 1 : ℂ)) /
        ((γ₂.1 1 0 : ℂ) * p.τ + (γ₂.1 1 1 : ℂ))) + (γ₁.1 0 1 : ℂ) =
      ((((γ₁ * γ₂).1 0 0 : ℤ) : ℂ) * p.τ + (((γ₁ * γ₂).1 0 1 : ℤ) : ℂ)) /
        ((γ₂.1 1 0 : ℂ) * p.τ + (γ₂.1 1 1 : ℂ)) := by
    rw [eq_div_iff hd2, add_mul, mul_assoc, div_mul_cancel₀ _ hd2]
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Int.cast_add, Int.cast_mul]
    ring
  apply GenericJacobiPt.ext <;> simp only [sl2ActPt_apply]
  · rw [hnum, hden, div_div_div_cancel_right₀ hd2]
  · rw [hden, div_div_div_cancel_right₀ hd2]

/-- Weight-$0$, index-$\frac{1 - M}{M} = \frac{c^{[M]}}{6}$ linear Jacobi slash action of
$SL_2(\mathbb{Z})$ on `GenericJacobiPt → ℂ`. -/
def jacobiSlash (M : ℕ) (γ : SL(2, ℤ)) : (GenericJacobiPt → ℂ) →ₗ[ℂ] (GenericJacobiPt → ℂ) where
  toFun f p :=
    cexp (2 * π * I * ((M : ℂ) - 1) / M * (γ.1 1 0 : ℂ) * p.z ^ 2 /
        ((γ.1 1 0 : ℂ) * p.τ + (γ.1 1 1 : ℂ))) *
      f (sl2ActPt γ p)
  map_add' f g := by ext p; simp [mul_add]
  map_smul' c f := by ext p; simp [mul_left_comm]

/-- Pointwise evaluation formula for `jacobiSlash`. -/
theorem jacobiSlash_apply (M : ℕ) (γ : SL(2, ℤ)) (f : GenericJacobiPt → ℂ)
    (p : GenericJacobiPt) :
    jacobiSlash M γ f p =
      cexp (2 * π * I * ((M : ℂ) - 1) / M * (γ.1 1 0 : ℂ) * p.z ^ 2 /
          ((γ.1 1 0 : ℂ) * p.τ + (γ.1 1 1 : ℂ))) *
        f (sl2ActPt γ p) := by
  rw [jacobiSlash]; rfl

/-- Identity law for the Jacobi slash operator: `jacobiSlash M 1 f = f`. -/
@[simp]
theorem jacobiSlash_one (M : ℕ) (f : GenericJacobiPt → ℂ) :
    jacobiSlash M 1 f = f := by
  ext p
  simp only [jacobiSlash_apply, sl2ActPt_one, coe_one, Matrix.one_apply_ne one_ne_zero,
    Int.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, one_mul]

/-- Right-action cocycle law for the Jacobi slash operator on $SL_2(\mathbb{Z})$:
`jacobiSlash M (γ₁ * γ₂) f = jacobiSlash M γ₂ (jacobiSlash M γ₁ f)`. -/
theorem jacobiSlash_mul (M : ℕ) (γ₁ γ₂ : SL(2, ℤ)) (f : GenericJacobiPt → ℂ) :
    jacobiSlash M (γ₁ * γ₂) f = jacobiSlash M γ₂ (jacobiSlash M γ₁ f) := by
  ext p
  simp only [jacobiSlash_apply, sl2ActPt_mul]
  rw [← mul_assoc]
  congr 1
  rw [← Complex.exp_add]
  congr 1
  obtain ⟨hd2, hd12, hden⟩ := sl2ActPt_mul_aux γ₁ γ₂ p.τ p.im_pos
  have hdet2 : (γ₂.1 0 0 : ℂ) * (γ₂.1 1 1 : ℂ) - (γ₂.1 0 1 : ℂ) * (γ₂.1 1 0 : ℂ) = 1 := by
    have h := γ₂.2; rw [Matrix.det_fin_two] at h; exact_mod_cast h
  simp only [sl2ActPt_apply]
  let D₂ : ℂ := (γ₂.1 1 0 : ℂ) * p.τ + (γ₂.1 1 1 : ℂ)
  let D₁₂ : ℂ := (((γ₁ * γ₂).1 1 0 : ℤ) : ℂ) * p.τ + (((γ₁ * γ₂).1 1 1 : ℤ) : ℂ)
  let K : ℂ := 2 * π * I * ((M : ℂ) - 1) / M
  change K * (((γ₁ * γ₂).1 1 0 : ℤ) : ℂ) * p.z ^ 2 / D₁₂ =
    K * (γ₂.1 1 0 : ℂ) * p.z ^ 2 / D₂ +
      K * (γ₁.1 1 0 : ℂ) * (p.z / D₂) ^ 2 /
        ((γ₁.1 1 0 : ℂ) * (((γ₂.1 0 0 : ℂ) * p.τ + (γ₂.1 0 1 : ℂ)) / D₂) + (γ₁.1 1 1 : ℂ))
  have hterm2 : K * (γ₁.1 1 0 : ℂ) * (p.z / D₂) ^ 2 / (D₁₂ / D₂) =
      (K * (γ₁.1 1 0 : ℂ) * p.z ^ 2) / (D₂ * D₁₂) := by
    generalize p.z = z; generalize D₂ = d2 at hd2; generalize D₁₂ = d12 at hd12
    field_simp [hd2, hd12]
  rw [hden, hterm2, ← mul_div_mul_left _ D₁₂ hd2,
    ← mul_div_mul_right (K * (γ₂.1 1 0 : ℂ) * p.z ^ 2) D₂ hd12, ← add_div]
  congr 1
  dsimp [D₂, D₁₂]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
  linear_combination K * (γ₁.1 1 0 : ℂ) * p.z ^ 2 * hdet2

private lemma sl2z_span_invariant_of_S_T (M : ℕ)
    (W : Submodule ℂ (GenericJacobiPt → ℂ))
    (hS : ∀ f ∈ W, jacobiSlash M ModularGroup.S f ∈ W)
    (hT : ∀ f ∈ W, jacobiSlash M ModularGroup.T f ∈ W) :
    ∀ γ : SL(2, ℤ), ∀ f ∈ W, jacobiSlash M γ f ∈ W := by
  let P : SL(2, ℤ) → Prop := fun γ ↦ ∀ f ∈ W, jacobiSlash M γ f ∈ W
  have h1 : P 1 := fun f hf ↦ by simpa using hf
  have hmul : ∀ A B, P A → P B → P (A * B) := fun A B hA hB f hf ↦ by
    rw [jacobiSlash_mul M A B f]
    exact hB _ (hA f hf)
  have hS_inv : P ModularGroup.S⁻¹ := by
    have heq : ModularGroup.S⁻¹ = ModularGroup.S * ModularGroup.S * ModularGroup.S := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    rw [heq]
    exact hmul _ _ (hmul _ _ hS hS) hS
  have hT_inv : P ModularGroup.T⁻¹ := by
    have heq : ModularGroup.T⁻¹ =
        ModularGroup.S * ModularGroup.S * ModularGroup.S * ModularGroup.T *
          ModularGroup.S * ModularGroup.T * ModularGroup.S := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    rw [heq]
    exact hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ hS hS) hS) hT) hS) hT) hS
  let H : Subgroup SL(2, ℤ) :=
    { carrier := {γ | P γ ∧ P γ⁻¹}
      one_mem' := ⟨h1, by simpa using h1⟩
      mul_mem' := fun {A B} hA hB ↦ ⟨hmul A B hA.1 hB.1, by
        rw [_root_.mul_inv_rev]; exact hmul B⁻¹ A⁻¹ hB.2 hA.2⟩
      inv_mem' := fun {A} hA ↦ ⟨hA.2, by simpa using hA.1⟩ }
  have htop : H = ⊤ := eq_top_iff.mpr <| by
    rw [← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
    rintro γ (rfl | rfl)
    · exact ⟨hS, hS_inv⟩
    · exact ⟨hT, hT_inv⟩
  intro γ
  have hmem : γ ∈ H := by rw [htop]; trivial
  exact hmem.1

/-! ### Meromorphic Character Extensions & Theorem 11.1 (`\label{n4:thm:2023-103a}`) -/

private def psiOverDenom (σ : SmallN4Sector) (sign : Bool) (M : ℕ) (j₁ j₂ : ℝ)
    (p : GenericJacobiPt) : ℂ :=
  appellPsi M 1 0 (if sign then 1 / 2 else 0) j₁ j₂ p.τ p.z p.z 0 /
    smallN4Denom σ sign p.τ p.z

/-- Meromorphic continuation of the small $N=4$ module character
`(ddotH σ tp M 1 0 k₁ k₂).char sign` ($\mathrm{ch}^{(\pm)(\mathrm{tw})}_{\ddot{H}}$) from
`InSmallN4Strip` (where equality holds via `ddotHCharExt_eq_char_on_strip` and Equation `(7.3)`
via `eq_7_3_ddotH_char`) to the $SL_2(\mathbb{Z})$-invariant generic Jacobi domain
`GenericJacobiPt` (`main.tex:4490–4596`). Defined on `tp ∈ {.I, .III}` (the domain of Lemma 11.1
and Theorem 11.1) and returns `0` for `tp ∈ {.II, .IV}`. -/
def ddotHCharExt (σ : SmallN4Sector) (sign : Bool) (tp : AdmissibleType) (M : ℕ) (k₁ k₂ : ℤ) :
    GenericJacobiPt → ℂ :=
  match σ, tp with
  | .NS, .I =>
      (if sign then (1 : ℂ) else -1) •
        psiOverDenom .NS sign M ((k₁ : ℝ) + 1 / 2) ((M : ℝ) - ((k₁ : ℝ) + k₂ + 1 / 2))
  | .NS, .III =>
      (if sign then (-1 : ℂ) else 1) •
        psiOverDenom .NS sign M ((M : ℝ) - ((k₁ : ℝ) + 1 / 2)) ((k₁ : ℝ) + k₂ + 1 / 2)
  | .R, .I =>
      (-1 : ℂ) • psiOverDenom .R sign M ((M : ℝ) - k₁) ((k₁ : ℝ) + k₂ + 1)
  | .R, .III =>
      psiOverDenom .R sign M ((k₁ : ℝ) + 1) ((M : ℝ) - ((k₁ : ℝ) + k₂))
  | _, .II | _, .IV => 0

/-- Explicit meromorphic formula for `ddotHCharExt σ sign tp M k₁ k₂ p` in terms of `appellPsi`
and `smallN4Denom` (returning `0` outside the `{.I, .III}` domain of Lemma 11.1 / Theorem 11.1). -/
theorem ddotHCharExt_apply (σ : SmallN4Sector) (sign : Bool) (tp : AdmissibleType) (M : ℕ)
    (k₁ k₂ : ℤ) (p : GenericJacobiPt) :
    let ε : ℝ := if sign then 1 / 2 else 0
    ddotHCharExt σ sign tp M k₁ k₂ p =
      match σ, tp with
      | .NS, .I =>
          (if sign then (1 : ℂ) else -1) *
            (appellPsi M 1 0 ε ((k₁ : ℝ) + 1 / 2) ((M : ℝ) - ((k₁ : ℝ) + k₂ + 1 / 2))
              p.τ p.z p.z 0 / smallN4Denom .NS sign p.τ p.z)
      | .NS, .III =>
          (if sign then (-1 : ℂ) else 1) *
            (appellPsi M 1 0 ε ((M : ℝ) - ((k₁ : ℝ) + 1 / 2)) ((k₁ : ℝ) + k₂ + 1 / 2)
              p.τ p.z p.z 0 / smallN4Denom .NS sign p.τ p.z)
      | .R, .I =>
          (-1 : ℂ) *
            (appellPsi M 1 0 ε ((M : ℝ) - k₁) ((k₁ : ℝ) + k₂ + 1) p.τ p.z p.z 0 /
              smallN4Denom .R sign p.τ p.z)
      | .R, .III =>
          appellPsi M 1 0 ε ((k₁ : ℝ) + 1) ((M : ℝ) - ((k₁ : ℝ) + k₂))
            p.τ p.z p.z 0 / smallN4Denom .R sign p.τ p.z
      | _, .II | _, .IV => 0 := by
  cases σ <;> cases tp <;> rfl

/-- Conditional on `KacWakimotoA11AdmissibleConjecture`, on `InSmallN4Strip`, `ddotHCharExt`
coincides identically with the representation-theoretic graded character
`(ddotH σ tp M 1 0 k₁ k₂).char sign` (whose decomposition into `qhrReducedModule` characters is
given by `eq_7_3_ddotH_char`). -/
theorem ddotHCharExt_eq_char_on_strip (hKW : KacWakimotoA11AdmissibleConjecture)
    (σ : SmallN4Sector) (sign : Bool)
    (tp : AdmissibleType) (htp : tp = .I ∨ tp = .III) {M : ℕ} {k₁ k₂ : ℤ}
    (hM : 0 < M) (hrange : tp.paramRange M k₁ k₂)
    (p : GenericJacobiPt) (hz : InSmallN4Strip p.τ p.z) :
    ddotHCharExt σ sign tp M k₁ k₂ p = (ddotH σ tp M 1 0 k₁ k₂).char sign p.τ p.z := by
  have hden := smallN4Denom_ne_zero_of_inSmallN4Strip σ sign hz
  obtain ⟨hlNS, hlR⟩ := lemma_11_1_m_one_ddotH hKW tp htp hM hrange hz sign
  cases σ
  · apply mul_left_cancel₀ hden
    rw [hlNS]
    rcases htp with rfl | rfl <;>
      · dsimp [ddotHCharExt, psiOverDenom]
        rw [← mul_div_assoc, mul_div_cancel₀ _ hden]
  · apply mul_left_cancel₀ hden
    rw [hlR]
    rcases htp with rfl | rfl
    · dsimp [ddotHCharExt, psiOverDenom]
      rw [← mul_div_assoc, mul_div_cancel₀ _ hden, neg_one_mul]
    · dsimp [ddotHCharExt, psiOverDenom]
      rw [mul_div_cancel₀ _ hden]

/-- Conditional on `KacWakimotoA11AdmissibleConjecture`, on `InSmallN4Strip`, `ddotHCharExt`
equals `(ddotH σ tp M 1 0 k₁ k₂).char sign` and decomposes via Equation `(7.3)`
(`eq_7_3_ddotH_char`) as the signed sum of the `m₂ = 0` and `m₂ = 1` minimal QHR module
characters. -/
theorem ddotHCharExt_eq_qhr_sum_on_strip (hKW : KacWakimotoA11AdmissibleConjecture)
    (σ : SmallN4Sector) (sign : Bool)
    (tp : AdmissibleType) (htp : tp = .I ∨ tp = .III) {M : ℕ} {k₁ k₂ : ℤ}
    (hM : 0 < M) (hrange : tp.paramRange M k₁ k₂)
    (p : GenericJacobiPt) (hz : InSmallN4Strip p.τ p.z) :
    ddotHCharExt σ sign tp M k₁ k₂ p = (ddotH σ tp M 1 0 k₁ k₂).char sign p.τ p.z ∧
      ddotHCharExt σ sign tp M k₁ k₂ p =
        (qhrReducedModule σ (principalAdmissibleWeight tp M 1 0 k₁ k₂) 0).char sign p.τ p.z +
        (if sign then 1 else -1) *
          (qhrReducedModule σ (principalAdmissibleWeight tp M 1 1 k₁ k₂) 0).char sign
            p.τ p.z := by
  have heq := ddotHCharExt_eq_char_on_strip hKW σ sign tp htp hM hrange p hz
  refine ⟨heq, ?_⟩
  rw [heq]
  simpa only [Nat.cast_zero, zero_add, Nat.cast_one] using
    eq_7_3_ddotH_char σ tp 0 k₁ k₂ hM Nat.one_pos hz sign

/-- Generating set of meromorphic extensions `ddotHCharExt` of the small $N=4$ characters
`(ddotH σ tp M 1 0 k₁ k₂).char sign` for **Theorem 11.1 `1)`** (`main.tex:4574–4582`):
$\bigcup_{\heartsuit \in \{\mathrm{I}, \mathrm{III}\}} \{\mathrm{ch}^{(+)}_{\ddot{H}},
\mathrm{ch}^{(-)}_{\ddot{H}}, \mathrm{ch}^{(+)\mathrm{tw}}_{\ddot{H}} \mid (k_1, k_2) \text{
satisfies (4.7)}\}$. -/
def ddotHGenSet1 (M : ℕ) : Set (GenericJacobiPt → ℂ) :=
  {f | ∃ (tp : AdmissibleType) (k₁ k₂ : ℤ),
    (tp = .I ∨ tp = .III) ∧ tp.paramRange M k₁ k₂ ∧
      (f = ddotHCharExt .NS true tp M k₁ k₂ ∨
       f = ddotHCharExt .NS false tp M k₁ k₂ ∨
       f = ddotHCharExt .R true tp M k₁ k₂)}

/-- Membership characterization for `ddotHGenSet1`. -/
theorem mem_ddotHGenSet1_iff (M : ℕ) (f : GenericJacobiPt → ℂ) :
    f ∈ ddotHGenSet1 M ↔
      ∃ (tp : AdmissibleType) (k₁ k₂ : ℤ),
        (tp = .I ∨ tp = .III) ∧ tp.paramRange M k₁ k₂ ∧
          (f = ddotHCharExt .NS true tp M k₁ k₂ ∨
           f = ddotHCharExt .NS false tp M k₁ k₂ ∨
           f = ddotHCharExt .R true tp M k₁ k₂) := Iff.rfl

/-- Generating set of meromorphic extensions `ddotHCharExt` of the small $N=4$ supercharacters
`(ddotH .R tp M 1 0 k₁ k₂).char false` for **Theorem 11.1 `2)`** (`main.tex:4587–4593`):
$\bigcup_{\heartsuit \in \{\mathrm{I}, \mathrm{III}\}} \{\mathrm{ch}^{(-)\mathrm{tw}}_{\ddot{H}}
\mid (k_1, k_2) \text{ satisfies (4.7)}\}$. -/
def ddotHGenSet2 (M : ℕ) : Set (GenericJacobiPt → ℂ) :=
  {f | ∃ (tp : AdmissibleType) (k₁ k₂ : ℤ),
    (tp = .I ∨ tp = .III) ∧ tp.paramRange M k₁ k₂ ∧
      f = ddotHCharExt .R false tp M k₁ k₂}

/-- Membership characterization for `ddotHGenSet2`. -/
theorem mem_ddotHGenSet2_iff (M : ℕ) (f : GenericJacobiPt → ℂ) :
    f ∈ ddotHGenSet2 M ↔
      ∃ (tp : AdmissibleType) (k₁ k₂ : ℤ),
        (tp = .I ∨ tp = .III) ∧ tp.paramRange M k₁ k₂ ∧
          f = ddotHCharExt .R false tp M k₁ k₂ := Iff.rfl

/-- $\mathbb{C}$-linear span of the extended characters `ddotHGenSet1 M` (`Theorem 11.1 1)`), whose
generators coincide with `(ddotH σ tp M 1 0 k₁ k₂).char sign` on `InSmallN4Strip` via
`ddotHCharExt_eq_char_on_strip`. -/
def ddotHSpan1 (M : ℕ) : Submodule ℂ (GenericJacobiPt → ℂ) :=
  Submodule.span ℂ (ddotHGenSet1 M)

/-- $\mathbb{C}$-linear span of the extended supercharacters `ddotHGenSet2 M` (`Theorem 11.1 2)`),
whose generators coincide with `(ddotH .R tp M 1 0 k₁ k₂).char false` on `InSmallN4Strip` via
`ddotHCharExt_eq_char_on_strip`. -/
def ddotHSpan2 (M : ℕ) : Submodule ℂ (GenericJacobiPt → ℂ) :=
  Submodule.span ℂ (ddotHGenSet2 M)

private lemma psiOverDenom_swap {M : ℕ} (hM : 0 < M) (σ : SmallN4Sector) (sign : Bool)
    (q₁ q₂ : ℚ) :
    psiOverDenom σ sign M q₁ q₂ = psiOverDenom σ sign M q₂ q₁ := by
  ext p
  dsimp [psiOverDenom]
  congr 1
  have hε : (if sign then (1 / 2 : ℝ) else 0) = 0 ∨ (if sign then (1 / 2 : ℝ) else 0) = 1 / 2 := by
    cases sign <;> simp
  let εQ : ℚ := if sign then 1 / 2 else 0
  have hεQ : ((εQ : ℚ) : ℝ) = if sign then 1 / 2 else 0 := by cases sign <;> simp [εQ]
  have h1 : p.z + ((q₁ : ℝ) : ℂ) * p.τ + Complex.ofReal (if sign then 1 / 2 else 0) ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * p.τ, im_natCast_mul_pos hM p.im_pos⟩).lattice := by
    rw [← hεQ, show p.z + ((q₁ : ℝ) : ℂ) * p.τ + (((εQ : ℚ) : ℝ) : ℂ) =
      p.z + (q₁ : ℂ) * p.τ + (εQ : ℂ) by push_cast; ring]
    exact isGenericJacobiPt_notMem_lat hM q₁ εQ
  have h2 : p.z + ((q₂ : ℝ) : ℂ) * p.τ - Complex.ofReal (if sign then 1 / 2 else 0) ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * p.τ, im_natCast_mul_pos hM p.im_pos⟩).lattice := by
    rw [← hεQ, show p.z + ((q₂ : ℝ) : ℂ) * p.τ - (((εQ : ℚ) : ℝ) : ℂ) =
      p.z + (q₂ : ℂ) * p.τ + ((-εQ : ℚ) : ℂ) by push_cast; ring]
    exact isGenericJacobiPt_notMem_lat hM q₂ (-εQ)
  exact lemma_2_2_3_swap hM _ _ _ hε p.im_pos p.z p.z h1 h2

private lemma psiOverDenom_NS_mem_span1 {M : ℕ} (hM : 0 < M) (sign : Bool)
    {a b : ℤ} (ha : a ∈ Finset.Ico (0 : ℤ) M) (hb : b ∈ Finset.Ico (0 : ℤ) M) :
    psiOverDenom .NS sign M ((a : ℝ) + 1 / 2) ((b : ℝ) + 1 / 2) ∈ ddotHSpan1 M := by
  rw [Finset.mem_Ico] at ha hb
  let u : ℤ := min a b
  let v : ℤ := max a b
  have hu0 : 0 ≤ u := le_min ha.1 hb.1
  have hvM : v < M := max_lt ha.2 hb.2
  have huv : u ≤ v := min_le_max
  have hswap_ab : psiOverDenom .NS sign M ((a : ℝ) + 1 / 2) ((b : ℝ) + 1 / 2) =
      psiOverDenom .NS sign M ((u : ℝ) + 1 / 2) ((v : ℝ) + 1 / 2) := by
    rcases le_total a b with hab | hba
    · simp [u, v, min_eq_left hab, max_eq_right hab]
    · simp only [u, v, min_eq_right hba, max_eq_left hba]
      simpa [Rat.cast_add, Rat.cast_intCast] using
        psiOverDenom_swap hM .NS sign ((a : ℚ) + 1 / 2) ((b : ℚ) + 1 / 2)
  rw [hswap_ab]
  by_cases hsum_le : u + v + 1 ≤ (M : ℤ)
  · let k₁ : ℤ := u
    let k₂ : ℤ := (M : ℤ) - 1 - u - v
    have hrange : AdmissibleType.I.paramRange M k₁ k₂ := ⟨hu0, by omega, by omega⟩
    have hmem : ddotHCharExt .NS sign .I M k₁ k₂ ∈ ddotHSpan1 M :=
      Submodule.subset_span ⟨.I, k₁, k₂, Or.inl rfl, hrange, by
        cases sign <;> [exact Or.inr (Or.inl rfl); exact Or.inl rfl]⟩
    have heq : psiOverDenom .NS sign M ((u : ℝ) + 1 / 2) ((v : ℝ) + 1 / 2) =
        (if sign then (1 : ℂ) else -1) • ddotHCharExt .NS sign .I M k₁ k₂ := by
      ext p
      dsimp [ddotHCharExt]
      have hs : (if sign then (1 : ℂ) else -1) * (if sign then 1 else -1) = 1 := by
        cases sign <;> norm_num
      rw [← mul_assoc, hs, one_mul]
      congr 1; dsimp only [k₁, k₂]; push_cast; ring
    rw [heq]; exact Submodule.smul_mem _ _ hmem
  · let k₁ : ℤ := (M : ℤ) - 1 - v
    let k₂ : ℤ := u + v + 1 - (M : ℤ)
    have hrange : AdmissibleType.III.paramRange M k₁ k₂ := ⟨by omega, by omega, by omega⟩
    have hmem : ddotHCharExt .NS sign .III M k₁ k₂ ∈ ddotHSpan1 M :=
      Submodule.subset_span ⟨.III, k₁, k₂, Or.inr rfl, hrange, by
        cases sign <;> [exact Or.inr (Or.inl rfl); exact Or.inl rfl]⟩
    have hsw : psiOverDenom .NS sign M ((u : ℝ) + 1 / 2) ((v : ℝ) + 1 / 2) =
        psiOverDenom .NS sign M ((v : ℝ) + 1 / 2) ((u : ℝ) + 1 / 2) := by
      simpa [Rat.cast_add, Rat.cast_intCast] using
        psiOverDenom_swap hM .NS sign ((u : ℚ) + 1 / 2) ((v : ℚ) + 1 / 2)
    have heq : psiOverDenom .NS sign M ((v : ℝ) + 1 / 2) ((u : ℝ) + 1 / 2) =
        (if sign then (-1 : ℂ) else 1) • ddotHCharExt .NS sign .III M k₁ k₂ := by
      ext p
      dsimp [ddotHCharExt]
      have hs : (if sign then (-1 : ℂ) else 1) * (if sign then -1 else 1) = 1 := by
        cases sign <;> norm_num
      rw [← mul_assoc, hs, one_mul]
      congr 1 <;> (dsimp only [k₁, k₂]; push_cast; ring)
    rw [hsw, heq]; exact Submodule.smul_mem _ _ hmem

private lemma psiOverDenom_R_mem_span {M : ℕ} (hM : 0 < M) (sign : Bool)
    {a b : ℤ} (ha : a ∈ Finset.Ico (0 : ℤ) M) (hb : b ∈ Finset.Ico (0 : ℤ) M) :
    psiOverDenom .R sign M a b ∈ (if sign then ddotHSpan1 M else ddotHSpan2 M) := by
  rw [Finset.mem_Ico] at ha hb
  let a' : ℤ := if a = 0 then M else a
  let b' : ℤ := if b = 0 then M else b
  let qa : ℤ := if a = 0 then -1 else 0
  let qb : ℤ := if b = 0 then -1 else 0
  have ha'_eq : (a : ℝ) = (a' : ℝ) + (qa : ℝ) * (M : ℝ) := by
    by_cases h0 : a = 0 <;> simp [a', qa, h0]
  have hb'_eq : (b : ℝ) = (b' : ℝ) + (qb : ℝ) * (M : ℝ) := by
    by_cases h0 : b = 0 <;> simp [b', qb, h0]
  have ha'_bounds : 1 ≤ a' ∧ a' ≤ M := by
    by_cases h0 : a = 0 <;> simp [a', h0] <;> omega
  have hb'_bounds : 1 ≤ b' ∧ b' ≤ M := by
    by_cases h0 : b = 0 <;> simp [b', h0] <;> omega
  let εQ : ℚ := if sign then 1 / 2 else 0
  have hεQ : ((εQ : ℚ) : ℝ) = if sign then 1 / 2 else 0 := by cases sign <;> simp [εQ]
  have hshift_ab : psiOverDenom .R sign M a b =
      cexp (2 * π * I * ((qa : ℂ) - qb) * Complex.ofReal (if sign then 1 / 2 else 0)) •
        psiOverDenom .R sign M a' b' := by
    ext p
    dsimp [psiOverDenom]
    rw [← mul_div_assoc]
    congr 1
    have h1 : p.z + ((a' : ℝ) : ℂ) * p.τ + Complex.ofReal (if sign then 1 / 2 else 0) ∉
        (UpperHalfPlane.periodPair ⟨(M : ℂ) * p.τ, im_natCast_mul_pos hM p.im_pos⟩).lattice := by
      rw [← hεQ, show p.z + ((a' : ℝ) : ℂ) * p.τ + (((εQ : ℚ) : ℝ) : ℂ) =
        p.z + ((a' : ℚ) : ℂ) * p.τ + (εQ : ℂ) by push_cast; ring]
      exact isGenericJacobiPt_notMem_lat hM a' εQ
    have h2 : p.z + ((b' : ℝ) : ℂ) * p.τ - Complex.ofReal (if sign then 1 / 2 else 0) ∉
        (UpperHalfPlane.periodPair ⟨(M : ℂ) * p.τ, im_natCast_mul_pos hM p.im_pos⟩).lattice := by
      rw [← hεQ, show p.z + ((b' : ℝ) : ℂ) * p.τ - (((εQ : ℚ) : ℝ) : ℂ) =
        p.z + ((b' : ℚ) : ℂ) * p.τ + ((-εQ : ℚ) : ℂ) by push_cast; ring]
      exact isGenericJacobiPt_notMem_lat hM b' (-εQ)
    rw [ha'_eq, hb'_eq]
    exact lemma_2_2_1_lattice_shift hM _ a' b' qa qb p.im_pos p.z p.z h1 h2
  rw [hshift_ab]
  apply Submodule.smul_mem
  let u : ℤ := min a' b'
  let v : ℤ := max a' b'
  have hu1 : 1 ≤ u := le_min ha'_bounds.1 hb'_bounds.1
  have hvM : v ≤ M := max_le ha'_bounds.2 hb'_bounds.2
  have huv : u ≤ v := min_le_max
  have hswap_ab : psiOverDenom .R sign M a' b' = psiOverDenom .R sign M u v := by
    rcases le_total a' b' with hab | hba
    · simp [u, v, min_eq_left hab, max_eq_right hab]
    · simp only [u, v, min_eq_right hba, max_eq_left hba]
      simpa [Rat.cast_intCast] using psiOverDenom_swap hM .R sign a' b'
  rw [hswap_ab]
  by_cases hsum_le : u + v ≤ (M : ℤ)
  · let k₁ : ℤ := u - 1
    let k₂ : ℤ := (M : ℤ) + 1 - u - v
    have hrange : AdmissibleType.III.paramRange M k₁ k₂ := ⟨by omega, by omega, by omega⟩
    have heq : psiOverDenom .R sign M u v = ddotHCharExt .R sign .III M k₁ k₂ := by
      ext p
      dsimp [ddotHCharExt]
      congr 3 <;> (dsimp only [k₁, k₂]; push_cast; ring)
    rw [heq]
    cases sign
    · exact Submodule.subset_span ⟨.III, k₁, k₂, Or.inr rfl, hrange, rfl⟩
    · exact Submodule.subset_span ⟨.III, k₁, k₂, Or.inr rfl, hrange, Or.inr (Or.inr rfl)⟩
  · let k₁ : ℤ := (M : ℤ) - v
    let k₂ : ℤ := u + v - (M : ℤ) - 1
    have hrange : AdmissibleType.I.paramRange M k₁ k₂ := ⟨by omega, by omega, by omega⟩
    have hsw : psiOverDenom .R sign M u v = psiOverDenom .R sign M v u := by
      simpa [Rat.cast_intCast] using psiOverDenom_swap hM .R sign u v
    have heq : psiOverDenom .R sign M v u = (-1 : ℂ) • ddotHCharExt .R sign .I M k₁ k₂ := by
      ext p
      dsimp [ddotHCharExt]
      rw [← mul_assoc, show (-1 : ℂ) * -1 = 1 by norm_num, one_mul]
      congr 3 <;> (dsimp only [k₁, k₂]; push_cast; ring)
    rw [hsw, heq]
    apply Submodule.smul_mem
    cases sign
    · exact Submodule.subset_span ⟨.I, k₁, k₂, Or.inl rfl, hrange, rfl⟩
    · exact Submodule.subset_span ⟨.I, k₁, k₂, Or.inl rfl, hrange, Or.inr (Or.inr rfl)⟩

private lemma jacobiSlash_T_psiOverDenom {M : ℕ} (hM : 0 < M) (σ : SmallN4Sector) (sign : Bool)
    (j₁ j₂ : ℝ)
    (hj₁ : ∃ n₁ : ℤ, j₁ - (if σ = .NS then 1 / 2 else 0) = n₁)
    (hj₂ : ∃ n₂ : ℤ, j₂ - (if σ = .NS then 1 / 2 else 0) = n₂) :
    jacobiSlash M ModularGroup.T (psiOverDenom σ sign M j₁ j₂) =
      match σ with
      | .NS => (cexp (2 * π * I * j₁ * j₂ / M) / (-I)) • psiOverDenom .NS (!sign) M j₁ j₂
      | .R => cexp (2 * π * I * j₁ * j₂ / M) • psiOverDenom .R sign M j₁ j₂ := by
  ext p
  obtain ⟨n₁, hn₁⟩ := hj₁
  obtain ⟨n₂, hn₂⟩ := hj₂
  let ε : ℝ := if sign then 1 / 2 else 0
  let ε' : ℝ := if σ = .NS then 1 / 2 else 0
  have hε : ε = 0 ∨ ε = 1 / 2 := by cases sign <;> simp [ε]
  have hε' : ε' = 0 ∨ ε' = 1 / 2 := by cases σ <;> simp [ε']
  let q₁ : ℚ := n₁ + if σ = .NS then 1 / 2 else 0
  let q₂ : ℚ := n₂ + if σ = .NS then 1 / 2 else 0
  let qsh : ℚ := (if sign then 1 / 2 else 0) + (if σ = .NS then 1 / 2 else 0)
  have hq₁ : ((q₁ : ℚ) : ℝ) = j₁ := by
    have : j₁ = n₁ + ε' := by linarith
    rw [this]; cases σ <;> simp [q₁, ε']
  have hq₂ : ((q₂ : ℚ) : ℝ) = j₂ := by
    have : j₂ = n₂ + ε' := by linarith
    rw [this]; cases σ <;> simp [q₂, ε']
  have hqsh : ((qsh : ℚ) : ℝ) = ε + ε' := by cases sign <;> cases σ <;> simp [qsh, ε, ε']
  have hlat1 : p.z + (j₁ : ℂ) * p.τ + ((ε + ε' : ℝ) : ℂ) ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * p.τ, im_natCast_mul_pos hM p.im_pos⟩).lattice := by
    rw [← hq₁, ← hqsh, show p.z + (((q₁ : ℚ) : ℝ) : ℂ) * p.τ + (((qsh : ℚ) : ℝ) : ℂ) =
      p.z + (q₁ : ℂ) * p.τ + (qsh : ℂ) by push_cast; ring]
    exact isGenericJacobiPt_notMem_lat hM q₁ qsh
  have hlat2 : p.z + (j₂ : ℂ) * p.τ - ((ε + ε' : ℝ) : ℂ) ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * p.τ, im_natCast_mul_pos hM p.im_pos⟩).lattice := by
    rw [← hq₂, ← hqsh, show p.z + (((q₂ : ℚ) : ℝ) : ℂ) * p.τ - (((qsh : ℚ) : ℝ) : ℂ) =
      p.z + (q₂ : ℂ) * p.τ + ((-qsh : ℚ) : ℂ) by push_cast; ring]
    exact isGenericJacobiPt_notMem_lat hM q₂ (-qsh)
  rw [Complex.ofReal_add] at hlat1 hlat2
  have hT_psi := (lemma_2_1_2_T_transform hM ε ε' j₁ j₂ hε hε' ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
    p.im_pos p.z p.z 0 hlat1 hlat2).2
  have hT_τ : (sl2ActPt ModularGroup.T p).τ = p.τ + 1 := by simp [sl2ActPt, ModularGroup.coe_T]
  have hT_z : (sl2ActPt ModularGroup.T p).z = p.z := by simp [sl2ActPt, ModularGroup.coe_T]
  simp only [jacobiSlash, LinearMap.coe_mk, AddHom.coe_mk, ModularGroup.coe_T, Matrix.of_apply,
    Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_zero, Int.cast_one,
    mul_zero, zero_mul, zero_div, Complex.exp_zero, one_mul, psiOverDenom, hT_τ, hT_z]
  rw [hT_psi, (eq_5_5_smallN4Denom_modular p.im_pos p.z).2 σ sign]
  cases σ <;> cases sign <;> simp [psiOverDenom, ε, ε', Pi.smul_apply, smul_eq_mul] <;>
    field_simp [I_ne_zero]

private lemma jacobiSlash_S_psiOverDenom {M : ℕ} (hM : 0 < M) (σ : SmallN4Sector) (sign : Bool)
    (j₁ j₂ : ℝ)
    (hj₁ : ∃ n₁ : ℤ, j₁ - (if σ = .NS then 1 / 2 else 0) = n₁)
    (hj₂ : ∃ n₂ : ℤ, j₂ - (if σ = .NS then 1 / 2 else 0) = n₂) :
    let ε : ℝ := if sign then 1 / 2 else 0
    let σ' : SmallN4Sector := if sign then .NS else .R
    let sign' : Bool := if σ = .NS then true else false
    jacobiSlash M ModularGroup.S (psiOverDenom σ sign M j₁ j₂) =
      ∑ a ∈ Finset.Ico (0 : ℤ) M, ∑ b ∈ Finset.Ico (0 : ℤ) M,
        (((if σ = .NS ∧ sign = true then (-1 : ℂ) else 1) / M) *
          cexp (-2 * π * I * (((ε : ℂ) + a) * j₂ + ((ε : ℂ) + b) * j₁) / M)) •
          psiOverDenom σ' sign' M (ε + a) (ε + b) := by
  dsimp only
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  ext p
  have hτ0 : p.τ ≠ 0 := ne_of_apply_ne Complex.im (by simpa using p.im_pos.ne')
  let ε : ℝ := if sign then 1 / 2 else 0
  let ε' : ℝ := if σ = .NS then 1 / 2 else 0
  have hε : ε = 0 ∨ ε = 1 / 2 := by cases sign <;> simp [ε]
  have hε' : ε' = 0 ∨ ε' = 1 / 2 := by cases σ <;> simp [ε']
  have hlat1 : ∀ a ∈ Finset.Ico (0 : ℤ) M, p.z + ((ε : ℂ) + a) * p.τ + (ε' : ℂ) ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * p.τ, im_natCast_mul_pos hM p.im_pos⟩).lattice := by
    intro a _
    let q₁ : ℚ := (if sign then 1 / 2 else 0) + a
    let q₂ : ℚ := if σ = .NS then 1 / 2 else 0
    have heq : p.z + ((ε : ℂ) + a) * p.τ + (ε' : ℂ) = p.z + (q₁ : ℂ) * p.τ + (q₂ : ℂ) := by
      cases sign <;> cases σ <;> simp [q₁, q₂, ε, ε']
    rw [heq]; exact isGenericJacobiPt_notMem_lat hM q₁ q₂
  have hlat2 : ∀ a ∈ Finset.Ico (0 : ℤ) M, p.z + ((ε : ℂ) + a) * p.τ - (ε' : ℂ) ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * p.τ, im_natCast_mul_pos hM p.im_pos⟩).lattice := by
    intro a _
    let q₁ : ℚ := (if sign then 1 / 2 else 0) + a
    let q₂ : ℚ := -(if σ = .NS then 1 / 2 else 0)
    have heq : p.z + ((ε : ℂ) + a) * p.τ - (ε' : ℂ) = p.z + (q₁ : ℂ) * p.τ + (q₂ : ℂ) := by
      cases sign <;> cases σ <;> simp [q₁, q₂, ε, ε', sub_eq_add_neg]
    rw [heq]; exact isGenericJacobiPt_notMem_lat hM q₁ q₂
  have hS_psi := lemma_2_1_1_S_transform hM ε ε' j₁ j₂ hε hε' hj₁ hj₂ p.im_pos p.z p.z 0
    hlat1 hlat2
  have hS_τ : (sl2ActPt ModularGroup.S p).τ = -1 / p.τ := by
    simp [sl2ActPt, ModularGroup.coe_S, neg_div]
  have hS_z : (sl2ActPt ModularGroup.S p).z = p.z / p.τ := by simp [sl2ActPt, ModularGroup.coe_S]
  obtain ⟨hS_NS_t, hS_NS_f, hS_R_t, hS_R_f⟩ := (eq_5_5_smallN4Denom_modular p.im_pos p.z).1
  have hS_den :
      smallN4Denom σ sign (-1 / p.τ) (p.z / p.τ) =
        (if σ = .NS ∧ sign = true then -1 else 1) * p.τ *
          cexp (2 * π * I * p.z ^ 2 / p.τ) *
          smallN4Denom (if sign then .NS else .R) (if σ = .NS then true else false) p.τ p.z :=
    by cases σ <;> cases sign <;> simp [hS_NS_t, hS_NS_f, hS_R_t, hS_R_f]
  have hden_ne : smallN4Denom (if sign then .NS else .R) (if σ = .NS then true else false)
      p.τ p.z ≠ 0 := isGenericJacobiPt_smallN4Denom_ne_zero _ _ p
  have hexp_prod :
      cexp (2 * π * I * ((M : ℂ) - 1) / M * 1 * p.z ^ 2 / (1 * p.τ + 0)) *
          cexp (2 * π * I * p.z * p.z / (M * p.τ)) =
        cexp (2 * π * I * p.z ^ 2 / p.τ) := by
    rw [← Complex.exp_add]; congr 1; field_simp [hM0, hτ0]; ring
  simp only [jacobiSlash, LinearMap.coe_mk, AddHom.coe_mk, ModularGroup.coe_S, Matrix.of_apply,
    Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_one, Int.cast_zero,
    psiOverDenom, hS_τ, hS_z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hS_psi, hS_den]
  have he_ne : cexp (2 * π * I * p.z ^ 2 / p.τ) ≠ 0 := Complex.exp_ne_zero _
  have hsgn_sq : (if σ = .NS ∧ sign = true then (-1 : ℂ) else 1) *
      (if σ = .NS ∧ sign = true then -1 else 1) = 1 := by split_ifs <;> norm_num
  have hε_eq : (if (if σ = .NS then true else false) = true then (1 / 2 : ℝ) else 0) = ε' := by
    cases σ <;> simp [ε']
  simp_rw [hε_eq]
  set S_sum := ∑ a ∈ Finset.Ico (0 : ℤ) M, ∑ b ∈ Finset.Ico (0 : ℤ) M,
    cexp (-2 * π * I * (((ε : ℂ) + a) * j₂ + ((ε : ℂ) + b) * j₁) / M) *
      appellPsi M 1 0 ε' (ε + a) (ε + b) p.τ p.z p.z 0
  have hrhs_sum :
      (∑ a ∈ Finset.Ico (0 : ℤ) M, ∑ b ∈ Finset.Ico (0 : ℤ) M,
          ((if σ = .NS ∧ sign = true then (-1 : ℂ) else 1) / M *
            cexp (-2 * π * I * (((ε : ℂ) + a) * j₂ + ((ε : ℂ) + b) * j₁) / M)) *
            (appellPsi M 1 0 ε' (ε + a) (ε + b) p.τ p.z p.z 0 /
              smallN4Denom (if sign then .NS else .R) (if σ = .NS then true else false)
                p.τ p.z)) =
        ((if σ = .NS ∧ sign = true then (-1 : ℂ) else 1) /
          (M * smallN4Denom (if sign then .NS else .R) (if σ = .NS then true else false)
            p.τ p.z)) * S_sum := by
    dsimp [S_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hrhs_sum]
  calc cexp (2 * π * I * ((M : ℂ) - 1) / M * 1 * p.z ^ 2 / (1 * p.τ + 0)) *
          (p.τ / M * cexp (2 * π * I * p.z * p.z / (M * p.τ)) * S_sum /
            ((if σ = .NS ∧ sign = true then -1 else 1) * p.τ *
              cexp (2 * π * I * p.z ^ 2 / p.τ) *
              smallN4Denom (if sign then .NS else .R) (if σ = .NS then true else false)
                p.τ p.z))
      = ((cexp (2 * π * I * ((M : ℂ) - 1) / M * 1 * p.z ^ 2 / (1 * p.τ + 0)) *
            cexp (2 * π * I * p.z * p.z / (M * p.τ))) * p.τ * S_sum) /
          ((if σ = .NS ∧ sign = true then -1 else 1) * p.τ *
            cexp (2 * π * I * p.z ^ 2 / p.τ) * M *
            smallN4Denom (if sign then .NS else .R) (if σ = .NS then true else false)
              p.τ p.z) := by
          field_simp [hM0, hτ0, he_ne, hden_ne,
            show (if σ = .NS ∧ sign = true then (-1 : ℂ) else 1) ≠ 0 by split_ifs <;> norm_num]
    _ = _ := by
          rw [hexp_prod]
          field_simp [hM0, hτ0, he_ne, hden_ne,
            show (if σ = .NS ∧ sign = true then (-1 : ℂ) else 1) ≠ 0 by split_ifs <;> norm_num]
          linear_combination -S_sum * hsgn_sq

/-- **Theorem 11.1 `1)` (`\label{n4:thm:2023-103a}`, `main.tex:4572–4584`)**: for every positive
integer $M > 0$, the $\mathbb{C}$-linear span `ddotHSpan1 M` of the meromorphic continuations
`ddotHCharExt` (agreeing identically on `InSmallN4Strip` with
`(ddotH σ tp M 1 0 k₁ k₂).char sign` for `(σ, sign) ∈ {(.NS, true), (.NS, false), (.R, true)}`
via `ddotHCharExt_eq_char_on_strip` and Equation `(7.3)` via `eq_7_3_ddotH_char`) is
$SL_2(\mathbb{Z})$-invariant under `jacobiSlash M`. See also
`theorem_11_1_1_ddotH_char_invariance` for the direct `(ddotH ...).char` bridge on
`InSmallN4Strip`. -/
theorem theorem_11_1_1_SL2Z_span_invariance {M : ℕ} (hM : 0 < M) (γ : SL(2, ℤ))
    {f : GenericJacobiPt → ℂ} (hf : f ∈ ddotHSpan1 M) :
    jacobiSlash M γ f ∈ ddotHSpan1 M := by
  refine sl2z_span_invariant_of_S_T M (ddotHSpan1 M) ?_ ?_ γ f hf
  · intro g hg
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
      (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hg
    rintro _ ⟨tp, k₁, k₂, htp, hrange, rfl | rfl | rfl⟩
    · have hpsi : ∀ (j₁ j₂ : ℝ),
          (∃ n₁ : ℤ, j₁ - 1 / 2 = n₁) → (∃ n₂ : ℤ, j₂ - 1 / 2 = n₂) →
          jacobiSlash M ModularGroup.S (psiOverDenom .NS true M j₁ j₂) ∈ ddotHSpan1 M := by
        intro j₁ j₂ hj₁ hj₂
        rw [jacobiSlash_S_psiOverDenom hM .NS true j₁ j₂ (by simpa using hj₁) (by simpa using hj₂)]
        refine sum_mem fun a ha ↦ sum_mem fun b hb ↦ Submodule.smul_mem _ _ ?_
        simpa [add_comm] using psiOverDenom_NS_mem_span1 hM true ha hb
      rcases htp with rfl | rfl
      · dsimp [ddotHCharExt]; rw [map_smul]
        exact Submodule.smul_mem _ _ (hpsi _ _ ⟨k₁, by ring⟩
          ⟨(M : ℤ) - k₁ - k₂ - 1, by push_cast; ring⟩)
      · dsimp [ddotHCharExt]; rw [map_smul]
        exact Submodule.smul_mem _ _ (hpsi _ _ ⟨(M : ℤ) - k₁ - 1, by push_cast; ring⟩
          ⟨k₁ + k₂, by push_cast; ring⟩)
    · have hpsi : ∀ (j₁ j₂ : ℝ),
          (∃ n₁ : ℤ, j₁ - 1 / 2 = n₁) → (∃ n₂ : ℤ, j₂ - 1 / 2 = n₂) →
          jacobiSlash M ModularGroup.S (psiOverDenom .NS false M j₁ j₂) ∈ ddotHSpan1 M := by
        intro j₁ j₂ hj₁ hj₂
        rw [jacobiSlash_S_psiOverDenom hM .NS false j₁ j₂
          (by simpa using hj₁) (by simpa using hj₂)]
        refine sum_mem fun a ha ↦ sum_mem fun b hb ↦ Submodule.smul_mem _ _ ?_
        simpa using psiOverDenom_R_mem_span hM true ha hb
      rcases htp with rfl | rfl
      · dsimp [ddotHCharExt]; rw [map_smul]
        exact Submodule.smul_mem _ _ (hpsi _ _ ⟨k₁, by ring⟩
          ⟨(M : ℤ) - k₁ - k₂ - 1, by push_cast; ring⟩)
      · dsimp [ddotHCharExt]; rw [map_smul]
        exact Submodule.smul_mem _ _ (hpsi _ _ ⟨(M : ℤ) - k₁ - 1, by push_cast; ring⟩
          ⟨k₁ + k₂, by push_cast; ring⟩)
    · have hpsi : ∀ (j₁ j₂ : ℝ),
          (∃ n₁ : ℤ, j₁ = n₁) → (∃ n₂ : ℤ, j₂ = n₂) →
          jacobiSlash M ModularGroup.S (psiOverDenom .R true M j₁ j₂) ∈ ddotHSpan1 M := by
        intro j₁ j₂ ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
        rw [jacobiSlash_S_psiOverDenom hM .R true j₁ j₂
          ⟨n₁, by simp [hn₁]⟩ ⟨n₂, by simp [hn₂]⟩]
        refine sum_mem fun a ha ↦ sum_mem fun b hb ↦ Submodule.smul_mem _ _ ?_
        simpa [add_comm] using psiOverDenom_NS_mem_span1 hM false ha hb
      rcases htp with rfl | rfl
      · dsimp [ddotHCharExt]; rw [map_smul]
        exact Submodule.smul_mem _ _ (hpsi _ _ ⟨(M : ℤ) - k₁, by push_cast; ring⟩
          ⟨k₁ + k₂ + 1, by push_cast; ring⟩)
      · dsimp [ddotHCharExt]
        exact hpsi _ _ ⟨k₁ + 1, by push_cast; ring⟩ ⟨(M : ℤ) - k₁ - k₂, by push_cast; ring⟩
  · intro g hg
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
      (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hg
    rintro _ ⟨tp, k₁, k₂, htp, hrange, rfl | rfl | rfl⟩
    · have hmem : ddotHCharExt .NS false tp M k₁ k₂ ∈ ddotHSpan1 M :=
        Submodule.subset_span ⟨tp, k₁, k₂, htp, hrange, Or.inr (Or.inl rfl)⟩
      rcases htp with rfl | rfl
      · dsimp [ddotHCharExt] at hmem ⊢
        rw [one_smul, jacobiSlash_T_psiOverDenom hM .NS true _ _
          ⟨k₁, by simp only [↓reduceIte]; ring⟩
          ⟨(M : ℤ) - k₁ - k₂ - 1, by simp only [↓reduceIte]; push_cast; ring⟩, Bool.not_true]
        have heq : psiOverDenom .NS false M ((k₁ : ℝ) + 1 / 2)
            ((M : ℝ) - ((k₁ : ℝ) + k₂ + 1 / 2)) =
            (-1 : ℂ) • ((-1 : ℂ) • psiOverDenom .NS false M ((k₁ : ℝ) + 1 / 2)
              ((M : ℝ) - ((k₁ : ℝ) + k₂ + 1 / 2))) := by ext p; simp
        rw [heq]; exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hmem)
      · dsimp [ddotHCharExt] at hmem ⊢
        rw [one_smul] at hmem
        rw [map_smul, jacobiSlash_T_psiOverDenom hM .NS true _ _
          ⟨(M : ℤ) - k₁ - 1, by simp only [↓reduceIte]; push_cast; ring⟩
          ⟨k₁ + k₂, by simp only [↓reduceIte]; push_cast; ring⟩, Bool.not_true]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hmem)
    · have hmem : ddotHCharExt .NS true tp M k₁ k₂ ∈ ddotHSpan1 M :=
        Submodule.subset_span ⟨tp, k₁, k₂, htp, hrange, Or.inl rfl⟩
      rcases htp with rfl | rfl
      · dsimp [ddotHCharExt] at hmem ⊢
        rw [one_smul] at hmem
        rw [map_smul, jacobiSlash_T_psiOverDenom hM .NS false _ _
          ⟨k₁, by simp only [↓reduceIte]; ring⟩
          ⟨(M : ℤ) - k₁ - k₂ - 1, by simp only [↓reduceIte]; push_cast; ring⟩, Bool.not_false]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hmem)
      · dsimp [ddotHCharExt] at hmem ⊢
        rw [one_smul, jacobiSlash_T_psiOverDenom hM .NS false _ _
          ⟨(M : ℤ) - k₁ - 1, by simp only [↓reduceIte]; push_cast; ring⟩
          ⟨k₁ + k₂, by simp only [↓reduceIte]; push_cast; ring⟩, Bool.not_false]
        have heq : psiOverDenom .NS true M ((M : ℝ) - ((k₁ : ℝ) + 1 / 2))
            ((k₁ : ℝ) + k₂ + 1 / 2) =
            (-1 : ℂ) • ((-1 : ℂ) • psiOverDenom .NS true M ((M : ℝ) - ((k₁ : ℝ) + 1 / 2))
              ((k₁ : ℝ) + k₂ + 1 / 2)) := by ext p; simp
        rw [heq]; exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hmem)
    · have hmem : ddotHCharExt .R true tp M k₁ k₂ ∈ ddotHSpan1 M :=
        Submodule.subset_span ⟨tp, k₁, k₂, htp, hrange, Or.inr (Or.inr rfl)⟩
      rcases htp with rfl | rfl
      · dsimp [ddotHCharExt] at hmem ⊢
        rw [map_smul, jacobiSlash_T_psiOverDenom hM .R true _ _
          ⟨(M : ℤ) - k₁, by simp only [reduceCtorEq, ↓reduceIte]; push_cast; ring⟩
          ⟨k₁ + k₂ + 1, by simp only [reduceCtorEq, ↓reduceIte]; push_cast; ring⟩, smul_comm]
        exact Submodule.smul_mem _ _ hmem
      · dsimp [ddotHCharExt] at hmem ⊢
        rw [jacobiSlash_T_psiOverDenom hM .R true _ _
          ⟨k₁ + 1, by simp only [reduceCtorEq, ↓reduceIte]; push_cast; ring⟩
          ⟨(M : ℤ) - k₁ - k₂, by simp only [reduceCtorEq, ↓reduceIte]; push_cast; ring⟩]
        exact Submodule.smul_mem _ _ hmem

/-- **Theorem 11.1 `2)` (`\label{n4:thm:2023-103a}`, `main.tex:4585–4595`)**: for every positive
integer $M > 0$, the $\mathbb{C}$-linear span `ddotHSpan2 M` of the meromorphic continuations
`ddotHCharExt` (agreeing identically on `InSmallN4Strip` with
`(ddotH .R tp M 1 0 k₁ k₂).char false` via `ddotHCharExt_eq_char_on_strip` and Equation `(7.3)`
via `eq_7_3_ddotH_char`) is $SL_2(\mathbb{Z})$-invariant under `jacobiSlash M`. See also
`theorem_11_1_2_ddotH_char_invariance` for the direct `(ddotH ...).char` bridge on
`InSmallN4Strip`. -/
theorem theorem_11_1_2_SL2Z_span_invariance_R_minus {M : ℕ} (hM : 0 < M) (γ : SL(2, ℤ))
    {f : GenericJacobiPt → ℂ} (hf : f ∈ ddotHSpan2 M) :
    jacobiSlash M γ f ∈ ddotHSpan2 M := by
  refine sl2z_span_invariant_of_S_T M (ddotHSpan2 M) ?_ ?_ γ f hf
  · intro g hg
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
      (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hg
    rintro _ ⟨tp, k₁, k₂, htp, hrange, rfl⟩
    have hpsi : ∀ (j₁ j₂ : ℝ),
        (∃ n₁ : ℤ, j₁ = n₁) → (∃ n₂ : ℤ, j₂ = n₂) →
        jacobiSlash M ModularGroup.S (psiOverDenom .R false M j₁ j₂) ∈ ddotHSpan2 M := by
      intro j₁ j₂ ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
      rw [jacobiSlash_S_psiOverDenom hM .R false j₁ j₂
        ⟨n₁, by simp [hn₁]⟩ ⟨n₂, by simp [hn₂]⟩]
      refine sum_mem fun a ha ↦ sum_mem fun b hb ↦ Submodule.smul_mem _ _ ?_
      simpa using psiOverDenom_R_mem_span hM false ha hb
    rcases htp with rfl | rfl
    · dsimp [ddotHCharExt]; rw [map_smul]
      exact Submodule.smul_mem _ _ (hpsi _ _ ⟨(M : ℤ) - k₁, by push_cast; ring⟩
        ⟨k₁ + k₂ + 1, by push_cast; ring⟩)
    · dsimp [ddotHCharExt]
      exact hpsi _ _ ⟨k₁ + 1, by push_cast; ring⟩ ⟨(M : ℤ) - k₁ - k₂, by push_cast; ring⟩
  · intro g hg
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
      (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hg
    rintro _ ⟨tp, k₁, k₂, htp, hrange, rfl⟩
    have hmem : ddotHCharExt .R false tp M k₁ k₂ ∈ ddotHSpan2 M :=
      Submodule.subset_span ⟨tp, k₁, k₂, htp, hrange, rfl⟩
    rcases htp with rfl | rfl
    · dsimp [ddotHCharExt] at hmem ⊢
      rw [map_smul, jacobiSlash_T_psiOverDenom hM .R false _ _
        ⟨(M : ℤ) - k₁, by simp only [reduceCtorEq, ↓reduceIte]; push_cast; ring⟩
        ⟨k₁ + k₂ + 1, by simp only [reduceCtorEq, ↓reduceIte]; push_cast; ring⟩, smul_comm]
      exact Submodule.smul_mem _ _ hmem
    · dsimp [ddotHCharExt] at hmem ⊢
      rw [jacobiSlash_T_psiOverDenom hM .R false _ _
        ⟨k₁ + 1, by simp only [reduceCtorEq, ↓reduceIte]; push_cast; ring⟩
        ⟨(M : ℤ) - k₁ - k₂, by simp only [reduceCtorEq, ↓reduceIte]; push_cast; ring⟩]
      exact Submodule.smul_mem _ _ hmem

private lemma mem_span_fin_comb {s : Set (GenericJacobiPt → ℂ)} {f : GenericJacobiPt → ℂ}
    (hf : f ∈ Submodule.span ℂ s) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (g : Fin n → GenericJacobiPt → ℂ),
      (∀ i, g i ∈ s) ∧ ∀ p : GenericJacobiPt, f p = ∑ i, c i * g i p := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · intro g hg; exact ⟨1, fun _ ↦ 1, fun _ ↦ g, fun _ ↦ hg, fun p ↦ by simp⟩
  · exact ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun p ↦ by simp⟩
  · rintro x y _ _ ⟨n₁, c₁, g₁, hg₁, hp₁⟩ ⟨n₂, c₂, g₂, hg₂, hp₂⟩
    refine ⟨n₁ + n₂, Fin.addCases c₁ c₂, Fin.addCases g₁ g₂, fun i ↦ ?_, fun p ↦ ?_⟩
    · induction i using Fin.addCases with
      | left i => simpa using hg₁ i
      | right j => simpa using hg₂ j
    · rw [Pi.add_apply, hp₁ p, hp₂ p, Fin.sum_univ_add]; simp
  · rintro a x _ ⟨n, c, g, hg, hp⟩
    exact ⟨n, fun i ↦ a * c i, g, hg, fun p ↦ by simp [hp p, Finset.mul_sum, mul_assoc]⟩

/-- Conditional on `KacWakimotoA11AdmissibleConjecture`, every element `f ∈ ddotHSpan1 M` is a
finite `ℂ`-linear combination of `ddotHCharExt` generators on `GenericJacobiPt` and therefore
restricts on `InSmallN4Strip` to a finite `ℂ`-linear combination of the actual small $N=4$ module
characters `(ddotH σ tp M 1 0 k₁ k₂).char sign`. -/
theorem mem_ddotHSpan1_strip_eq (hKW : KacWakimotoA11AdmissibleConjecture) {M : ℕ} (hM : 0 < M)
    {f : GenericJacobiPt → ℂ} (hf : f ∈ ddotHSpan1 M) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (σ : Fin n → SmallN4Sector) (sign : Fin n → Bool)
      (tp : Fin n → AdmissibleType) (k₁ k₂ : Fin n → ℤ),
      (∀ i, (σ i = .NS ∨ (σ i = .R ∧ sign i = true)) ∧
        (tp i = .I ∨ tp i = .III) ∧ (tp i).paramRange M (k₁ i) (k₂ i)) ∧
      (∀ p : GenericJacobiPt,
        f p = ∑ i, c i * ddotHCharExt (σ i) (sign i) (tp i) M (k₁ i) (k₂ i) p) ∧
      (∀ p : GenericJacobiPt, InSmallN4Strip p.τ p.z →
        f p = ∑ i, c i * (ddotH (σ i) (tp i) M 1 0 (k₁ i) (k₂ i)).char (sign i) p.τ p.z) := by
  obtain ⟨n, c, g, hg, hglob⟩ := mem_span_fin_comb hf
  have hex : ∀ i, ∃ q : SmallN4Sector × Bool × AdmissibleType × ℤ × ℤ,
      (q.1 = .NS ∨ (q.1 = .R ∧ q.2.1 = true)) ∧ (q.2.2.1 = .I ∨ q.2.2.1 = .III) ∧
      q.2.2.1.paramRange M q.2.2.2.1 q.2.2.2.2 ∧
      g i = ddotHCharExt q.1 q.2.1 q.2.2.1 M q.2.2.2.1 q.2.2.2.2 := fun i ↦ by
    rcases hg i with ⟨tp, k₁, k₂, htp, hrange, h | h | h⟩
    · exact ⟨(.NS, true, tp, k₁, k₂), Or.inl rfl, htp, hrange, h⟩
    · exact ⟨(.NS, false, tp, k₁, k₂), Or.inl rfl, htp, hrange, h⟩
    · exact ⟨(.R, true, tp, k₁, k₂), Or.inr ⟨rfl, rfl⟩, htp, hrange, h⟩
  choose q hq using hex
  refine ⟨n, c, fun i ↦ (q i).1, fun i ↦ (q i).2.1, fun i ↦ (q i).2.2.1,
    fun i ↦ (q i).2.2.2.1, fun i ↦ (q i).2.2.2.2,
    fun i ↦ ⟨(hq i).1, (hq i).2.1, (hq i).2.2.1⟩, fun p ↦ ?_, fun p hz ↦ ?_⟩
  · rw [hglob p]; exact Finset.sum_congr rfl fun i _ ↦ by rw [(hq i).2.2.2]
  · rw [hglob p]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hq i).2.2.2, ddotHCharExt_eq_char_on_strip hKW _ _ _ (hq i).2.1 hM (hq i).2.2.1 p hz]

/-- Conditional on `KacWakimotoA11AdmissibleConjecture`, every element `f ∈ ddotHSpan2 M` is a
finite `ℂ`-linear combination of `ddotHCharExt` generators on `GenericJacobiPt` and therefore
restricts on `InSmallN4Strip` to a finite `ℂ`-linear combination of the actual small $N=4$ module
supercharacters `(ddotH .R tp M 1 0 k₁ k₂).char false`. -/
theorem mem_ddotHSpan2_strip_eq (hKW : KacWakimotoA11AdmissibleConjecture) {M : ℕ} (hM : 0 < M)
    {f : GenericJacobiPt → ℂ} (hf : f ∈ ddotHSpan2 M) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (tp : Fin n → AdmissibleType) (k₁ k₂ : Fin n → ℤ),
      (∀ i, (tp i = .I ∨ tp i = .III) ∧ (tp i).paramRange M (k₁ i) (k₂ i)) ∧
      (∀ p : GenericJacobiPt,
        f p = ∑ i, c i * ddotHCharExt .R false (tp i) M (k₁ i) (k₂ i) p) ∧
      (∀ p : GenericJacobiPt, InSmallN4Strip p.τ p.z →
        f p = ∑ i, c i * (ddotH .R (tp i) M 1 0 (k₁ i) (k₂ i)).char false p.τ p.z) := by
  obtain ⟨n, c, g, hg, hglob⟩ := mem_span_fin_comb hf
  have hex : ∀ i, ∃ q : AdmissibleType × ℤ × ℤ,
      (q.1 = .I ∨ q.1 = .III) ∧ q.1.paramRange M q.2.1 q.2.2 ∧
      g i = ddotHCharExt .R false q.1 M q.2.1 q.2.2 := fun i ↦ by
    rcases hg i with ⟨tp, k₁, k₂, htp, hrange, h⟩
    exact ⟨(tp, k₁, k₂), htp, hrange, h⟩
  choose q hq using hex
  refine ⟨n, c, fun i ↦ (q i).1, fun i ↦ (q i).2.1, fun i ↦ (q i).2.2,
    fun i ↦ ⟨(hq i).1, (hq i).2.1⟩, fun p ↦ ?_, fun p hz ↦ ?_⟩
  · rw [hglob p]; exact Finset.sum_congr rfl fun i _ ↦ by rw [(hq i).2.2]
  · rw [hglob p]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hq i).2.2, ddotHCharExt_eq_char_on_strip hKW .R false _ (hq i).1 hM (hq i).2.1 p hz]

/-- **Theorem 11.1 `1)` (`(ddotH ...).char` bridge, `\label{n4:thm:2023-103a}`,
`main.tex:4572–4584`)**: conditional on `KacWakimotoA11AdmissibleConjecture`, directly connects
every generating small $N=4$ character `(ddotH σ tp M 1 0 k₁ k₂).char sign`
(`(σ, sign) ∈ {(.NS, true), (.NS, false), (.R, true)}`, with Equation `(7.3)` decomposition
`eq_7_3_ddotH_char`) to its meromorphic continuation
`F = ddotHCharExt σ sign tp M k₁ k₂ ∈ ddotHSpan1 M`, shows `jacobiSlash M γ F ∈ ddotHSpan1 M` for
every $\gamma \in SL_2(\mathbb{Z})$, and expresses `jacobiSlash M γ F` on `InSmallN4Strip` as a
finite $\mathbb{C}$-linear combination of `(ddotH (σ' i) (tp' i) M 1 0 (k₁' i) (k₂' i)).char`
(including directly on `(ddotH σ tp M 1 0 k₁ k₂).char sign (sl2ActPt γ p)` whenever `sl2ActPt γ p`
remains in `InSmallN4Strip`). -/
theorem theorem_11_1_1_ddotH_char_invariance (hKW : KacWakimotoA11AdmissibleConjecture)
    {M : ℕ} (hM : 0 < M) (γ : SL(2, ℤ))
    (σ : SmallN4Sector) (sign : Bool) (hσ : σ = .NS ∨ (σ = .R ∧ sign = true))
    (tp : AdmissibleType) (htp : tp = .I ∨ tp = .III) {k₁ k₂ : ℤ}
    (hrange : tp.paramRange M k₁ k₂) :
    let F : GenericJacobiPt → ℂ := ddotHCharExt σ sign tp M k₁ k₂
    F ∈ ddotHSpan1 M ∧
    jacobiSlash M γ F ∈ ddotHSpan1 M ∧
    (∀ p : GenericJacobiPt, InSmallN4Strip p.τ p.z →
      F p = (ddotH σ tp M 1 0 k₁ k₂).char sign p.τ p.z ∧
      F p =
        (qhrReducedModule σ (principalAdmissibleWeight tp M 1 0 k₁ k₂) 0).char sign
          p.τ p.z +
        (if sign then 1 else -1) *
          (qhrReducedModule σ (principalAdmissibleWeight tp M 1 1 k₁ k₂) 0).char sign
            p.τ p.z) ∧
    ∃ (n : ℕ) (c : Fin n → ℂ) (σ' : Fin n → SmallN4Sector) (sign' : Fin n → Bool)
      (tp' : Fin n → AdmissibleType) (k₁' k₂' : Fin n → ℤ),
      (∀ i, (σ' i = .NS ∨ (σ' i = .R ∧ sign' i = true)) ∧
        (tp' i = .I ∨ tp' i = .III) ∧ (tp' i).paramRange M (k₁' i) (k₂' i)) ∧
      (∀ p : GenericJacobiPt,
        jacobiSlash M γ F p =
          ∑ i, c i * ddotHCharExt (σ' i) (sign' i) (tp' i) M (k₁' i) (k₂' i) p) ∧
      (∀ p : GenericJacobiPt, InSmallN4Strip p.τ p.z →
        jacobiSlash M γ F p =
          ∑ i, c i *
            (ddotH (σ' i) (tp' i) M 1 0 (k₁' i) (k₂' i)).char (sign' i) p.τ p.z) ∧
      (∀ p : GenericJacobiPt,
        InSmallN4Strip (sl2ActPt γ p).τ (sl2ActPt γ p).z → InSmallN4Strip p.τ p.z →
          cexp (2 * π * I * ((M : ℂ) - 1) / M * (γ.1 1 0 : ℂ) * p.z ^ 2 /
              ((γ.1 1 0 : ℂ) * p.τ + (γ.1 1 1 : ℂ))) *
            (ddotH σ tp M 1 0 k₁ k₂).char sign (sl2ActPt γ p).τ (sl2ActPt γ p).z =
            ∑ i, c i *
              (ddotH (σ' i) (tp' i) M 1 0 (k₁' i) (k₂' i)).char (sign' i) p.τ p.z) := by
  dsimp only
  have hF_gen : ddotHCharExt σ sign tp M k₁ k₂ ∈ ddotHGenSet1 M := by
    refine ⟨tp, k₁, k₂, htp, hrange, ?_⟩
    rcases hσ with rfl | ⟨rfl, rfl⟩
    · cases sign <;> [exact Or.inr (Or.inl rfl); exact Or.inl rfl]
    · exact Or.inr (Or.inr rfl)
  have hF_span : ddotHCharExt σ sign tp M k₁ k₂ ∈ ddotHSpan1 M := Submodule.subset_span hF_gen
  have hγ_span : jacobiSlash M γ (ddotHCharExt σ sign tp M k₁ k₂) ∈ ddotHSpan1 M :=
    theorem_11_1_1_SL2Z_span_invariance hM γ hF_span
  obtain ⟨n, c, σ', sign', tp', k₁', k₂', hg, hglob, hstrip⟩ :=
    mem_ddotHSpan1_strip_eq hKW hM hγ_span
  refine ⟨hF_span, hγ_span,
    fun p hz ↦ ddotHCharExt_eq_qhr_sum_on_strip hKW σ sign tp htp hM hrange p hz,
    n, c, σ', sign', tp', k₁', k₂', hg, hglob, hstrip, fun p hz_act hz ↦ ?_⟩
  rw [← hstrip p hz, jacobiSlash_apply,
    ddotHCharExt_eq_char_on_strip hKW σ sign tp htp hM hrange (sl2ActPt γ p) hz_act]

/-- **Theorem 11.1 `2)` (`(ddotH ...).char` bridge, `\label{n4:thm:2023-103a}`,
`main.tex:4585–4595`)**: conditional on `KacWakimotoA11AdmissibleConjecture`, directly connects
every generating small $N=4$ Ramond supercharacter `(ddotH .R tp M 1 0 k₁ k₂).char false` (with
Equation `(7.3)` decomposition `eq_7_3_ddotH_char`) to its meromorphic continuation
`F = ddotHCharExt .R false tp M k₁ k₂ ∈ ddotHSpan2 M`, shows `jacobiSlash M γ F ∈ ddotHSpan2 M` for
every $\gamma \in SL_2(\mathbb{Z})$, and expresses `jacobiSlash M γ F` on `InSmallN4Strip` as a
finite $\mathbb{C}$-linear combination of `(ddotH .R (tp' i) M 1 0 (k₁' i) (k₂' i)).char false`
(including directly on `(ddotH .R tp M 1 0 k₁ k₂).char false (sl2ActPt γ p)` whenever `sl2ActPt γ p`
remains in `InSmallN4Strip`). -/
theorem theorem_11_1_2_ddotH_char_invariance (hKW : KacWakimotoA11AdmissibleConjecture)
    {M : ℕ} (hM : 0 < M) (γ : SL(2, ℤ))
    (tp : AdmissibleType) (htp : tp = .I ∨ tp = .III) {k₁ k₂ : ℤ}
    (hrange : tp.paramRange M k₁ k₂) :
    let F : GenericJacobiPt → ℂ := ddotHCharExt .R false tp M k₁ k₂
    F ∈ ddotHSpan2 M ∧
    jacobiSlash M γ F ∈ ddotHSpan2 M ∧
    (∀ p : GenericJacobiPt, InSmallN4Strip p.τ p.z →
      F p = (ddotH .R tp M 1 0 k₁ k₂).char false p.τ p.z ∧
      F p =
        (qhrReducedModule .R (principalAdmissibleWeight tp M 1 0 k₁ k₂) 0).char false
          p.τ p.z +
        (-1 : ℂ) *
          (qhrReducedModule .R (principalAdmissibleWeight tp M 1 1 k₁ k₂) 0).char false
            p.τ p.z) ∧
    ∃ (n : ℕ) (c : Fin n → ℂ) (tp' : Fin n → AdmissibleType) (k₁' k₂' : Fin n → ℤ),
      (∀ i, (tp' i = .I ∨ tp' i = .III) ∧ (tp' i).paramRange M (k₁' i) (k₂' i)) ∧
      (∀ p : GenericJacobiPt,
        jacobiSlash M γ F p =
          ∑ i, c i * ddotHCharExt .R false (tp' i) M (k₁' i) (k₂' i) p) ∧
      (∀ p : GenericJacobiPt, InSmallN4Strip p.τ p.z →
        jacobiSlash M γ F p =
          ∑ i, c i * (ddotH .R (tp' i) M 1 0 (k₁' i) (k₂' i)).char false p.τ p.z) ∧
      (∀ p : GenericJacobiPt,
        InSmallN4Strip (sl2ActPt γ p).τ (sl2ActPt γ p).z → InSmallN4Strip p.τ p.z →
          cexp (2 * π * I * ((M : ℂ) - 1) / M * (γ.1 1 0 : ℂ) * p.z ^ 2 /
              ((γ.1 1 0 : ℂ) * p.τ + (γ.1 1 1 : ℂ))) *
            (ddotH .R tp M 1 0 k₁ k₂).char false (sl2ActPt γ p).τ (sl2ActPt γ p).z =
            ∑ i, c i * (ddotH .R (tp' i) M 1 0 (k₁' i) (k₂' i)).char false p.τ p.z) := by
  dsimp only
  have hF_gen : ddotHCharExt .R false tp M k₁ k₂ ∈ ddotHGenSet2 M :=
    ⟨tp, k₁, k₂, htp, hrange, rfl⟩
  have hF_span : ddotHCharExt .R false tp M k₁ k₂ ∈ ddotHSpan2 M := Submodule.subset_span hF_gen
  have hγ_span : jacobiSlash M γ (ddotHCharExt .R false tp M k₁ k₂) ∈ ddotHSpan2 M :=
    theorem_11_1_2_SL2Z_span_invariance_R_minus hM γ hF_span
  obtain ⟨n, c, tp', k₁', k₂', hg, hglob, hstrip⟩ := mem_ddotHSpan2_strip_eq hKW hM hγ_span
  refine ⟨hF_span, hγ_span, fun p hz ↦ ?_, n, c, tp', k₁', k₂', hg, hglob, hstrip,
    fun p hz_act hz ↦ ?_⟩
  · simpa using ddotHCharExt_eq_qhr_sum_on_strip hKW .R false tp htp hM hrange p hz
  · rw [← hstrip p hz, jacobiSlash_apply,
      ddotHCharExt_eq_char_on_strip hKW .R false tp htp hM hrange (sl2ActPt γ p) hz_act]

private lemma ddotHCharExt_witness_ne_zero {M : ℕ} (hM : 0 < M)
    (σ : SmallN4Sector) (sign : Bool) :
    ddotHCharExt σ sign .I M 0 0
      ⟨I, (Real.sqrt 2 : ℝ) - I / 4,
        ((isGenericJacobiPt_iff _ _).mp genericJacobiPt_witness_in_strip.1).1,
        ((isGenericJacobiPt_iff _ _).mp genericJacobiPt_witness_in_strip.1).2⟩ ≠ 0 := by
  let p : GenericJacobiPt :=
    ⟨I, (Real.sqrt 2 : ℝ) - I / 4,
      ((isGenericJacobiPt_iff _ _).mp genericJacobiPt_witness_in_strip.1).1,
      ((isGenericJacobiPt_iff _ _).mp genericJacobiPt_witness_in_strip.1).2⟩
  have hMτ := im_natCast_mul_pos hM p.im_pos
  have hden := isGenericJacobiPt_smallN4Denom_ne_zero σ sign p
  have heta : η ((M : ℂ) * p.τ) ≠ 0 := ModularForm.eta_ne_zero hMτ
  let εQ : ℚ := if sign then 1 / 2 else 0
  have hεQ : ((εQ : ℚ) : ℝ) = if sign then 1 / 2 else 0 := by cases sign <;> simp [εQ]
  have hlat_of : ∀ q : ℚ, ∀ sgn : ℤ,
      p.z + ((q : ℝ) : ℂ) * p.τ + (sgn : ℂ) * Complex.ofReal (if sign then 1 / 2 else 0) ∉
        (UpperHalfPlane.periodPair ⟨(M : ℂ) * p.τ, hMτ⟩).lattice := fun q sgn ↦ by
    rw [← hεQ, show p.z + (((q : ℚ) : ℝ) : ℂ) * p.τ +
        (sgn : ℂ) * (((εQ : ℚ) : ℝ) : ℂ) =
      p.z + (q : ℂ) * p.τ + ((sgn * εQ : ℚ) : ℂ) by push_cast; ring]
    exact isGenericJacobiPt_notMem_lat hM q (sgn * εQ)
  have hpsi_ne : ∀ (q₁ q₂ : ℚ) (n : ℤ),
      ((q₁ : ℂ) + (q₂ : ℂ)) = (n : ℂ) →
      appellPsi M 1 0 (if sign then 1 / 2 else 0) q₁ q₂ p.τ p.z p.z 0 ≠ 0 := by
    intro q₁ q₂ n hsum
    have h1 := hlat_of q₁ 1
    have h2 := hlat_of q₂ (-1)
    simp only [Int.cast_one, one_mul, Int.cast_neg, neg_one_mul, ← sub_eq_add_neg] at h1 h2
    have hpsi_eq := appellPsi_one_int_eq hM 0 (if sign then 1 / 2 else 0) q₁ q₂
      p.im_pos p.z p.z 0 h1 h2
    simp only [Int.cast_zero] at hpsi_eq
    rw [hpsi_eq]
    have hnum_lat : p.z + p.z + ((q₁ : ℝ) + (q₂ : ℝ) : ℂ) * p.τ ∉
        (UpperHalfPlane.periodPair ⟨(M : ℂ) * p.τ, hMτ⟩).lattice := by
      intro hmem
      obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hmem
      have him := congrArg Complex.im hab
      have hsum' : ((q₁ : ℝ) : ℂ) + ((q₂ : ℝ) : ℂ) = (n : ℂ) := by simpa using hsum
      rw [hsum'] at him
      dsimp only [p] at him
      simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one,
        Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
        add_zero, Complex.sub_im, Complex.ofReal_im, Complex.div_ofNat_im,
        Complex.I_im, Complex.I_re, Complex.natCast_re, Complex.natCast_im] at him
      have hZ : 2 * (a * (M : ℤ)) = 2 * n - 1 := by
        have hR : 2 * ((a : ℝ) * (M : ℝ)) = 2 * (n : ℝ) - 1 := by linarith
        exact_mod_cast hR
      omega
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (Complex.exp_ne_zero _))
      (div_ne_zero
        (mul_ne_zero (pow_ne_zero 3 heta) ((jacobiTheta11_eq_zero_iff hMτ _).not.mpr hnum_lat))
        (mul_ne_zero ((jacobiTheta11_eq_zero_iff hMτ _).not.mpr h1)
          ((jacobiTheta11_eq_zero_iff hMτ _).not.mpr h2)))
  cases σ
  · have hpsi := hpsi_ne (1 / 2) ((M : ℚ) - 1 / 2) M (by push_cast; ring)
    rw [ddotHCharExt_apply]; dsimp only
    rw [show ((0 : ℤ) : ℝ) + 1 / 2 = ((1 / 2 : ℚ) : ℝ) by norm_num,
      show (M : ℝ) - (((0 : ℤ) : ℝ) + (0 : ℤ) + 1 / 2) = (((M : ℚ) - 1 / 2 : ℚ) : ℝ) by
        push_cast; ring]
    exact mul_ne_zero (by cases sign <;> norm_num) (div_ne_zero hpsi hden)
  · have hpsi := hpsi_ne (M : ℚ) 1 (M + 1) (by push_cast; ring)
    rw [ddotHCharExt_apply]; dsimp only
    rw [show (M : ℝ) - ((0 : ℤ) : ℝ) = ((M : ℚ) : ℝ) by push_cast; ring,
      show ((0 : ℤ) : ℝ) + (0 : ℤ) + 1 = ((1 : ℚ) : ℝ) by norm_num]
    exact mul_ne_zero (by norm_num) (div_ne_zero hpsi hden)

/-- Explicit joint non-vacuity for **Theorem 11.1**: at the strip witness
`p = (I, √2 - I / 4)`, both `p` and `sl2ActPt ModularGroup.T p` lie in `InSmallN4Strip`, and for
every `M > 0` the admissible range `AdmissibleType.I.paramRange M 0 0` holds, both generating
sets `ddotHGenSet1 M` and `ddotHGenSet2 M` are nonempty, both spans `ddotHSpan1 M` and
`ddotHSpan2 M` are nontrivial (`≠ ⊥`), and `ddotHCharExt σ sign .I M 0 0 p ≠ 0` for every
`σ, sign`. -/
theorem theorem_11_1_nonvacuity :
    let p : GenericJacobiPt :=
      ⟨I, (Real.sqrt 2 : ℝ) - I / 4,
        ((isGenericJacobiPt_iff _ _).mp genericJacobiPt_witness_in_strip.1).1,
        ((isGenericJacobiPt_iff _ _).mp genericJacobiPt_witness_in_strip.1).2⟩
    InSmallN4Strip p.τ p.z ∧
    InSmallN4Strip (sl2ActPt ModularGroup.T p).τ (sl2ActPt ModularGroup.T p).z ∧
    ∀ {M : ℕ}, 0 < M →
      AdmissibleType.I.paramRange M 0 0 ∧
      (ddotHGenSet1 M).Nonempty ∧ (ddotHGenSet2 M).Nonempty ∧
      ddotHSpan1 M ≠ ⊥ ∧ ddotHSpan2 M ≠ ⊥ ∧
      ∀ σ sign, ddotHCharExt σ sign .I M 0 0 p ≠ 0 := by
  let p : GenericJacobiPt :=
    ⟨I, (Real.sqrt 2 : ℝ) - I / 4,
      ((isGenericJacobiPt_iff _ _).mp genericJacobiPt_witness_in_strip.1).1,
      ((isGenericJacobiPt_iff _ _).mp genericJacobiPt_witness_in_strip.1).2⟩
  have hz_p : InSmallN4Strip p.τ p.z := genericJacobiPt_witness_in_strip.2
  have hz_Tp :
      InSmallN4Strip (sl2ActPt ModularGroup.T p).τ (sl2ActPt ModularGroup.T p).z := by
    simp only [sl2ActPt_apply, ModularGroup.coe_T, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Int.cast_one, Int.cast_zero, one_mul, zero_mul, zero_add, div_one]
    dsimp only [p]
    rw [inSmallN4Strip_iff]
    simp only [Complex.add_im, Complex.I_im, Complex.one_im, add_zero, Complex.sub_im,
      Complex.ofReal_im, Complex.div_ofNat_im, zero_sub]
    norm_num
  refine ⟨hz_p, hz_Tp, fun {M} hM ↦ ?_⟩
  have hrange : AdmissibleType.I.paramRange M 0 0 := by
    rw [AdmissibleType.paramRange_def]; exact ⟨le_rfl, le_rfl, by omega⟩
  have hg1 : ddotHCharExt .NS true .I M 0 0 ∈ ddotHGenSet1 M :=
    ⟨.I, 0, 0, Or.inl rfl, hrange, Or.inl rfl⟩
  have hg2 : ddotHCharExt .R false .I M 0 0 ∈ ddotHGenSet2 M :=
    ⟨.I, 0, 0, Or.inl rfl, hrange, rfl⟩
  have hne_bot : ∀ (W : Submodule ℂ (GenericJacobiPt → ℂ)) {f}, f ∈ W → f p ≠ 0 → W ≠ ⊥ :=
    fun W f hf hfp hbot ↦ hfp (by rw [hbot, Submodule.mem_bot] at hf; exact congrFun hf p)
  exact ⟨hrange, ⟨_, hg1⟩, ⟨_, hg2⟩,
    hne_bot _ (Submodule.subset_span hg1) (ddotHCharExt_witness_ne_zero hM .NS true),
    hne_bot _ (Submodule.subset_span hg2) (ddotHCharExt_witness_ne_zero hM .R false),
    ddotHCharExt_witness_ne_zero hM⟩

/-- Conditional on `KacWakimotoA11AdmissibleConjecture`, non-vanishing of the actual small $N=4$
characters `(ddotH σ .I M 1 0 0 0).char sign` and their Equation `(7.3)` QHR decompositions at
the strip witness `p = (I, √2 - I / 4)` for every `M > 0`. -/
theorem theorem_11_1_ddotH_char_nonvacuity (hKW : KacWakimotoA11AdmissibleConjecture)
    {M : ℕ} (hM : 0 < M) (σ : SmallN4Sector) (sign : Bool) :
    let p : GenericJacobiPt :=
      ⟨I, (Real.sqrt 2 : ℝ) - I / 4,
        ((isGenericJacobiPt_iff _ _).mp genericJacobiPt_witness_in_strip.1).1,
        ((isGenericJacobiPt_iff _ _).mp genericJacobiPt_witness_in_strip.1).2⟩
    (ddotH σ .I M 1 0 0 0).char sign p.τ p.z ≠ 0 ∧
    (qhrReducedModule σ (principalAdmissibleWeight .I M 1 0 0 0) 0).char sign p.τ p.z +
      (if sign then 1 else -1) *
        (qhrReducedModule σ (principalAdmissibleWeight .I M 1 1 0 0) 0).char sign
          p.τ p.z ≠ 0 := by
  dsimp only
  have ⟨hz_p, _, h⟩ := theorem_11_1_nonvacuity
  have ⟨hrange, _, _, _, _, hne⟩ := h hM
  obtain ⟨hchar, hqhr⟩ :=
    ddotHCharExt_eq_qhr_sum_on_strip hKW σ sign .I (Or.inl rfl) hM hrange _ hz_p
  exact ⟨by rw [← hchar]; exact hne σ sign, by
    simp only [Int.cast_zero] at hqhr; rw [← hqhr]; exact hne σ sign⟩

end Papers.arxiv_2301_04028
