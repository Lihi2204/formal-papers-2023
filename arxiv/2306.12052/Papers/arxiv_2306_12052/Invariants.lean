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

public import Papers.arxiv_2306_12052.IndefiniteUnitary

/-!
# Trace and Extended Discriminant $\triangle(T)$ in $U(1,1;\mathbb{H})$

This module formalizes Section 2.1 of Cailing Yao, Bingzhe Hou, and Xiaoqi Feng, *Some invariants of
$U(1,1;\mathbb{H})$ and diagonalization* (`arXiv:2306.12052v1`), under standard Lean axioms.

1. **Extended discriminant $\triangle(T)$**:
   Defines `deltaExt T = ‖T 0 1 - star (T 1 0)‖ ^ 2 - ((T 0 0).re - (T 1 1).re) ^ 2` on
   $2 \times 2$ quaternionic matrices, proves `deltaExt_eq_cpwDelta` when $b \neq \overline{c}$ and
   $c \neq 0$, establishes the four-branch behavior on $U(1,1;\mathbb{H})$, and relates the sign
   and vanishing of `deltaExt` to the Cao–Parker–Wang simple/compound classification.
2. **Trace identity and $\mathrm{GL}_2(\mathbb{H})$ / $U(1,1;\mathbb{H})$ similarity invariance**:
   Proves Theorem `deltaExt_eq_trace_formula`:
   $\triangle(T) = \frac{1}{4}(\mathrm{Tr}(T))^2 - \frac{1}{2}\mathrm{Tr}(T^2) - 2$ for every
   $T \in U(1,1;\mathbb{H})$, yielding invariance of $\triangle(T)$ under all $U(1,1;\mathbb{H})$
   and $\mathrm{GL}_2(\mathbb{H})$ similarities preserving $U(1,1;\mathbb{H})$.
3. **Powers $T^2$, $T^3$, $T^6$ and the $\mathrm{Tr}(T) = 0$ corollaries**:
   Proves Proposition `deltaExt_sq` ($\triangle(T^2) = (\mathrm{Tr}(T))^2\,\triangle(T)$), the two
   $\mathrm{Tr}(T) = 0$ corollaries (simplicity of $g_{T^2}$ and sharp bound
   $\mathrm{Tr}(T^2) \le 4$ with equality iff $d \in \mathbb{R}$, handling both $t = -1$ and
   $t \neq -1$ cleanly without division-by-zero gaps), Proposition `deltaExt_cube`
   ($\triangle(T^3) = (\frac{1}{2}(\mathrm{Tr}(T))^2 + \frac{1}{2}\mathrm{Tr}(T^2) - 1)^2
   \triangle(T)$), and Corollary `deltaExt_pow_six`.

## Main declarations

* `Papers.arxiv_2306_12052.deltaExt`, `Papers.arxiv_2306_12052.deltaExt_eq_cpwDelta`,
  `Papers.arxiv_2306_12052.deltaExt_eq_trace_formula`,
  `Papers.arxiv_2306_12052.IsU11HSimilar.deltaExt_eq`: extended discriminant $\triangle(T)$,
  trace expression, and similarity invariance.
* `Papers.arxiv_2306_12052.deltaExt_sq`,
  `Papers.arxiv_2306_12052.sq_isSimpleMobiusCPW_of_trace_zero`,
  `Papers.arxiv_2306_12052.quatRealTrace_sq_le_four_of_trace_zero`,
  `Papers.arxiv_2306_12052.quatRealTrace_sq_eq_four_iff_of_trace_zero`,
  `Papers.arxiv_2306_12052.deltaExt_cube`, `Papers.arxiv_2306_12052.deltaExt_pow_six`:
  power identities and traceless sharp trace inequality.

## Source correspondence

* `main.tex`, Section 2.1 (lines 215–477):
  - Lines 222–260 and Lemma 2.1 (lines 236–260): `deltaExt`, `deltaExt_def`,
    `deltaExt_eq_cpwDelta`, `deltaExt_four_cases`, `deltaExt_neg_iff_isCompoundEllipticCPW`,
    `deltaExt_zero_of_isSimpleMobiusCPW`, `deltaExt_eq_zero_iff_cpw`,
    `deltaExt_pos_iff_isCompoundLoxodromicCPW`.
  - Theorem 2.2 (`\label{triT}`, lines 262–294): `deltaExt_eq_trace_formula`,
    `IsGLSimilar.deltaExt_eq`, `IsU11HSimilar.deltaExt_eq`.
  - Proposition 2.3 (`\label{triT2}`, lines 296–324): `deltaExt_sq`.
  - Corollary 2.4 (lines 326–367): `sq_isSimpleMobiusCPW_of_trace_zero`.
  - Corollary 2.5 (lines 369–426):
    `quatRealTrace_sq_le_four_of_trace_zero`, `quatRealTrace_sq_eq_four_iff_of_trace_zero`.
  - Proposition 2.6 (`\label{triT3}`, lines 428–464): `deltaExt_cube`.
  - Corollary 2.7 (`\label{triT6}`, lines 466–477): `deltaExt_pow_six`.

## Formalization Notes

None (see `Papers/arxiv_2306_12052/IndefiniteUnitary.lean` and
`README.md#formalization-notes` for errata elsewhere in the paper).
-/

@[expose] public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2306_12052

section InvariantsDelta

private theorem quat_norm_sq_eq (q : ℍ[ℝ]) :
    ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']

private theorem quat_add_star_eq (q : ℍ[ℝ]) :
    q + star q = (((2 * q.re : ℝ)) : ℍ[ℝ]) := by
  ext <;> simp [two_mul]

private theorem quat_re_mul_comm (p q : ℍ[ℝ]) : (p * q).re = (q * p).re := by
  simp only [Quaternion.re_mul]; ring

private theorem quat_re_mul_cycle (p q r : ℍ[ℝ]) : (p * q * r).re = (r * p * q).re := by
  rw [quat_re_mul_comm (p * q) r, mul_assoc]

private theorem quat_re_sq (q : ℍ[ℝ]) :
    (q ^ 2).re = 2 * q.re ^ 2 - ‖q‖ ^ 2 := by
  rw [sq, Quaternion.re_mul, quat_norm_sq_eq]
  ring

private theorem quat_im_norm_sq (q : ℍ[ℝ]) :
    ‖q.im‖ ^ 2 = ‖q‖ ^ 2 - q.re ^ 2 := by
  rw [quat_norm_sq_eq, quat_norm_sq_eq]
  simp only [Quaternion.re_im]
  change 0 ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 =
    q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 - q.re ^ 2
  ring

private theorem quat_norm_sq_sub (p q : ℍ[ℝ]) :
    ‖p - q‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 - 2 * (p * star q).re := by
  have h1 : (p - q) * star (p - q) = (((‖p - q‖ ^ 2 : ℝ)) : ℍ[ℝ]) := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq]
  have h2 : p * star p = (((‖p‖ ^ 2 : ℝ)) : ℍ[ℝ]) := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq]
  have h3 : q * star q = (((‖q‖ ^ 2 : ℝ)) : ℍ[ℝ]) := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq]
  have hre := congrArg QuaternionAlgebra.re h1
  rw [Quaternion.re_coe] at hre
  rw [← hre]
  have hexp : (p - q) * star (p - q) = p * star p + q * star q - (p * star q + q * star p) := by
    simp only [star_sub, sub_mul, mul_sub]
    abel
  have hre_pq : (q * star p).re = (p * star q).re := by
    have hs : star (p * star q) = q * star p := by simp
    rw [← hs, Quaternion.re_star]
  rw [hexp, Quaternion.re_sub, Quaternion.re_add, Quaternion.re_add, h2, h3,
    Quaternion.re_coe, Quaternion.re_coe, hre_pq]
  ring

private theorem quat_re_mul_im_abs_le (x y : ℍ[ℝ]) (hx : x.re = 0) (hy : y.re = 0) :
    |(x * y).re| ≤ ‖x‖ * ‖y‖ := by
  have hxy : (x * y).re = -(x.imI * y.imI + x.imJ * y.imJ + x.imK * y.imK) := by
    simp [hx, hy]; ring
  rw [hxy, abs_neg]
  have hcs : (x.imI * y.imI + x.imJ * y.imJ + x.imK * y.imK) ^ 2 ≤
      ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
    rw [quat_norm_sq_eq, quat_norm_sq_eq, hx, hy]
    nlinarith [sq_nonneg (x.imI * y.imJ - x.imJ * y.imI),
      sq_nonneg (x.imI * y.imK - x.imK * y.imI),
      sq_nonneg (x.imJ * y.imK - x.imK * y.imJ)]
  have hsq : |x.imI * y.imI + x.imJ * y.imJ + x.imK * y.imK| ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 := by
    rw [sq_abs, mul_pow]
    exact hcs
  nlinarith [abs_nonneg (x.imI * y.imI + x.imJ * y.imJ + x.imK * y.imK),
    mul_nonneg (norm_nonneg x) (norm_nonneg y)]

/-- Extended Cao–Parker–Wang discriminant on $M_2(\mathbb{H})$:
$\triangle(T) = \|b - \overline{c}\|^2 - (a_0 - d_0)^2$. -/
noncomputable def deltaExt (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) : ℝ :=
  ‖T 0 1 - star (T 1 0)‖ ^ 2 - ((T 0 0).re - (T 1 1).re) ^ 2

/-- Definitional expansion of `deltaExt`. -/
theorem deltaExt_def (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    deltaExt T = ‖T 0 1 - star (T 1 0)‖ ^ 2 - ((T 0 0).re - (T 1 1).re) ^ 2 := rfl

@[simp, grind =]
theorem deltaExt_one : deltaExt (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) = 0 := by
  simp [deltaExt_def]

@[grind =]
theorem deltaExt_neg_one : deltaExt (-1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) = 0 := by
  simp [deltaExt_def]

@[simp, grind =]
theorem deltaExt_neg (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) : deltaExt (-T) = deltaExt T := by
  rw [deltaExt_def, deltaExt_def]
  have h1 : -T 0 1 - star (-T 1 0) = -(T 0 1 - star (T 1 0)) := by
    rw [star_neg]; abel
  simp only [Matrix.neg_apply, h1, norm_neg, Quaternion.re_neg]
  ring

/-- Coincidence lemma: for any $T \in U(1,1;\mathbb{H})$ with $b \neq \overline{c}$ and
$c \neq 0$, `deltaExt T` coincides with `cpwDelta T`. -/
theorem deltaExt_eq_cpwDelta {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hT : IsJUnitaryQuat T)
    (_hbc : T 0 1 ≠ star (T 1 0)) (hc : T 1 0 ≠ 0) :
    deltaExt T = cpwDelta T := by
  obtain ⟨had, _, hac, _, h5⟩ := (isJUnitaryQuat_iff_entry_conditions T).mp hT
  let u : ℍ[ℝ] := (star (T 1 0))⁻¹ * T 0 1 - 1
  have hstar_c : star (T 1 0) ≠ 0 := by simpa using hc
  have hfactor : T 0 1 - star (T 1 0) = star (T 1 0) * u := by
    simp only [u, mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hstar_c, one_mul]
  have hnorm_c : ‖star (T 1 0)‖ ^ 2 = ‖T 1 1‖ ^ 2 - 1 := by
    rw [norm_star, ← had]; linarith
  have hnorm_diff : ‖T 0 1 - star (T 1 0)‖ ^ 2 = ‖u‖ ^ 2 * (‖T 1 1‖ ^ 2 - 1) := by
    rw [hfactor, norm_mul, mul_pow, hnorm_c, mul_comm]
  have ha_re : (T 0 0).re = ((star (T 1 0))⁻¹ * T 0 1 * star (T 1 1)).re := by
    have h := congrArg (fun q ↦ q * (star (T 1 0))⁻¹) h5
    have ha_id : T 0 0 = T 0 1 * star (T 1 1) * (star (T 1 0))⁻¹ := by
      simpa [mul_assoc, hstar_c] using h
    rw [ha_id]
    exact quat_re_mul_cycle (T 0 1) (star (T 1 1)) (star (T 1 0))⁻¹
  have hre_diff : (T 0 0).re - (T 1 1).re = (u * star (T 1 1)).re := by
    have h1 : (T 1 1).re = (star (T 1 1)).re := (Quaternion.re_star (T 1 1)).symm
    have h2 : u * star (T 1 1) = (star (T 1 0))⁻¹ * T 0 1 * star (T 1 1) - star (T 1 1) := by
      simp [u, sub_mul]
    rw [h2, Quaternion.re_sub, ← ha_re, ← h1]
  have him_eq : (u * star (T 1 1)).im =
      ((star (T 1 0))⁻¹ * T 0 1 * star (T 1 1) + T 1 1).im := by
    have h1 : u * star (T 1 1) = (star (T 1 0))⁻¹ * T 0 1 * star (T 1 1) - star (T 1 1) := by
      simp [u, sub_mul]
    have hsum : star (T 1 1) + T 1 1 = (((2 * (T 1 1).re : ℝ)) : ℍ[ℝ]) := by
      rw [add_comm]; exact quat_add_star_eq (T 1 1)
    have hdiff : ((star (T 1 0))⁻¹ * T 0 1 * star (T 1 1) + T 1 1) - (u * star (T 1 1)) =
        (((2 * (T 1 1).re : ℝ)) : ℍ[ℝ]) := by
      rw [h1]
      calc
        ((star (T 1 0))⁻¹ * T 0 1 * star (T 1 1) + T 1 1) -
            ((star (T 1 0))⁻¹ * T 0 1 * star (T 1 1) - star (T 1 1))
          = star (T 1 1) + T 1 1 := by abel
        _ = (((2 * (T 1 1).re : ℝ)) : ℍ[ℝ]) := hsum
    have him0 : (((star (T 1 0))⁻¹ * T 0 1 * star (T 1 1) + T 1 1) -
        (u * star (T 1 1))).im = 0 := by
      rw [hdiff, Quaternion.im_coe]
    rw [Quaternion.im_sub, sub_eq_zero] at him0
    exact him0.symm
  rw [deltaExt_def, cpwDelta_def, hnorm_diff, hre_diff, ← him_eq, quat_im_norm_sq, norm_mul,
    mul_pow, norm_star]
  ring

/-- When $T \in U(1,1;\mathbb{H})$ has $b = \overline{c} \neq 0$, then $a$ is conjugate to
$\overline{d}$ (specifically $a = \overline{c}\,\overline{d}\,\overline{c}^{-1}$) and hence
$\mathrm{Re}(a) = \mathrm{Re}(d)$. -/
theorem re_diag_eq_of_isJUnitaryQuat_of_eq_star {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsJUnitaryQuat T) (hbc : T 0 1 = star (T 1 0)) (hc : T 1 0 ≠ 0) :
    (T 0 0).re = (T 1 1).re := by
  obtain ⟨_, _, _, _, h5⟩ := (isJUnitaryQuat_iff_entry_conditions T).mp hT
  have hstar_c : star (T 1 0) ≠ 0 := by simpa using hc
  have h5' : T 0 0 * star (T 1 0) = star (T 1 0) * star (T 1 1) := by simpa [hbc] using h5
  have hmul := congrArg (fun q ↦ q * (star (T 1 0))⁻¹) h5'
  have ha_id : T 0 0 = star (T 1 0) * star (T 1 1) * (star (T 1 0))⁻¹ := by
    simpa [mul_assoc, hstar_c] using hmul
  rw [ha_id, quat_re_mul_cycle, inv_mul_cancel₀ hstar_c, one_mul, Quaternion.re_star]

/-- Four-case value characterization of `deltaExt` on $U(1,1;\mathbb{H})$. -/
theorem deltaExt_four_cases {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hT : IsJUnitaryQuat T) :
    (T 0 1 = 0 ∧ T 1 0 = 0 ∧ (T 0 0).re = (T 1 1).re → deltaExt T = 0) ∧
    (T 0 1 = 0 ∧ T 1 0 = 0 ∧ (T 0 0).re ≠ (T 1 1).re → deltaExt T < 0) ∧
    (T 0 1 = star (T 1 0) ∧ T 1 0 ≠ 0 → deltaExt T = 0) ∧
    (T 0 1 ≠ star (T 1 0) ∧ T 1 0 ≠ 0 → deltaExt T = cpwDelta T) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hb, hc, hre⟩; simp [deltaExt_def, hb, hc, hre]
  · rintro ⟨hb, hc, hne⟩
    rw [deltaExt_def, hb, hc]
    simp only [star_zero, sub_zero, norm_zero, zero_pow two_ne_zero, zero_sub, neg_lt_zero]
    exact sq_pos_iff.mpr (sub_ne_zero.mpr hne)
  · rintro ⟨hbc, hc⟩
    rw [deltaExt_def, hbc, re_diag_eq_of_isJUnitaryQuat_of_eq_star hT hbc hc]
    simp
  · rintro ⟨hbc, hc⟩
    exact deltaExt_eq_cpwDelta hT hbc hc

/-- Whenever $T \in U(1,1;\mathbb{H})$ is simple (`IsSimpleMobiusCPW T`), `deltaExt T = 0`. -/
theorem deltaExt_zero_of_isSimpleMobiusCPW {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsJUnitaryQuat T) (hS : IsSimpleMobiusCPW T) : deltaExt T = 0 := by
  rw [isSimpleMobiusCPW_iff] at hS
  rcases eq_or_ne (T 1 0) 0 with hc | hc
  · have hb : T 0 1 = 0 := by simp [hS.1, hc]
    exact (deltaExt_four_cases hT).1 ⟨hb, hc, hS.2 hc⟩
  · exact (deltaExt_four_cases hT).2.2.1 ⟨hS.1, hc⟩

/-- On $U(1,1;\mathbb{H})$, `deltaExt T = 0` iff $T$ is simple or compound parabolic. -/
theorem deltaExt_eq_zero_iff_cpw {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hT : IsJUnitaryQuat T) :
    deltaExt T = 0 ↔ IsSimpleMobiusCPW T ∨ IsCompoundParabolicCPW T := by
  have h4 := deltaExt_four_cases hT
  constructor
  · intro h0
    rcases cpw_sixfold_exhaustion hT with h1 | h2 | h3 | h4c | h5 | h6
    · exact Or.inl (Or.inl h1)
    · rcases h2 with ⟨hb, hc, hne⟩ | ⟨hbc, hc, hdel⟩
      · exact absurd h0 (ne_of_lt (h4.2.1 ⟨hb, hc, hne⟩))
      · rw [h4.2.2.2 ⟨hbc, hc⟩] at h0
        linarith
    · exact Or.inl (Or.inr (Or.inl h3))
    · exact Or.inr h4c
    · exact Or.inl (Or.inr (Or.inr h5))
    · rcases h6 with ⟨hbc, hc, hdel⟩
      rw [h4.2.2.2 ⟨hbc, hc⟩] at h0
      linarith
  · rintro (hS | ⟨hbc, hc, hdel⟩)
    · exact deltaExt_zero_of_isSimpleMobiusCPW hT hS
    · rw [h4.2.2.2 ⟨hbc, hc⟩, hdel]

/-- On $U(1,1;\mathbb{H})$, `deltaExt T < 0` iff $T$ is compound elliptic. -/
theorem deltaExt_neg_iff_isCompoundEllipticCPW {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsJUnitaryQuat T) : deltaExt T < 0 ↔ IsCompoundEllipticCPW T := by
  have h4 := deltaExt_four_cases hT
  constructor
  · intro hneg
    rcases cpw_sixfold_exhaustion hT with h1 | h2 | h3 | h4c | h5 | h6
    · exact absurd (deltaExt_zero_of_isSimpleMobiusCPW hT (Or.inl h1)) (ne_of_lt hneg)
    · exact h2
    · exact absurd (deltaExt_zero_of_isSimpleMobiusCPW hT (Or.inr (Or.inl h3))) (ne_of_lt hneg)
    · rcases h4c with ⟨hbc, hc, hdel⟩
      rw [h4.2.2.2 ⟨hbc, hc⟩, hdel] at hneg
      exact absurd hneg (lt_irrefl 0)
    · exact absurd (deltaExt_zero_of_isSimpleMobiusCPW hT (Or.inr (Or.inr h5))) (ne_of_lt hneg)
    · rcases h6 with ⟨hbc, hc, hdel⟩
      rw [h4.2.2.2 ⟨hbc, hc⟩] at hneg
      linarith
  · rintro (⟨hb, hc, hne⟩ | ⟨hbc, hc, hdel⟩)
    · exact h4.2.1 ⟨hb, hc, hne⟩
    · rw [h4.2.2.2 ⟨hbc, hc⟩]; exact hdel

/-- On $U(1,1;\mathbb{H})$, `0 < deltaExt T` iff $T$ is compound loxodromic. -/
theorem deltaExt_pos_iff_isCompoundLoxodromicCPW {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsJUnitaryQuat T) : 0 < deltaExt T ↔ IsCompoundLoxodromicCPW T := by
  have h4 := deltaExt_four_cases hT
  constructor
  · intro hpos
    rcases cpw_sixfold_exhaustion hT with h1 | h2 | h3 | h4c | h5 | h6
    · exact absurd (deltaExt_zero_of_isSimpleMobiusCPW hT (Or.inl h1)) (ne_of_gt hpos)
    · exact absurd ((deltaExt_neg_iff_isCompoundEllipticCPW hT).mpr h2) (not_lt_of_gt hpos)
    · exact absurd (deltaExt_zero_of_isSimpleMobiusCPW hT (Or.inr (Or.inl h3))) (ne_of_gt hpos)
    · rcases h4c with ⟨hbc, hc, hdel⟩
      rw [h4.2.2.2 ⟨hbc, hc⟩, hdel] at hpos
      exact absurd hpos (lt_irrefl 0)
    · exact absurd (deltaExt_zero_of_isSimpleMobiusCPW hT (Or.inr (Or.inr h5))) (ne_of_gt hpos)
    · exact h6
  · rintro ⟨hbc, hc, hdel⟩
    rw [h4.2.2.2 ⟨hbc, hc⟩]; exact hdel

/-- For every $T \in U(1,1;\mathbb{H})$, the extended discriminant satisfies
$\triangle(T) = \frac{1}{4}(\mathrm{Tr}(T))^2 - \frac{1}{2}\mathrm{Tr}(T^2) - 2$. -/
theorem deltaExt_eq_trace_formula {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hT : IsJUnitaryQuat T) :
    deltaExt T = (1 / 4 : ℝ) * (quatRealTrace T) ^ 2 - (1 / 2 : ℝ) * quatRealTrace (T ^ 2) - 2 := by
  obtain ⟨had, hbc, hac, _, _⟩ := (isJUnitaryQuat_iff_entry_conditions T).mp hT
  have hT2_00 : (T ^ 2) 0 0 = T 0 0 ^ 2 + T 0 1 * T 1 0 := by
    rw [sq]; simp [Matrix.mul_apply, Fin.sum_univ_two, sq]
  have hT2_11 : (T ^ 2) 1 1 = T 1 0 * T 0 1 + T 1 1 ^ 2 := by
    rw [sq]; simp [Matrix.mul_apply, Fin.sum_univ_two, sq]
  have hTr2 : quatRealTrace (T ^ 2) =
      4 * (T 0 0).re ^ 2 + 4 * (T 1 1).re ^ 2 - 2 * ‖T 0 0‖ ^ 2 - 2 * ‖T 1 1‖ ^ 2 +
        4 * (T 0 1 * T 1 0).re := by
    rw [quatRealTrace_fin_two, hT2_00, hT2_11, Quaternion.re_add, Quaternion.re_add,
      quat_re_sq (T 0 0), quat_re_sq (T 1 1), quat_re_mul_comm (T 1 0) (T 0 1)]
    ring
  have hnorm_b : ‖T 0 1‖ ^ 2 = ‖T 1 0‖ ^ 2 := by rw [hbc]
  have hnorm_a : ‖T 0 0‖ ^ 2 = 1 + ‖T 1 0‖ ^ 2 := by linarith
  have hnorm_d : ‖T 1 1‖ ^ 2 = 1 + ‖T 1 0‖ ^ 2 := by rw [← had, hnorm_a]
  have hdelta_expand : deltaExt T =
      ‖T 0 1‖ ^ 2 + ‖T 1 0‖ ^ 2 - 2 * (T 0 1 * T 1 0).re - ((T 0 0).re - (T 1 1).re) ^ 2 := by
    rw [deltaExt_def, quat_norm_sq_sub, norm_star, star_star]
  rw [quatRealTrace_fin_two, hTr2, hdelta_expand, hnorm_b, hnorm_a, hnorm_d]
  ring

/-- Similarity invariance of `deltaExt` under any $\mathrm{GL}_2(\mathbb{H})$-similarity whose
source and target both lie in $U(1,1;\mathbb{H})$. -/
theorem IsGLSimilar.deltaExt_eq {T T' : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsJUnitaryQuat T) (hT' : IsJUnitaryQuat T') (hsim : IsGLSimilar T T') :
    deltaExt T = deltaExt T' := by
  have hsq_sim : IsGLSimilar (T ^ 2) (T' ^ 2) := by
    obtain ⟨g, _, hg⟩ := hsim
    refine ⟨g, trivial, ?_⟩
    calc
      ((g⁻¹ : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ) : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) * T ^ 2 *
          (g : Matrix (Fin 2) (Fin 2) ℍ[ℝ])
        = (((g⁻¹ : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ) : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) * T *
            (g : Matrix (Fin 2) (Fin 2) ℍ[ℝ])) *
          (((g⁻¹ : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ) : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) * T *
            (g : Matrix (Fin 2) (Fin 2) ℍ[ℝ])) := by
            simp only [sq, Matrix.mul_assoc]
            have hgg : (g : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) *
                ((g⁻¹ : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ) : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) = 1 :=
              Units.mul_inv g
            calc
              ((g⁻¹ : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ) : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) *
                  (T * (T * (g : Matrix (Fin 2) (Fin 2) ℍ[ℝ])))
                = ((g⁻¹ : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ) : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) *
                    (T * (((g : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) *
                      ((g⁻¹ : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ) : Matrix (Fin 2) (Fin 2) ℍ[ℝ])) *
                      (T * (g : Matrix (Fin 2) (Fin 2) ℍ[ℝ])))) := by rw [hgg, Matrix.one_mul]
              _ = _ := by simp only [Matrix.mul_assoc]
      _ = T' ^ 2 := by rw [hg, sq]
  rw [deltaExt_eq_trace_formula hT, deltaExt_eq_trace_formula hT',
    hsim.quatRealTrace_eq, hsq_sim.quatRealTrace_eq]

/-- $U(1,1;\mathbb{H})$-similarity invariance of `deltaExt`. -/
theorem IsU11HSimilar.deltaExt_eq {T T' : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsJUnitaryQuat T) (hsim : IsU11HSimilar T T') :
    deltaExt T = deltaExt T' := by
  have hT' : IsJUnitaryQuat T' := by
    obtain ⟨X, hX, hEq⟩ := (isU11HSimilar_iff_exists_conj T T').mp hsim
    rw [← hEq]
    exact (hX.mul hT).mul hX.jUnitaryQuatInv_mem
  exact hsim.isGLSimilar.deltaExt_eq hT hT'

/-- For every $T \in U(1,1;\mathbb{H})$,
$\triangle(T^2) = (\mathrm{Tr}(T))^2 \cdot \triangle(T)$. -/
theorem deltaExt_sq {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hT : IsJUnitaryQuat T) :
    deltaExt (T ^ 2) = (quatRealTrace T) ^ 2 * deltaExt T := by
  obtain ⟨had, _, _, h4, h5⟩ := (isJUnitaryQuat_iff_entry_conditions T).mp hT
  let a := T 0 0; let b := T 0 1; let c := T 1 0; let d := T 1 1
  have ha0 : a + star a = (((2 * a.re : ℝ)) : ℍ[ℝ]) := quat_add_star_eq a
  have hd0 : d + star d = (((2 * d.re : ℝ)) : ℍ[ℝ]) := quat_add_star_eq d
  have hT2_00 : (T ^ 2) 0 0 = a ^ 2 + b * c := by
    rw [sq]; simp [a, b, c, Matrix.mul_apply, Fin.sum_univ_two, sq]
  have hT2_01 : (T ^ 2) 0 1 = a * b + b * d := by
    rw [sq]; simp [a, b, d, Matrix.mul_apply, Fin.sum_univ_two]
  have hT2_10 : (T ^ 2) 1 0 = c * a + d * c := by
    rw [sq]; simp [a, c, d, Matrix.mul_apply, Fin.sum_univ_two]
  have hT2_11 : (T ^ 2) 1 1 = c * b + d ^ 2 := by
    rw [sq]; simp [b, c, d, Matrix.mul_apply, Fin.sum_univ_two, sq]
  have h4' : star a * b = star c * d := h4
  have h5' : a * star c = b * star d := h5
  have hoff : (T ^ 2) 0 1 - star ((T ^ 2) 1 0) =
      (2 * (a.re + d.re)) • (b - star c) := by
    calc
      (T ^ 2) 0 1 - star ((T ^ 2) 1 0)
        = a * b + b * d - (star a * star c + star c * star d) := by
            rw [hT2_01, hT2_10, star_add, star_mul, star_mul]
      _ = (a + star a) * (b - star c) + (b - star c) * (d + star d) := by
            simp only [add_mul, mul_add, sub_mul, mul_sub]
            rw [h4', h5']
            abel
      _ = (((2 * a.re : ℝ)) : ℍ[ℝ]) * (b - star c) +
            (b - star c) * (((2 * d.re : ℝ)) : ℍ[ℝ]) := by rw [ha0, hd0]
      _ = (((2 * a.re : ℝ)) : ℍ[ℝ]) * (b - star c) +
            (((2 * d.re : ℝ)) : ℍ[ℝ]) * (b - star c) := by
            rw [Quaternion.coe_commutes (2 * d.re) (b - star c)]
      _ = (((2 * (a.re + d.re) : ℝ)) : ℍ[ℝ]) * (b - star c) := by
            rw [← add_mul, ← Quaternion.coe_add]; congr 2; ring
      _ = (2 * (a.re + d.re)) • (b - star c) := by
            rw [Quaternion.coe_mul_eq_smul]
  have hdiag : ((T ^ 2) 0 0).re - ((T ^ 2) 1 1).re =
      2 * (a.re + d.re) * (a.re - d.re) := by
    have had_norm : ‖a‖ ^ 2 = ‖d‖ ^ 2 := by rw [had]
    rw [hT2_00, hT2_11, Quaternion.re_add, Quaternion.re_add, quat_re_sq a, quat_re_sq d,
      quat_re_mul_comm c b, had_norm]
    ring
  rw [deltaExt_def, hoff, hdiag, quatRealTrace_fin_two, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs]
  change (2 * (a.re + d.re)) ^ 2 * ‖b - star c‖ ^ 2 -
      (2 * (a.re + d.re) * (a.re - d.re)) ^ 2 =
    (2 * (a.re + d.re)) ^ 2 * (‖b - star c‖ ^ 2 - (a.re - d.re) ^ 2)
  ring

/-- If $T \in U(1,1;\mathbb{H})$ satisfies $\mathrm{Tr}(T) = 0$, then $T^2$ corresponds to a
simple quaternionic Möbius transformation (`IsSimpleMobiusCPW (T ^ 2)`). -/
theorem sq_isSimpleMobiusCPW_of_trace_zero {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsJUnitaryQuat T) (htr : quatRealTrace T = 0) :
    IsSimpleMobiusCPW (T ^ 2) := by
  obtain ⟨_, _, _, h4, h5⟩ := (isJUnitaryQuat_iff_entry_conditions T).mp hT
  have ha_add_d : (T 0 0).re + (T 1 1).re = 0 := by
    rw [quatRealTrace_fin_two] at htr; linarith
  have hoff : (T ^ 2) 0 1 - star ((T ^ 2) 1 0) = 0 := by
    let a := T 0 0; let b := T 0 1; let c := T 1 0; let d := T 1 1
    have ha0 : a + star a = (((2 * a.re : ℝ)) : ℍ[ℝ]) := quat_add_star_eq a
    have hd0 : d + star d = (((2 * d.re : ℝ)) : ℍ[ℝ]) := quat_add_star_eq d
    have hT2_01 : (T ^ 2) 0 1 = a * b + b * d := by
      rw [sq]; simp [a, b, d, Matrix.mul_apply, Fin.sum_univ_two]
    have hT2_10 : (T ^ 2) 1 0 = c * a + d * c := by
      rw [sq]; simp [a, c, d, Matrix.mul_apply, Fin.sum_univ_two]
    calc
      (T ^ 2) 0 1 - star ((T ^ 2) 1 0)
        = (a + star a) * (b - star c) + (b - star c) * (d + star d) := by
            rw [hT2_01, hT2_10, star_add, star_mul, star_mul]
            simp only [add_mul, mul_add, sub_mul, mul_sub]
            have h4' : star a * b = star c * d := h4
            have h5' : a * star c = b * star d := h5
            rw [h4', h5']; abel
      _ = (((2 * (a.re + d.re) : ℝ)) : ℍ[ℝ]) * (b - star c) := by
            rw [ha0, hd0, ← Quaternion.coe_commutes (2 * d.re) (b - star c), ← add_mul,
              ← Quaternion.coe_add]
            congr 2; ring
      _ = 0 := by rw [ha_add_d]; simp
  have hbc2 : (T ^ 2) 0 1 = star ((T ^ 2) 1 0) := sub_eq_zero.mp hoff
  have hdel2 : deltaExt (T ^ 2) = 0 := by
    rw [deltaExt_sq hT, htr]; ring
  rw [isSimpleMobiusCPW_iff]
  refine ⟨hbc2, fun _ ↦ ?_⟩
  rw [deltaExt_def, hoff, norm_zero, zero_pow two_ne_zero, zero_sub, neg_eq_zero] at hdel2
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hdel2)

/-- Auxiliary bound on `deltaExt T` when $\mathrm{Tr}(T) = 0$ and $b \neq \overline{c}$:
$\triangle(T) \ge -4$ with equality iff $d \in \mathbb{R}$ (`(T 1 1).im = 0`). -/
private theorem deltaExt_ge_of_trace_zero_of_ne_star {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsJUnitaryQuat T) (htr : quatRealTrace T = 0) (hbc : T 0 1 ≠ star (T 1 0)) :
    -4 ≤ deltaExt T ∧ (deltaExt T = -4 ↔ (T 1 1).im = 0) := by
  obtain ⟨had, hbc_norm, hac, _, h5⟩ := (isJUnitaryQuat_iff_entry_conditions T).mp hT
  have hc : T 1 0 ≠ 0 := by
    intro hc0
    have hb0 : T 0 1 = 0 := by
      rw [hc0, norm_zero] at hbc_norm; exact norm_eq_zero.mp hbc_norm
    exact hbc (by simp [hb0, hc0])
  have hc_pos : 0 < ‖T 1 0‖ ^ 2 := sq_pos_iff.mpr (norm_ne_zero_iff.mpr hc)
  have hc_norm : ‖T 1 0‖ ^ 2 = ‖T 1 1‖ ^ 2 - 1 := by rw [← had]; linarith
  have ha_eq_neg_d : (T 0 0).re = -(T 1 1).re := by
    rw [quatRealTrace_fin_two] at htr; linarith
  let t : ℍ[ℝ] := (star (T 1 0))⁻¹ * T 0 1
  have hnorm_t : ‖t‖ = 1 := by
    have hb_norm_eq : ‖T 0 1‖ = ‖T 1 0‖ := hbc_norm
    rw [norm_mul, norm_inv, norm_star, hb_norm_eq, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc)]
  have hRt_sq : t.re ^ 2 ≤ 1 := by
    have h := quat_norm_sq_eq t
    rw [hnorm_t, one_pow] at h
    nlinarith [sq_nonneg t.imI, sq_nonneg t.imJ, sq_nonneg t.imK]
  have hd_pos : 0 < ‖T 1 1‖ ^ 2 := by linarith
  have hd_re_bound : (T 1 1).re ^ 2 ≤ ‖T 1 1‖ ^ 2 := by
    rw [quat_norm_sq_eq]
    nlinarith [sq_nonneg (T 1 1).imI, sq_nonneg (T 1 1).imJ, sq_nonneg (T 1 1).imK]
  have hre_t_d : (t * star (T 1 1)).re = -(T 1 1).re := by
    have hstar_c : star (T 1 0) ≠ 0 := by simpa using hc
    have ha_id : T 0 0 = T 0 1 * star (T 1 1) * (star (T 1 0))⁻¹ := by
      simpa [mul_assoc, hstar_c] using congrArg (fun q ↦ q * (star (T 1 0))⁻¹) h5
    have ha_re : (T 0 0).re = (t * star (T 1 1)).re := by
      rw [ha_id]
      exact quat_re_mul_cycle (T 0 1) (star (T 1 1)) (star (T 1 0))⁻¹
    linarith
  have htim : (t.im * (star (T 1 1)).im).re = -(T 1 1).re * (1 + t.re) := by
    have ht_split : t = (((t.re : ℝ)) : ℍ[ℝ]) + t.im := by ext <;> simp
    have hd_split : star (T 1 1) = (((T 1 1).re : ℝ) : ℍ[ℝ]) + (star (T 1 1)).im := by
      ext <;> simp
    have hmul_re : (t * star (T 1 1)).re =
        t.re * (T 1 1).re + (t.im * (star (T 1 1)).im).re := by
      conv_lhs => rw [ht_split, hd_split]
      have hre1 : ((((t.re : ℝ)) : ℍ[ℝ]) * (star (T 1 1)).im).re = 0 := by
        rw [Quaternion.coe_mul_eq_smul, Quaternion.re_smul, smul_eq_mul, Quaternion.re_im, mul_zero]
      have hre2 : (t.im * (((T 1 1).re : ℝ) : ℍ[ℝ])).re = 0 := by
        rw [← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul, Quaternion.re_smul,
          smul_eq_mul, Quaternion.re_im, mul_zero]
      have hre0 : ((((t.re : ℝ)) : ℍ[ℝ]) * (((T 1 1).re : ℝ) : ℍ[ℝ])).re =
          t.re * (T 1 1).re := by
        rw [Quaternion.coe_mul_eq_smul, Quaternion.re_smul, smul_eq_mul, Quaternion.re_coe]
      rw [add_mul, mul_add, mul_add, Quaternion.re_add, Quaternion.re_add, Quaternion.re_add,
        hre0, hre1, hre2]
      ring
    linarith
  have hcs := quat_re_mul_im_abs_le t.im (star (T 1 1)).im (by simp) (by simp)
  have him_sq_t : ‖t.im‖ ^ 2 = 1 - t.re ^ 2 := by
    rw [quat_im_norm_sq, hnorm_t, one_pow]
  have him_sq_d : ‖(star (T 1 1)).im‖ ^ 2 = ‖T 1 1‖ ^ 2 - (T 1 1).re ^ 2 := by
    rw [quat_im_norm_sq, norm_star, Quaternion.re_star]
  have hquad : ‖T 1 1‖ ^ 2 * t.re ^ 2 + 2 * (T 1 1).re ^ 2 * t.re +
      (2 * (T 1 1).re ^ 2 - ‖T 1 1‖ ^ 2) ≤ 0 := by
    have hsq1 : (-(T 1 1).re * (1 + t.re)) ^ 2 ≤ ‖t.im‖ ^ 2 * ‖(star (T 1 1)).im‖ ^ 2 := by
      rw [← htim, ← sq_abs, ← mul_pow]
      exact sq_le_sq' (by nlinarith [abs_nonneg (t.im * (star (T 1 1)).im).re]) hcs
    rw [him_sq_t, him_sq_d] at hsq1
    linarith
  have hdelta_expr : deltaExt T = 2 * ‖T 1 0‖ ^ 2 * (1 - t.re) - 4 * (T 1 1).re ^ 2 := by
    have hfac : T 0 1 - star (T 1 0) = star (T 1 0) * (t - 1) := by
      simp [t, mul_sub, ← mul_assoc, mul_inv_cancel₀ (by simpa using hc : star (T 1 0) ≠ 0)]
    have hnorm_t_sub : ‖t - 1‖ ^ 2 = 2 * (1 - t.re) := by
      rw [quat_norm_sq_sub, hnorm_t, norm_one, star_one, mul_one]; ring
    rw [deltaExt_def, hfac, norm_mul, mul_pow, norm_star, hnorm_t_sub, ha_eq_neg_d]
    ring
  have hge_neg4 : -4 ≤ deltaExt T := by
    by_cases hneg1 : 1 + t.re = 0
    · have ht_neg1 : t.re = -1 := by linarith
      rw [hdelta_expr, ht_neg1, hc_norm]
      nlinarith [hd_re_bound]
    · have hm1_pos : 0 < 1 + t.re := lt_of_le_of_ne (by nlinarith) (Ne.symm hneg1)
      have hprod_quad :
          (‖T 1 1‖ ^ 2 * t.re + (2 * (T 1 1).re ^ 2 - ‖T 1 1‖ ^ 2)) * (1 + t.re) ≤ 0 := by
        linarith
      have hRt_bound : ‖T 1 1‖ ^ 2 * (1 - t.re) ≥ 2 * (T 1 1).re ^ 2 := by
        have hfac_le : ‖T 1 1‖ ^ 2 * t.re + (2 * (T 1 1).re ^ 2 - ‖T 1 1‖ ^ 2) ≤ 0 :=
          nonpos_of_mul_nonpos_left hprod_quad hm1_pos
        linarith
      have hmul : deltaExt T * ‖T 1 1‖ ^ 2 ≥ -4 * (T 1 1).re ^ 2 := by
        rw [hdelta_expr, hc_norm]
        have h1 : 2 * (‖T 1 1‖ ^ 2 - 1) * (‖T 1 1‖ ^ 2 * (1 - t.re) - 2 * (T 1 1).re ^ 2) ≥ 0 :=
          mul_nonneg (by linarith [hc_norm, hc_pos]) (by linarith [hRt_bound])
        linarith
      have hmul2 : (-4 : ℝ) * ‖T 1 1‖ ^ 2 ≤ deltaExt T * ‖T 1 1‖ ^ 2 := by
        nlinarith [hd_re_bound]
      have hdiff_nonneg : 0 ≤ (deltaExt T + 4) * ‖T 1 1‖ ^ 2 := by linarith
      have hsum_nonneg : 0 ≤ deltaExt T + 4 := nonneg_of_mul_nonneg_left hdiff_nonneg hd_pos
      linarith
  refine ⟨hge_neg4, ?_⟩
  constructor
  · intro heq
    have hd_im0 : ‖(T 1 1).im‖ ^ 2 = 0 := by
      by_cases hneg1 : 1 + t.re = 0
      · have ht_neg1 : t.re = -1 := by linarith
        rw [hdelta_expr, ht_neg1, hc_norm] at heq
        have heq_norm : ‖T 1 1‖ ^ 2 = (T 1 1).re ^ 2 := by linarith
        rw [quat_im_norm_sq, heq_norm, sub_self]
      · have hm1_pos : 0 < 1 + t.re := lt_of_le_of_ne (by nlinarith) (Ne.symm hneg1)
        have hprod_quad :
            (‖T 1 1‖ ^ 2 * t.re + (2 * (T 1 1).re ^ 2 - ‖T 1 1‖ ^ 2)) * (1 + t.re) ≤ 0 := by
          linarith
        have hRt_bound : ‖T 1 1‖ ^ 2 * (1 - t.re) ≥ 2 * (T 1 1).re ^ 2 := by
          have hfac_le : ‖T 1 1‖ ^ 2 * t.re + (2 * (T 1 1).re ^ 2 - ‖T 1 1‖ ^ 2) ≤ 0 :=
            nonpos_of_mul_nonpos_left hprod_quad hm1_pos
          linarith
        have hmul : deltaExt T * ‖T 1 1‖ ^ 2 ≥ -4 * (T 1 1).re ^ 2 := by
          rw [hdelta_expr, hc_norm]
          have h1 : 2 * (‖T 1 1‖ ^ 2 - 1) * (‖T 1 1‖ ^ 2 * (1 - t.re) - 2 * (T 1 1).re ^ 2) ≥ 0 :=
            mul_nonneg (by linarith [hc_norm, hc_pos]) (by linarith [hRt_bound])
          linarith
        rw [heq] at hmul
        have heq_norm : ‖T 1 1‖ ^ 2 = (T 1 1).re ^ 2 := by linarith
        rw [quat_im_norm_sq, heq_norm, sub_self]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hd_im0)
  · intro him_zero
    have hd_norm_eq : ‖T 1 1‖ ^ 2 = (T 1 1).re ^ 2 := by
      have h := quat_im_norm_sq (T 1 1)
      rw [him_zero, norm_zero, zero_pow two_ne_zero] at h
      linarith
    have hd_re_ne : (T 1 1).re ≠ 0 := by
      intro h0; rw [h0, zero_pow two_ne_zero] at hd_norm_eq; linarith
    have ht_neg1 : t.re = -1 := by
      have him_d : (star (T 1 1)).im = 0 := by
        ext <;> simp [Quaternion.im_star]
        · have h := congrArg QuaternionAlgebra.imI him_zero; simpa using h
        · have h := congrArg QuaternionAlgebra.imJ him_zero; simpa using h
        · have h := congrArg QuaternionAlgebra.imK him_zero; simpa using h
      have htim0 : -(T 1 1).re * (1 + t.re) = 0 := by
        have h := htim
        rw [him_d, mul_zero, Quaternion.re_zero] at h
        exact h.symm
      rcases mul_eq_zero.mp htim0 with h1 | h2
      · exact absurd (by linarith : (T 1 1).re = 0) hd_re_ne
      · linarith
    rw [hdelta_expr, ht_neg1, hc_norm, hd_norm_eq]
    ring

/-- If $T \in U(1,1;\mathbb{H})$ has $\mathrm{Tr}(T) = 0$, then $\mathrm{Tr}(T^2) \le 4$. -/
theorem quatRealTrace_sq_le_four_of_trace_zero {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsJUnitaryQuat T) (htr : quatRealTrace T = 0) :
    quatRealTrace (T ^ 2) ≤ 4 := by
  have hformula : deltaExt T = -(1 / 2 : ℝ) * quatRealTrace (T ^ 2) - 2 := by
    rw [deltaExt_eq_trace_formula hT, htr]; ring
  have hge : -4 ≤ deltaExt T := by
    obtain ⟨had, _, hac, _, _⟩ := (isJUnitaryQuat_iff_entry_conditions T).mp hT
    have ha_eq_neg_d : (T 0 0).re = -(T 1 1).re := by
      rw [quatRealTrace_fin_two] at htr; linarith
    by_cases hbc : T 0 1 = star (T 1 0)
    · by_cases hc : T 1 0 = 0
      · have hnorm_d : ‖T 1 1‖ ^ 2 = 1 := by
          rw [← had]; linarith [show ‖T 1 0‖ ^ 2 = 0 by simp [hc]]
        have hd0_sq : (T 1 1).re ^ 2 ≤ 1 := by
          have h := quat_norm_sq_eq (T 1 1)
          rw [hnorm_d] at h
          nlinarith [sq_nonneg (T 1 1).imI, sq_nonneg (T 1 1).imJ, sq_nonneg (T 1 1).imK]
        rw [deltaExt_def, hbc, hc, star_zero, sub_self, norm_zero, zero_pow two_ne_zero,
          ha_eq_neg_d]
        linarith
      · rw [(deltaExt_four_cases hT).2.2.1 ⟨hbc, hc⟩]
        norm_num
    · exact (deltaExt_ge_of_trace_zero_of_ne_star hT htr hbc).1
  linarith

/-- For $T \in U(1,1;\mathbb{H})$ with $\mathrm{Tr}(T) = 0$, equality $\mathrm{Tr}(T^2) = 4$ holds
if and only if $d \in \mathbb{R}$ (`(T 1 1).im = 0`). -/
theorem quatRealTrace_sq_eq_four_iff_of_trace_zero {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsJUnitaryQuat T) (htr : quatRealTrace T = 0) :
    quatRealTrace (T ^ 2) = 4 ↔ (T 1 1).im = 0 := by
  have hformula : deltaExt T = -(1 / 2 : ℝ) * quatRealTrace (T ^ 2) - 2 := by
    rw [deltaExt_eq_trace_formula hT, htr]; ring
  have hiff_delta : quatRealTrace (T ^ 2) = 4 ↔ deltaExt T = -4 := by
    constructor <;> intro h <;> linarith
  rw [hiff_delta]
  obtain ⟨had, _, hac, _, _⟩ := (isJUnitaryQuat_iff_entry_conditions T).mp hT
  have ha_eq_neg_d : (T 0 0).re = -(T 1 1).re := by
    rw [quatRealTrace_fin_two] at htr; linarith
  by_cases hbc : T 0 1 = star (T 1 0)
  · by_cases hc : T 1 0 = 0
    · have hnorm_d : ‖T 1 1‖ ^ 2 = 1 := by
        rw [← had]; linarith [show ‖T 1 0‖ ^ 2 = 0 by simp [hc]]
      have hdel : deltaExt T = -4 * (T 1 1).re ^ 2 := by
        rw [deltaExt_def, hbc, hc, star_zero, sub_self, norm_zero, zero_pow two_ne_zero,
          ha_eq_neg_d]
        ring
      rw [hdel]
      constructor
      · intro h4
        have hd_re_sq : (T 1 1).re ^ 2 = 1 := by linarith
        have him_sq : ‖(T 1 1).im‖ ^ 2 = 0 := by
          rw [quat_im_norm_sq, hnorm_d, hd_re_sq, sub_self]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp him_sq)
      · intro him0
        have him_sq : ‖(T 1 1).im‖ ^ 2 = 0 := by simp [him0]
        rw [quat_im_norm_sq, hnorm_d] at him_sq
        linarith
    · rw [(deltaExt_four_cases hT).2.2.1 ⟨hbc, hc⟩]
      have hre0 : (T 1 1).re = 0 := by
        have := re_diag_eq_of_isJUnitaryQuat_of_eq_star hT hbc hc
        linarith
      have hnorm_d_gt : 1 < ‖T 1 1‖ ^ 2 := by
        have hc_pos : 0 < ‖T 1 0‖ ^ 2 := sq_pos_iff.mpr (norm_ne_zero_iff.mpr hc)
        rw [← had]; linarith
      constructor
      · intro h0; norm_num at h0
      · intro him0
        have him_sq : ‖(T 1 1).im‖ ^ 2 = 0 := by simp [him0]
        rw [quat_im_norm_sq, hre0] at him_sq
        linarith
  · exact (deltaExt_ge_of_trace_zero_of_ne_star hT htr hbc).2

/-- Cubic extended-discriminant identity: for every $T \in U(1,1;\mathbb{H})$,
$\triangle(T^3) = \left(\frac{1}{2}(\mathrm{Tr}(T))^2 + \frac{1}{2}\mathrm{Tr}(T^2) - 1\right)^2
\cdot \triangle(T)$. -/
theorem deltaExt_cube {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hT : IsJUnitaryQuat T) :
    deltaExt (T ^ 3) =
      ((1 / 2 : ℝ) * (quatRealTrace T) ^ 2 + (1 / 2 : ℝ) * quatRealTrace (T ^ 2) - 1) ^ 2 *
        deltaExt T := by
  obtain ⟨had, hbc_norm, hac, h4, h5⟩ := (isJUnitaryQuat_iff_entry_conditions T).mp hT
  let a := T 0 0; let b := T 0 1; let c := T 1 0; let d := T 1 1
  have hnorm_b : ‖b‖ ^ 2 = ‖c‖ ^ 2 := by simpa [b, c] using hbc_norm
  have hnorm_ad : ‖a‖ ^ 2 = ‖d‖ ^ 2 := by simpa [a, d] using had
  have hnorm_d_c : ‖d‖ ^ 2 - ‖b‖ ^ 2 = 1 := by
    have : ‖a‖ ^ 2 - ‖c‖ ^ 2 = 1 := hac
    linarith [hnorm_b, hnorm_ad]
  have ha0 : a + star a = (((2 * a.re : ℝ)) : ℍ[ℝ]) := quat_add_star_eq a
  have hd0 : d + star d = (((2 * d.re : ℝ)) : ℍ[ℝ]) := quat_add_star_eq d
  have ha2_re : a ^ 2 + star a ^ 2 = (((2 * (a ^ 2).re : ℝ)) : ℍ[ℝ]) := by
    rw [← star_pow]; exact quat_add_star_eq (a ^ 2)
  have hd2_re : d ^ 2 + star d ^ 2 = (((2 * (d ^ 2).re : ℝ)) : ℍ[ℝ]) := by
    rw [← star_pow]; exact quat_add_star_eq (d ^ 2)
  have hbc_re : b * c + star c * star b = (((2 * (b * c).re : ℝ)) : ℍ[ℝ]) := by
    simpa [star_mul] using quat_add_star_eq (b * c)
  have h4' : star a * b = star c * d := h4
  have h5' : a * star c = b * star d := h5
  have h6' : star b * a = star d * c := by
    have := congrArg star h4'; simpa [star_mul] using this
  have h7' : c * star a = d * star b := by
    have := congrArg star h5'; simpa [star_mul] using this
  have h_a_star_a : a * star a = (((‖a‖ ^ 2 : ℝ)) : ℍ[ℝ]) := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq]
  have h_star_a_a : star a * a = (((‖a‖ ^ 2 : ℝ)) : ℍ[ℝ]) := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, ← sq]
  have h_d_star_d : d * star d = (((‖d‖ ^ 2 : ℝ)) : ℍ[ℝ]) := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq]
  have h_star_d_d : star d * d = (((‖d‖ ^ 2 : ℝ)) : ℍ[ℝ]) := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, ← sq]
  have h_b_star_b : b * star b = (((‖b‖ ^ 2 : ℝ)) : ℍ[ℝ]) := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq]
  have h_star_c_c : star c * c = (((‖c‖ ^ 2 : ℝ)) : ℍ[ℝ]) := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, ← sq]
  have h_c_star_c : c * star c = (((‖c‖ ^ 2 : ℝ)) : ℍ[ℝ]) := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq]
  let S : ℝ :=
    (1 / 2 : ℝ) * (quatRealTrace T) ^ 2 + (1 / 2 : ℝ) * quatRealTrace (T ^ 2) - 1
  have hS_eq : S = 2 * (a ^ 2).re + 2 * (d ^ 2).re + 2 * (b * c).re +
      4 * a.re * d.re + ‖b‖ ^ 2 + ‖d‖ ^ 2 := by
    have hT2_00 : (T ^ 2) 0 0 = a ^ 2 + b * c := by
      rw [sq]; simp [a, b, c, Matrix.mul_apply, Fin.sum_univ_two, sq]
    have hT2_11 : (T ^ 2) 1 1 = c * b + d ^ 2 := by
      rw [sq]; simp [b, c, d, Matrix.mul_apply, Fin.sum_univ_two, sq]
    have hTr2 : quatRealTrace (T ^ 2) = 2 * (a ^ 2).re + 2 * (d ^ 2).re + 4 * (b * c).re := by
      rw [quatRealTrace_fin_two, hT2_00, hT2_11, Quaternion.re_add, Quaternion.re_add,
        quat_re_mul_comm c b]
      ring
    have hTr_sq : (quatRealTrace T) ^ 2 = 4 * a.re ^ 2 + 8 * a.re * d.re + 4 * d.re ^ 2 := by
      rw [quatRealTrace_fin_two]; ring
    dsimp [S]
    rw [hTr_sq, hTr2, quat_re_sq a, quat_re_sq d]
    have hbc_re_eq : (b * c).re = b.re * c.re - b.imI * c.imI - b.imJ * c.imJ -
        b.imK * c.imK := by
      simp
    rw [hbc_re_eq]
    linarith [hnorm_ad, hnorm_d_c]
  have hT3_entries :
      (T ^ 3) 0 0 = a ^ 3 + b * c * a + a * b * c + b * d * c ∧
      (T ^ 3) 0 1 = a ^ 2 * b + b * d ^ 2 + b * c * b + a * b * d ∧
      (T ^ 3) 1 0 = c * a ^ 2 + d ^ 2 * c + d * c * a + c * b * c ∧
      (T ^ 3) 1 1 = c * b * d + c * a * b + d * c * b + d ^ 3 := by
    have hp : T ^ 3 = T ^ 2 * T := by rw [pow_succ]
    have h2 : T ^ 2 = T * T := sq T
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [hp, h2]
      simp [a, b, c, d, Matrix.mul_apply, Fin.sum_univ_two, pow_succ, add_mul, mul_assoc]
      abel
  rcases hT3_entries with ⟨h3_00, h3_01, h3_10, h3_11⟩
  have hdiff_off : (T ^ 3) 0 1 - star ((T ^ 3) 1 0) = S • (b - star c) := by
    have h1 : star ((T ^ 3) 1 0) =
        star a ^ 2 * star c + star c * star d ^ 2 + star a * star c * star d +
          star c * star b * star c := by
      rw [h3_10]
      simp only [star_add, star_mul, star_pow, mul_assoc]
    have h_4ad : (((4 * a.re * d.re : ℝ)) : ℍ[ℝ]) * (b - star c) =
        (a + star a) * (b - star c) * (d + star d) := by
      rw [ha0, hd0]
      ext <;> simp <;> ring
    have hid1 : a ^ 2 * star c = a * (b * star d) := by
      calc a ^ 2 * star c = a * (a * star c) := by rw [sq, mul_assoc]
      _ = a * (b * star d) := by rw [h5']
    have hid2 : star a ^ 2 * b = star a * (star c * d) := by
      calc star a ^ 2 * b = star a * (star a * b) := by rw [sq, mul_assoc]
      _ = star a * (star c * d) := by rw [h4']
    have hid3 : star c * d ^ 2 = star a * (b * d) := by
      calc star c * d ^ 2 = (star c * d) * d := by rw [sq, ← mul_assoc]
      _ = (star a * b) * d := by rw [h4']
      _ = star a * (b * d) := by rw [mul_assoc]
    have hid4 : b * star d ^ 2 = a * (star c * star d) := by
      calc b * star d ^ 2 = (b * star d) * star d := by rw [sq, ← mul_assoc]
      _ = (a * star c) * star d := by rw [h5']
      _ = a * (star c * star d) := by rw [mul_assoc]
    have hid5 : a * (star c * d) = b * (((‖d‖ ^ 2 : ℝ)) : ℍ[ℝ]) := by
      calc a * (star c * d) = (a * star c) * d := by rw [← mul_assoc]
      _ = (b * star d) * d := by rw [h5']
      _ = b * (star d * d) := by rw [mul_assoc]
      _ = b * (((‖d‖ ^ 2 : ℝ)) : ℍ[ℝ]) := by rw [h_star_d_d]
    have hid6 : star a * (b * star d) = (((‖d‖ ^ 2 : ℝ)) : ℍ[ℝ]) * star c := by
      calc star a * (b * star d) = star a * (a * star c) := by rw [h5']
      _ = (star a * a) * star c := by rw [← mul_assoc]
      _ = (((‖a‖ ^ 2 : ℝ)) : ℍ[ℝ]) * star c := by rw [h_star_a_a]
      _ = (((‖d‖ ^ 2 : ℝ)) : ℍ[ℝ]) * star c := by rw [hnorm_ad]
    have hid7 : b * (c * star c) = b * (((‖b‖ ^ 2 : ℝ)) : ℍ[ℝ]) := by
      rw [h_c_star_c, hnorm_b]
    have hid8 : star c * (star b * b) = (((‖b‖ ^ 2 : ℝ)) : ℍ[ℝ]) * star c := by
      have hb : star b * b = (((‖b‖ ^ 2 : ℝ)) : ℍ[ℝ]) := by
        rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, ← sq]
      rw [hb, Quaternion.coe_commutes]
    have hS_coe : (((S : ℝ)) : ℍ[ℝ]) * (b - star c) =
        (a ^ 2 + star a ^ 2) * (b - star c) +
          (b - star c) * (d ^ 2 + star d ^ 2) +
          (b * c + star c * star b) * (b - star c) +
          (a + star a) * (b - star c) * (d + star d) +
          ((((‖b‖ ^ 2 : ℝ)) : ℍ[ℝ]) * (b - star c) +
            (((‖d‖ ^ 2 : ℝ)) : ℍ[ℝ]) * (b - star c)) := by
      have h1_coe : (((S : ℝ)) : ℍ[ℝ]) =
          (a ^ 2 + star a ^ 2) + (d ^ 2 + star d ^ 2) + (b * c + star c * star b) +
            (((4 * a.re * d.re : ℝ)) : ℍ[ℝ]) +
            ((((‖b‖ ^ 2 : ℝ)) : ℍ[ℝ]) + (((‖d‖ ^ 2 : ℝ)) : ℍ[ℝ])) := by
        rw [hS_eq, Quaternion.coe_add, Quaternion.coe_add, Quaternion.coe_add,
          Quaternion.coe_add, Quaternion.coe_add, ha2_re, hd2_re, hbc_re]
        abel
      rw [h1_coe, add_mul, add_mul, add_mul, add_mul, add_mul, h_4ad]
      have hcomm_d2 : (d ^ 2 + star d ^ 2) * (b - star c) =
          (b - star c) * (d ^ 2 + star d ^ 2) := by
        rw [hd2_re, Quaternion.coe_commutes]
      rw [hcomm_d2]
      simp only [add_mul, add_assoc]
    have hexp_off : (T ^ 3) 0 1 - star ((T ^ 3) 1 0) = (((S : ℝ)) : ℍ[ℝ]) * (b - star c) := by
      rw [hS_coe, h3_01, h1]
      have hb_comm : (((‖b‖ ^ 2 : ℝ)) : ℍ[ℝ]) * (b - star c) =
          b * (((‖b‖ ^ 2 : ℝ)) : ℍ[ℝ]) - (((‖b‖ ^ 2 : ℝ)) : ℍ[ℝ]) * star c := by
        rw [mul_sub, Quaternion.coe_commutes]
      have hd_comm : (((‖d‖ ^ 2 : ℝ)) : ℍ[ℝ]) * (b - star c) =
          b * (((‖d‖ ^ 2 : ℝ)) : ℍ[ℝ]) - (((‖d‖ ^ 2 : ℝ)) : ℍ[ℝ]) * star c := by
        rw [mul_sub, Quaternion.coe_commutes]
      rw [hb_comm, hd_comm]
      simp only [add_mul, mul_add, sub_mul, mul_sub, mul_assoc]
      rw [hid1, hid2, hid3, hid4, hid5, hid6, hid7, hid8]
      abel
    rw [hexp_off, Quaternion.coe_mul_eq_smul]
  have hdiff_diag : ((T ^ 3) 0 0).re - ((T ^ 3) 1 1).re = S * (a.re - d.re) := by
    have hre_a3 : (a ^ 3).re = 4 * a.re ^ 3 - 3 * ‖a‖ ^ 2 * a.re := by
      have ha_pow : a ^ 3 = a ^ 2 * a := by rw [pow_succ]
      have hsplit : a ^ 2 * a = a ^ 2 * (a + star a) - a * (a * star a) := by
        rw [mul_add, ← mul_assoc, sq]
        abel
      rw [ha_pow, hsplit, ha0, h_a_star_a, Quaternion.re_sub]
      have h1 : (a ^ 2 * (((2 * a.re : ℝ)) : ℍ[ℝ])).re = 2 * a.re * (a ^ 2).re := by
        rw [← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul, Quaternion.re_smul, smul_eq_mul]
      have h2 : (a * (((‖a‖ ^ 2 : ℝ)) : ℍ[ℝ])).re = ‖a‖ ^ 2 * a.re := by
        rw [← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul, Quaternion.re_smul, smul_eq_mul]
      rw [h1, h2, quat_re_sq a]
      ring
    have hre_d3 : (d ^ 3).re = 4 * d.re ^ 3 - 3 * ‖d‖ ^ 2 * d.re := by
      have hd_pow : d ^ 3 = d ^ 2 * d := by rw [pow_succ]
      have hsplit : d ^ 2 * d = d ^ 2 * (d + star d) - d * (d * star d) := by
        rw [mul_add, ← mul_assoc, sq]
        abel
      rw [hd_pow, hsplit, hd0, h_d_star_d, Quaternion.re_sub]
      have h1 : (d ^ 2 * (((2 * d.re : ℝ)) : ℍ[ℝ])).re = 2 * d.re * (d ^ 2).re := by
        rw [← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul, Quaternion.re_smul, smul_eq_mul]
      have h2 : (d * (((‖d‖ ^ 2 : ℝ)) : ℍ[ℝ])).re = ‖d‖ ^ 2 * d.re := by
        rw [← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul, Quaternion.re_smul, smul_eq_mul]
      rw [h1, h2, quat_re_sq d]
      ring
    have hre_bca_star : (b * c * star a).re = ‖b‖ ^ 2 * d.re := by
      calc (b * c * star a).re = (b * (c * star a)).re := by rw [mul_assoc]
      _ = (b * (d * star b)).re := by rw [h7']
      _ = (star b * b * d).re := by rw [← mul_assoc, quat_re_mul_cycle b d (star b)]
      _ = ((((‖b‖ ^ 2 : ℝ)) : ℍ[ℝ]) * d).re := by
            have hb : star b * b = (((‖b‖ ^ 2 : ℝ)) : ℍ[ℝ]) := by
              rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, ← sq]
            rw [hb]
      _ = ‖b‖ ^ 2 * d.re := by
            rw [Quaternion.coe_mul_eq_smul, Quaternion.re_smul, smul_eq_mul]
    have hre_bca : (b * c * a).re = 2 * a.re * (b * c).re - ‖b‖ ^ 2 * d.re := by
      have hsplit : b * c * a = b * c * (a + star a) - b * c * star a := by
        rw [mul_add]; abel
      rw [hsplit, ha0, Quaternion.re_sub]
      have h1 : (b * c * (((2 * a.re : ℝ)) : ℍ[ℝ])).re = 2 * a.re * (b * c).re := by
        rw [← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul, Quaternion.re_smul, smul_eq_mul]
      rw [h1, hre_bca_star]
    have hre_abc : (a * b * c).re = (b * c * a).re := (quat_re_mul_cycle b c a).symm
    have hre_bdc : (b * d * c).re = 2 * d.re * (b * c).re - ‖b‖ ^ 2 * a.re := by
      have hsplit : b * d * c = b * (d + star d) * c - b * star d * c := by
        simp only [mul_add, add_mul]; abel
      have h1 : (b * (d + star d) * c).re = 2 * d.re * (b * c).re := by
        rw [hd0, mul_assoc b, Quaternion.coe_commutes (2 * d.re) c, ← mul_assoc,
          ← Quaternion.coe_commutes (2 * d.re) (b * c), Quaternion.coe_mul_eq_smul,
          Quaternion.re_smul, smul_eq_mul]
      have h2 : (b * star d * c).re = ‖b‖ ^ 2 * a.re := by
        calc (b * star d * c).re = (a * star c * c).re := by rw [← h5']
        _ = (a * (star c * c)).re := by rw [mul_assoc]
        _ = (a * (((‖b‖ ^ 2 : ℝ)) : ℍ[ℝ])).re := by rw [h_star_c_c, hnorm_b]
        _ = ‖b‖ ^ 2 * a.re := by
              rw [← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul, Quaternion.re_smul,
                smul_eq_mul]
      rw [hsplit, Quaternion.re_sub, h1, h2]
    have hre_star_dcb : (star d * c * b).re = ‖b‖ ^ 2 * a.re := by
      calc (star d * c * b).re = (star b * a * b).re := by rw [h6']
      _ = (b * star b * a).re := by rw [quat_re_mul_cycle (star b) a b]
      _ = ((((‖b‖ ^ 2 : ℝ)) : ℍ[ℝ]) * a).re := by rw [h_b_star_b]
      _ = ‖b‖ ^ 2 * a.re := by
            rw [Quaternion.coe_mul_eq_smul, Quaternion.re_smul, smul_eq_mul]
    have hre_dcb : (d * c * b).re = 2 * d.re * (b * c).re - ‖b‖ ^ 2 * a.re := by
      have hsplit : d * c * b = (d + star d) * c * b - star d * c * b := by
        simp only [add_mul]; abel
      have h1 : ((d + star d) * c * b).re = 2 * d.re * (b * c).re := by
        rw [hd0, mul_assoc, Quaternion.coe_mul_eq_smul, Quaternion.re_smul, smul_eq_mul,
          quat_re_mul_comm c b]
      rw [hsplit, Quaternion.re_sub, h1, hre_star_dcb]
    have hre_cbd : (c * b * d).re = (d * c * b).re := quat_re_mul_cycle c b d
    have hre_cab : (c * a * b).re = 2 * a.re * (b * c).re - ‖b‖ ^ 2 * d.re := by
      have hsplit : c * a * b = c * (a + star a) * b - c * star a * b := by
        simp only [mul_add, add_mul]; abel
      have h1 : (c * (a + star a) * b).re = 2 * a.re * (b * c).re := by
        rw [ha0, mul_assoc c, Quaternion.coe_commutes (2 * a.re) b, ← mul_assoc,
          ← Quaternion.coe_commutes (2 * a.re) (c * b), Quaternion.coe_mul_eq_smul,
          Quaternion.re_smul, smul_eq_mul, quat_re_mul_comm c b]
      have h2 : (c * star a * b).re = ‖b‖ ^ 2 * d.re := by
        calc (c * star a * b).re = (d * star b * b).re := by rw [h7']
        _ = (d * (star b * b)).re := by rw [mul_assoc]
        _ = (d * (((‖b‖ ^ 2 : ℝ)) : ℍ[ℝ])).re := by
              have hb : star b * b = (((‖b‖ ^ 2 : ℝ)) : ℍ[ℝ]) := by
                rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, ← sq]
              rw [hb]
        _ = ‖b‖ ^ 2 * d.re := by
              rw [← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul, Quaternion.re_smul,
                smul_eq_mul]
      rw [hsplit, Quaternion.re_sub, h1, h2]
    rw [h3_00, h3_11]
    simp only [Quaternion.re_add]
    rw [hre_a3, hre_d3, hre_abc, hre_bca, hre_bdc, hre_cbd, hre_cab, hre_dcb, hS_eq,
      quat_re_sq a, quat_re_sq d, hnorm_ad]
    ring
  rw [deltaExt_def, hdiff_off, hdiff_diag, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    deltaExt_def]
  change S ^ 2 * ‖b - star c‖ ^ 2 - (S * (a.re - d.re)) ^ 2 =
    S ^ 2 * (‖b - star c‖ ^ 2 - (a.re - d.re) ^ 2)
  ring

/-- Sixth-power extended-discriminant identities: for every $T \in U(1,1;\mathbb{H})$,
$\triangle(T^6)$ satisfies both factorization identities
$\triangle(T^6) = \left(\frac{1}{2}(\mathrm{Tr}(T^2))^2 + \frac{1}{2}\mathrm{Tr}(T^4) - 1\right)^2
\cdot (\mathrm{Tr}(T))^2 \cdot \triangle(T)$
and
$\triangle(T^6) = \left(\frac{1}{2}(\mathrm{Tr}(T))^2 + \frac{1}{2}\mathrm{Tr}(T^2) - 1\right)^2
\cdot (\mathrm{Tr}(T^3))^2 \cdot \triangle(T)$. -/
theorem deltaExt_pow_six {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hT : IsJUnitaryQuat T) :
    deltaExt (T ^ 6) =
      ((1 / 2 : ℝ) * (quatRealTrace (T ^ 2)) ^ 2 + (1 / 2 : ℝ) * quatRealTrace (T ^ 4) - 1) ^ 2 *
        (quatRealTrace T) ^ 2 * deltaExt T ∧
    deltaExt (T ^ 6) =
      ((1 / 2 : ℝ) * (quatRealTrace T) ^ 2 + (1 / 2 : ℝ) * quatRealTrace (T ^ 2) - 1) ^ 2 *
        (quatRealTrace (T ^ 3)) ^ 2 * deltaExt T := by
  have hT2 : IsJUnitaryQuat (T ^ 2) := by rw [sq]; exact hT.mul hT
  have hT3 : IsJUnitaryQuat (T ^ 3) := by rw [pow_succ]; exact hT2.mul hT
  have hp6_23 : T ^ 6 = (T ^ 2) ^ 3 := by rw [← pow_mul]
  have hp6_32 : T ^ 6 = (T ^ 3) ^ 2 := by rw [← pow_mul]
  have hp4_22 : T ^ 4 = (T ^ 2) ^ 2 := by rw [← pow_mul]
  refine ⟨?_, ?_⟩
  · rw [hp6_23, deltaExt_cube hT2, hp4_22, deltaExt_sq hT]
    ring
  · rw [hp6_32, deltaExt_sq hT3, deltaExt_cube hT]
    ring

end InvariantsDelta

end Papers.arxiv_2306_12052

