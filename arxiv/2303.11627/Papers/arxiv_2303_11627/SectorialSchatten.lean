module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksim V. Kukushkin, "Schatten-von Neumann
   classes with more subtle asymptotics than one of the power type", arXiv:2303.11627v1,
   https://arxiv.org/abs/2303.11627. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2303_11627.KatoForms

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Papers.arxiv_2303_11627.WeightedOperatorCalc
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Adjoint

/-!
# Sectoriality of Squares, Theorem 1, and Asymptotic Remark

Formalizes the square-sectoriality analysis,
Theorem 1 (`R_W \in \mathfrak{S}^\star_{1/\mu}`), and the Section 3.5 asymptotic Remark from
M. V. Kukushkin, *Schatten-von Neumann classes with more subtle asymptotics than one of the power
type* (`arXiv:2303.11627v1`).

## Main declarations

- `re_im_sq_kato`, `w_sq_sectorial_of_hs_lt_one`, `exists_unbounded_w_sq_sectorial_witness`,
  `realPart_sq_le_adjoint_mul_add_mul_adjoint`, `singularValue_realPart_sq_two_mul_le`,
  `singularValue_realPart_sq_four_mul_le`.
- `theorem1_memSchatten_of_upper`, `theorem1_memSchattenStar_of_twoSided`, `theorem1_branches`.
- `sectorial_isLittleO_singularValue_of_realPart`, `sectorial_logPowDeriv_isLittleO_of_realPart`,
  `memSchattenStar_sectorialFormInv_iff_realFormInv`,
  `memSchattenStar_sectorialFormInv_iff_realPart`.

## Source correspondence

`main.tex` (`arXiv:2303.11627v1`, compiled lines 1–1487):
- Section 3.1 (lines 320–408): square sectoriality.
- Section 3.1 (lines 420–425, Theorem 1): `theorem1_memSchattenStar_of_twoSided`,
  `theorem1_branches`.
- Section 3.5 Remark (lines 1092–1108): asymptotic transfer and Schatten-star equivalences.

## Formalization Notes

- At line 329, the paper drops the factor of $2$ and writes $H^{1/2} f$ in place
  of $H f$ in $\mathrm{Im}\langle W^2 f, f\rangle$; `re_im_sq_kato` and
  `w_sq_sectorial_of_hs_lt_one` formalize the corrected identity
  $\mathrm{Im}\langle f, W^2 f\rangle = 2\,\mathrm{Re}\langle M f, H f\rangle$ and the resulting
  sectoriality bound for $W^2$ on a dense domain $M \subseteq \mathfrak{H}$.
-/

open scoped InnerProductSpace NNReal ENNReal ComplexStarModule
open Filter Set Topology Asymptotics

namespace Papers.arxiv_2303_11627

public section

/-! ### 4. Sectoriality of `W²` under the Hilbert–Schmidt condition -/

section SquareSectoriality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Real and imaginary parts of `⟪f, W² f⟫_ℂ` for `W = H_op + i M_op` defined on a domain
`M : Submodule ℂ H` with symmetric components `H_op, M_op : M →ₗ[ℂ] H` and `f ∈ D(W²)`
(`W f ∈ M`). -/
theorem re_im_sq_kato {M : Submodule ℂ H} {H_op M_op : M →ₗ[ℂ] H}
    (hH : ∀ u v : M, ⟪(u : H), H_op v⟫_ℂ = ⟪H_op u, (v : H)⟫_ℂ)
    (hM : ∀ u v : M, ⟪(u : H), M_op v⟫_ℂ = ⟪M_op u, (v : H)⟫_ℂ)
    (f : M) (hfW : (H_op + Complex.I • M_op) f ∈ M) :
    (⟪(f : H), (H_op + Complex.I • M_op) ⟨(H_op + Complex.I • M_op) f, hfW⟩⟫_ℂ).re =
        ‖H_op f‖ ^ 2 - ‖M_op f‖ ^ 2 ∧
      (⟪(f : H), (H_op + Complex.I • M_op) ⟨(H_op + Complex.I • M_op) f, hfW⟩⟫_ℂ).im =
        2 * (⟪M_op f, H_op f⟫_ℂ).re := by
  let w : M := ⟨(H_op + Complex.I • M_op) f, hfW⟩
  have hexp : ⟪(f : H), (H_op + Complex.I • M_op) w⟫_ℂ =
      ⟪H_op f, H_op f⟫_ℂ - ⟪M_op f, M_op f⟫_ℂ +
        Complex.I * (⟪M_op f, H_op f⟫_ℂ + starRingEnd ℂ ⟪M_op f, H_op f⟫_ℂ) := by
    rw [LinearMap.add_apply, LinearMap.smul_apply, inner_add_right, inner_smul_right,
      hH f w, hM f w]
    have hw : (w : H) = H_op f + Complex.I • M_op f := by simp [w]
    rw [hw, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      (inner_conj_symm (M_op f) (H_op f)).symm]
    ring_nf; simp [Complex.I_sq]; ring
  have him0 (x : H) : (⟪x, x⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp (inner_conj_symm x x)
  have hre0 (x : H) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
    simpa only [RCLike.re_to_complex] using (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  rw [hexp, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
    one_mul, zero_sub, Complex.add_im, Complex.conj_im, Complex.add_im, Complex.sub_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, one_mul, zero_mul,
    hre0 (H_op f), hre0 (M_op f), him0 (H_op f), him0 (M_op f)]
  simp only [Complex.add_re, Complex.conj_re]
  constructor <;> ring

private theorem tsum_mul_sq_le_of_nonneg {u v : ℕ → ℝ} (hu0 : ∀ k, 0 ≤ u k) (hv0 : ∀ k, 0 ≤ v k)
    (hu : Summable fun k ↦ u k ^ 2) (hv : Summable fun k ↦ v k ^ 2) :
    Summable (fun k ↦ u k * v k) ∧
      (∑' k, u k * v k) ^ 2 ≤ (∑' k, u k ^ 2) * (∑' k, v k ^ 2) := by
  have huv : Summable fun k ↦ u k * v k :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hu0 k) (hv0 k))
      (fun k ↦ by nlinarith [sq_nonneg (u k - v k)]) ((hu.add hv).mul_left (2⁻¹ : ℝ))
  refine ⟨huv, le_of_tendsto_of_tendsto (huv.hasSum.tendsto_sum_nat.pow 2)
    (hu.hasSum.tendsto_sum_nat.mul hv.hasSum.tendsto_sum_nat)
    (Eventually.of_forall fun N ↦ ?_)⟩
  exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) u v

/-- **Sectoriality of `W²` under the Hilbert–Schmidt condition**: on a domain `M : Submodule ℂ H`
with symmetric components `H_op, M_op : M →ₗ[ℂ] H`, an eigenbasis `e` of `H_op` with positive
eigenvalues `lam n`, and matrix coefficients `b n k` of `G` satisfying
`hsNorm = (∑_n ∑_k ‖b n k‖² (lam n / lam k))^{1/2} < 1`, there is a uniform semi-angle
`θ ∈ [0, π/2)` such that `⟪f, W² f⟫_ℂ ∈ Complex.closedSector θ` on `D(W²) ⊆ M`. -/
theorem w_sq_sectorial_of_hs_lt_one (e : HilbertBasis ℕ ℂ H) {M : Submodule ℂ H}
    {H_op M_op : M →ₗ[ℂ] H}
    (hH : ∀ u v : M, ⟪(u : H), H_op v⟫_ℂ = ⟪H_op u, (v : H)⟫_ℂ)
    (hM : ∀ u v : M, ⟪(u : H), M_op v⟫_ℂ = ⟪M_op u, (v : H)⟫_ℂ)
    {lam : ℕ → ℝ} (hlam_pos : ∀ n, 0 < lam n) {b : ℕ → ℕ → ℂ}
    (h_hs_inner : ∀ n, Summable fun k ↦ ‖b n k‖ ^ 2 * (lam n / lam k))
    (h_hs_outer : Summable fun n ↦ ∑' k, ‖b n k‖ ^ 2 * (lam n / lam k))
    (h_hs_lt : Real.sqrt (∑' n, ∑' k, ‖b n k‖ ^ 2 * (lam n / lam k)) < 1) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < Real.pi / 2 ∧
      ∀ (f : M) (hfW : (H_op + Complex.I • M_op) f ∈ M),
        (∀ n, ⟪e n, H_op f⟫_ℂ = (lam n : ℂ) * ⟪e n, (f : H)⟫_ℂ) →
        (∀ n, ⟪e n, M_op f⟫_ℂ =
          (Real.sqrt (lam n) : ℂ) * ∑' k, b n k * (Real.sqrt (lam k) : ℂ) * ⟪e k, (f : H)⟫_ℂ) →
        ⟪(f : H), (H_op + Complex.I • M_op) ⟨(H_op + Complex.I • M_op) f, hfW⟩⟫_ℂ ∈
          Complex.closedSector θ := by
  let hsSq := ∑' n, ∑' k, ‖b n k‖ ^ 2 * (lam n / lam k)
  let hsNorm := Real.sqrt hsSq
  have hsSq_nn : 0 ≤ hsSq := tsum_nonneg fun n ↦ tsum_nonneg fun k ↦ by
    have := hlam_pos n; have := hlam_pos k; positivity
  have hsNorm_nn : 0 ≤ hsNorm := Real.sqrt_nonneg _
  have hsNorm_sq : hsNorm ^ 2 = hsSq := Real.sq_sqrt hsSq_nn
  have hden_pos : 0 < 1 - hsNorm ^ 2 := by nlinarith
  have hθ0 : 0 ≤ Real.arctan (2 * hsNorm / (1 - hsNorm ^ 2)) :=
    Real.arctan_nonneg.mpr (div_nonneg (by positivity) hden_pos.le)
  have hθpi : Real.arctan (2 * hsNorm / (1 - hsNorm ^ 2)) < Real.pi / 2 :=
    Real.arctan_lt_pi_div_two _
  refine ⟨Real.arctan (2 * hsNorm / (1 - hsNorm ^ 2)), hθ0, hθpi, fun f hfW hHf hMf ↦ ?_⟩
  have hHf_sq : ∑' k, (lam k) ^ 2 * ‖⟪e k, (f : H)⟫_ℂ‖ ^ 2 = ‖H_op f‖ ^ 2 :=
    (tsum_congr fun k ↦ by
      rw [hHf k, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam_pos k).le, mul_pow]).trans
      (e.tsum_norm_sq_inner (H_op f))
  have hHf_sum : Summable fun k ↦ (lam k) ^ 2 * ‖⟪e k, (f : H)⟫_ℂ‖ ^ 2 :=
    (e.summable_norm_sq_inner (H_op f)).congr fun k ↦ by
      rw [hHf k, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam_pos k).le, mul_pow]
  have hMf_coord : ∀ n, ‖⟪e n, M_op f⟫_ℂ‖ ^ 2 ≤
      (∑' k, ‖b n k‖ ^ 2 * (lam n / lam k)) * ‖H_op f‖ ^ 2 := fun n ↦ by
    let u := fun k ↦ ‖b n k‖ * Real.sqrt (lam n / lam k)
    let v := fun k ↦ lam k * ‖⟪e k, (f : H)⟫_ℂ‖
    have hu_sq : Summable fun k ↦ u k ^ 2 := (h_hs_inner n).congr fun k ↦ by
      simp only [u, mul_pow, Real.sq_sqrt (div_nonneg (hlam_pos n).le (hlam_pos k).le)]
    have hv_sq : Summable fun k ↦ v k ^ 2 := hHf_sum.congr fun k ↦ by simp only [v, mul_pow]
    obtain ⟨huv_sum, huv_cs⟩ := tsum_mul_sq_le_of_nonneg
      (fun k ↦ by positivity) (fun k ↦ by have := hlam_pos k; positivity) hu_sq hv_sq
    have hterm_norm : ∀ k, ‖(Real.sqrt (lam n) : ℂ) *
        (b n k * (Real.sqrt (lam k) : ℂ) * ⟪e k, (f : H)⟫_ℂ)‖ = u k * v k := fun k ↦ by
      have hln := hlam_pos n; have hlk := hlam_pos k
      simp only [u, v, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      rw [Real.sqrt_div hln.le,
        show Real.sqrt (lam n) * (‖b n k‖ * Real.sqrt (lam k) * ‖⟪e k, (f : H)⟫_ℂ‖) =
          ‖b n k‖ * (Real.sqrt (lam n) * Real.sqrt (lam k)) * ‖⟪e k, (f : H)⟫_ℂ‖ by ring,
        show ‖b n k‖ * (Real.sqrt (lam n) / Real.sqrt (lam k)) * (lam k * ‖⟪e k, (f : H)⟫_ℂ‖) =
          ‖b n k‖ * (Real.sqrt (lam n) * (lam k / Real.sqrt (lam k))) * ‖⟪e k, (f : H)⟫_ℂ‖ by
            ring,
        Real.div_sqrt]
    have hterm_sum : Summable fun k ↦
        (Real.sqrt (lam n) : ℂ) * (b n k * (Real.sqrt (lam k) : ℂ) * ⟪e k, (f : H)⟫_ℂ) := by
      refine Summable.of_norm_bounded (g := fun k ↦ u k * v k) huv_sum fun k ↦ ?_
      exact (hterm_norm k).le
    have hnorm_le : ‖⟪e n, M_op f⟫_ℂ‖ ≤ ∑' k, u k * v k := by
      rw [hMf n, ← tsum_mul_left]
      have hts := norm_tsum_le_tsum_norm hterm_sum.norm
      exact hts.trans_eq (tsum_congr hterm_norm)
    have hsq_le := (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans huv_cs
    have hu_eq : ∑' k, u k ^ 2 = ∑' k, ‖b n k‖ ^ 2 * (lam n / lam k) := tsum_congr fun k ↦ by
      simp only [u, mul_pow, Real.sq_sqrt (div_nonneg (hlam_pos n).le (hlam_pos k).le)]
    have hv_eq : ∑' k, v k ^ 2 = ‖H_op f‖ ^ 2 := by
      rw [← hHf_sq]; exact tsum_congr fun k ↦ by simp only [v, mul_pow]
    rwa [hu_eq, hv_eq] at hsq_le
  have hMf_sq : ‖M_op f‖ ^ 2 ≤ hsNorm ^ 2 * ‖H_op f‖ ^ 2 := by
    rw [← e.tsum_norm_sq_inner (M_op f), hsNorm_sq, ← tsum_mul_right]
    exact Summable.tsum_le_tsum hMf_coord (e.summable_norm_sq_inner (M_op f))
      (h_hs_outer.mul_right (‖H_op f‖ ^ 2))
  have hMf_le : ‖M_op f‖ ≤ hsNorm * ‖H_op f‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp <| by rwa [mul_pow]
  obtain ⟨hre, him⟩ := re_im_sq_kato hH hM f hfW
  rw [mem_closedSector_iff_tan hθ0 hθpi, hre, him, Real.tan_arctan]
  have hre_lb : (1 - hsNorm ^ 2) * ‖H_op f‖ ^ 2 ≤ ‖H_op f‖ ^ 2 - ‖M_op f‖ ^ 2 := by nlinarith
  refine ⟨(mul_nonneg hden_pos.le (sq_nonneg _)).trans hre_lb, ?_⟩
  calc |2 * (⟪M_op f, H_op f⟫_ℂ).re|
      = 2 * |(⟪M_op f, H_op f⟫_ℂ).re| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ 2 * ‖⟪M_op f, H_op f⟫_ℂ‖ := by gcongr; exact Complex.abs_re_le_norm _
    _ ≤ 2 * (‖M_op f‖ * ‖H_op f‖) := by gcongr; exact norm_inner_le_norm _ _
    _ ≤ 2 * ((hsNorm * ‖H_op f‖) * ‖H_op f‖) := by gcongr
    _ = (2 * hsNorm / (1 - hsNorm ^ 2)) * ((1 - hsNorm ^ 2) * ‖H_op f‖ ^ 2) := by
        field_simp [hden_pos.ne']
    _ ≤ (2 * hsNorm / (1 - hsNorm ^ 2)) * (‖H_op f‖ ^ 2 - ‖M_op f‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hre_lb (div_nonneg (by positivity) hden_pos.le)

/-- Joint non-vacuity witness for `w_sq_sectorial_of_hs_lt_one`: on `ℓ²(ℕ, ℂ)` with dense
finitely-supported domain `M = finSuppSubmodule`, the unbounded symmetric operator
`H_op e_n = (n + 1)² e_n` (`lam n → ∞`) and nonzero symmetric off-diagonal perturbation
`M_op` (`hsSq = 17/64 < 1`) satisfy `(H_op + i M_op)(M) ⊆ M` and all hypotheses of
`w_sq_sectorial_of_hs_lt_one` jointly without Hellinger–Toeplitz truncation. -/
theorem exists_unbounded_w_sq_sectorial_witness :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (e : HilbertBasis ℕ ℂ H) (M : Submodule ℂ H) (H_op M_op : M →ₗ[ℂ] H)
      (lam : ℕ → ℝ) (b : ℕ → ℕ → ℂ),
      Dense (M : Set H) ∧
      (∀ u v : M, ⟪(u : H), H_op v⟫_ℂ = ⟪H_op u, (v : H)⟫_ℂ) ∧
      (∀ u v : M, ⟪(u : H), M_op v⟫_ℂ = ⟪M_op u, (v : H)⟫_ℂ) ∧
      M_op ≠ 0 ∧
      (∀ n, 0 < lam n) ∧ Tendsto lam atTop atTop ∧
      (∀ n, Summable fun k ↦ ‖b n k‖ ^ 2 * (lam n / lam k)) ∧
      (Summable fun n ↦ ∑' k, ‖b n k‖ ^ 2 * (lam n / lam k)) ∧
      Real.sqrt (∑' n, ∑' k, ‖b n k‖ ^ 2 * (lam n / lam k)) < 1 ∧
      (∀ f : M, (H_op + Complex.I • M_op) f ∈ M) ∧
      (∀ f : M, ∀ n, ⟪e n, H_op f⟫_ℂ = (lam n : ℂ) * ⟪e n, (f : H)⟫_ℂ) ∧
      (∀ f : M, ∀ n, ⟪e n, M_op f⟫_ℂ =
        (Real.sqrt (lam n) : ℂ) *
          ∑' k, b n k * (Real.sqrt (lam k) : ℂ) * ⟪e k, (f : H)⟫_ℂ) ∧
      ∃ θ : ℝ, 0 ≤ θ ∧ θ < Real.pi / 2 ∧
        ∀ (f : M) (hfW : (H_op + Complex.I • M_op) f ∈ M),
          ⟪(f : H), (H_op + Complex.I • M_op) ⟨(H_op + Complex.I • M_op) f, hfW⟩⟫_ℂ ∈
            Complex.closedSector θ := by
  let s_vec : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun n ↦ lp.single (2 : ℝ≥0∞) n (1 : ℂ)
  have hs_coord (k j : ℕ) : s_vec k j = if j = k then 1 else 0 := by
    simp [s_vec, lp.single_apply, Pi.single_apply, eq_comm]
  have hadd_coord (x y : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) : (x + y) k = x k + y k := rfl
  have hsmul_coord (c : ℂ) (x : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) : (c • x) k = c * x k := rfl
  have hs_orth : Orthonormal ℂ s_vec := orthonormal_iff_ite.mpr fun m n ↦ by
    rw [lp.inner_eq_tsum, tsum_eq_single m (fun k hk ↦ by
      simp [hs_coord, hk])]
    simp only [hs_coord, ↓reduceIte, RCLike.inner_apply', map_one, one_mul]
  have hs_bot : (Submodule.span ℂ (Set.range s_vec))ᗮ = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun x hx ↦ lp.ext <| funext fun n ↦ by
      have h0 := (Submodule.mem_orthogonal _ _).mp hx (s_vec n) (Submodule.subset_span ⟨n, rfl⟩)
      rw [lp.inner_eq_tsum, tsum_eq_single n (fun k hk ↦ by
        simp [hs_coord, hk])] at h0
      simpa [hs_coord] using h0
  let e : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    HilbertBasis.mkOfOrthogonalEqBot hs_orth hs_bot
  have he_inner (n : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) : ⟪e n, x⟫_ℂ = x n := by
    change ⟪(HilbertBasis.mkOfOrthogonalEqBot hs_orth hs_bot :
      ℕ → lp (fun _ : ℕ ↦ ℂ) 2) n, x⟫_ℂ = x n
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot, lp.inner_eq_tsum, tsum_eq_single n (fun k hk ↦ by
      simp [hs_coord, hk])]
    simp [hs_coord]
  let M : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := finSuppSubmodule
  let lam : ℕ → ℝ := fun n ↦ (n + 1 : ℝ) ^ 2
  have hlam_pos : ∀ n, 0 < lam n := fun n ↦ by positivity
  have hlam_tend : Tendsto lam atTop atTop := by
    have ht : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact ((tendsto_rpow_atTop zero_lt_two).comp ht).congr fun n ↦ by simp [lam]
  let H_op : M →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    { toFun := fun f ↦ ⟨fun n ↦ ((lam n : ℝ) : ℂ) * f.1 n, memℓp_gen <|
        summable_of_ne_finset_zero (s := (mem_finSuppSubmodule_iff.mp f.2).toFinset) fun n hn ↦ by
          have h0 : f.1 n = 0 := by
            by_contra h; exact hn ((mem_finSuppSubmodule_iff.mp f.2).mem_toFinset.mpr h)
          simp [h0]⟩
      map_add' := fun f g ↦ lp.ext <| funext fun n ↦ by
        change ((lam n : ℝ) : ℂ) * (f.1 n + g.1 n) =
          ((lam n : ℝ) : ℂ) * f.1 n + ((lam n : ℝ) : ℂ) * g.1 n
        ring
      map_smul' := fun c f ↦ lp.ext <| funext fun n ↦ by
        change ((lam n : ℝ) : ℂ) * (c * f.1 n) = c * (((lam n : ℝ) : ℂ) * f.1 n)
        ring }
  let M_op : M →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    { toFun := fun f ↦ ((1 / 2 : ℂ) * f.1 1) • s_vec 0 + ((1 / 2 : ℂ) * f.1 0) • s_vec 1
      map_add' := fun f g ↦ by
        change ((1 / 2 : ℂ) * (f.1 1 + g.1 1)) • s_vec 0 +
            ((1 / 2 : ℂ) * (f.1 0 + g.1 0)) • s_vec 1 = _
        simp only [mul_add, add_smul]; abel
      map_smul' := fun c f ↦ by
        change ((1 / 2 : ℂ) * (c * f.1 1)) • s_vec 0 + ((1 / 2 : ℂ) * (c * f.1 0)) • s_vec 1 = _
        simp only [RingHom.id_apply, smul_add, smul_smul]; ring_nf }
  have hH_symm : ∀ u v : M, ⟪(u : lp (fun _ : ℕ ↦ ℂ) 2), H_op v⟫_ℂ =
      ⟪H_op u, (v : lp (fun _ : ℕ ↦ ℂ) 2)⟫_ℂ := fun u v ↦ by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [RCLike.inner_apply', RCLike.inner_apply']
    change starRingEnd ℂ (u.1 n) * (((lam n : ℝ) : ℂ) * v.1 n) =
      starRingEnd ℂ (((lam n : ℝ) : ℂ) * u.1 n) * v.1 n
    rw [map_mul, Complex.conj_ofReal]; ring
  have hM_symm : ∀ u v : M, ⟪(u : lp (fun _ : ℕ ↦ ℂ) 2), M_op v⟫_ℂ =
      ⟪M_op u, (v : lp (fun _ : ℕ ↦ ℂ) 2)⟫_ℂ := fun u v ↦ by
    have hm_coord (w : M) (n : ℕ) : M_op w n =
        if n = 0 then (1 / 2 : ℂ) * w.1 1 else if n = 1 then (1 / 2 : ℂ) * w.1 0 else 0 := by
      change (((1 / 2 : ℂ) * w.1 1) • s_vec 0 + ((1 / 2 : ℂ) * w.1 0) • s_vec 1) n = _
      rw [hadd_coord, hsmul_coord, hsmul_coord, hs_coord, hs_coord]
      rcases n with _ | _ | n <;> simp
    rw [lp.inner_eq_tsum, tsum_eq_sum (s := ({0, 1} : Finset ℕ)) (fun n hn ↦ by
      have hn0 : n ≠ 0 := fun h ↦ hn (by simp [h])
      have hn1 : n ≠ 1 := fun h ↦ hn (by simp [h])
      simp [hm_coord, hn0, hn1])]
    rw [lp.inner_eq_tsum, tsum_eq_sum (s := ({0, 1} : Finset ℕ)) (fun n hn ↦ by
      have hn0 : n ≠ 0 := fun h ↦ hn (by simp [h])
      have hn1 : n ≠ 1 := fun h ↦ hn (by simp [h])
      simp [hm_coord, hn0, hn1])]
    rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    rw [RCLike.inner_apply', RCLike.inner_apply', RCLike.inner_apply', RCLike.inner_apply']
    simp only [hm_coord, ↓reduceIte, Nat.one_ne_zero, map_mul, one_div, map_inv₀, map_ofNat]
    ring
  have hs_mem : ∀ k : ℕ, s_vec k ∈ M := fun k ↦ by
    rw [mem_finSuppSubmodule_iff]
    refine (Set.finite_singleton k).subset fun n hn ↦ ?_
    simp only [Function.mem_support, hs_coord, ne_eq] at hn
    by_contra hnk; exact hn (ite_eq_right_iff.mpr fun h ↦ absurd h hnk)
  have hM_ne : M_op ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun f : M →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦ (f ⟨s_vec 0, hs_mem 0⟩) 1) h
    simp only [LinearMap.zero_apply, lp.coeFn_zero, Pi.zero_apply] at h0
    change (((1 / 2 : ℂ) * s_vec 0 1) • s_vec 0 +
      ((1 / 2 : ℂ) * s_vec 0 0) • s_vec 1) 1 = 0 at h0
    simp only [hadd_coord, hsmul_coord, hs_coord] at h0
    norm_num at h0
  let b : ℕ → ℕ → ℂ := fun n k ↦ if (n = 0 ∧ k = 1) ∨ (n = 1 ∧ k = 0) then (1 / 4 : ℂ) else 0
  have h_hs_inner : ∀ n, Summable fun k ↦ ‖b n k‖ ^ 2 * (lam n / lam k) := fun n ↦
    summable_of_ne_finset_zero (s := ({0, 1} : Finset ℕ)) fun k hk ↦ by
      have hk0 : k ≠ 0 := fun h ↦ hk (by simp [h])
      have hk1 : k ≠ 1 := fun h ↦ hk (by simp [h])
      simp [b, hk0, hk1]
  have h_hs_outer : Summable fun n ↦ ∑' k, ‖b n k‖ ^ 2 * (lam n / lam k) :=
    summable_of_ne_finset_zero (s := ({0, 1} : Finset ℕ)) fun n hn ↦ by
      have hn0 : n ≠ 0 := fun h ↦ hn (by simp [h])
      have hn1 : n ≠ 1 := fun h ↦ hn (by simp [h])
      simp [b, hn0, hn1]
  have h_hs_lt : Real.sqrt (∑' n, ∑' k, ‖b n k‖ ^ 2 * (lam n / lam k)) < 1 := by
    have hs_eq : (∑' n, ∑' k, ‖b n k‖ ^ 2 * (lam n / lam k)) = 17 / 64 := by
      rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ)) (fun n hn ↦ by
        have hn0 : n ≠ 0 := fun h ↦ hn (by simp [h])
        have hn1 : n ≠ 1 := fun h ↦ hn (by simp [h])
        simp [b, hn0, hn1]), Finset.sum_pair (by decide)]
      rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ)) (fun k hk ↦ by
        have hk1 : k ≠ 1 := fun h ↦ hk (by simp [h])
        simp [b, hk1]),
        tsum_eq_sum (s := ({0, 1} : Finset ℕ)) (fun k hk ↦ by
        have hk0 : k ≠ 0 := fun h ↦ hk (by simp [h])
        simp [b, hk0]),
        Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
      norm_num [b, lam]
    rw [hs_eq]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hW_mem : ∀ f : M, (H_op + Complex.I • M_op) f ∈ M := fun f ↦ by
    have hH_mem : H_op f ∈ M := by
      rw [mem_finSuppSubmodule_iff]
      refine (mem_finSuppSubmodule_iff.mp f.2).subset fun n hn ↦ ?_
      simp only [Function.mem_support] at hn ⊢
      exact fun hf0 ↦ hn (by change ((lam n : ℝ) : ℂ) * f.1 n = 0; simp [hf0])
    have hM_mem : M_op f ∈ M :=
      M.add_mem (M.smul_mem _ (hs_mem 0)) (M.smul_mem _ (hs_mem 1))
    exact M.add_mem hH_mem (M.smul_mem _ hM_mem)
  have hHf : ∀ (f : M) (n : ℕ),
      ⟪e n, H_op f⟫_ℂ = (lam n : ℂ) * ⟪e n, (f : lp (fun _ : ℕ ↦ ℂ) 2)⟫_ℂ :=
    fun f n ↦ by rw [he_inner, he_inner]; rfl
  have hMf : ∀ (f : M) (n : ℕ), ⟪e n, M_op f⟫_ℂ =
      (Real.sqrt (lam n) : ℂ) *
        ∑' k, b n k * (Real.sqrt (lam k) : ℂ) * ⟪e k, (f : lp (fun _ : ℕ ↦ ℂ) 2)⟫_ℂ :=
    fun f n ↦ by
      rw [he_inner]
      simp_rw [he_inner]
      change (((1 / 2 : ℂ) * f.1 1) • s_vec 0 + ((1 / 2 : ℂ) * f.1 0) • s_vec 1) n = _
      rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ)) (fun k hk ↦ by
        have hk0 : k ≠ 0 := fun h ↦ hk (by simp [h])
        have hk1 : k ≠ 1 := fun h ↦ hk (by simp [h])
        simp [b, hk0, hk1]), Finset.sum_pair (by decide), hadd_coord, hsmul_coord, hsmul_coord,
        hs_coord, hs_coord]
      have hsq1 : Real.sqrt (lam 0) = 1 := by
        rw [show lam 0 = 1 by norm_num [lam], Real.sqrt_one]
      have hsq2 : Real.sqrt (lam 1) = 2 := by
        rw [show lam 1 = 2 ^ 2 by norm_num [lam], Real.sqrt_sq zero_le_two]
      rcases n with _ | _ | n
      · have hb00 : b 0 0 = 0 := by simp [b]
        have hb01 : b 0 1 = 1 / 4 := by simp [b]
        rw [hb00, hb01, hsq1, hsq2]; norm_num
      · have hb10 : b 1 0 = 1 / 4 := by simp [b]
        have hb11 : b 1 1 = 0 := by simp [b]
        rw [hb10, hb11, hsq1, hsq2]; norm_num; ring
      · have hbz0 : b (n + 2) 0 = 0 := by simp [b]
        have hbz1 : b (n + 2) 1 = 0 := by simp [b]
        rw [hbz0, hbz1]
        simp
  obtain ⟨θ, hθ0, hθpi, hsec⟩ := w_sq_sectorial_of_hs_lt_one e hH_symm hM_symm hlam_pos
    h_hs_inner h_hs_outer h_hs_lt
  exact ⟨lp (fun _ : ℕ ↦ ℂ) 2, inferInstance, inferInstance, inferInstance, e, M, H_op, M_op,
    lam, b, dense_finSuppSubmodule, hH_symm, hM_symm, hM_ne, hlam_pos, hlam_tend,
    h_hs_inner, h_hs_outer, h_hs_lt, hW_mem, hHf, hMf,
    ⟨θ, hθ0, hθpi, fun f hfW ↦ hsec f hfW (hHf f) (hMf f)⟩⟩

/-- Quadratic-form inequality `Re ⟪f, ½ (A² + A*²) f⟫ ≤ Re ⟪f, (A* A + A A*) f⟫`. -/
theorem realPart_sq_le_adjoint_mul_add_mul_adjoint [CompleteSpace H] (A : H →L[ℂ] H) (f : H) :
    (⟪f, (((2 : ℂ)⁻¹) • (A ^ 2 + A.adjoint ^ 2)) f⟫_ℂ).re ≤
      (⟪f, (A.adjoint * A + A * A.adjoint) f⟫_ℂ).re := by
  have h1 : ((2 : ℂ)⁻¹) • (A ^ 2 + A.adjoint ^ 2) =
      (ℜ A : H →L[ℂ] H) ^ 2 - (ℑ A : H →L[ℂ] H) ^ 2 := by
    have hsum : A ^ 2 + A.adjoint ^ 2 =
        (2 : ℂ) • ((ℜ A : H →L[ℂ] H) ^ 2 - (ℑ A : H →L[ℂ] H) ^ 2) := by
      have hA : A = (ℜ A : H →L[ℂ] H) + Complex.I • (ℑ A : H →L[ℂ] H) :=
        (realPart_add_I_smul_imaginaryPart A).symm
      have hAdj : A.adjoint = (ℜ A : H →L[ℂ] H) - Complex.I • (ℑ A : H →L[ℂ] H) :=
        (realPart_sub_I_smul_imaginaryPart A).symm
      calc A ^ 2 + A.adjoint ^ 2
          = ((ℜ A : H →L[ℂ] H) + Complex.I • (ℑ A : H →L[ℂ] H)) ^ 2 +
              ((ℜ A : H →L[ℂ] H) - Complex.I • (ℑ A : H →L[ℂ] H)) ^ 2 := by rw [← hA, ← hAdj]
        _ = (2 : ℂ) • ((ℜ A : H →L[ℂ] H) ^ 2 - (ℑ A : H →L[ℂ] H) ^ 2) := by
            rw [pow_two, pow_two, pow_two, pow_two]
            simp only [add_mul, sub_mul, mul_add, mul_sub, smul_add, smul_sub,
              smul_mul_assoc, mul_smul_comm]
            rw [smul_smul, Complex.I_mul_I, neg_one_smul]
            module
    rw [hsum, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have h2 : A.adjoint * A + A * A.adjoint =
      (2 : ℂ) • ((ℜ A : H →L[ℂ] H) ^ 2 + (ℑ A : H →L[ℂ] H) ^ 2) := by
    have h := congrArg ((2 : ℝ) • ·)
      (PaperLib.ContinuousLinearMap.realPart_sq_add_imaginaryPart_sq A)
    rw [smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul] at h
    refine h.symm.trans (ContinuousLinearMap.ext fun y ↦ ?_)
    rw [smul_apply, smul_apply, ← Complex.coe_smul]; norm_num
  have hR : (⟪f, ((ℜ A : H →L[ℂ] H) ^ 2) f⟫_ℂ).re = ‖(ℜ A : H →L[ℂ] H) f‖ ^ 2 := by
    rw [pow_two]; exact re_inner_sq_of_isSelfAdjoint (ℜ A).2 f
  have hI : (⟪f, ((ℑ A : H →L[ℂ] H) ^ 2) f⟫_ℂ).re = ‖(ℑ A : H →L[ℂ] H) f‖ ^ 2 := by
    rw [pow_two]; exact re_inner_sq_of_isSelfAdjoint (ℑ A).2 f
  rw [h1, h2]
  simp only [sub_apply, add_apply, smul_apply, inner_sub_right, inner_add_right, inner_smul_right,
    Complex.sub_re]
  rw [hR, hI, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.add_re,
    hR, hI]
  nlinarith [sq_nonneg ‖(ℜ A : H →L[ℂ] H) f‖, sq_nonneg ‖(ℑ A : H →L[ℂ] H) f‖]

/-- When `½ (A² + A*²)` is positive, its `(2n)`-th singular value satisfies
`s_{2n}(½ (A² + A*²)) ≤ 2 s_n(A)²`. -/
theorem singularValue_realPart_sq_two_mul_le [CompleteSpace H] {A : H →L[ℂ] H}
    (hpos : (((2 : ℂ)⁻¹) • (A ^ 2 + A.adjoint ^ 2)).IsPositive) (n : ℕ) :
    ((((2 : ℂ)⁻¹) • (A ^ 2 + A.adjoint ^ 2)).singularValue (2 * n) : ℝ) ≤
      2 * (A.singularValue n : ℝ) ^ 2 := by
  have hQ_pos : (A.adjoint * A + A * A.adjoint).IsPositive := by
    change (A.adjoint ∘L A + A ∘L A.adjoint).IsPositive
    exact A.isPositive_adjoint_comp_self.add (by
      simpa only [ContinuousLinearMap.adjoint_adjoint] using A.adjoint.isPositive_adjoint_comp_self)
  have h1 := singularValue_le_of_isPositive_le hpos hQ_pos
    (realPart_sq_le_adjoint_mul_add_mul_adjoint A) (2 * n)
  have h2 : (A.adjoint * A + A * A.adjoint).singularValue (2 * n) ≤ 2 * A.singularValue n ^ 2 := by
    rw [two_mul]
    calc (A.adjoint * A + A * A.adjoint).singularValue (n + n)
        ≤ (A.adjoint * A).singularValue n + (A * A.adjoint).singularValue n :=
          ContinuousLinearMap.singularValue_add_index_le _ _ n n
      _ = (A.adjoint ∘L A).singularValue n + (A ∘L A.adjoint).singularValue n := rfl
      _ = A.singularValue n ^ 2 + A.singularValue n ^ 2 := by
          rw [singularValue_adjoint_comp_self_eq, singularValue_self_comp_adjoint_eq]
      _ = 2 * A.singularValue n ^ 2 := by ring
  exact_mod_cast h1.trans h2

/-- Unconditional Ky Fan bound `s_{4n}(½ (A² + A*²)) ≤ s_n(A)²` for any bounded operator `A`. -/
theorem singularValue_realPart_sq_four_mul_le [CompleteSpace H] (A : H →L[ℂ] H) (n : ℕ) :
    ((((2 : ℂ)⁻¹) • (A ^ 2 + A.adjoint ^ 2)).singularValue (4 * n) : ℝ) ≤
      (A.singularValue n : ℝ) ^ 2 := by
  rw [ContinuousLinearMap.singularValue_smul, NNReal.coe_mul, coe_nnNorm, norm_inv,
    Complex.norm_ofNat]
  have h1 : (A ^ 2 + A.adjoint ^ 2).singularValue (4 * n) ≤
      (A ^ 2).singularValue (2 * n) + (A.adjoint ^ 2).singularValue (2 * n) := by
    rw [show 4 * n = 2 * n + 2 * n by omega]
    exact ContinuousLinearMap.singularValue_add_index_le _ _ (2 * n) (2 * n)
  have h2 : (A ^ 2).singularValue (2 * n) ≤ A.singularValue n ^ 2 := by
    rw [pow_two, two_mul, pow_two]; exact ContinuousLinearMap.singularValue_comp_add_le_mul A A n n
  have h3 : (A.adjoint ^ 2).singularValue (2 * n) ≤ A.singularValue n ^ 2 := by
    rw [pow_two, two_mul, pow_two]
    calc (A.adjoint ∘L A.adjoint).singularValue (n + n)
        ≤ A.adjoint.singularValue n * A.adjoint.singularValue n :=
          ContinuousLinearMap.singularValue_comp_add_le_mul A.adjoint A.adjoint n n
      _ = A.singularValue n * A.singularValue n := by rw [ContinuousLinearMap.singularValue_adjoint]
  have hsum : ((A ^ 2 + A.adjoint ^ 2).singularValue (4 * n) : ℝ) ≤
      2 * (A.singularValue n : ℝ) ^ 2 := by
    exact_mod_cast (h1.trans (add_le_add h2 h3)).trans_eq (by ring : _ = 2 * A.singularValue n ^ 2)
  linarith

end SquareSectoriality

/-! ### 5. Theorem 1 and asymptotic Remark -/

section TheoremOneAndRemark

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem memSchatten_of_two_mul_le {S T : H →L[ℂ] H} {c p : ℝ} (hc : 0 ≤ c)
    (hle : ∀ n : ℕ, (S.singularValue (2 * n) : ℝ) ≤ c * (T.singularValue n : ℝ))
    (hT : T.MemSchatten p) : S.MemSchatten p := by
  have hp : 0 < p := hT.pos
  rw [ContinuousLinearMap.memSchatten_iff_tsum_ne_top] at hT ⊢
  refine ⟨hp, ?_⟩
  have hbound : ∀ n : ℕ, (S.singularValue (2 * n) : ℝ≥0∞) ^ p ≤
      (ENNReal.ofReal c) ^ p * (T.singularValue n : ℝ≥0∞) ^ p := fun n ↦ by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    refine ENNReal.rpow_le_rpow ?_ hp.le
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hc]
    exact ENNReal.ofReal_le_ofReal (hle n)
  have hodd : ∀ n : ℕ, (S.singularValue (2 * n + 1) : ℝ≥0∞) ^ p ≤
      (ENNReal.ofReal c) ^ p * (T.singularValue n : ℝ≥0∞) ^ p := fun n ↦
    (ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.mpr (S.antitone_singularValue (Nat.le_succ (2 * n))))
      hp.le).trans (hbound n)
  rw [← tsum_even_add_odd CompleteLattice.summable CompleteLattice.summable]
  have hle_sum : (∑' n, (S.singularValue (2 * n) : ℝ≥0∞) ^ p) +
      (∑' n, (S.singularValue (2 * n + 1) : ℝ≥0∞) ^ p) ≤
      2 * (ENNReal.ofReal c) ^ p * (∑' n, (T.singularValue n : ℝ≥0∞) ^ p) :=
    (add_le_add (tsum_le_tsum hbound) (tsum_le_tsum hodd)).trans_eq <| by
      rw [ENNReal.tsum_mul_left, ← two_mul, mul_assoc]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)) hT.2) hle_sum

/-- One-sided Schatten membership: under `(H1)`, `(H2)` and an upper power bound
`s_n(R_H) ≤ c₂ (n + 1)^{-μ}` (`μ > 0`), `R_W ∈ S_{1/μ + ε}` for every `ε > 0`. -/
theorem theorem1_memSchatten_of_upper {ι : V →L[ℂ] H} (hι : IsCompactEmbedding ι)
    {M : Submodule ℂ V} (hM : Dense (M : Set V)) {L : M →ₗ[ℂ] H} {C₁ C₂ μ c₂ : ℝ}
    (hL : SatisfiesH2 ι L C₁ C₂) (hμ : 0 < μ) (hc₂ : 0 < c₂)
    (h_upper : ∀ n : ℕ, ((realFormInv ι hM L hL).singularValue n : ℝ) ≤ c₂ * (n + 1 : ℝ) ^ (-μ)) :
    ∀ ε : ℝ, 0 < ε → (sectorialFormInv ι hM L hL).MemSchatten (1 / μ + ε) := by
  intro ε hε
  have hp : 0 < 1 / μ + ε := by positivity
  refine memSchatten_of_two_mul_le (c := 1) zero_le_one
    (fun n ↦ by rw [one_mul]; exact singularValue_sectorialFormInv_upper hι hM hL n) ?_
  rw [ContinuousLinearMap.memSchatten_iff]
  refine ⟨hp, ?_⟩
  have hexp : 1 < μ * (1 / μ + ε) := by
    have : μ * (1 / μ + ε) = 1 + μ * ε := by field_simp [hμ.ne']
    linarith [mul_pos hμ hε]
  have hpsum : Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ (μ * (1 / μ + ε)))⁻¹ := by
    have h1 := (summable_nat_add_iff 1).mpr
      ((Real.summable_nat_rpow_inv (p := μ * (1 / μ + ε))).mpr hexp)
    simpa only [Nat.cast_add, Nat.cast_one] using h1
  refine Summable.of_nonneg_of_le (fun n ↦ Real.rpow_nonneg (NNReal.coe_nonneg _) _) (fun n ↦ ?_)
    (hpsum.mul_left (c₂ ^ (1 / μ + ε)))
  have h1 := Real.rpow_le_rpow (NNReal.coe_nonneg _) (h_upper n) hp.le
  rwa [Real.mul_rpow hc₂.le (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_mul (by positivity), neg_mul, Real.rpow_neg (by positivity)] at h1

/-- **Main convergence-exponent theorem (Theorem 1)**: under `(H1)`, `(H2)` and two-sided power
asymptotics `c₁ (n + 1)^{-μ} ≤ s_n(R_H) ≤ c₂ (n + 1)^{-μ}` (`μ > 0`), the inverse operator `R_W`
belongs to the convergence-exponent class `S^*_{1/μ}` unconditionally for all `μ > 0`. -/
theorem theorem1_memSchattenStar_of_twoSided {ι : V →L[ℂ] H} (hι : IsCompactEmbedding ι)
    {M : Submodule ℂ V} (hM : Dense (M : Set V)) {L : M →ₗ[ℂ] H} {C₁ C₂ μ : ℝ}
    (hL : SatisfiesH2 ι L C₁ C₂) (hμ : 0 < μ)
    (h_asymp : ∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ,
      c₁ * (n + 1 : ℝ) ^ (-μ) ≤ ((realFormInv ι hM L hL).singularValue n : ℝ) ∧
        ((realFormInv ι hM L hL).singularValue n : ℝ) ≤ c₂ * (n + 1 : ℝ) ^ (-μ)) :
    MemSchattenStar (1 / μ) (sectorialFormInv ι hM L hL) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hbounds⟩ := h_asymp
  refine memSchattenStar_iff.mpr ⟨by positivity,
    theorem1_memSchatten_of_upper hι hM hL hμ hc₂ (fun n ↦ (hbounds n).2), fun hmem ↦ ?_⟩
  obtain ⟨S, G, -, hS_pos, hS_sq, hG_sa, -, hU, hRW⟩ :=
    exists_kato_representation_sectorialFormInv hι hM hL
  let c₀ : ℝ := (1 + ‖G‖ ^ 2)⁻¹ * c₁ * (2 : ℝ) ^ (-μ)
  have hc₀ : 0 < c₀ := by positivity
  have hlb : ∀ n : ℕ, c₀ ^ (1 / μ) * ((n + 1 : ℝ)⁻¹) ≤
      ((sectorialFormInv ι hM L hL).singularValue n : ℝ) ^ (1 / μ) := fun n ↦ by
    have hrpow : (2 : ℝ) ^ (-μ) * (n + 1 : ℝ) ^ (-μ) ≤ ((2 * n : ℕ) + 1 : ℝ) ^ (-μ) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]; push_cast
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.mpr hμ.le)
    have hsv : c₀ * (n + 1 : ℝ) ^ (-μ) ≤ ((sectorialFormInv ι hM L hL).singularValue n : ℝ) := calc
      c₀ * (n + 1 : ℝ) ^ (-μ)
          = (1 + ‖G‖ ^ 2)⁻¹ * (c₁ * ((2 : ℝ) ^ (-μ) * (n + 1 : ℝ) ^ (-μ))) := by ring
      _ ≤ (1 + ‖G‖ ^ 2)⁻¹ * (c₁ * ((2 * n : ℕ) + 1 : ℝ) ^ (-μ)) := by gcongr
      _ ≤ (1 + ‖G‖ ^ 2)⁻¹ * ((realFormInv ι hM L hL).singularValue (2 * n) : ℝ) := by
          gcongr; exact (hbounds (2 * n)).1
      _ ≤ ((sectorialFormInv ι hM L hL).singularValue n : ℝ) :=
          singularValue_sectorialFormInv_lower hM hL hS_pos hS_sq hG_sa hU hRW n
    have hpow := Real.rpow_le_rpow (by positivity) hsv (one_div_pos.mpr hμ).le
    rw [Real.mul_rpow hc₀.le (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity), neg_mul, mul_one_div_cancel hμ.ne',
      Real.rpow_neg_one] at hpow
    exact hpow
  have hharm : Summable fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹) :=
    ((Summable.of_nonneg_of_le (fun _ ↦ by positivity) hlb hmem.summable).mul_left
      ((c₀ ^ (1 / μ))⁻¹)).congr fun n ↦ by
        rw [← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hc₀ _).ne', one_mul]
  exact Real.not_summable_natCast_inv <| (summable_nat_add_iff 1).mp <| by
    simpa only [Nat.cast_add, Nat.cast_one] using hharm

/-- Two-branch statement matching Theorem 1 (`main.tex` lines 420–425): if `μ ≤ 1` then
`R_W ∈ S^*_{1/μ}`, while if `μ > 1` then `R_W ∈ S_s ∪ S^*_s` for `s = 1/μ ≤ 1/μ` (and indeed
`R_W ∈ S^*_{1/μ}` unconditionally for all `μ > 0`). -/
theorem theorem1_branches {ι : V →L[ℂ] H} (hι : IsCompactEmbedding ι)
    {M : Submodule ℂ V} (hM : Dense (M : Set V)) {L : M →ₗ[ℂ] H} {C₁ C₂ μ : ℝ}
    (hL : SatisfiesH2 ι L C₁ C₂) (hμ : 0 < μ)
    (h_asymp : ∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ,
      c₁ * (n + 1 : ℝ) ^ (-μ) ≤ ((realFormInv ι hM L hL).singularValue n : ℝ) ∧
        ((realFormInv ι hM L hL).singularValue n : ℝ) ≤ c₂ * (n + 1 : ℝ) ^ (-μ)) :
    (μ ≤ 1 → MemSchattenStar (1 / μ) (sectorialFormInv ι hM L hL)) ∧
      (1 < μ → ∃ s : ℝ, 0 < s ∧ s ≤ 1 / μ ∧
        ((sectorialFormInv ι hM L hL).MemSchatten s ∨
          MemSchattenStar s (sectorialFormInv ι hM L hL))) ∧
      MemSchattenStar (1 / μ) (sectorialFormInv ι hM L hL) := by
  have hmain := theorem1_memSchattenStar_of_twoSided hι hM hL hμ h_asymp
  exact ⟨fun _ ↦ hmain, fun _ ↦ ⟨1 / μ, one_div_pos.mpr hμ, le_rfl, Or.inr hmain⟩, hmain⟩

private theorem tendsto_nat_div_two : Tendsto (fun m : ℕ ↦ m / 2) atTop atTop :=
  tendsto_atTop_atTop.mpr fun N ↦ ⟨2 * N, fun m hm ↦ by omega⟩

private theorem rpow_div_two_isBigO {ρ : ℝ} (hρ : 0 < ρ) :
    (fun m : ℕ ↦ (((m / 2 : ℕ) + 1 : ℝ) ^ (-1 / ρ))) =O[atTop]
      (fun m : ℕ ↦ ((m + 1 : ℝ) ^ (-1 / ρ))) := by
  refine IsBigO.of_bound (2 ^ (1 / ρ)) (Eventually.of_forall fun m ↦ ?_)
  have hpos1 : (0 : ℝ) < (m / 2 : ℕ) + 1 := by positivity
  have hpos2 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos1.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hpos2.le _)]
  have hle : (m : ℝ) + 1 ≤ 2 * ((m / 2 : ℕ) + 1 : ℝ) := by
    have : m + 1 ≤ 2 * (m / 2 + 1) := by omega
    exact_mod_cast this
  have h1 := Real.rpow_le_rpow_of_nonpos (z := -1 / ρ) hpos2 hle
    (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  rw [Real.mul_rpow (by positivity) hpos1.le] at h1
  calc ((m / 2 : ℕ) + 1 : ℝ) ^ (-1 / ρ)
      = (2 : ℝ) ^ (1 / ρ) * ((2 : ℝ) ^ (-1 / ρ) * ((m / 2 : ℕ) + 1 : ℝ) ^ (-1 / ρ)) := by
        rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          show 1 / ρ + -1 / ρ = 0 by ring, Real.rpow_zero, one_mul]
    _ ≤ (2 : ℝ) ^ (1 / ρ) * ((m : ℝ) + 1) ^ (-1 / ρ) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by positivity) _)

/-- Asymptotic transfer for singular values of a sectorial operator:
`s_m(Re B) = o((m + 1)^{-1/ρ})` implies `s_m(B) = o((m + 1)^{-1/ρ})`. -/
theorem sectorial_isLittleO_singularValue_of_realPart {B : H →L[ℂ] H} {θ ρ : ℝ}
    (hB : IsSectorialCLM B θ) (hρ : 0 < ρ)
    (ho : (fun m : ℕ ↦ ((ℜ B : H →L[ℂ] H).singularValue m : ℝ)) =o[atTop]
      (fun m : ℕ ↦ ((m + 1 : ℝ) ^ (-1 / ρ)))) :
    (fun m : ℕ ↦ (B.singularValue m : ℝ)) =o[atTop]
      (fun m : ℕ ↦ ((m + 1 : ℝ) ^ (-1 / ρ))) := by
  have hO : (fun m : ℕ ↦ (B.singularValue m : ℝ)) =O[atTop]
      (fun m : ℕ ↦ ((ℜ B : H →L[ℂ] H).singularValue (m / 2) : ℝ)) := by
    refine IsBigO.of_bound (Real.cos θ)⁻¹ (Eventually.of_forall fun m ↦ ?_)
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg _), Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    exact (NNReal.coe_le_coe.mpr (B.antitone_singularValue (Nat.mul_div_le m 2))).trans
      (singularValue_two_mul_le_sec_mul_realPart hB (m / 2))
  exact (hO.trans_isLittleO (ho.comp_tendsto tendsto_nat_div_two)).trans_isBigO
    (rpow_div_two_isBigO hρ)

private theorem antitoneOn_logPowDeriv {κ : ℝ} (hκ : 0 < κ) :
    AntitoneOn (logPowDeriv κ) (Set.Ici (Real.exp κ)) := by
  have h1_lt : ∀ x ∈ Set.Ici (Real.exp κ), 1 < x := fun x hx ↦
    (Real.one_lt_exp_iff.mpr hκ).trans_le hx
  have hderiv : ∀ x ∈ Set.Ici (Real.exp κ),
      HasDerivAt (logPowDeriv κ)
        ((1 + κ) * ((Real.log x) ^ (κ - 1) * (κ - Real.log x) / x ^ 2)) x := fun x hx ↦ by
    have hx_pos : 0 < x := zero_lt_one.trans (h1_lt x hx)
    have hl_pos : 0 < Real.log x := Real.log_pos (h1_lt x hx)
    have hnum_d : HasDerivAt (fun t : ℝ ↦ (1 + κ) * (Real.log t) ^ κ)
        ((1 + κ) * (κ * (Real.log x) ^ (κ - 1) * x⁻¹)) x :=
      ((Real.hasDerivAt_rpow_const (p := κ) (Or.inl hl_pos.ne')).comp x
        (Real.hasDerivAt_log hx_pos.ne')).const_mul (1 + κ)
    have heq : ((1 + κ) * (κ * (Real.log x) ^ (κ - 1) * x⁻¹) * x -
        (1 + κ) * (Real.log x) ^ κ * 1) / x ^ 2 =
        (1 + κ) * ((Real.log x) ^ (κ - 1) * (κ - Real.log x) / x ^ 2) := by
      have hsplit : (Real.log x) ^ κ = (Real.log x) ^ (κ - 1) * Real.log x := by
        rw [← Real.rpow_add_one hl_pos.ne', sub_add_cancel]
      rw [hsplit]; field_simp [hx_pos.ne']
    have hfun : logPowDeriv κ = (fun t : ℝ ↦ (1 + κ) * (Real.log t) ^ κ) / id :=
      funext fun t ↦ logPowDeriv_def κ t
    rw [hfun, ← heq]; exact hnum_d.div (hasDerivAt_id x) hx_pos.ne'
  refine antitoneOn_of_deriv_nonpos (convex_Ici (Real.exp κ))
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    fun x hx ↦ ?_
  have hx' : x ∈ Set.Ici (Real.exp κ) := interior_subset hx
  rw [(hderiv x hx').deriv]
  have hle : κ ≤ Real.log x := by rw [← Real.log_exp κ]; exact Real.log_le_log (Real.exp_pos κ) hx'
  exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
    (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (Real.log_pos (h1_lt x hx')).le _)
        (sub_nonpos.mpr hle)) (sq_nonneg x))

/-- Refined logarithmic-power derivative asymptotic transfer for compact sectorial operators:
`logPowDeriv (1/ρ) (s_m(Re B)⁻¹) = o((m + 1)^{-1/ρ})` implies
`logPowDeriv (1/ρ) (s_m(B)⁻¹) = o((m + 1)^{-1/ρ})`. -/
theorem sectorial_logPowDeriv_isLittleO_of_realPart {B : H →L[ℂ] H} {θ ρ : ℝ}
    (hB_comp : IsCompactOperator B) (hB : IsSectorialCLM B θ) (hρ : 0 < ρ)
    (ho : (fun m : ℕ ↦ logPowDeriv (1 / ρ) (((ℜ B : H →L[ℂ] H).singularValue m : ℝ)⁻¹)) =o[atTop]
      (fun m : ℕ ↦ ((m + 1 : ℝ) ^ (-1 / ρ)))) :
    (fun m : ℕ ↦ logPowDeriv (1 / ρ) ((B.singularValue m : ℝ)⁻¹)) =o[atTop]
      (fun m : ℕ ↦ ((m + 1 : ℝ) ^ (-1 / ρ))) := by
  obtain ⟨hθ0, hθpi, -⟩ := isSectorialCLM_iff.mp hB
  let κ : ℝ := 1 / ρ; have hκ : 0 < κ := one_div_pos.mpr hρ
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ0, Real.pi_pos], hθpi⟩
  let C : ℝ := (Real.cos θ)⁻¹
  have hC_ge_one : 1 ≤ C := (one_le_inv₀ hcos_pos).mpr (Real.cos_le_one θ)
  by_cases hzero : ∃ k₀ : ℕ, (ℜ B : H →L[ℂ] H).singularValue k₀ = 0
  · obtain ⟨k₀, hk₀⟩ := hzero
    have hev : ∀ᶠ m : ℕ in atTop, logPowDeriv κ ((B.singularValue m : ℝ)⁻¹) = 0 := by
      filter_upwards [eventually_ge_atTop (2 * k₀)] with m hm
      have hre0 : ((ℜ B : H →L[ℂ] H).singularValue (m / 2) : ℝ) = 0 := by
        have hle := (ℜ B : H →L[ℂ] H).antitone_singularValue (by omega : k₀ ≤ m / 2)
        rw [hk₀, le_zero_iff] at hle; exact_mod_cast hle
      have hB0 : (B.singularValue m : ℝ) = 0 := by
        have hle := (NNReal.coe_le_coe.mpr (B.antitone_singularValue (Nat.mul_div_le m 2))).trans
          (singularValue_two_mul_le_sec_mul_realPart hB (m / 2))
        rw [hre0, mul_zero] at hle; exact le_antisymm hle (NNReal.coe_nonneg _)
      rw [hB0, inv_zero, logPowDeriv_def, div_zero]
    exact (isLittleO_zero _ _).congr'
      (hev.mono fun _ hm ↦ hm.symm) (Eventually.of_forall fun _ ↦ rfl)
  · push Not at hzero
    have hre_tendsto : Tendsto (fun m : ℕ ↦ ((ℜ B : H →L[ℂ] H).singularValue (m / 2) : ℝ))
        atTop (𝓝 0) :=
      ((NNReal.continuous_coe.tendsto 0).comp
        (isCompactOperator_realPart hB_comp).tendsto_singularValue).comp tendsto_nat_div_two
    have hO : (fun m : ℕ ↦ logPowDeriv κ ((B.singularValue m : ℝ)⁻¹)) =O[atTop]
        (fun m : ℕ ↦ logPowDeriv κ (((ℜ B : H →L[ℂ] H).singularValue (m / 2) : ℝ)⁻¹)) := by
      refine IsBigO.of_bound C ?_
      filter_upwards
        [hre_tendsto.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (C * Real.exp κ)⁻¹))]
        with m hm
      set lam := ((ℜ B : H →L[ℂ] H).singularValue (m / 2) : ℝ)
      have hlam_pos : 0 < lam := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hzero (m / 2)))
      have hm_le : lam ≤ (C * Real.exp κ)⁻¹ := hm.le
      have hy_ge : C * Real.exp κ ≤ lam⁻¹ :=
        (le_inv_comm₀ hlam_pos (by positivity)).mp hm_le
      have hCy_ge : Real.exp κ ≤ C⁻¹ * lam⁻¹ :=
        (le_inv_mul_iff₀ (zero_lt_one.trans_le hC_ge_one)).mpr hy_ge
      have hCy_gt1 : 1 < C⁻¹ * lam⁻¹ := (Real.one_lt_exp_iff.mpr hκ).trans_le hCy_ge
      have hy_ge_Cy : C⁻¹ * lam⁻¹ ≤ lam⁻¹ :=
        (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hC_ge_one) (by positivity)).trans_eq
          (one_mul _)
      have hlpd_y_nn : 0 ≤ logPowDeriv κ lam⁻¹ := by
        rw [logPowDeriv_def]
        exact div_nonneg (mul_nonneg (by positivity)
          (Real.rpow_nonneg (Real.log_pos (hCy_gt1.trans_le hy_ge_Cy)).le _)) (by positivity)
      rw [Real.norm_of_nonneg hlpd_y_nn]
      by_cases hBm0 : (B.singularValue m : ℝ) = 0
      · rw [hBm0, inv_zero, logPowDeriv_def, div_zero, norm_zero]
        exact mul_nonneg (zero_le_one.trans hC_ge_one) hlpd_y_nn
      · have hBm_pos : 0 < (B.singularValue m : ℝ) :=
          lt_of_le_of_ne (NNReal.coe_nonneg _) (Ne.symm hBm0)
        have hx_ge : C⁻¹ * lam⁻¹ ≤ (B.singularValue m : ℝ)⁻¹ := by
          rw [← mul_inv_rev, mul_comm lam C]
          exact inv_anti₀ hBm_pos <|
            (NNReal.coe_le_coe.mpr (B.antitone_singularValue (Nat.mul_div_le m 2))).trans
              (singularValue_two_mul_le_sec_mul_realPart hB (m / 2))
        have hlpd_x_nn : 0 ≤ logPowDeriv κ ((B.singularValue m : ℝ)⁻¹) := by
          rw [logPowDeriv_def]
          exact div_nonneg (mul_nonneg (by positivity)
            (Real.rpow_nonneg (Real.log_pos (hCy_gt1.trans_le hx_ge)).le _)) (by positivity)
        rw [Real.norm_of_nonneg hlpd_x_nn]
        refine (antitoneOn_logPowDeriv hκ hCy_ge (hCy_ge.trans hx_ge) hx_ge).trans ?_
        rw [logPowDeriv_def, logPowDeriv_def]
        have hrpow_le : (Real.log (C⁻¹ * lam⁻¹)) ^ κ ≤ (Real.log lam⁻¹) ^ κ :=
          Real.rpow_le_rpow (Real.log_pos hCy_gt1).le
            (Real.log_le_log (zero_lt_one.trans hCy_gt1) hy_ge_Cy) hκ.le
        have hC_pos : 0 < C := zero_lt_one.trans_le hC_ge_one
        calc (1 + κ) * (Real.log (C⁻¹ * lam⁻¹)) ^ κ / (C⁻¹ * lam⁻¹)
            = C * ((1 + κ) * (Real.log (C⁻¹ * lam⁻¹)) ^ κ / lam⁻¹) := by
              field_simp [hC_pos.ne', hlam_pos.ne']
          _ ≤ C * ((1 + κ) * (Real.log lam⁻¹) ^ κ / lam⁻¹) := by gcongr
    exact (hO.trans_isLittleO (ho.comp_tendsto tendsto_nat_div_two)).trans_isBigO
      (rpow_div_two_isBigO hρ)

/-- Under `(H1)` and `(H2)`, `R_W ∈ S^*_ρ` if and only if `R_H ∈ S^*_ρ`. -/
theorem memSchattenStar_sectorialFormInv_iff_realFormInv {ι : V →L[ℂ] H} (hι : IsCompactEmbedding ι)
    {M : Submodule ℂ V} (hM : Dense (M : Set V)) {L : M →ₗ[ℂ] H} {C₁ C₂ : ℝ}
    (hL : SatisfiesH2 ι L C₁ C₂) (ρ : ℝ) :
    MemSchattenStar ρ (sectorialFormInv ι hM L hL) ↔
      MemSchattenStar ρ (realFormInv ι hM L hL) := by
  obtain ⟨S, G, -, hS_pos, hS_sq, hG_sa, -, hU, hRW⟩ :=
    exists_kato_representation_sectorialFormInv hι hM hL
  have hiff_p : ∀ p : ℝ, (sectorialFormInv ι hM L hL).MemSchatten p ↔
      (realFormInv ι hM L hL).MemSchatten p := fun p ↦ ⟨
    fun hW ↦ memSchatten_of_two_mul_le (c := 1 + ‖G‖ ^ 2) (by positivity) (fun n ↦
      (inv_mul_le_iff₀ (by positivity)).mp
        (singularValue_sectorialFormInv_lower hM hL hS_pos hS_sq hG_sa hU hRW n)) hW,
    fun hH ↦ memSchatten_of_two_mul_le (c := 1) zero_le_one
      (fun n ↦ by rw [one_mul]; exact singularValue_sectorialFormInv_upper hι hM hL n) hH⟩
  simp only [memSchattenStar_iff, hiff_p]

/-- Under `(H1)` and `(H2)`, `R_W ∈ S^*_ρ` if and only if `Re(R_W) ∈ S^*_ρ`. -/
theorem memSchattenStar_sectorialFormInv_iff_realPart {ι : V →L[ℂ] H} (hι : IsCompactEmbedding ι)
    {M : Submodule ℂ V} (hM : Dense (M : Set V)) {L : M →ₗ[ℂ] H} {C₁ C₂ : ℝ}
    (hL : SatisfiesH2 ι L C₁ C₂) (ρ : ℝ) :
    MemSchattenStar ρ (sectorialFormInv ι hM L hL) ↔
      MemSchattenStar ρ (ℜ (sectorialFormInv ι hM L hL) : H →L[ℂ] H) := by
  obtain ⟨S, G, -, hS_pos, hS_sq, hG_sa, -, hU, hRW⟩ :=
    exists_kato_representation_sectorialFormInv hι hM hL
  have hiff_re : ∀ p : ℝ, (ℜ (sectorialFormInv ι hM L hL) : H →L[ℂ] H).MemSchatten p ↔
      (realFormInv ι hM L hL).MemSchatten p := fun p ↦ by
    have heq := singularValue_realPart_sectorialFormInv_equiv hM hL hS_pos hS_sq hG_sa hU hRW
    refine ⟨fun hRe ↦ memSchatten_of_two_mul_le (c := 1 + ‖G‖ ^ 2) (by positivity) (fun n ↦ ?_) hRe,
      fun hH ↦ memSchatten_of_two_mul_le (c := 1) zero_le_one (fun n ↦ ?_) hH⟩
    · exact (inv_mul_le_iff₀ (by positivity)).mp <| (heq (2 * n)).1.trans <|
        NNReal.coe_le_coe.mpr <|
          (ℜ (sectorialFormInv ι hM L hL) : H →L[ℂ] H).antitone_singularValue
            (Nat.le_mul_of_pos_left n two_pos)
    · rw [one_mul]
      exact (NNReal.coe_le_coe.mpr
        ((ℜ (sectorialFormInv ι hM L hL) : H →L[ℂ] H).antitone_singularValue
          (Nat.le_mul_of_pos_left n two_pos))).trans (heq n).2
  rw [memSchattenStar_sectorialFormInv_iff_realFormInv hι hM hL ρ]
  simp only [memSchattenStar_iff, hiff_re]

end TheoremOneAndRemark

end

end Papers.arxiv_2303_11627
