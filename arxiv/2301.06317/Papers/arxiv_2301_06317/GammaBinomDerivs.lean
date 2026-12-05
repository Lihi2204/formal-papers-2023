module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Necdet Batir, Junesang Choi, "Four types of
   variant Euler harmonic sums", arXiv:2301.06317, https://arxiv.org/abs/2301.06317. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06317.BetaShiftSeries

/-!
# Higher-Order Derivatives of Generalized Binomial Coefficients at Natural Numbers

Evaluates the second- and third-order differential operators
$$L_2(f)(n) = f''(n) - 2 H_n f'(n), \qquad
L_3(f)(n) = f'''(n) - 3 H_n f''(n) + 3\big(H_n^2 + H_n^{(2)}\big) f'(n)$$
on $f_k(t) = \binom{t}{k}$ at $t = n \in \mathbb{N}$ in both the finite regime ($k \le n$) and
the tail regime ($k = n + 1 + j$, $j \ge 0$), as well as the $x = 0$ derivatives of
`betaKernel x s` and `betaShift x z` used in Theorems `\ref{Thm2.1}`, `\ref{Theorem2.3}`,
`\ref{Theorem2.9}`, `\ref{Theorem2.11}` and Corollaries `\ref{Cor2.2}`, `\ref{Cor2.4}`,
`\ref{Cor2.10}`, `\ref{Cor2.12}`.

## Main declarations

* `Papers.arxiv_2301_06317.L2_gammaChoose_nat_head`,
  `Papers.arxiv_2301_06317.L2_gammaChoose_nat_tail`: second-order operator $L_2$ on
  $\binom{t}{k}$ at $t = n$.
* `Papers.arxiv_2301_06317.L3_gammaChoose_nat_head`,
  `Papers.arxiv_2301_06317.L3_gammaChoose_nat_tail`: third-order operator $L_3$ on
  $\binom{t}{k}$ at $t = n$.
* `Papers.arxiv_2301_06317.iteratedDeriv_two_betaShift_zero`,
  `Papers.arxiv_2301_06317.iteratedDeriv_three_betaShift_zero`: $x = 0$ derivatives of
  `betaShift` (`\eqref{e:21}`, `\eqref{Cor24-pf2-a}`).
* `Papers.arxiv_2301_06317.iteratedDeriv_two_betaKernel_zero`,
  `Papers.arxiv_2301_06317.iteratedDeriv_three_betaKernel_zero`: $x = 0$ derivatives of
  `betaKernel` in terms of `quadZetaPsi` (`h(s)`) and `cubicZetaPsi` (`g(s)`).

## Source correspondence

* `main.tex` (`arXiv:2301.06317v1`):
  - Section 3, `\eqref{Thm2.1-eq-pf3}`–`\eqref{Th21-FR}`, `\eqref{e:21}`,
    `\eqref{Th33-pf1}`–`\eqref{Th33-pf2}`, `\eqref{Cor24-pf2-a}`, `\eqref{Cr2-10-eq}` proof,
    `\eqref{Cor2.12-eq}` proof.

## Formalization notes

None for these derivative identities.
-/

public section

namespace Papers.arxiv_2301_06317

noncomputable section

open Complex Filter Set Topology
open scoped Nat BigOperators ContDiff

/-! ### Helper derivatives of `Complex.Gamma` and `invGamma` -/

private theorem isClosed_negNat' : IsClosed ({-(m : ℂ) | m : ℕ}) := by
  rw [isClosed_iff_nhds]
  intro z hz
  by_contra hnz
  obtain ⟨N, hN⟩ := exists_nat_gt (‖z‖ + 1)
  have hfin : ({-(m : ℂ) | m : ℕ} ∩ Metric.ball z 1).Finite := by
    refine Set.Finite.subset ((Finset.range N).finite_toSet.image fun m : ℕ ↦ -(m : ℂ)) ?_
    rintro w ⟨⟨m, rfl⟩, hw⟩
    rw [Set.mem_image]
    refine ⟨m, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), rfl⟩
    have h1 : ‖-(m : ℂ)‖ - ‖z‖ ≤ dist (-(m : ℂ)) z := by
      rw [dist_eq_norm]; exact norm_sub_norm_le _ _
    have h2 : dist (-(m : ℂ)) z < 1 := by simpa [Metric.mem_ball] using hw
    have h3 : (m : ℝ) < N := by rw [norm_neg, Complex.norm_natCast] at h1; linarith
    exact_mod_cast h3
  have hmem : z ∈ closure ({-(m : ℂ) | m : ℕ} ∩ Metric.ball z 1) := by
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨w, hwU, hwm⟩ := hz (U ∩ Metric.ball z 1)
      (Filter.inter_mem hU (Metric.ball_mem_nhds z one_pos))
    exact ⟨w, hwU.1, hwm, hwU.2⟩
  rw [hfin.isClosed.closure_eq] at hmem
  exact hnz hmem.1

private theorem isOpen_nonpole : IsOpen {w : ℂ | ∀ m : ℕ, w ≠ -(m : ℂ)} := by
  have heq : {w : ℂ | ∀ m : ℕ, w ≠ -(m : ℂ)} = ({-(m : ℂ) | m : ℕ})ᶜ := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_exists]
    constructor <;> intro h m hm <;> exact h m hm.symm
  rw [heq]
  exact isClosed_negNat'.isOpen_compl

private theorem isOpen_nonpole_add_one' : IsOpen {t : ℂ | ∀ m : ℕ, t + 1 ≠ -(m : ℂ)} := by
  have heq : {t : ℂ | ∀ m : ℕ, t + 1 ≠ -(m : ℂ)} =
      (fun t : ℂ ↦ t + 1) ⁻¹' {w : ℂ | ∀ m : ℕ, w ≠ -(m : ℂ)} := rfl
  rw [heq]
  exact isOpen_nonpole.preimage (continuous_id.add continuous_const)

private theorem nonpole_of_mem_punctured_ball (j : ℕ) {w : ℂ}
    (hw : w ∈ Metric.ball (-(j : ℂ)) (1 / 2) \ {-(j : ℂ)}) (m : ℕ) : w ≠ -(m : ℂ) := by
  intro hm
  have hne_mj : m ≠ j := fun h ↦ hw.2 (by rw [hm, h, Set.mem_singleton_iff])
  have hnorm : ‖w + (j : ℂ)‖ < 1 / 2 := by
    simpa [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] using hw.1
  rcases lt_or_gt_of_ne hne_mj with hlt | hgt
  · have heq : w + (j : ℂ) = ((j - m : ℕ) : ℂ) := by
      rw [Nat.cast_sub hlt.le]; linear_combination hm
    rw [heq, Complex.norm_natCast] at hnorm
    have h1 : (1 : ℝ) ≤ (j - m : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hlt
    linarith
  · have heq : w + (j : ℂ) = -((m - j : ℕ) : ℂ) := by
      rw [Nat.cast_sub hgt.le]; linear_combination hm
    rw [heq, norm_neg, Complex.norm_natCast] at hnorm
    have h1 : (1 : ℝ) ≤ (m - j : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hgt
    linarith

private theorem contDiffAt_Gamma_add_one (z : ℂ) (hz : ∀ m : ℕ, z + 1 ≠ -(m : ℂ)) (r : ℕ∞) :
    ContDiffAt ℂ r (fun t : ℂ ↦ Complex.Gamma (t + 1)) z := by
  have h1 : AnalyticAt ℂ (fun t : ℂ ↦ t + 1) z := analyticAt_id.add analyticAt_const
  exact (AnalyticAt.comp (f := fun t : ℂ ↦ t + 1) (Complex.analyticAt_Gamma hz)
    h1).contDiffAt.of_le le_top

private theorem contDiffAt_invGamma_add_const (z c : ℂ) (r : ℕ∞) :
    ContDiffAt ℂ r (fun t : ℂ ↦ invGamma (t + c)) z := by
  have h1 : AnalyticAt ℂ (fun t : ℂ ↦ t + c) z := analyticAt_id.add analyticAt_const
  exact (AnalyticAt.comp (f := fun t : ℂ ↦ t + c) (analyticAt_invGamma (z + c))
    h1).contDiffAt.of_le le_top

private theorem contDiff_invGamma_top : ContDiff ℂ (⊤ : ℕ∞) invGamma :=
  contDiff_iff_contDiffAt.mpr fun z ↦ (analyticAt_invGamma z).contDiffAt

private theorem deriv_Gamma_of_nonpole {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    deriv Complex.Gamma z = Complex.Gamma z * Complex.digamma z := by
  have hG_ne := Complex.Gamma_ne_zero hz
  rw [Complex.digamma_def, logDeriv_apply, mul_div_cancel₀ _ hG_ne]

private theorem hasDerivAt_digamma_of_nonpole {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    HasDerivAt Complex.digamma (Complex.polygamma 1 z) z := by
  have hz_add : ∀ m : ℕ, z + (m : ℂ) ≠ 0 := fun m hm ↦ hz m (by linear_combination hm)
  have hdig0 : DifferentiableAt ℂ Complex.digamma z := by
    simpa [funext Complex.polygamma_zero] using Complex.differentiableAt_polygamma 0 hz_add
  rw [Complex.polygamma_one]
  exact hdig0.hasDerivAt

private theorem hasDerivAt_digamma_sq {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    HasDerivAt (fun w : ℂ ↦ Complex.digamma w ^ 2)
      (2 * Complex.digamma z * Complex.polygamma 1 z) z := by
  have hdig := hasDerivAt_digamma_of_nonpole hz
  have h : HasDerivAt (fun w : ℂ ↦ Complex.digamma w * Complex.digamma w)
      (2 * Complex.digamma z * Complex.polygamma 1 z) z :=
    (hdig.fun_mul hdig).congr_deriv (by ring)
  simpa only [sq] using h

private theorem iteratedDeriv_two_Gamma_of_nonpole {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    iteratedDeriv 2 Complex.Gamma z =
      Complex.Gamma z * (Complex.digamma z ^ 2 + Complex.polygamma 1 z) := by
  have hev : deriv Complex.Gamma =ᶠ[𝓝 z] fun w : ℂ ↦ Complex.Gamma w * Complex.digamma w := by
    filter_upwards [isOpen_nonpole.mem_nhds hz] with w hw
    exact deriv_Gamma_of_nonpole hw
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
  have hdig := hasDerivAt_digamma_of_nonpole hz
  have hG : HasDerivAt Complex.Gamma (Complex.Gamma z * Complex.digamma z) z :=
    deriv_Gamma_of_nonpole hz ▸ (Complex.differentiableAt_Gamma z hz).hasDerivAt
  rw [(hG.fun_mul hdig).deriv]
  ring

private theorem iteratedDeriv_three_Gamma_of_nonpole {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    iteratedDeriv 3 Complex.Gamma z =
      Complex.Gamma z * (Complex.digamma z ^ 3 +
        3 * Complex.digamma z * Complex.polygamma 1 z + Complex.polygamma 2 z) := by
  have hev : iteratedDeriv 2 Complex.Gamma =ᶠ[𝓝 z]
      fun w : ℂ ↦ Complex.Gamma w * (Complex.digamma w ^ 2 + Complex.polygamma 1 w) := by
    filter_upwards [isOpen_nonpole.mem_nhds hz] with w hw
    exact iteratedDeriv_two_Gamma_of_nonpole hw
  rw [iteratedDeriv_succ, hev.deriv_eq]
  have hz_add : ∀ m : ℕ, z + (m : ℂ) ≠ 0 := fun m hm ↦ hz m (by linear_combination hm)
  have hpg1 : HasDerivAt (Complex.polygamma 1) (Complex.polygamma 2 z) z := by
    rw [Complex.polygamma_succ]
    exact (Complex.differentiableAt_polygamma 1 hz_add).hasDerivAt
  have hG : HasDerivAt Complex.Gamma (Complex.Gamma z * Complex.digamma z) z :=
    deriv_Gamma_of_nonpole hz ▸ (Complex.differentiableAt_Gamma z hz).hasDerivAt
  rw [(hG.fun_mul ((hasDerivAt_digamma_sq hz).fun_add hpg1)).deriv]
  ring

private theorem deriv_invGamma_of_nonpole {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    deriv invGamma z = -Complex.digamma z * invGamma z := by
  have hG_diff := Complex.differentiableAt_Gamma z hz
  have hG_ne := Complex.Gamma_ne_zero hz
  have hd := (hG_diff.hasDerivAt.fun_inv hG_ne).congr_of_eventuallyEq
    (Eventually.of_forall invGamma_def)
  rw [hd.deriv, deriv_Gamma_of_nonpole hz, invGamma_def]
  field_simp [hG_ne]

private theorem iteratedDeriv_two_invGamma_of_nonpole {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    iteratedDeriv 2 invGamma z =
      (Complex.digamma z ^ 2 - Complex.polygamma 1 z) * invGamma z := by
  have hev : deriv invGamma =ᶠ[𝓝 z] fun w : ℂ ↦ -Complex.digamma w * invGamma w := by
    filter_upwards [isOpen_nonpole.mem_nhds hz] with w hw
    exact deriv_invGamma_of_nonpole hw
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
  have hdig : HasDerivAt (fun w : ℂ ↦ -Complex.digamma w) (-Complex.polygamma 1 z) z :=
    (hasDerivAt_digamma_of_nonpole hz).neg
  have hI : HasDerivAt invGamma (-Complex.digamma z * invGamma z) z :=
    deriv_invGamma_of_nonpole hz ▸ (analyticAt_invGamma z).differentiableAt.hasDerivAt
  rw [(hdig.fun_mul hI).deriv]
  ring

private theorem iteratedDeriv_three_invGamma_of_nonpole {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    iteratedDeriv 3 invGamma z =
      -(Complex.digamma z ^ 3 - 3 * Complex.digamma z * Complex.polygamma 1 z +
        Complex.polygamma 2 z) * invGamma z := by
  have hev : iteratedDeriv 2 invGamma =ᶠ[𝓝 z]
      fun w : ℂ ↦ (Complex.digamma w ^ 2 - Complex.polygamma 1 w) * invGamma w := by
    filter_upwards [isOpen_nonpole.mem_nhds hz] with w hw
    exact iteratedDeriv_two_invGamma_of_nonpole hw
  rw [iteratedDeriv_succ, hev.deriv_eq]
  have hz_add : ∀ m : ℕ, z + (m : ℂ) ≠ 0 := fun m hm ↦ hz m (by linear_combination hm)
  have hpg1 : HasDerivAt (Complex.polygamma 1) (Complex.polygamma 2 z) z := by
    rw [Complex.polygamma_succ]
    exact (Complex.differentiableAt_polygamma 1 hz_add).hasDerivAt
  have hI : HasDerivAt invGamma (-Complex.digamma z * invGamma z) z :=
    deriv_invGamma_of_nonpole hz ▸ (analyticAt_invGamma z).differentiableAt.hasDerivAt
  rw [(((hasDerivAt_digamma_sq hz).fun_sub hpg1).fun_mul hI).deriv]
  ring

private theorem iteratedDeriv_two_invGamma_neg_nat (j : ℕ) :
    iteratedDeriv 2 invGamma (-(j : ℂ)) =
      -(2 * (-1 : ℂ) ^ j * (j.factorial : ℂ) * Complex.digamma ((j : ℂ) + 1)) := by
  have hcont : Tendsto (iteratedDeriv 2 invGamma) (𝓝[≠] (-(j : ℂ)))
      (𝓝 (iteratedDeriv 2 invGamma (-(j : ℂ)))) :=
    (contDiff_invGamma_top.continuous_iteratedDeriv 2
      (by simp)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : iteratedDeriv 2 invGamma =ᶠ[𝓝[≠] (-(j : ℂ))]
      fun w : ℂ ↦ (Complex.digamma w ^ 2 - Complex.polygamma 1 w) / Complex.Gamma w := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (-(j : ℂ)) (by norm_num : (0 : ℝ) < 1 / 2))] with w
      hwne hwb
    rw [iteratedDeriv_two_invGamma_of_nonpole (nonpole_of_mem_punctured_ball j ⟨hwb, hwne⟩),
      invGamma_def, div_eq_mul_inv]
  exact tendsto_nhds_unique (hcont.congr' hev)
    (tendsto_digamma_sq_sub_polygamma_div_gamma_neg_nat j)

private theorem iteratedDeriv_three_invGamma_neg_nat (j : ℕ) :
    iteratedDeriv 3 invGamma (-(j : ℂ)) =
      3 * (-1 : ℂ) ^ j * (j.factorial : ℂ) *
        (Complex.digamma ((j : ℂ) + 1) ^ 2 - riemannZeta 2 - genHarmonicC j 2) := by
  have hcont : Tendsto (fun w : ℂ ↦ -iteratedDeriv 3 invGamma w) (𝓝[≠] (-(j : ℂ)))
      (𝓝 (-iteratedDeriv 3 invGamma (-(j : ℂ)))) :=
    ((contDiff_invGamma_top.continuous_iteratedDeriv 3
      (by simp)).neg).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : (fun w : ℂ ↦ -iteratedDeriv 3 invGamma w) =ᶠ[𝓝[≠] (-(j : ℂ))]
      fun w : ℂ ↦ (Complex.digamma w ^ 3 - 3 * Complex.digamma w * Complex.polygamma 1 w +
        Complex.polygamma 2 w) / Complex.Gamma w := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (-(j : ℂ)) (by norm_num : (0 : ℝ) < 1 / 2))] with w
      hwne hwb
    rw [iteratedDeriv_three_invGamma_of_nonpole (nonpole_of_mem_punctured_ball j ⟨hwb, hwne⟩),
      invGamma_def]
    ring
  have hlim := tendsto_nhds_unique (hcont.congr' hev) (tendsto_digamma_cube_div_gamma_neg_nat j)
  linear_combination -hlim

private theorem polygamma_one_nat_add_one (r : ℕ) :
    Complex.polygamma 1 ((r : ℂ) + 1) = riemannZeta 2 - genHarmonicC r 2 := by
  have h := genHarmonicC_eq_extHarmonic r 2 (by omega)
  rw [extHarmonic_add_two r 0] at h
  norm_num [Nat.factorial] at h
  linear_combination h

private theorem polygamma_two_nat_add_one (r : ℕ) :
    Complex.polygamma 2 ((r : ℂ) + 1) = 2 * (genHarmonicC r 3 - riemannZeta 3) := by
  have h := genHarmonicC_eq_extHarmonic r 3 (by omega)
  rw [extHarmonic_add_two r 1] at h
  norm_num [Nat.factorial] at h
  linear_combination -2 * h

private theorem choose_nat_inv_factorial (n k : ℕ) (hk : k ≤ n) :
    (k.factorial : ℂ)⁻¹ * ((n.factorial : ℂ) * ((n - k).factorial : ℂ)⁻¹) =
      (n.choose k : ℂ) := by
  have hnat := Nat.choose_mul_factorial_mul_factorial hk
  have h1 : (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) = (n.factorial : ℂ) := by
    exact_mod_cast hnat
  have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnk_fne : ((n - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  field_simp [hk_ne, hnk_fne]
  linear_combination h1.symm

private theorem tail_inv_factorial_eq_inv_choose (n j : ℕ) :
    (((n + 1 + j).factorial : ℂ))⁻¹ * ((n.factorial : ℂ) * (j.factorial : ℂ)) =
      1 / ((((j + 1 : ℕ) : ℂ) * ((n + (j + 1)).choose (j + 1) : ℂ))) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : j + 1 ≤ n + (j + 1))
  rw [show n + (j + 1) - (j + 1) = n by omega] at h1
  have h2 : (j + 1) * ((n + (j + 1)).choose (j + 1) * (j + 1).factorial * n.factorial) =
      (j + 1) * (n + (j + 1)).factorial := by rw [h1]
  rw [Nat.factorial_succ j] at h2
  have h3 : (n + (j + 1)).factorial = (n + 1 + j).factorial := by
    rw [show n + (j + 1) = n + 1 + j by omega]
  have hch_nat : ((j + 1) * (n + (j + 1)).choose (j + 1)) * (n.factorial * j.factorial) =
      (n + 1 + j).factorial := by nlinarith
  have hch_c : (((j + 1 : ℕ) : ℂ) * ((n + (j + 1)).choose (j + 1) : ℂ)) *
      ((n.factorial : ℂ) * (j.factorial : ℂ)) = ((n + 1 + j).factorial : ℂ) := by
    exact_mod_cast hch_nat
  have hne1 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have hne2 : ((n + (j + 1)).choose (j + 1) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hne3 : ((n + 1 + j).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hne1, hne2, hne3]
  rw [show n + (j + 1) = n + j + 1 by omega] at hch_c
  linear_combination hch_c

private theorem iteratedDeriv_gammaChoose_eq_mul_inv_factorial (n k r : ℕ) :
    iteratedDeriv r (fun t : ℂ ↦ Complex.gammaChoose t (k : ℂ)) (n : ℂ) =
      (k.factorial : ℂ)⁻¹ *
        iteratedDeriv r (fun t : ℂ ↦ Complex.Gamma (t + 1) * invGamma (t - (k : ℂ) + 1))
          (n : ℂ) := by
  have hx_ne : ∀ m : ℕ, (n : ℂ) + 1 ≠ -(m : ℂ) := fun m hm ↦ by
    have := congrArg Complex.re hm
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.neg_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
  have hev : (fun t : ℂ ↦ Complex.gammaChoose t (k : ℂ)) =ᶠ[𝓝 (n : ℂ)]
      fun t : ℂ ↦ (k.factorial : ℂ)⁻¹ * (Complex.Gamma (t + 1) * invGamma (t - (k : ℂ) + 1)) := by
    filter_upwards [isOpen_nonpole_add_one'.mem_nhds hx_ne] with t ht
    rw [Complex.gammaChoose_def, invGamma_def,
      show Complex.Gamma ((k : ℂ) + 1) = (k.factorial : ℂ) by
        simpa using Complex.Gamma_nat_eq_factorial k]
    ring
  rw [hev.iteratedDeriv_eq r, iteratedDeriv_const_mul_field]

private theorem iteratedDeriv_gamma_shift_nat (n r : ℕ) :
    iteratedDeriv r (fun t : ℂ ↦ Complex.Gamma (t + 1)) (n : ℂ) =
      iteratedDeriv r Complex.Gamma ((n : ℂ) + 1) :=
  congrFun (iteratedDeriv_comp_add_const r Complex.Gamma 1) (n : ℂ)

private theorem iteratedDeriv_invGamma_shift_nat (n k r : ℕ) :
    iteratedDeriv r (fun t : ℂ ↦ invGamma (t - (k : ℂ) + 1)) (n : ℂ) =
      iteratedDeriv r invGamma ((n : ℂ) - (k : ℂ) + 1) := by
  have heq : (fun t : ℂ ↦ invGamma (t - (k : ℂ) + 1)) =
      fun t : ℂ ↦ invGamma (t + (1 - (k : ℂ))) := funext fun t ↦ by ring_nf
  rw [heq, congrFun (iteratedDeriv_comp_add_const r invGamma (1 - (k : ℂ))) (n : ℂ)]
  ring_nf

/-! ### Second- and third-order operators $L_2, L_3$ on `Complex.gammaChoose` at `x = n` -/

private theorem choose_two_one : (Nat.choose 2 1 : ℂ) = 2 := by norm_num

private theorem choose_three_one : (Nat.choose 3 1 : ℂ) = 3 := by norm_num

private theorem choose_three_two : (Nat.choose 3 2 : ℂ) = 3 := by norm_num

private theorem inv_factorial_sub_eq (n k : ℕ) (hk : k ≤ n) :
    ((n - k).factorial : ℂ)⁻¹ =
      (n.factorial : ℂ)⁻¹ * ((k.factorial : ℂ) * (n.choose k : ℂ)) := by
  have hn_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [← choose_nat_inv_factorial n k hk]
  field_simp [hn_ne, hk_ne]

private theorem inv_factorial_add_one_add (n j : ℕ) :
    (((n + 1 + j).factorial : ℂ))⁻¹ =
      ((n.factorial : ℂ) * (j.factorial : ℂ))⁻¹ *
        (1 / ((((j + 1 : ℕ) : ℂ) * ((n + (j + 1)).choose (j + 1) : ℂ)))) := by
  have hn_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hj_ne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  rw [← tail_inv_factorial_eq_inv_choose n j]
  field_simp [hn_ne, hj_ne]

/-- Second-order operator $L_2(f)(n) = f''(n) - 2 H_n f'(n)$ on $f_k(t) = \binom{t}{k}$
in the finite regime $k \le n$:
equals $\binom{n}{k}(H_{n-k}^2 + H_{n-k}^{(2)} - H_n^2 - H_n^{(2)})$. -/
theorem L2_gammaChoose_nat_head {n k : ℕ} (hk : k ≤ n) :
    iteratedDeriv 2 (fun t : ℂ ↦ Complex.gammaChoose t (k : ℂ)) (n : ℂ) -
        2 * (harmonic n : ℂ) * deriv (fun t : ℂ ↦ Complex.gammaChoose t (k : ℂ)) (n : ℂ) =
      (n.choose k : ℂ) *
        ((harmonic (n - k) : ℂ) ^ 2 + genHarmonicC (n - k) 2 -
          (harmonic n : ℂ) ^ 2 - genHarmonicC n 2) := by
  have hn_ne : ∀ m : ℕ, (n : ℂ) + 1 ≠ -(m : ℂ) := fun m hm ↦ by
    have := congrArg Complex.re hm
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.neg_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
  have hnk_eq : (n : ℂ) - (k : ℂ) + 1 = ((n - k : ℕ) : ℂ) + 1 := by rw [Nat.cast_sub hk]
  have hnk_ne : ∀ m : ℕ, (n : ℂ) - (k : ℂ) + 1 ≠ -(m : ℂ) := fun m hm ↦ by
    rw [hnk_eq] at hm
    have := congrArg Complex.re hm
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.neg_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) (n - k), Nat.cast_nonneg (α := ℝ) m]
  have hg_cd := contDiffAt_Gamma_add_one (n : ℂ) hn_ne 2
  have hh_cd : ContDiffAt ℂ 2 (fun t : ℂ ↦ invGamma (t - (k : ℂ) + 1)) (n : ℂ) := by
    have heq : (fun t : ℂ ↦ invGamma (t - (k : ℂ) + 1)) =
        fun t : ℂ ↦ invGamma (t + (1 - (k : ℂ))) := funext fun t ↦ by ring_nf
    rw [heq]; exact contDiffAt_invGamma_add_const (n : ℂ) (1 - (k : ℂ)) 2
  rw [iteratedDeriv_gammaChoose_eq_mul_inv_factorial n k 2,
    iteratedDeriv_fun_mul hg_cd hh_cd]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.reduceSubDiff, iteratedDeriv_zero, iteratedDeriv_one,
    Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, choose_two_one,
    iteratedDeriv_gamma_shift_nat, iteratedDeriv_invGamma_shift_nat,
    deriv_Gamma_of_nonpole hn_ne, iteratedDeriv_two_Gamma_of_nonpole hn_ne,
    deriv_invGamma_of_nonpole hnk_ne, iteratedDeriv_two_invGamma_of_nonpole hnk_ne]
  have hGn : Complex.Gamma ((n : ℂ) + 1) = (n.factorial : ℂ) := Complex.Gamma_nat_eq_factorial n
  have hIn : invGamma ((n : ℂ) - (k : ℂ) + 1) = ((n - k).factorial : ℂ)⁻¹ := by
    rw [hnk_eq, invGamma_def, Complex.Gamma_nat_eq_factorial (n - k)]
  have hnf_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hkf_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [hGn, hIn, hnk_eq, Complex.digamma_nat_add_one n, Complex.digamma_nat_add_one (n - k),
    polygamma_one_nat_add_one n, polygamma_one_nat_add_one (n - k),
    deriv_gammaChoose_nat_head hk, inv_factorial_sub_eq n k hk]
  field_simp [hnf_ne, hkf_ne]
  ring

/-- Second-order operator $L_2(f)(n) = f''(n) - 2 H_n f'(n)$ on $f_{n+1+j}(t) = \binom{t}{n+1+j}$
in the tail regime: equals $-2(-1)^j H_j / ((j + 1)\binom{n + j + 1}{j + 1})$. -/
theorem L2_gammaChoose_nat_tail (n j : ℕ) :
    iteratedDeriv 2 (fun t : ℂ ↦ Complex.gammaChoose t (((n + 1 + j : ℕ) : ℂ))) (n : ℂ) -
        2 * (harmonic n : ℂ) *
          deriv (fun t : ℂ ↦ Complex.gammaChoose t (((n + 1 + j : ℕ) : ℂ))) (n : ℂ) =
      -2 * (-1 : ℂ) ^ j * (harmonic j : ℂ) /
        ((((j + 1 : ℕ) : ℂ) * ((n + (j + 1)).choose (j + 1) : ℂ))) := by
  have hn_ne : ∀ m : ℕ, (n : ℂ) + 1 ≠ -(m : ℂ) := fun m hm ↦ by
    have := congrArg Complex.re hm
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.neg_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
  have hg_cd := contDiffAt_Gamma_add_one (n : ℂ) hn_ne 2
  have hh_cd : ContDiffAt ℂ 2 (fun t : ℂ ↦ invGamma (t - ((n + 1 + j : ℕ) : ℂ) + 1)) (n : ℂ) := by
    have heq : (fun t : ℂ ↦ invGamma (t - ((n + 1 + j : ℕ) : ℂ) + 1)) =
        fun t : ℂ ↦ invGamma (t + (1 - ((n + 1 + j : ℕ) : ℂ))) := funext fun t ↦ by ring_nf
    rw [heq]; exact contDiffAt_invGamma_add_const (n : ℂ) (1 - ((n + 1 + j : ℕ) : ℂ)) 2
  rw [iteratedDeriv_gammaChoose_eq_mul_inv_factorial n (n + 1 + j) 2,
    iteratedDeriv_fun_mul hg_cd hh_cd]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.reduceSubDiff, iteratedDeriv_zero, iteratedDeriv_one,
    Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, choose_two_one,
    iteratedDeriv_gamma_shift_nat, iteratedDeriv_invGamma_shift_nat,
    deriv_Gamma_of_nonpole hn_ne]
  have hsub : (n : ℂ) - ((n + 1 + j : ℕ) : ℂ) + 1 = -(j : ℂ) := by push_cast; ring
  have hGn : Complex.Gamma ((n : ℂ) + 1) = (n.factorial : ℂ) := Complex.Gamma_nat_eq_factorial n
  have hI0 : invGamma (-(j : ℂ)) = 0 := by
    rw [invGamma_def, Complex.Gamma_neg_nat_eq_zero j, inv_zero]
  have hI1 : deriv invGamma (-(j : ℂ)) = (-1 : ℂ) ^ j * (j.factorial : ℂ) := by
    have heq_inv : invGamma = fun w : ℂ ↦ (Complex.Gamma w)⁻¹ := funext invGamma_def
    rw [heq_inv, (Complex.hasDerivAt_inv_Gamma_neg_nat j).deriv]
  have hnf_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hjf_ne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hd_ne : (((j + 1 : ℕ) : ℂ) * ((n + (j + 1)).choose (j + 1) : ℂ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))
      (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
  rw [hsub, hGn, hI0, hI1, iteratedDeriv_two_invGamma_neg_nat j,
    Complex.digamma_nat_add_one n, Complex.digamma_nat_add_one j,
    deriv_gammaChoose_nat_tail n j, inv_factorial_add_one_add n j]
  field_simp [hnf_ne, hjf_ne, hd_ne]
  ring

/-- Third-order operator $L_3(f)(n) = f'''(n) - 3 H_n f''(n) + 3(H_n^2 + H_n^{(2)}) f'(n)$
on $f_k(t) = \binom{t}{k}$ in the finite regime $k \le n$:
equals $\binom{n}{k}(\mathrm{cubicHarmonicCombo}\; n - \mathrm{cubicHarmonicCombo}\; (n - k))$. -/
theorem L3_gammaChoose_nat_head {n k : ℕ} (hk : k ≤ n) :
    iteratedDeriv 3 (fun t : ℂ ↦ Complex.gammaChoose t (k : ℂ)) (n : ℂ) -
        3 * (harmonic n : ℂ) *
          iteratedDeriv 2 (fun t : ℂ ↦ Complex.gammaChoose t (k : ℂ)) (n : ℂ) +
        3 * ((harmonic n : ℂ) ^ 2 + genHarmonicC n 2) *
          deriv (fun t : ℂ ↦ Complex.gammaChoose t (k : ℂ)) (n : ℂ) =
      (n.choose k : ℂ) * (cubicHarmonicCombo n - cubicHarmonicCombo (n - k)) := by
  have hn_ne : ∀ m : ℕ, (n : ℂ) + 1 ≠ -(m : ℂ) := fun m hm ↦ by
    have := congrArg Complex.re hm
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.neg_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
  have hnk_eq : (n : ℂ) - (k : ℂ) + 1 = ((n - k : ℕ) : ℂ) + 1 := by rw [Nat.cast_sub hk]
  have hnk_ne : ∀ m : ℕ, (n : ℂ) - (k : ℂ) + 1 ≠ -(m : ℂ) := fun m hm ↦ by
    rw [hnk_eq] at hm
    have := congrArg Complex.re hm
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.neg_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) (n - k), Nat.cast_nonneg (α := ℝ) m]
  have hg_cd := contDiffAt_Gamma_add_one (n : ℂ) hn_ne 3
  have hh_cd : ContDiffAt ℂ 3 (fun t : ℂ ↦ invGamma (t - (k : ℂ) + 1)) (n : ℂ) := by
    have heq : (fun t : ℂ ↦ invGamma (t - (k : ℂ) + 1)) =
        fun t : ℂ ↦ invGamma (t + (1 - (k : ℂ))) := funext fun t ↦ by ring_nf
    rw [heq]; exact contDiffAt_invGamma_add_const (n : ℂ) (1 - (k : ℂ)) 3
  have hL2 : iteratedDeriv 2 (fun t : ℂ ↦ Complex.gammaChoose t (k : ℂ)) (n : ℂ) =
      2 * (harmonic n : ℂ) * deriv (fun t : ℂ ↦ Complex.gammaChoose t (k : ℂ)) (n : ℂ) +
        (n.choose k : ℂ) * ((harmonic (n - k) : ℂ) ^ 2 + genHarmonicC (n - k) 2 -
          (harmonic n : ℂ) ^ 2 - genHarmonicC n 2) := by
    linear_combination L2_gammaChoose_nat_head hk
  rw [iteratedDeriv_gammaChoose_eq_mul_inv_factorial n k 3,
    iteratedDeriv_fun_mul hg_cd hh_cd]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.reduceSubDiff, iteratedDeriv_zero, iteratedDeriv_one,
    Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, choose_three_one, choose_three_two,
    iteratedDeriv_gamma_shift_nat, iteratedDeriv_invGamma_shift_nat,
    deriv_Gamma_of_nonpole hn_ne, iteratedDeriv_two_Gamma_of_nonpole hn_ne,
    iteratedDeriv_three_Gamma_of_nonpole hn_ne,
    deriv_invGamma_of_nonpole hnk_ne, iteratedDeriv_two_invGamma_of_nonpole hnk_ne,
    iteratedDeriv_three_invGamma_of_nonpole hnk_ne]
  have hGn : Complex.Gamma ((n : ℂ) + 1) = (n.factorial : ℂ) := Complex.Gamma_nat_eq_factorial n
  have hIn : invGamma ((n : ℂ) - (k : ℂ) + 1) = ((n - k).factorial : ℂ)⁻¹ := by
    rw [hnk_eq, invGamma_def, Complex.Gamma_nat_eq_factorial (n - k)]
  have hnf_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hkf_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [hGn, hIn, hnk_eq, Complex.digamma_nat_add_one n, Complex.digamma_nat_add_one (n - k),
    polygamma_one_nat_add_one n, polygamma_one_nat_add_one (n - k),
    polygamma_two_nat_add_one n, polygamma_two_nat_add_one (n - k),
    hL2, deriv_gammaChoose_nat_head hk, inv_factorial_sub_eq n k hk,
    cubicHarmonicCombo_def, cubicHarmonicCombo_def,
    ← genHarmonicC_ofReal n 3, ← genHarmonicC_ofReal n 2,
    ← genHarmonicC_ofReal (n - k) 3, ← genHarmonicC_ofReal (n - k) 2]
  simp only [Complex.ofReal_ofNat]
  field_simp [hnf_ne, hkf_ne]
  ring

/-- Third-order operator $L_3(f)(n) = f'''(n) - 3 H_n f''(n) + 3(H_n^2 + H_n^{(2)}) f'(n)$
on $f_{n+1+j}(t) = \binom{t}{n+1+j}$ in the tail regime:
equals $3(-1)^j (H_j^2 - H_j^{(2)}) / ((j + 1)\binom{n + j + 1}{j + 1})$. -/
theorem L3_gammaChoose_nat_tail (n j : ℕ) :
    iteratedDeriv 3 (fun t : ℂ ↦ Complex.gammaChoose t (((n + 1 + j : ℕ) : ℂ))) (n : ℂ) -
        3 * (harmonic n : ℂ) *
          iteratedDeriv 2 (fun t : ℂ ↦ Complex.gammaChoose t (((n + 1 + j : ℕ) : ℂ))) (n : ℂ) +
        3 * ((harmonic n : ℂ) ^ 2 + genHarmonicC n 2) *
          deriv (fun t : ℂ ↦ Complex.gammaChoose t (((n + 1 + j : ℕ) : ℂ))) (n : ℂ) =
      3 * (-1 : ℂ) ^ j * ((harmonic j : ℂ) ^ 2 - genHarmonicC j 2) /
        ((((j + 1 : ℕ) : ℂ) * ((n + (j + 1)).choose (j + 1) : ℂ))) := by
  have hn_ne : ∀ m : ℕ, (n : ℂ) + 1 ≠ -(m : ℂ) := fun m hm ↦ by
    have := congrArg Complex.re hm
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.neg_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
  have hg_cd := contDiffAt_Gamma_add_one (n : ℂ) hn_ne 3
  have hh_cd : ContDiffAt ℂ 3 (fun t : ℂ ↦ invGamma (t - ((n + 1 + j : ℕ) : ℂ) + 1)) (n : ℂ) := by
    have heq : (fun t : ℂ ↦ invGamma (t - ((n + 1 + j : ℕ) : ℂ) + 1)) =
        fun t : ℂ ↦ invGamma (t + (1 - ((n + 1 + j : ℕ) : ℂ))) := funext fun t ↦ by ring_nf
    rw [heq]; exact contDiffAt_invGamma_add_const (n : ℂ) (1 - ((n + 1 + j : ℕ) : ℂ)) 3
  have hL2 :
      iteratedDeriv 2 (fun t : ℂ ↦ Complex.gammaChoose t (((n + 1 + j : ℕ) : ℂ))) (n : ℂ) =
      2 * (harmonic n : ℂ) *
        deriv (fun t : ℂ ↦ Complex.gammaChoose t (((n + 1 + j : ℕ) : ℂ))) (n : ℂ) +
        -2 * (-1 : ℂ) ^ j * (harmonic j : ℂ) /
          ((((j + 1 : ℕ) : ℂ) * ((n + (j + 1)).choose (j + 1) : ℂ))) := by
    linear_combination L2_gammaChoose_nat_tail n j
  rw [iteratedDeriv_gammaChoose_eq_mul_inv_factorial n (n + 1 + j) 3,
    iteratedDeriv_fun_mul hg_cd hh_cd]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.reduceSubDiff, iteratedDeriv_zero, iteratedDeriv_one,
    Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, choose_three_one, choose_three_two,
    iteratedDeriv_gamma_shift_nat, iteratedDeriv_invGamma_shift_nat,
    deriv_Gamma_of_nonpole hn_ne, iteratedDeriv_two_Gamma_of_nonpole hn_ne]
  have hsub : (n : ℂ) - ((n + 1 + j : ℕ) : ℂ) + 1 = -(j : ℂ) := by push_cast; ring
  have hGn : Complex.Gamma ((n : ℂ) + 1) = (n.factorial : ℂ) := Complex.Gamma_nat_eq_factorial n
  have hI0 : invGamma (-(j : ℂ)) = 0 := by
    rw [invGamma_def, Complex.Gamma_neg_nat_eq_zero j, inv_zero]
  have hI1 : deriv invGamma (-(j : ℂ)) = (-1 : ℂ) ^ j * (j.factorial : ℂ) := by
    have heq_inv : invGamma = fun w : ℂ ↦ (Complex.Gamma w)⁻¹ := funext invGamma_def
    rw [heq_inv, (Complex.hasDerivAt_inv_Gamma_neg_nat j).deriv]
  have hnf_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hjf_ne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hd_ne : (((j + 1 : ℕ) : ℂ) * ((n + (j + 1)).choose (j + 1) : ℂ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))
      (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
  rw [hsub, hGn, hI0, hI1, iteratedDeriv_two_invGamma_neg_nat j,
    iteratedDeriv_three_invGamma_neg_nat j,
    Complex.digamma_nat_add_one n, Complex.digamma_nat_add_one j,
    polygamma_one_nat_add_one n, hL2, deriv_gammaChoose_nat_tail n j,
    inv_factorial_add_one_add n j]
  field_simp [hnf_ne, hjf_ne, hd_ne]
  ring

/-! ### Derivatives of `betaKernel x s` and `betaShift x z` at `x = 0` -/

private theorem nonpole_one (m : ℕ) : (1 : ℂ) ≠ -(m : ℂ) := by
  intro hm
  have := congrArg Complex.re hm
  simp only [Complex.one_re, Complex.neg_re, Complex.natCast_re] at this
  linarith [Nat.cast_nonneg (α := ℝ) m]

private theorem nonpole_zero_add_one (m : ℕ) : (0 : ℂ) + 1 ≠ -(m : ℂ) := by
  simpa using nonpole_one m

private theorem polygamma_one_one_zeta : Complex.polygamma 1 1 = riemannZeta 2 := by
  have h := polygamma_one_nat_add_one 0
  simp only [Nat.cast_zero, zero_add, genHarmonicC_zero_left, sub_zero] at h
  exact h

private theorem polygamma_two_one : Complex.polygamma 2 1 = -2 * riemannZeta 3 := by
  have h := polygamma_two_nat_add_one 0
  simp only [Nat.cast_zero, zero_add, genHarmonicC_zero_left, zero_sub] at h
  linear_combination h

private theorem iteratedDeriv_gamma_add_one_zero (r : ℕ) :
    iteratedDeriv r (fun t : ℂ ↦ Complex.Gamma (t + 1)) 0 = iteratedDeriv r Complex.Gamma 1 := by
  simpa using congrFun (iteratedDeriv_comp_add_const r Complex.Gamma 1) 0

private theorem iteratedDeriv_invGamma_add_const_zero (w : ℂ) (r : ℕ) :
    iteratedDeriv r (fun t : ℂ ↦ invGamma (t + w)) 0 = iteratedDeriv r invGamma w := by
  simpa using congrFun (iteratedDeriv_comp_add_const r invGamma w) 0

private theorem iteratedDeriv_two_gamma_mul_invGamma_zero {w : ℂ} (hw : ∀ m : ℕ, w ≠ -(m : ℂ)) :
    iteratedDeriv 2 (fun t : ℂ ↦ Complex.Gamma (t + 1) * invGamma (t + w)) 0 =
      (((Real.eulerMascheroniConstant : ℂ) + Complex.digamma w) ^ 2 +
        riemannZeta 2 - Complex.polygamma 1 w) * invGamma w := by
  rw [iteratedDeriv_fun_mul (contDiffAt_Gamma_add_one 0 nonpole_zero_add_one 2)
    (contDiffAt_invGamma_add_const 0 w 2)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.reduceSubDiff, iteratedDeriv_zero, iteratedDeriv_one,
    Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, choose_two_one,
    iteratedDeriv_gamma_add_one_zero, iteratedDeriv_invGamma_add_const_zero,
    deriv_Gamma_of_nonpole nonpole_one, iteratedDeriv_two_Gamma_of_nonpole nonpole_one,
    deriv_invGamma_of_nonpole hw, iteratedDeriv_two_invGamma_of_nonpole hw,
    Complex.Gamma_one, Complex.digamma_one, polygamma_one_one_zeta]
  ring

private theorem iteratedDeriv_three_gamma_mul_invGamma_zero {w : ℂ} (hw : ∀ m : ℕ, w ≠ -(m : ℂ)) :
    iteratedDeriv 3 (fun t : ℂ ↦ Complex.Gamma (t + 1) * invGamma (t + w)) 0 =
      -(((Real.eulerMascheroniConstant : ℂ) + Complex.digamma w) ^ 3 +
          3 * ((Real.eulerMascheroniConstant : ℂ) + Complex.digamma w) *
            (riemannZeta 2 - Complex.polygamma 1 w) +
          (2 * riemannZeta 3 + Complex.polygamma 2 w)) * invGamma w := by
  rw [iteratedDeriv_fun_mul (contDiffAt_Gamma_add_one 0 nonpole_zero_add_one 3)
    (contDiffAt_invGamma_add_const 0 w 3)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.reduceSubDiff, iteratedDeriv_zero, iteratedDeriv_one,
    Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, choose_three_one, choose_three_two,
    iteratedDeriv_gamma_add_one_zero, iteratedDeriv_invGamma_add_const_zero,
    deriv_Gamma_of_nonpole nonpole_one, iteratedDeriv_two_Gamma_of_nonpole nonpole_one,
    iteratedDeriv_three_Gamma_of_nonpole nonpole_one,
    deriv_invGamma_of_nonpole hw, iteratedDeriv_two_invGamma_of_nonpole hw,
    iteratedDeriv_three_invGamma_of_nonpole hw,
    Complex.Gamma_one, Complex.digamma_one, polygamma_one_one_zeta, polygamma_two_one]
  ring

/-- Second $x$-derivative of `betaKernel x s` at `x = 0` for `s ∉ -ℕ`:
equals `quadZetaPsi s / s` (where `quadZetaPsi s = (γ + ψ(s + 1))^2 + ζ(2) - ψ'(s + 1)`). -/
theorem iteratedDeriv_two_betaKernel_zero {s : ℂ} (hs : ∀ k : ℕ, s ≠ -(k : ℂ)) :
    iteratedDeriv 2 (fun t : ℂ ↦ betaKernel t s) 0 = quadZetaPsi s / s := by
  have hs0 : s ≠ 0 := by simpa using hs 0
  have hs1 : ∀ m : ℕ, s + 1 ≠ -(m : ℂ) := fun m hm ↦
    hs (m + 1) (by push_cast; linear_combination hm)
  have heq : (fun t : ℂ ↦ betaKernel t s) =
      fun t : ℂ ↦ Complex.Gamma s * (Complex.Gamma (t + 1) * invGamma (t + (s + 1))) := by
    ext t; rw [betaKernel_def, invGamma_def]; ring_nf
  rw [heq, iteratedDeriv_const_mul_field, iteratedDeriv_two_gamma_mul_invGamma_zero hs1]
  have hGs : Complex.Gamma (s + 1) = s * Complex.Gamma s := Complex.Gamma_add_one s hs0
  have hGs1_ne : Complex.Gamma (s + 1) ≠ 0 := Complex.Gamma_ne_zero hs1
  rw [invGamma_def, quadZetaPsi_def]
  field_simp [hs0, hGs1_ne]
  rw [hGs]
  ring

/-- Third $x$-derivative of `betaKernel x s` at `x = 0` for `s ∉ -ℕ`:
equals `cubicZetaPsi s / s`. -/
theorem iteratedDeriv_three_betaKernel_zero {s : ℂ} (hs : ∀ k : ℕ, s ≠ -(k : ℂ)) :
    iteratedDeriv 3 (fun t : ℂ ↦ betaKernel t s) 0 = cubicZetaPsi s / s := by
  have hs0 : s ≠ 0 := by simpa using hs 0
  have hs1 : ∀ m : ℕ, s + 1 ≠ -(m : ℂ) := fun m hm ↦
    hs (m + 1) (by push_cast; linear_combination hm)
  have heq : (fun t : ℂ ↦ betaKernel t s) =
      fun t : ℂ ↦ Complex.Gamma s * (Complex.Gamma (t + 1) * invGamma (t + (s + 1))) := by
    ext t; rw [betaKernel_def, invGamma_def]; ring_nf
  rw [heq, iteratedDeriv_const_mul_field, iteratedDeriv_three_gamma_mul_invGamma_zero hs1]
  have hGs : Complex.Gamma (s + 1) = s * Complex.Gamma s := Complex.Gamma_add_one s hs0
  have hGs1_ne : Complex.Gamma (s + 1) ≠ 0 := Complex.Gamma_ne_zero hs1
  rw [invGamma_def, cubicZetaPsi_def]
  field_simp [hs0, hGs1_ne]
  rw [hGs]
  ring

/-- Second $x$-derivative of `betaShift x z` at `x = 0` for `z ∉ ℤ_{≤ 0}` (`\eqref{e:21}`):
equals `quadZetaPsi (z - 1)`. -/
theorem iteratedDeriv_two_betaShift_zero {z : ℂ} (hz : ∀ k : ℕ, z ≠ -(k : ℂ)) :
    iteratedDeriv 2 (fun t : ℂ ↦ betaShift t z) 0 = quadZetaPsi (z - 1) := by
  have heq : (fun t : ℂ ↦ betaShift t z) =
      fun t : ℂ ↦ Complex.Gamma z * (Complex.Gamma (t + 1) * invGamma (t + z)) := by
    ext t; rw [betaShift_def, invGamma_def]; ring_nf
  rw [heq, iteratedDeriv_const_mul_field, iteratedDeriv_two_gamma_mul_invGamma_zero hz]
  have hGz_ne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hz
  rw [invGamma_def, quadZetaPsi_def, sub_add_cancel]
  field_simp [hGz_ne]

/-- Third $x$-derivative of `betaShift x z` at `x = 0` for `z ∉ ℤ_{≤ 0}`:
equals `cubicZetaPsi (z - 1)`. -/
theorem iteratedDeriv_three_betaShift_zero {z : ℂ} (hz : ∀ k : ℕ, z ≠ -(k : ℂ)) :
    iteratedDeriv 3 (fun t : ℂ ↦ betaShift t z) 0 = cubicZetaPsi (z - 1) := by
  have heq : (fun t : ℂ ↦ betaShift t z) =
      fun t : ℂ ↦ Complex.Gamma z * (Complex.Gamma (t + 1) * invGamma (t + z)) := by
    ext t; rw [betaShift_def, invGamma_def]; ring_nf
  rw [heq, iteratedDeriv_const_mul_field, iteratedDeriv_three_gamma_mul_invGamma_zero hz]
  have hGz_ne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hz
  rw [invGamma_def, cubicZetaPsi_def, sub_add_cancel]
  field_simp [hGz_ne]
  ring

end

end Papers.arxiv_2301_06317
