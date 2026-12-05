module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jinbing Chen and Dmitry E. Pelinovsky, "Rogue waves arising on the standing periodic waves in the
   Ablowitz-Ladik equation", arXiv:2303.17052 (v1), https://arxiv.org/abs/2303.17052v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2303_17052.LaxPair
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Elementary
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Addition
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Degeneration

/-!
# Standing Periodic, Constant-Amplitude, and Solitary Waves in the Ablowitz--Ladik Equation

Formalizes Section 2.2 of Jinbing Chen and Dmitry E. Pelinovsky,
*"Rogue waves arising on the standing periodic waves in the Ablowitz-Ladik equation"*
(`arXiv:2303.17052v1`, `ALwaves.tex`):

* Helper identities, quarter-period shifts, positivity/range bounds, and modulus/argument limits
  for the real Jacobi elliptic functions `TauCeti.Real.jacobiSn`, `TauCeti.Real.jacobiCn`,
  `TauCeti.Real.jacobiDn`, and complete elliptic integral `TauCeti.Real.legendreK`.
* The **dnoidal** standing periodic wave family (`dnoidalProfile`, `dnoidalFreq`) for
  $k \in (0, 1)$, $\alpha \in (0, K(k))$, together with its standing-wave verification
  (`isStandingWaveProfile_dnoidal`) and conserved quantities $F_0 = 0$ and
  $F_1 = (1 - k^2) \mathrm{sn}^4(\alpha; k) / \mathrm{cn}^4(\alpha; k)$ (`conservedF1_dnoidal`).
* The **constant-amplitude** standing wave (`constantProfile`, `constantFreq`) for
  $\alpha \in (0, \pi / 2)$ as the $k \to 0^+$ degeneration of the dnoidal family.
* The **solitary** standing wave (`solitaryProfile`, `solitaryFreq`) for $\alpha > 0$ as the
  $k \to 1^-$ degeneration of both the dnoidal and cnoidal families.
* The **cnoidal** standing periodic wave family (`cnoidalProfile`, `cnoidalFreq`) for
  $k \in (0, 1)$, $\alpha \in (0, 2K(k))$, together with its standing-wave verification
  (`isStandingWaveProfile_cnoidal`) and conserved quantities $F_0 = 0$,
  $F_1 = -k^2 (1 - k^2) \frac{\mathrm{sn}^4(\alpha; k)}{\mathrm{dn}^4(\alpha; k)}$
  (`conservedF1_cnoidal`).
* The small-amplitude continuum limit $\alpha \to 0^+$ recovering the dnoidal and cnoidal
  standing waves of the continuous focusing NLS equation.

## Main declarations

* `Papers.arxiv_2303_17052.jacobiSn_add_legendreK`,
  `Papers.arxiv_2303_17052.jacobiCn_add_legendreK`,
  `Papers.arxiv_2303_17052.jacobiDn_add_legendreK`: quarter-period shift identities.
* `Papers.arxiv_2303_17052.dnoidalProfile`, `Papers.arxiv_2303_17052.dnoidalFreq`,
  `Papers.arxiv_2303_17052.isStandingWaveProfile_dnoidal`,
  `Papers.arxiv_2303_17052.conservedF1_dnoidal`.
* `Papers.arxiv_2303_17052.constantProfile`, `Papers.arxiv_2303_17052.constantFreq`,
  `Papers.arxiv_2303_17052.isStandingWaveProfile_constant`,
  `Papers.arxiv_2303_17052.tendsto_dnoidalProfile_nhdsGT_zero`.
* `Papers.arxiv_2303_17052.solitaryProfile`, `Papers.arxiv_2303_17052.solitaryFreq`,
  `Papers.arxiv_2303_17052.isStandingWaveProfile_solitary`,
  `Papers.arxiv_2303_17052.tendsto_dnoidalProfile_nhdsLT_one`,
  `Papers.arxiv_2303_17052.tendsto_cnoidalProfile_nhdsLT_one`.
* `Papers.arxiv_2303_17052.cnoidalProfile`, `Papers.arxiv_2303_17052.cnoidalFreq`,
  `Papers.arxiv_2303_17052.isStandingWaveProfile_cnoidal`,
  `Papers.arxiv_2303_17052.conservedF1_cnoidal`.

## Source correspondence

* `ALwaves.tex` Section 2 (`\label{sec:2}`, `\eqref{2.3}`--`\eqref{2.6}`, `\eqref{3-1-0}`,
  `\eqref{3-2-2-0}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_17052

open Real Complex Filter Topology TauCeti.Real

/-! ### Jacobi elliptic function helper identities and bounds -/

theorem jacobiSn_sub {k : ℝ} (hk : k ^ 2 < 1) (u v : ℝ) :
    jacobiSn k (u - v) =
      (jacobiSn k u * jacobiCn k v * jacobiDn k v -
        jacobiSn k v * jacobiCn k u * jacobiDn k u) /
        (1 - k ^ 2 * jacobiSn k u ^ 2 * jacobiSn k v ^ 2) := by
  rw [sub_eq_add_neg, jacobiSn_add hk, jacobiSn_neg, jacobiCn_neg, jacobiDn_neg]
  ring

theorem jacobiCn_sub {k : ℝ} (hk : k ^ 2 < 1) (u v : ℝ) :
    jacobiCn k (u - v) =
      (jacobiCn k u * jacobiCn k v +
        jacobiSn k u * jacobiDn k u * jacobiSn k v * jacobiDn k v) /
        (1 - k ^ 2 * jacobiSn k u ^ 2 * jacobiSn k v ^ 2) := by
  rw [sub_eq_add_neg, jacobiCn_add hk, jacobiSn_neg, jacobiCn_neg, jacobiDn_neg]
  ring

theorem jacobiDn_sub {k : ℝ} (hk : k ^ 2 < 1) (u v : ℝ) :
    jacobiDn k (u - v) =
      (jacobiDn k u * jacobiDn k v +
        k ^ 2 * jacobiSn k u * jacobiCn k u * jacobiSn k v * jacobiCn k v) /
        (1 - k ^ 2 * jacobiSn k u ^ 2 * jacobiSn k v ^ 2) := by
  rw [sub_eq_add_neg, jacobiDn_add hk, jacobiSn_neg, jacobiCn_neg, jacobiDn_neg]
  ring

theorem jacobiDn_add_add_jacobiDn_sub {k : ℝ} (hk : k ^ 2 < 1) (u v : ℝ) :
    jacobiDn k (u + v) + jacobiDn k (u - v) =
      2 * jacobiDn k u * jacobiDn k v /
        (1 - k ^ 2 * jacobiSn k u ^ 2 * jacobiSn k v ^ 2) := by
  rw [jacobiDn_add hk, jacobiDn_sub hk]
  ring

theorem jacobiCn_add_add_jacobiCn_sub {k : ℝ} (hk : k ^ 2 < 1) (u v : ℝ) :
    jacobiCn k (u + v) + jacobiCn k (u - v) =
      2 * jacobiCn k u * jacobiCn k v /
        (1 - k ^ 2 * jacobiSn k u ^ 2 * jacobiSn k v ^ 2) := by
  rw [jacobiCn_add hk, jacobiCn_sub hk]
  ring

/-- Quarter-period shift $\mathrm{sn}(u + K(k); k) = \mathrm{cn}(u; k) / \mathrm{dn}(u; k)$. -/
theorem jacobiSn_add_legendreK {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiSn k (u + legendreK k) = jacobiCn k u / jacobiDn k u := by
  rw [jacobiSn_add hk, jacobiSn_legendreK hk, jacobiCn_legendreK hk, jacobiDn_legendreK hk]
  have hdn : 1 - k ^ 2 * jacobiSn k u ^ 2 * 1 ^ 2 = jacobiDn k u ^ 2 := by
    rw [one_pow, mul_one, ← jacobiDn_sq hk.le]
  rw [hdn]
  have hpos : jacobiDn k u ≠ 0 := (jacobiDn_pos hk u).ne'
  field_simp [hpos]
  ring

/-- Quarter-period shift
$\mathrm{cn}(u + K(k); k) = -\sqrt{1 - k^2}\,\mathrm{sn}(u; k) / \mathrm{dn}(u; k)$. -/
theorem jacobiCn_add_legendreK {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiCn k (u + legendreK k) =
      -Real.sqrt (1 - k ^ 2) * jacobiSn k u / jacobiDn k u := by
  rw [jacobiCn_add hk, jacobiSn_legendreK hk, jacobiCn_legendreK hk, jacobiDn_legendreK hk]
  have hdn : 1 - k ^ 2 * jacobiSn k u ^ 2 * 1 ^ 2 = jacobiDn k u ^ 2 := by
    rw [one_pow, mul_one, ← jacobiDn_sq hk.le]
  rw [hdn]
  have hpos : jacobiDn k u ≠ 0 := (jacobiDn_pos hk u).ne'
  field_simp [hpos]
  ring

/-- Quarter-period shift $\mathrm{dn}(u + K(k); k) = \sqrt{1 - k^2} / \mathrm{dn}(u; k)$. -/
theorem jacobiDn_add_legendreK {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiDn k (u + legendreK k) = Real.sqrt (1 - k ^ 2) / jacobiDn k u := by
  rw [jacobiDn_add hk, jacobiSn_legendreK hk, jacobiCn_legendreK hk, jacobiDn_legendreK hk]
  have hdn : 1 - k ^ 2 * jacobiSn k u ^ 2 * 1 ^ 2 = jacobiDn k u ^ 2 := by
    rw [one_pow, mul_one, ← jacobiDn_sq hk.le]
  rw [hdn]
  have hpos : jacobiDn k u ≠ 0 := (jacobiDn_pos hk u).ne'
  field_simp [hpos]
  ring

/-- Bounds on $\mathrm{sn}(\alpha; k)$, $\mathrm{cn}(\alpha; k)$, and $\mathrm{dn}(\alpha; k)$ for
$k \in (0, 1)$ and $\alpha \in (0, K(k))$. -/
theorem jacobiElliptic_bounds_Ioo_legendreK {k α : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hα0 : 0 < α) (hαK : α < legendreK k) :
    0 < jacobiSn k α ∧ jacobiSn k α < 1 ∧
    0 < jacobiCn k α ∧ jacobiCn k α < 1 ∧
    Real.sqrt (1 - k ^ 2) < jacobiDn k α ∧ jacobiDn k α < 1 := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have ham0 : 0 < jacobiAm k α := by
    simpa only [jacobiAm_zero] using strictMono_jacobiAm k hα0
  have hamK : jacobiAm k α < π / 2 := by
    simpa only [jacobiAm_legendreK hk2] using strictMono_jacobiAm k hαK
  have hsn0 : 0 < jacobiSn k α := by
    rw [jacobiSn_def]
    exact Real.sin_pos_of_pos_of_lt_pi ham0 (by linarith [Real.pi_pos])
  have hsn1 : jacobiSn k α < 1 := by
    rw [jacobiSn_def, ← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl hamK
  have hcn0 : 0 < jacobiCn k α := by
    rw [jacobiCn_def]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hamK⟩
  have hcn1 : jacobiCn k α < 1 := by
    have hsq : jacobiCn k α ^ 2 = 1 - jacobiSn k α ^ 2 := by
      linarith [jacobiSn_sq_add_jacobiCn_sq k α]
    nlinarith
  have hdn_low : Real.sqrt (1 - k ^ 2) < jacobiDn k α := by
    rw [jacobiDn_def]
    refine Real.sqrt_lt_sqrt (by nlinarith) ?_
    have hk_pos : 0 < k ^ 2 := sq_pos_of_pos hk0
    have hsn_sq : jacobiSn k α ^ 2 < 1 := by nlinarith
    nlinarith
  have hdn_high : jacobiDn k α < 1 := by
    rw [jacobiDn_def]
    refine (Real.sqrt_lt_sqrt (one_sub_sq_mul_jacobiSn_sq_nonneg hk2.le α) ?_).trans_eq
      Real.sqrt_one
    have hk_pos : 0 < k ^ 2 := sq_pos_of_pos hk0
    have hsn_sq : 0 < jacobiSn k α ^ 2 := sq_pos_of_pos hsn0
    nlinarith
  exact ⟨hsn0, hsn1, hcn0, hcn1, hdn_low, hdn_high⟩

/-- Positivity of $\mathrm{sn}(\alpha; k)$ and $\mathrm{dn}(\alpha; k)$ for $k \in (0, 1)$ and
$\alpha \in (0, 2K(k))$. -/
theorem jacobiElliptic_pos_Ioo_two_mul_legendreK {k α : ℝ} (hk1 : k < 1) (hk0 : 0 ≤ k)
    (hα0 : 0 < α) (hα2K : α < 2 * legendreK k) :
    0 < jacobiSn k α ∧ 0 < jacobiDn k α := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have ham0 : 0 < jacobiAm k α := by
    simpa only [jacobiAm_zero] using strictMono_jacobiAm k hα0
  have ham2K : jacobiAm k α < π := by
    have h2 : jacobiAm k (2 * legendreK k) = π := by
      simpa using jacobiAm_add_two_mul_legendreK hk2 0
    simpa only [h2] using strictMono_jacobiAm k hα2K
  refine ⟨?_, jacobiDn_pos hk2 α⟩
  rw [jacobiSn_def]
  exact Real.sin_pos_of_pos_of_lt_pi ham0 ham2K

/-- As $k \to 0$, $\mathrm{am}(u; k) \to u$. -/
theorem tendsto_jacobiAm_nhds_zero (u : ℝ) :
    Tendsto (fun k ↦ jacobiAm k u) (𝓝 0) (𝓝 u) := by
  have hopen : IsOpen {k : ℝ | k ^ 2 < 1} :=
    isOpen_lt (continuous_pow 2) continuous_const
  have hmem : {k : ℝ | k ^ 2 < 1} ∈ 𝓝 (0 : ℝ) := hopen.mem_nhds (by norm_num)
  have hF : Tendsto (fun k ↦ legendreF u k) (𝓝 0) (𝓝 u) := by
    have hcont : ContinuousAt (legendreF u) 0 :=
      (continuousOn_legendreF_modulus u).continuousAt hmem
    simpa only [legendreF_zero_modulus] using hcont.tendsto
  have herr : Tendsto (fun k ↦ dist u (legendreF u k)) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := u)).dist hF
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' ?_ ?_ herr)
  · exact Eventually.of_forall fun _ ↦ dist_nonneg
  · filter_upwards [hmem] with k hk
    simpa only [NNReal.coe_one, one_mul, jacobiAm_legendreF hk] using
      (lipschitzWith_jacobiAm k).dist_le_mul u (legendreF u k)

theorem tendsto_jacobiSn_nhds_zero (u : ℝ) :
    Tendsto (fun k ↦ jacobiSn k u) (𝓝 0) (𝓝 (Real.sin u)) := by
  simp_rw [jacobiSn_def]
  exact Real.continuous_sin.continuousAt.tendsto.comp (tendsto_jacobiAm_nhds_zero u)

theorem tendsto_jacobiCn_nhds_zero (u : ℝ) :
    Tendsto (fun k ↦ jacobiCn k u) (𝓝 0) (𝓝 (Real.cos u)) := by
  simp_rw [jacobiCn_def]
  exact Real.continuous_cos.continuousAt.tendsto.comp (tendsto_jacobiAm_nhds_zero u)

theorem tendsto_jacobiDn_nhds_zero (u : ℝ) :
    Tendsto (fun k ↦ jacobiDn k u) (𝓝 0) (𝓝 1) := by
  have hk : Tendsto (fun k : ℝ ↦ k) (𝓝 0) (𝓝 (0 : ℝ)) := tendsto_id
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    ((hk.pow 2).mul ((tendsto_jacobiSn_nhds_zero u).pow 2))).sqrt
  simpa only [← jacobiDn_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    sub_zero, Real.sqrt_one] using hlim

/-! ### Standing wave families -/

/-- Dnoidal standing wave spatial profile
$U_n = \frac{\mathrm{sn}(\alpha; k)}{\mathrm{cn}(\alpha; k)} \mathrm{dn}(\alpha n; k)$. -/
noncomputable def dnoidalProfile (α k : ℝ) (n : ℤ) : ℝ :=
  (jacobiSn k α / jacobiCn k α) * jacobiDn k (α * n)

/-- Dnoidal standing wave frequency
$\omega = \frac{\mathrm{dn}(\alpha; k)}{\mathrm{cn}^2(\alpha; k)}$. -/
noncomputable def dnoidalFreq (α k : ℝ) : ℝ :=
  jacobiDn k α / jacobiCn k α ^ 2

theorem dnoidalProfile_def (α k : ℝ) (n : ℤ) :
    dnoidalProfile α k n = (jacobiSn k α / jacobiCn k α) * jacobiDn k (α * n) :=
  rfl

theorem dnoidalFreq_def (α k : ℝ) :
    dnoidalFreq α k = jacobiDn k α / jacobiCn k α ^ 2 :=
  rfl

/-- Positivity of the dnoidal profile for $k \in (0, 1)$ and $\alpha \in (0, K(k))$. -/
theorem dnoidalProfile_pos {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hα0 : 0 < α) (hαK : α < legendreK k) (n : ℤ) :
    0 < dnoidalProfile α k n := by
  obtain ⟨hsn0, _, hcn0, _, _, _⟩ := jacobiElliptic_bounds_Ioo_legendreK hk0 hk1 hα0 hαK
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hdn : 0 < jacobiDn k (α * n) := jacobiDn_pos hk2 (α * n)
  rw [dnoidalProfile_def]
  positivity

/-- The dnoidal wave solves the second-order standing-wave difference equation. -/
theorem isStandingWaveProfile_dnoidal {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hα0 : 0 < α) (hαK : α < legendreK k) :
    IsStandingWaveProfile (fun n ↦ (dnoidalProfile α k n : ℂ)) (dnoidalFreq α k) := by
  obtain ⟨_, _, hcn0, _, _, _⟩ := jacobiElliptic_bounds_Ioo_legendreK hk0 hk1 hα0 hαK
  have hk2 : k ^ 2 < 1 := by nlinarith
  intro n
  dsimp only
  simp only [normSq_ofReal]
  norm_cast
  simp only [← sq, dnoidalProfile_def, dnoidalFreq_def]
  have hshift1 : α * ((n + 1 : ℤ) : ℝ) = α * n + α := by push_cast; ring
  have hshift2 : α * ((n - 1 : ℤ) : ℝ) = α * n - α := by push_cast; ring
  rw [hshift1, hshift2]
  have hsum := jacobiDn_add_add_jacobiDn_sub hk2 (α * n) α
  have hdn_sq : jacobiDn k (α * n) ^ 2 = 1 - k ^ 2 * jacobiSn k (α * n) ^ 2 :=
    jacobiDn_sq hk2.le (α * n)
  have hsc : jacobiSn k α ^ 2 + jacobiCn k α ^ 2 = 1 := jacobiSn_sq_add_jacobiCn_sq k α
  have hden : 1 - k ^ 2 * jacobiSn k (α * n) ^ 2 * jacobiSn k α ^ 2 ≠ 0 :=
    (one_sub_sq_mul_jacobiSn_sq_mul_jacobiSn_sq_pos hk2 (α * n) α).ne'
  have hcn_ne : jacobiCn k α ≠ 0 := hcn0.ne'
  calc (1 + (jacobiSn k α / jacobiCn k α * jacobiDn k (α * n)) ^ 2) *
        (jacobiSn k α / jacobiCn k α * jacobiDn k (α * n + α) +
         jacobiSn k α / jacobiCn k α * jacobiDn k (α * n - α))
      = (1 + (jacobiSn k α / jacobiCn k α * jacobiDn k (α * n)) ^ 2) *
        ((jacobiSn k α / jacobiCn k α) *
          (jacobiDn k (α * n + α) + jacobiDn k (α * n - α))) := by ring
    _ = ((jacobiCn k α ^ 2 + jacobiSn k α ^ 2 * jacobiDn k (α * n) ^ 2) / jacobiCn k α ^ 2) *
        ((jacobiSn k α / jacobiCn k α) *
          (2 * jacobiDn k (α * n) * jacobiDn k α /
            (1 - k ^ 2 * jacobiSn k (α * n) ^ 2 * jacobiSn k α ^ 2))) := by
          rw [hsum]
          field_simp [hcn_ne]
    _ = ((1 - k ^ 2 * jacobiSn k (α * n) ^ 2 * jacobiSn k α ^ 2) / jacobiCn k α ^ 2) *
        ((jacobiSn k α / jacobiCn k α) *
          (2 * jacobiDn k (α * n) * jacobiDn k α /
            (1 - k ^ 2 * jacobiSn k (α * n) ^ 2 * jacobiSn k α ^ 2))) := by
          rw [hdn_sq]
          have hid : jacobiCn k α ^ 2 + jacobiSn k α ^ 2 * (1 - k ^ 2 * jacobiSn k (α * n) ^ 2) =
              1 - k ^ 2 * jacobiSn k (α * n) ^ 2 * jacobiSn k α ^ 2 := by
            linear_combination hsc
          rw [hid]
    _ = 2 * (jacobiDn k α / jacobiCn k α ^ 2) *
        (jacobiSn k α / jacobiCn k α * jacobiDn k (α * n)) := by
          field_simp [hcn_ne, hden]

/-- Conserved quantities $F_0 = 0$ and
$F_1 = (1 - k^2) \frac{\mathrm{sn}^4(\alpha; k)}{\mathrm{cn}^4(\alpha; k)}$ for the dnoidal wave. -/
theorem conservedF0_dnoidal (α k : ℝ) (n : ℤ) :
    conservedF0 (fun m ↦ (dnoidalProfile α k m : ℂ)) n = 0 := by
  rw [conservedF0_def]
  simp only [← ofReal_mul, conj_ofReal, sub_self, mul_zero, zero_re]

theorem conservedF1_dnoidal {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hα0 : 0 < α) (hαK : α < legendreK k) (n : ℤ) :
    conservedF1 (fun m ↦ (dnoidalProfile α k m : ℂ)) (dnoidalFreq α k) n =
      (1 - k ^ 2) * (jacobiSn k α / jacobiCn k α) ^ 4 := by
  have hprof := isStandingWaveProfile_dnoidal hk0 hk1 hα0 hαK
  rw [conservedF1_eq hprof n 1, conservedF1_def]
  obtain ⟨_, _, hcn0, _, _, _⟩ := jacobiElliptic_bounds_Ioo_legendreK hk0 hk1 hα0 hαK
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hcn_ne : jacobiCn k α ≠ 0 := hcn0.ne'
  simp only [dnoidalProfile_def, dnoidalFreq_def, Int.cast_one, mul_one,
    sub_self, Int.cast_zero, mul_zero, jacobiDn_zero, ← ofReal_mul, conj_ofReal,
    ← ofReal_add, ofReal_re, normSq_ofReal]
  have hsc : jacobiSn k α ^ 2 + jacobiCn k α ^ 2 = 1 := jacobiSn_sq_add_jacobiCn_sq k α
  have hcn2 : jacobiCn k α ^ 2 = 1 - jacobiSn k α ^ 2 := by linarith
  have hdn : jacobiDn k α ^ 2 = 1 - k ^ 2 * jacobiSn k α ^ 2 := jacobiDn_sq hk2.le α
  field_simp [hcn_ne]
  rw [hdn, hcn2]
  ring

/-- Constant-amplitude standing wave profile $U_n = \tan \alpha$. -/
noncomputable def constantProfile (α : ℝ) (_ : ℤ) : ℝ := Real.tan α

/-- Constant-amplitude standing wave frequency $\omega = \sec^2 \alpha$. -/
noncomputable def constantFreq (α : ℝ) : ℝ := (Real.cos α)⁻¹ ^ 2

theorem constantProfile_def (α : ℝ) (n : ℤ) : constantProfile α n = Real.tan α := rfl

theorem constantFreq_def (α : ℝ) : constantFreq α = (Real.cos α)⁻¹ ^ 2 := rfl

/-- The constant-amplitude wave solves the standing-wave difference equation. -/
theorem isStandingWaveProfile_constant {α : ℝ} (hα0 : 0 < α) (hαpi : α < π / 2) :
    IsStandingWaveProfile (fun n ↦ (constantProfile α n : ℂ)) (constantFreq α) := by
  have hcos : Real.cos α ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, hαpi⟩).ne'
  intro n
  dsimp only
  simp only [normSq_ofReal]
  norm_cast
  simp only [← sq, constantProfile_def, constantFreq_def, Real.tan_eq_sin_div_cos, inv_pow]
  have hsin2 : Real.sin α ^ 2 = 1 - Real.cos α ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq α]
  field_simp [hcos]
  rw [hsin2]
  ring

theorem conservedF0_constant (α : ℝ) (n : ℤ) :
    conservedF0 (fun m ↦ (constantProfile α m : ℂ)) n = 0 := by
  rw [conservedF0_def]
  simp only [← ofReal_mul, conj_ofReal, sub_self, mul_zero, zero_re]

theorem conservedF1_constant {α : ℝ} (hα0 : 0 < α) (hαpi : α < π / 2) (n : ℤ) :
    conservedF1 (fun m ↦ (constantProfile α m : ℂ)) (constantFreq α) n =
      Real.tan α ^ 4 := by
  have hcos : Real.cos α ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, hαpi⟩).ne'
  rw [conservedF1_def]
  simp only [constantProfile_def, constantFreq_def, ← ofReal_mul, conj_ofReal,
    ← ofReal_add, ofReal_re, normSq_ofReal, Real.tan_eq_sin_div_cos]
  have hcos2 : Real.cos α ^ 2 = 1 - Real.sin α ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq α]
  field_simp [hcos]
  rw [hcos2]
  ring

/-- Degeneration $k \to 0^+$ of the dnoidal wave to the constant-amplitude wave. -/
theorem tendsto_dnoidalProfile_nhdsGT_zero {α : ℝ} (hα0 : 0 < α) (hαpi : α < π / 2) (n : ℤ) :
    Tendsto (fun k ↦ dnoidalProfile α k n) (𝓝[>] 0) (𝓝 (constantProfile α n)) := by
  have hcos : Real.cos α ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, hαpi⟩).ne'
  have h1 : Tendsto (fun k ↦ jacobiSn k α) (𝓝[>] 0) (𝓝 (Real.sin α)) :=
    (tendsto_jacobiSn_nhds_zero α).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun k ↦ jacobiCn k α) (𝓝[>] 0) (𝓝 (Real.cos α)) :=
    (tendsto_jacobiCn_nhds_zero α).mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun k ↦ jacobiDn k (α * n)) (𝓝[>] 0) (𝓝 1) :=
    (tendsto_jacobiDn_nhds_zero (α * n)).mono_left nhdsWithin_le_nhds
  have hlim := (h1.div h2 hcos).mul h3
  have heq : Real.sin α / Real.cos α * 1 = constantProfile α n := by
    rw [constantProfile_def, Real.tan_eq_sin_div_cos, mul_one]
  rw [heq] at hlim
  exact hlim.congr fun _ ↦ rfl

theorem tendsto_dnoidalFreq_nhdsGT_zero {α : ℝ} (hα0 : 0 < α) (hαpi : α < π / 2) :
    Tendsto (fun k ↦ dnoidalFreq α k) (𝓝[>] 0) (𝓝 (constantFreq α)) := by
  have hcos : Real.cos α ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, hαpi⟩).ne'
  have h1 : Tendsto (fun k ↦ jacobiDn k α) (𝓝[>] 0) (𝓝 1) :=
    (tendsto_jacobiDn_nhds_zero α).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun k ↦ jacobiCn k α ^ 2) (𝓝[>] 0) (𝓝 (Real.cos α ^ 2)) :=
    ((tendsto_jacobiCn_nhds_zero α).mono_left nhdsWithin_le_nhds).pow 2
  have hlim := h1.div h2 (pow_ne_zero 2 hcos)
  have heq : (1 : ℝ) / Real.cos α ^ 2 = constantFreq α := by
    rw [constantFreq_def, one_div, inv_pow]
  rw [heq] at hlim
  exact hlim.congr fun _ ↦ rfl

/-- Solitary standing wave profile $U_n = \sinh(\alpha) \mathrm{sech}(\alpha n)$. -/
noncomputable def solitaryProfile (α : ℝ) (n : ℤ) : ℝ :=
  Real.sinh α / Real.cosh (α * n)

/-- Solitary standing wave frequency $\omega = \cosh \alpha$. -/
noncomputable def solitaryFreq (α : ℝ) : ℝ := Real.cosh α

theorem solitaryProfile_def (α : ℝ) (n : ℤ) :
    solitaryProfile α n = Real.sinh α / Real.cosh (α * n) :=
  rfl

theorem solitaryFreq_def (α : ℝ) : solitaryFreq α = Real.cosh α := rfl

/-- The solitary wave solves the standing-wave difference equation. -/
theorem isStandingWaveProfile_solitary (α : ℝ) :
    IsStandingWaveProfile (fun n ↦ (solitaryProfile α n : ℂ)) (solitaryFreq α) := by
  intro n
  dsimp only
  simp only [normSq_ofReal]
  norm_cast
  simp only [← sq, solitaryProfile_def, solitaryFreq_def]
  have hshift1 : α * ((n + 1 : ℤ) : ℝ) = α * n + α := by push_cast; ring
  have hshift2 : α * ((n - 1 : ℤ) : ℝ) = α * n - α := by push_cast; ring
  rw [hshift1, hshift2, Real.cosh_add, Real.cosh_sub]
  have hc1 : Real.cosh (α * n) ≠ 0 := (Real.cosh_pos (α * n)).ne'
  have hc2 : Real.cosh (α * n) * Real.cosh α + Real.sinh α * Real.sinh (α * n) ≠ 0 := by
    rw [mul_comm (Real.sinh α), ← Real.cosh_add]
    exact (Real.cosh_pos _).ne'
  have hc3 : Real.cosh (α * n) * Real.cosh α - Real.sinh α * Real.sinh (α * n) ≠ 0 := by
    rw [mul_comm (Real.sinh α), ← Real.cosh_sub]
    exact (Real.cosh_pos _).ne'
  have h1 : Real.cosh α ^ 2 = 1 + Real.sinh α ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq α]
  have h2 : Real.sinh (α * n) ^ 2 = Real.cosh (α * n) ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (α * n)]
  field_simp [hc1, hc2, hc3]
  ring_nf
  rw [show Real.cosh α ^ 3 = Real.cosh α * Real.cosh α ^ 2 by ring, h1, h2]
  ring

theorem conservedF0_solitary (α : ℝ) (n : ℤ) :
    conservedF0 (fun m ↦ (solitaryProfile α m : ℂ)) n = 0 := by
  rw [conservedF0_def]
  simp only [← ofReal_mul, conj_ofReal, sub_self, mul_zero, zero_re]

theorem conservedF1_solitary (α : ℝ) (n : ℤ) :
    conservedF1 (fun m ↦ (solitaryProfile α m : ℂ)) (solitaryFreq α) n = 0 := by
  have hprof := isStandingWaveProfile_solitary α
  rw [conservedF1_eq hprof n 1, conservedF1_def]
  simp only [solitaryProfile_def, solitaryFreq_def, Int.cast_one, mul_one,
    sub_self, Int.cast_zero, mul_zero, Real.cosh_zero, div_one, ← ofReal_mul, conj_ofReal,
    ← ofReal_add, ofReal_re, normSq_ofReal]
  have hc : Real.cosh α ≠ 0 := (Real.cosh_pos α).ne'
  have hcosh2 : Real.cosh α ^ 2 = 1 + Real.sinh α ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq α]
  field_simp [hc]
  rw [hcosh2]
  ring

/-- Degeneration $k \to 1^-$ of the dnoidal wave to the solitary wave. -/
theorem tendsto_dnoidalProfile_nhdsLT_one (α : ℝ) (n : ℤ) :
    Tendsto (fun k ↦ dnoidalProfile α k n) (𝓝[<] 1) (𝓝 (solitaryProfile α n)) := by
  have h1 : Tendsto (fun k ↦ jacobiSn k α) (𝓝[<] 1) (𝓝 (Real.tanh α)) :=
    tendsto_jacobiSn_nhdsLT_one α
  have h2 : Tendsto (fun k ↦ jacobiCn k α) (𝓝[<] 1) (𝓝 (1 / Real.cosh α)) :=
    tendsto_jacobiCn_nhdsLT_one α
  have h3 : Tendsto (fun k ↦ jacobiDn k (α * n)) (𝓝[<] 1) (𝓝 (1 / Real.cosh (α * n))) :=
    tendsto_jacobiDn_nhdsLT_one (α * n)
  have hne : (1 : ℝ) / Real.cosh α ≠ 0 := one_div_ne_zero (Real.cosh_pos α).ne'
  have hlim := (h1.div h2 hne).mul h3
  have heq : Real.tanh α / (1 / Real.cosh α) * (1 / Real.cosh (α * n)) =
      solitaryProfile α n := by
    rw [solitaryProfile_def, Real.tanh_eq_sinh_div_cosh]
    have hc1 : Real.cosh α ≠ 0 := (Real.cosh_pos α).ne'
    have hc2 : Real.cosh (α * n) ≠ 0 := (Real.cosh_pos (α * n)).ne'
    field_simp [hc1, hc2]
  rw [heq] at hlim
  exact hlim.congr fun _ ↦ rfl

theorem tendsto_dnoidalFreq_nhdsLT_one (α : ℝ) :
    Tendsto (fun k ↦ dnoidalFreq α k) (𝓝[<] 1) (𝓝 (solitaryFreq α)) := by
  have h1 : Tendsto (fun k ↦ jacobiDn k α) (𝓝[<] 1) (𝓝 (1 / Real.cosh α)) :=
    tendsto_jacobiDn_nhdsLT_one α
  have h2 : Tendsto (fun k ↦ jacobiCn k α ^ 2) (𝓝[<] 1) (𝓝 ((1 / Real.cosh α) ^ 2)) :=
    (tendsto_jacobiCn_nhdsLT_one α).pow 2
  have hne : (1 / Real.cosh α) ^ 2 ≠ 0 := pow_ne_zero 2 (one_div_ne_zero (Real.cosh_pos α).ne')
  have hlim := h1.div h2 hne
  have heq : 1 / Real.cosh α / (1 / Real.cosh α) ^ 2 = solitaryFreq α := by
    rw [solitaryFreq_def]
    have hc : Real.cosh α ≠ 0 := (Real.cosh_pos α).ne'
    field_simp [hc]
  rw [heq] at hlim
  exact hlim.congr fun _ ↦ rfl

/-- Cnoidal standing wave spatial profile
$U_n = \frac{k\,\mathrm{sn}(\alpha; k)}{\mathrm{dn}(\alpha; k)} \mathrm{cn}(\alpha n; k)$. -/
noncomputable def cnoidalProfile (α k : ℝ) (n : ℤ) : ℝ :=
  (k * jacobiSn k α / jacobiDn k α) * jacobiCn k (α * n)

/-- Cnoidal standing wave frequency
$\omega = \frac{\mathrm{cn}(\alpha; k)}{\mathrm{dn}^2(\alpha; k)}$. -/
noncomputable def cnoidalFreq (α k : ℝ) : ℝ :=
  jacobiCn k α / jacobiDn k α ^ 2

theorem cnoidalProfile_def (α k : ℝ) (n : ℤ) :
    cnoidalProfile α k n = (k * jacobiSn k α / jacobiDn k α) * jacobiCn k (α * n) :=
  rfl

theorem cnoidalFreq_def (α k : ℝ) :
    cnoidalFreq α k = jacobiCn k α / jacobiDn k α ^ 2 :=
  rfl

/-- The cnoidal wave solves the second-order standing-wave difference equation. -/
theorem isStandingWaveProfile_cnoidal {α k : ℝ} (hk1 : k < 1) (hk0 : 0 ≤ k)
    (hα0 : 0 < α) (hα2K : α < 2 * legendreK k) :
    IsStandingWaveProfile (fun n ↦ (cnoidalProfile α k n : ℂ)) (cnoidalFreq α k) := by
  obtain ⟨_, hdn0⟩ := jacobiElliptic_pos_Ioo_two_mul_legendreK hk1 hk0 hα0 hα2K
  have hk2 : k ^ 2 < 1 := by nlinarith
  intro n
  dsimp only
  simp only [normSq_ofReal]
  norm_cast
  simp only [← sq, cnoidalProfile_def, cnoidalFreq_def]
  have hshift1 : α * ((n + 1 : ℤ) : ℝ) = α * n + α := by push_cast; ring
  have hshift2 : α * ((n - 1 : ℤ) : ℝ) = α * n - α := by push_cast; ring
  rw [hshift1, hshift2]
  have hsum := jacobiCn_add_add_jacobiCn_sub hk2 (α * n) α
  have hcn_sq : jacobiCn k (α * n) ^ 2 = 1 - jacobiSn k (α * n) ^ 2 := by
    linarith [jacobiSn_sq_add_jacobiCn_sq k (α * n)]
  have hdn_sq : jacobiDn k α ^ 2 = 1 - k ^ 2 * jacobiSn k α ^ 2 := jacobiDn_sq hk2.le α
  have hden : 1 - k ^ 2 * jacobiSn k (α * n) ^ 2 * jacobiSn k α ^ 2 ≠ 0 :=
    (one_sub_sq_mul_jacobiSn_sq_mul_jacobiSn_sq_pos hk2 (α * n) α).ne'
  have hdn_ne : jacobiDn k α ≠ 0 := hdn0.ne'
  calc (1 + (k * jacobiSn k α / jacobiDn k α * jacobiCn k (α * n)) ^ 2) *
        (k * jacobiSn k α / jacobiDn k α * jacobiCn k (α * n + α) +
         k * jacobiSn k α / jacobiDn k α * jacobiCn k (α * n - α))
      = (1 + (k * jacobiSn k α / jacobiDn k α * jacobiCn k (α * n)) ^ 2) *
        ((k * jacobiSn k α / jacobiDn k α) *
          (jacobiCn k (α * n + α) + jacobiCn k (α * n - α))) := by ring
    _ = ((jacobiDn k α ^ 2 + k ^ 2 * jacobiSn k α ^ 2 * jacobiCn k (α * n) ^ 2) /
          jacobiDn k α ^ 2) *
        ((k * jacobiSn k α / jacobiDn k α) *
          (2 * jacobiCn k (α * n) * jacobiCn k α /
            (1 - k ^ 2 * jacobiSn k (α * n) ^ 2 * jacobiSn k α ^ 2))) := by
          rw [hsum]
          field_simp [hdn_ne]
    _ = ((1 - k ^ 2 * jacobiSn k (α * n) ^ 2 * jacobiSn k α ^ 2) / jacobiDn k α ^ 2) *
        ((k * jacobiSn k α / jacobiDn k α) *
          (2 * jacobiCn k (α * n) * jacobiCn k α /
            (1 - k ^ 2 * jacobiSn k (α * n) ^ 2 * jacobiSn k α ^ 2))) := by
          rw [hcn_sq, hdn_sq]
          ring_nf
    _ = 2 * (jacobiCn k α / jacobiDn k α ^ 2) *
        (k * jacobiSn k α / jacobiDn k α * jacobiCn k (α * n)) := by
          field_simp [hdn_ne, hden]

/-- Conserved quantities $F_0 = 0$ and
$F_1 = -k^2 (1 - k^2) \mathrm{sn}^4(\alpha; k) / \mathrm{dn}^4(\alpha; k)$ for the cnoidal wave. -/
theorem conservedF0_cnoidal (α k : ℝ) (n : ℤ) :
    conservedF0 (fun m ↦ (cnoidalProfile α k m : ℂ)) n = 0 := by
  rw [conservedF0_def]
  simp only [← ofReal_mul, conj_ofReal, sub_self, mul_zero, zero_re]

theorem conservedF1_cnoidal {α k : ℝ} (hk1 : k < 1) (hk0 : 0 ≤ k)
    (hα0 : 0 < α) (hα2K : α < 2 * legendreK k) (n : ℤ) :
    conservedF1 (fun m ↦ (cnoidalProfile α k m : ℂ)) (cnoidalFreq α k) n =
      -k ^ 2 * (1 - k ^ 2) * (jacobiSn k α / jacobiDn k α) ^ 4 := by
  have hprof := isStandingWaveProfile_cnoidal hk1 hk0 hα0 hα2K
  rw [conservedF1_eq hprof n 1, conservedF1_def]
  obtain ⟨_, hdn0⟩ := jacobiElliptic_pos_Ioo_two_mul_legendreK hk1 hk0 hα0 hα2K
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hdn_ne : jacobiDn k α ≠ 0 := hdn0.ne'
  simp only [cnoidalProfile_def, cnoidalFreq_def, Int.cast_one, mul_one,
    sub_self, Int.cast_zero, mul_zero, jacobiCn_zero, ← ofReal_mul, conj_ofReal,
    ← ofReal_add, ofReal_re, normSq_ofReal]
  have hsc : jacobiSn k α ^ 2 + jacobiCn k α ^ 2 = 1 := jacobiSn_sq_add_jacobiCn_sq k α
  have hcn2 : jacobiCn k α ^ 2 = 1 - jacobiSn k α ^ 2 := by linarith
  have hdn : jacobiDn k α ^ 2 = 1 - k ^ 2 * jacobiSn k α ^ 2 := jacobiDn_sq hk2.le α
  field_simp [hdn_ne]
  rw [hdn, hcn2]
  ring

/-- Degeneration $k \to 0^+$ of the cnoidal wave to the trivial zero solution with frequency
$\cos \alpha$. -/
theorem tendsto_cnoidalProfile_nhdsGT_zero (α : ℝ) (n : ℤ) :
    Tendsto (fun k ↦ cnoidalProfile α k n) (𝓝[>] 0) (𝓝 0) := by
  have hk : Tendsto (fun k : ℝ ↦ k) (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun k ↦ jacobiSn k α) (𝓝[>] 0) (𝓝 (Real.sin α)) :=
    (tendsto_jacobiSn_nhds_zero α).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun k ↦ jacobiDn k α) (𝓝[>] 0) (𝓝 1) :=
    (tendsto_jacobiDn_nhds_zero α).mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun k ↦ jacobiCn k (α * n)) (𝓝[>] 0) (𝓝 (Real.cos (α * n))) :=
    (tendsto_jacobiCn_nhds_zero (α * n)).mono_left nhdsWithin_le_nhds
  have hlim := ((hk.mul h1).div h2 one_ne_zero).mul h3
  have heq : 0 * Real.sin α / 1 * Real.cos (α * n) = (0 : ℝ) := by ring
  rw [heq] at hlim
  exact hlim.congr fun _ ↦ rfl

theorem tendsto_cnoidalFreq_nhdsGT_zero (α : ℝ) :
    Tendsto (fun k ↦ cnoidalFreq α k) (𝓝[>] 0) (𝓝 (Real.cos α)) := by
  have h1 : Tendsto (fun k ↦ jacobiCn k α) (𝓝[>] 0) (𝓝 (Real.cos α)) :=
    (tendsto_jacobiCn_nhds_zero α).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun k ↦ jacobiDn k α ^ 2) (𝓝[>] 0) (𝓝 ((1 : ℝ) ^ 2)) :=
    ((tendsto_jacobiDn_nhds_zero α).mono_left nhdsWithin_le_nhds).pow 2
  have hlim := h1.div h2 (by norm_num)
  have heq : Real.cos α / (1 : ℝ) ^ 2 = Real.cos α := by ring
  rw [heq] at hlim
  exact hlim.congr fun _ ↦ rfl

/-- Degeneration $k \to 1^-$ of the cnoidal wave to the solitary wave. -/
theorem tendsto_cnoidalProfile_nhdsLT_one (α : ℝ) (n : ℤ) :
    Tendsto (fun k ↦ cnoidalProfile α k n) (𝓝[<] 1) (𝓝 (solitaryProfile α n)) := by
  have hk : Tendsto (fun k : ℝ ↦ k) (𝓝[<] 1) (𝓝 (1 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun k ↦ jacobiSn k α) (𝓝[<] 1) (𝓝 (Real.tanh α)) :=
    tendsto_jacobiSn_nhdsLT_one α
  have h2 : Tendsto (fun k ↦ jacobiDn k α) (𝓝[<] 1) (𝓝 (1 / Real.cosh α)) :=
    tendsto_jacobiDn_nhdsLT_one α
  have h3 : Tendsto (fun k ↦ jacobiCn k (α * n)) (𝓝[<] 1) (𝓝 (1 / Real.cosh (α * n))) :=
    tendsto_jacobiCn_nhdsLT_one (α * n)
  have hne : (1 : ℝ) / Real.cosh α ≠ 0 := one_div_ne_zero (Real.cosh_pos α).ne'
  have hlim := ((hk.mul h1).div h2 hne).mul h3
  have heq : 1 * Real.tanh α / (1 / Real.cosh α) * (1 / Real.cosh (α * n)) =
      solitaryProfile α n := by
    rw [solitaryProfile_def, Real.tanh_eq_sinh_div_cosh]
    have hc1 : Real.cosh α ≠ 0 := (Real.cosh_pos α).ne'
    have hc2 : Real.cosh (α * n) ≠ 0 := (Real.cosh_pos (α * n)).ne'
    field_simp [hc1, hc2]
  rw [heq] at hlim
  exact hlim.congr fun _ ↦ rfl

theorem tendsto_cnoidalFreq_nhdsLT_one (α : ℝ) :
    Tendsto (fun k ↦ cnoidalFreq α k) (𝓝[<] 1) (𝓝 (solitaryFreq α)) := by
  have h1 : Tendsto (fun k ↦ jacobiCn k α) (𝓝[<] 1) (𝓝 (1 / Real.cosh α)) :=
    tendsto_jacobiCn_nhdsLT_one α
  have h2 : Tendsto (fun k ↦ jacobiDn k α ^ 2) (𝓝[<] 1) (𝓝 ((1 / Real.cosh α) ^ 2)) :=
    (tendsto_jacobiDn_nhdsLT_one α).pow 2
  have hne : (1 / Real.cosh α) ^ 2 ≠ 0 := pow_ne_zero 2 (one_div_ne_zero (Real.cosh_pos α).ne')
  have hlim := h1.div h2 hne
  have heq : 1 / Real.cosh α / (1 / Real.cosh α) ^ 2 = solitaryFreq α := by
    rw [solitaryFreq_def]
    have hc : Real.cosh α ≠ 0 := (Real.cosh_pos α).ne'
    field_simp [hc]
  rw [heq] at hlim
  exact hlim.congr fun _ ↦ rfl

/-! ### Small-amplitude continuum limit $\alpha \to 0^+$ -/

theorem tendsto_jacobiSn_div_nhds_zero {k : ℝ} (hk : k ^ 2 < 1) :
    Tendsto (fun α ↦ jacobiSn k α / α) (𝓝[≠] 0) (𝓝 1) := by
  have hd : HasDerivAt (jacobiSn k) 1 0 := by
    simpa only [jacobiCn_zero, jacobiDn_zero, mul_one] using hasDerivAt_jacobiSn hk 0
  refine hd.tendsto_slope_zero.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α _
  simp [div_eq_inv_mul]

theorem tendsto_one_sub_jacobiCn_div_sq_nhds_zero {k : ℝ} (hk : k ^ 2 < 1) :
    Tendsto (fun α ↦ (1 - jacobiCn k α) / α ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  have hnum : ∀ α : ℝ,
      HasDerivAt (fun x : ℝ ↦ 1 - jacobiCn k x) (jacobiSn k α * jacobiDn k α) α := by
    intro α
    exact ((hasDerivAt_jacobiCn hk α).const_sub 1).congr_deriv (by ring)
  have hden : ∀ α : ℝ, HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * α) α := by
    intro α
    simpa using hasDerivAt_pow 2 α
  have hderiv : Tendsto (fun α ↦ (jacobiSn k α * jacobiDn k α) / (2 * α)) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
    have h1 := tendsto_jacobiSn_div_nhds_zero hk
    have h2 : Tendsto (fun α ↦ jacobiDn k α) (𝓝[≠] 0) (𝓝 (jacobiDn k 0)) :=
      (continuous_jacobiDn k).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [jacobiDn_zero] at h2
    have hmul := (h1.mul h2).div_const 2
    rw [one_mul] at hmul
    refine hmul.congr fun α ↦ ?_
    ring
  have hfa : Tendsto (fun x : ℝ ↦ 1 - jacobiCn k x) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Tendsto (fun x : ℝ ↦ 1 - jacobiCn k x) (𝓝 0) (𝓝 (1 - jacobiCn k 0)) :=
      (hnum 0).continuousAt.tendsto
    rw [jacobiCn_zero, sub_self] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hga : Tendsto (fun x : ℝ ↦ x ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hpow : Continuous (fun x : ℝ ↦ x ^ 2) := continuous_pow 2
    have hga0 : Tendsto (fun x : ℝ ↦ x ^ 2) (𝓝 0) (𝓝 0) := by simpa using hpow.tendsto 0
    exact hga0.mono_left nhdsWithin_le_nhds
  exact HasDerivAt.lhopital_zero_nhdsNE (Eventually.of_forall hnum) (Eventually.of_forall hden)
    (eventually_nhdsWithin_of_forall fun _ hα ↦ mul_ne_zero two_ne_zero hα) hfa hga hderiv

theorem tendsto_one_sub_jacobiDn_div_sq_nhds_zero {k : ℝ} (hk : k ^ 2 < 1) :
    Tendsto (fun α ↦ (1 - jacobiDn k α) / α ^ 2) (𝓝[≠] 0) (𝓝 (k ^ 2 / 2)) := by
  have hnum : ∀ α : ℝ,
      HasDerivAt (fun x : ℝ ↦ 1 - jacobiDn k x) (k ^ 2 * jacobiSn k α * jacobiCn k α) α := by
    intro α
    exact ((hasDerivAt_jacobiDn hk α).const_sub 1).congr_deriv (by ring)
  have hden : ∀ α : ℝ, HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * α) α := by
    intro α
    simpa using hasDerivAt_pow 2 α
  have hderiv : Tendsto (fun α ↦ (k ^ 2 * jacobiSn k α * jacobiCn k α) / (2 * α))
      (𝓝[≠] 0) (𝓝 (k ^ 2 / 2)) := by
    have h1 := tendsto_jacobiSn_div_nhds_zero hk
    have h2 : Tendsto (fun α ↦ jacobiCn k α) (𝓝[≠] 0) (𝓝 (jacobiCn k 0)) :=
      (continuous_jacobiCn k).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [jacobiCn_zero] at h2
    have hmul := ((tendsto_const_nhds (x := k ^ 2)).mul (h1.mul h2)).div_const 2
    rw [mul_one, mul_one] at hmul
    refine hmul.congr fun α ↦ ?_
    ring
  have hfa : Tendsto (fun x : ℝ ↦ 1 - jacobiDn k x) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Tendsto (fun x : ℝ ↦ 1 - jacobiDn k x) (𝓝 0) (𝓝 (1 - jacobiDn k 0)) :=
      (hnum 0).continuousAt.tendsto
    rw [jacobiDn_zero, sub_self] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hga : Tendsto (fun x : ℝ ↦ x ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hpow : Continuous (fun x : ℝ ↦ x ^ 2) := continuous_pow 2
    have hga0 : Tendsto (fun x : ℝ ↦ x ^ 2) (𝓝 0) (𝓝 0) := by simpa using hpow.tendsto 0
    exact hga0.mono_left nhdsWithin_le_nhds
  exact HasDerivAt.lhopital_zero_nhdsNE (Eventually.of_forall hnum) (Eventually.of_forall hden)
    (eventually_nhdsWithin_of_forall fun _ hα ↦ mul_ne_zero two_ne_zero hα) hfa hga hderiv

/-- Small-amplitude ($\alpha \to 0^+$) frequency expansion for the dnoidal wave:
$(\omega_{\mathrm{dn}}(\alpha, k) - 1) / \alpha^2 \to (2 - k^2) / 2$. -/
theorem tendsto_dnoidalFreq_sub_one_div_sq_nhds_zero {k : ℝ} (hk : k ^ 2 < 1) :
    Tendsto (fun α ↦ (dnoidalFreq α k - 1) / α ^ 2) (𝓝[≠] 0) (𝓝 ((2 - k ^ 2) / 2)) := by
  have hcn0 : ContinuousAt (jacobiCn k) 0 := (continuous_jacobiCn k).continuousAt
  have hcn_ne : ∀ᶠ α in 𝓝[≠] 0, jacobiCn k α ≠ 0 := by
    refine nhdsWithin_le_nhds (hcn0.eventually_ne ?_)
    simp
  have h1 := tendsto_one_sub_jacobiCn_div_sq_nhds_zero hk
  have h2 := tendsto_one_sub_jacobiDn_div_sq_nhds_zero hk
  have hcn_lim : Tendsto (fun α ↦ jacobiCn k α) (𝓝[≠] 0) (𝓝 1) := by
    have h : Tendsto (fun α ↦ jacobiCn k α) (𝓝[≠] 0) (𝓝 (jacobiCn k 0)) :=
      hcn0.tendsto.mono_left nhdsWithin_le_nhds
    rw [jacobiCn_zero] at h
    exact h
  have hcomb := (((tendsto_const_nhds (x := (1 : ℝ))).add hcn_lim).mul h1).sub h2
  have hdiv := hcomb.div (hcn_lim.pow 2) (by norm_num)
  have hlim_eq : ((1 + 1) * (1 / 2 : ℝ) - k ^ 2 / 2) / (1 : ℝ) ^ 2 = (2 - k ^ 2) / 2 := by ring
  rw [hlim_eq] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hcn_ne, self_mem_nhdsWithin] with α hcn (hα : α ≠ 0)
  simp only [Pi.div_apply, dnoidalFreq_def]
  field_simp [hcn, hα]
  ring

/-- Small-amplitude ($\alpha \to 0^+$) frequency expansion for the cnoidal wave:
$(\omega_{\mathrm{cn}}(\alpha, k) - 1) / \alpha^2 \to (2k^2 - 1) / 2$. -/
theorem tendsto_cnoidalFreq_sub_one_div_sq_nhds_zero {k : ℝ} (hk : k ^ 2 < 1) :
    Tendsto (fun α ↦ (cnoidalFreq α k - 1) / α ^ 2) (𝓝[≠] 0) (𝓝 ((2 * k ^ 2 - 1) / 2)) := by
  have hdn0 : ContinuousAt (jacobiDn k) 0 := (continuous_jacobiDn k).continuousAt
  have hdn_ne : ∀ᶠ α in 𝓝[≠] 0, jacobiDn k α ≠ 0 := by
    refine nhdsWithin_le_nhds (hdn0.eventually_ne ?_)
    simp
  have h1 := tendsto_one_sub_jacobiCn_div_sq_nhds_zero hk
  have h2 := tendsto_one_sub_jacobiDn_div_sq_nhds_zero hk
  have hdn_lim : Tendsto (fun α ↦ jacobiDn k α) (𝓝[≠] 0) (𝓝 1) := by
    have h : Tendsto (fun α ↦ jacobiDn k α) (𝓝[≠] 0) (𝓝 (jacobiDn k 0)) :=
      hdn0.tendsto.mono_left nhdsWithin_le_nhds
    rw [jacobiDn_zero] at h
    exact h
  have hcomb := (((tendsto_const_nhds (x := (1 : ℝ))).add hdn_lim).mul h2).sub h1
  have hdiv := hcomb.div (hdn_lim.pow 2) (by norm_num)
  have hlim_eq : ((1 + 1) * (k ^ 2 / 2 : ℝ) - 1 / 2) / (1 : ℝ) ^ 2 = (2 * k ^ 2 - 1) / 2 := by ring
  rw [hlim_eq] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hdn_ne, self_mem_nhdsWithin] with α hdn (hα : α ≠ 0)
  simp only [Pi.div_apply, cnoidalFreq_def]
  field_simp [hdn, hα]
  ring

/-- Continuous NLS dnoidal wave $\mathfrak{u}(X, T) = e^{i(2 - k^2)T} \mathrm{dn}(X; k)$. -/
noncomputable def nlsDnoidalWave (k X T : ℝ) : ℂ :=
  exp (I * ((2 - k ^ 2 : ℝ) : ℂ) * (T : ℂ)) * (jacobiDn k X : ℂ)

/-- Continuous NLS cnoidal wave $\mathfrak{u}(X, T) = e^{i(2k^2 - 1)T} k\,\mathrm{cn}(X; k)$. -/
noncomputable def nlsCnoidalWave (k X T : ℝ) : ℂ :=
  exp (I * ((2 * k ^ 2 - 1 : ℝ) : ℂ) * (T : ℂ)) * ((k * jacobiCn k X : ℝ) : ℂ)

/-- Continuum limit $\alpha \to 0^+$ with $X = \alpha n$, $T = \alpha^2 t$ of the discrete dnoidal
standing wave to $\mathfrak{u}(X, T) = e^{i(2 - k^2)T} \mathrm{dn}(X; k)$. -/
theorem tendsto_dnoidalWave_continuumLimit {k X T : ℝ} (hk : k ^ 2 < 1)
    {α : ℕ → ℝ} {n : ℕ → ℤ} (hα : Tendsto α atTop (𝓝[≠] 0))
    (hX : Tendsto (fun j ↦ α j * n j) atTop (𝓝 X)) :
    Tendsto
      (fun j ↦
        ((α j : ℝ) : ℂ)⁻¹ *
          standingWave (fun m ↦ (dnoidalProfile (α j) k m : ℂ))
            (dnoidalFreq (α j) k) (T / (α j) ^ 2) (n j) *
          exp (-2 * I * ((T / (α j) ^ 2 : ℝ) : ℂ)))
      atTop (𝓝 (nlsDnoidalWave k X T)) := by
  have hsn : Tendsto (fun j ↦ jacobiSn k (α j) / α j) atTop (𝓝 1) :=
    (tendsto_jacobiSn_div_nhds_zero hk).comp hα
  have hcn : Tendsto (fun j ↦ jacobiCn k (α j)) atTop (𝓝 1) := by
    have h : Tendsto (fun j ↦ jacobiCn k (α j)) atTop (𝓝 (jacobiCn k 0)) :=
      (continuous_jacobiCn k).continuousAt.tendsto.comp (hα.mono_right nhdsWithin_le_nhds)
    rw [jacobiCn_zero] at h
    exact h
  have hdn : Tendsto (fun j ↦ jacobiDn k (α j * n j)) atTop (𝓝 (jacobiDn k X)) :=
    ((continuous_jacobiDn k).continuousAt.tendsto.comp hX).congr fun _ ↦ rfl
  have hamp : Tendsto (fun j ↦ dnoidalProfile (α j) k (n j) / α j) atTop (𝓝 (jacobiDn k X)) := by
    have hlim := (hsn.div hcn one_ne_zero).mul hdn
    rw [div_one, one_mul] at hlim
    refine hlim.congr fun j ↦ ?_
    simp only [Pi.div_apply, dnoidalProfile_def]
    ring
  have hfreq : Tendsto (fun j ↦ 2 * ((dnoidalFreq (α j) k - 1) / α j ^ 2) * T)
      atTop (𝓝 ((2 - k ^ 2) * T)) := by
    have h := ((tendsto_const_nhds (x := (2 : ℝ))).mul
      ((tendsto_dnoidalFreq_sub_one_div_sq_nhds_zero hk).comp hα)).mul_const T
    have heq : 2 * ((2 - k ^ 2) / 2) * T = (2 - k ^ 2) * T := by ring
    rw [heq] at h
    exact h.congr fun _ ↦ rfl
  have hexp : Tendsto
      (fun j ↦ exp (I * ((2 * ((dnoidalFreq (α j) k - 1) / α j ^ 2) * T : ℝ) : ℂ)))
      atTop (𝓝 (exp (I * (((2 - k ^ 2) * T : ℝ) : ℂ)))) :=
    (continuous_exp.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := I)).mul
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hfreq))).congr fun _ ↦ rfl
  have hprod := (hexp.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hamp)).congr
    fun _ ↦ rfl
  have htarget : exp (I * (((2 - k ^ 2) * T : ℝ) : ℂ)) * (jacobiDn k X : ℂ) =
      nlsDnoidalWave k X T := by
    rw [nlsDnoidalWave]
    push_cast
    ring_nf
  rw [htarget] at hprod
  refine hprod.congr' ?_
  filter_upwards [hα.eventually self_mem_nhdsWithin] with j (hj : α j ≠ 0)
  have hαc : ((α j : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hj
  simp only [Function.comp_apply, standingWave_def]
  have hdiv : ((dnoidalProfile (α j) k (n j) / α j : ℝ) : ℂ) =
      (dnoidalProfile (α j) k (n j) : ℂ) / (α j : ℂ) := ofReal_div _ _
  have harg : 2 * I * (dnoidalFreq (α j) k : ℂ) * ((T / α j ^ 2 : ℝ) : ℂ) +
      -2 * I * ((T / α j ^ 2 : ℝ) : ℂ) =
      I * ((2 * ((dnoidalFreq (α j) k - 1) / α j ^ 2) * T : ℝ) : ℂ) := by
    push_cast
    field_simp [hj]
    ring
  rw [hdiv, ← harg, Complex.exp_add]
  field_simp [hαc]

/-- Continuum limit $\alpha \to 0^+$ with $X = \alpha n$, $T = \alpha^2 t$ of the discrete cnoidal
standing wave to $\mathfrak{u}(X, T) = e^{i(2k^2 - 1)T} k\,\mathrm{cn}(X; k)$. -/
theorem tendsto_cnoidalWave_continuumLimit {k X T : ℝ} (hk : k ^ 2 < 1)
    {α : ℕ → ℝ} {n : ℕ → ℤ} (hα : Tendsto α atTop (𝓝[≠] 0))
    (hX : Tendsto (fun j ↦ α j * n j) atTop (𝓝 X)) :
    Tendsto
      (fun j ↦
        ((α j : ℝ) : ℂ)⁻¹ *
          standingWave (fun m ↦ (cnoidalProfile (α j) k m : ℂ))
            (cnoidalFreq (α j) k) (T / (α j) ^ 2) (n j) *
          exp (-2 * I * ((T / (α j) ^ 2 : ℝ) : ℂ)))
      atTop (𝓝 (nlsCnoidalWave k X T)) := by
  have hsn : Tendsto (fun j ↦ jacobiSn k (α j) / α j) atTop (𝓝 1) :=
    (tendsto_jacobiSn_div_nhds_zero hk).comp hα
  have hdn : Tendsto (fun j ↦ jacobiDn k (α j)) atTop (𝓝 1) := by
    have h : Tendsto (fun j ↦ jacobiDn k (α j)) atTop (𝓝 (jacobiDn k 0)) :=
      (continuous_jacobiDn k).continuousAt.tendsto.comp (hα.mono_right nhdsWithin_le_nhds)
    rw [jacobiDn_zero] at h
    exact h
  have hcn : Tendsto (fun j ↦ jacobiCn k (α j * n j)) atTop (𝓝 (jacobiCn k X)) :=
    ((continuous_jacobiCn k).continuousAt.tendsto.comp hX).congr fun _ ↦ rfl
  have hamp : Tendsto (fun j ↦ cnoidalProfile (α j) k (n j) / α j) atTop
      (𝓝 (k * jacobiCn k X)) := by
    have hlim := ((tendsto_const_nhds (x := k)).mul (hsn.div hdn one_ne_zero)).mul hcn
    rw [div_one, mul_one] at hlim
    refine hlim.congr fun j ↦ ?_
    simp only [Pi.div_apply, cnoidalProfile_def]
    ring
  have hfreq : Tendsto (fun j ↦ 2 * ((cnoidalFreq (α j) k - 1) / α j ^ 2) * T)
      atTop (𝓝 ((2 * k ^ 2 - 1) * T)) := by
    have h := ((tendsto_const_nhds (x := (2 : ℝ))).mul
      ((tendsto_cnoidalFreq_sub_one_div_sq_nhds_zero hk).comp hα)).mul_const T
    have heq : 2 * ((2 * k ^ 2 - 1) / 2) * T = (2 * k ^ 2 - 1) * T := by ring
    rw [heq] at h
    exact h.congr fun _ ↦ rfl
  have hexp : Tendsto
      (fun j ↦ exp (I * ((2 * ((cnoidalFreq (α j) k - 1) / α j ^ 2) * T : ℝ) : ℂ)))
      atTop (𝓝 (exp (I * (((2 * k ^ 2 - 1) * T : ℝ) : ℂ)))) :=
    (continuous_exp.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := I)).mul
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hfreq))).congr fun _ ↦ rfl
  have hprod := (hexp.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hamp)).congr
    fun _ ↦ rfl
  have htarget : exp (I * (((2 * k ^ 2 - 1) * T : ℝ) : ℂ)) * ((k * jacobiCn k X : ℝ) : ℂ) =
      nlsCnoidalWave k X T := by
    rw [nlsCnoidalWave]
    push_cast
    ring_nf
  rw [htarget] at hprod
  refine hprod.congr' ?_
  filter_upwards [hα.eventually self_mem_nhdsWithin] with j (hj : α j ≠ 0)
  have hαc : ((α j : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hj
  simp only [Function.comp_apply, standingWave_def]
  have hdiv : ((cnoidalProfile (α j) k (n j) / α j : ℝ) : ℂ) =
      (cnoidalProfile (α j) k (n j) : ℂ) / (α j : ℂ) := ofReal_div _ _
  have harg : 2 * I * (cnoidalFreq (α j) k : ℂ) * ((T / α j ^ 2 : ℝ) : ℂ) +
      -2 * I * ((T / α j ^ 2 : ℝ) : ℂ) =
      I * ((2 * ((cnoidalFreq (α j) k - 1) / α j ^ 2) * T : ℝ) : ℂ) := by
    push_cast
    field_simp [hj]
    ring
  rw [hdiv, ← harg, Complex.exp_add]
  field_simp [hαc]

/-- The limiting dnoidal wave $\mathfrak{u}(X, T) = e^{i(2 - k^2)T} \mathrm{dn}(X; k)$ solves
the continuous focusing NLS equation. -/
theorem isNLSSolution_nlsDnoidalWave {k : ℝ} (hk : k ^ 2 < 1) (X T : ℝ) :
    I * deriv (fun τ ↦ nlsDnoidalWave k X τ) T +
      deriv (deriv (fun ξ ↦ nlsDnoidalWave k ξ T)) X +
      2 * (normSq (nlsDnoidalWave k X T) : ℂ) * nlsDnoidalWave k X T = 0 := by
  have hT : HasDerivAt (fun τ : ℝ ↦ nlsDnoidalWave k X τ)
      (I * ((2 - k ^ 2 : ℝ) : ℂ) * nlsDnoidalWave k X T) T := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ I * ((2 - k ^ 2 : ℝ) : ℂ) * (τ : ℂ))
        (I * ((2 - k ^ 2 : ℝ) : ℂ)) T :=
      ((hasDerivAt_id T).ofReal_comp.const_mul (I * ((2 - k ^ 2 : ℝ) : ℂ))).congr_deriv
        (mul_one _)
    refine (hlin.cexp.mul_const (jacobiDn k X : ℂ)).congr_deriv ?_
    rw [nlsDnoidalWave]
    ring
  have hX1 : ∀ ξ : ℝ, HasDerivAt (fun x : ℝ ↦ nlsDnoidalWave k x T)
      (exp (I * ((2 - k ^ 2 : ℝ) : ℂ) * (T : ℂ)) *
        ((-k ^ 2 * jacobiSn k ξ * jacobiCn k ξ : ℝ) : ℂ)) ξ := by
    intro ξ
    exact ((hasDerivAt_jacobiDn hk ξ).ofReal_comp).const_mul _
  have hderiv1 : (fun ξ : ℝ ↦ deriv (fun x : ℝ ↦ nlsDnoidalWave k x T) ξ) =
      fun ξ : ℝ ↦ exp (I * ((2 - k ^ 2 : ℝ) : ℂ) * (T : ℂ)) *
        ((-k ^ 2 * jacobiSn k ξ * jacobiCn k ξ : ℝ) : ℂ) :=
    funext fun ξ ↦ (hX1 ξ).deriv
  have hX2 : HasDerivAt (fun ξ : ℝ ↦ deriv (fun x : ℝ ↦ nlsDnoidalWave k x T) ξ)
      (exp (I * ((2 - k ^ 2 : ℝ) : ℂ) * (T : ℂ)) *
        ((-k ^ 2 * (jacobiCn k X ^ 2 - jacobiSn k X ^ 2) * jacobiDn k X : ℝ) : ℂ)) X := by
    rw [hderiv1]
    have hsn := hasDerivAt_jacobiSn hk X
    have hcn := hasDerivAt_jacobiCn hk X
    have hprod : HasDerivAt (fun ξ : ℝ ↦ -k ^ 2 * jacobiSn k ξ * jacobiCn k ξ)
        (-k ^ 2 * (jacobiCn k X * jacobiDn k X) * jacobiCn k X +
          -k ^ 2 * jacobiSn k X * (-jacobiSn k X * jacobiDn k X)) X :=
      (hsn.const_mul (-k ^ 2)).mul hcn
    refine (hprod.ofReal_comp.const_mul _).congr_deriv ?_
    push_cast
    ring
  have hnorm : (normSq (nlsDnoidalWave k X T) : ℂ) = ((jacobiDn k X ^ 2 : ℝ) : ℂ) := by
    have hexp : normSq (exp (((((2 - k ^ 2) * T : ℝ) : ℂ)) * I)) = 1 := by
      rw [normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow]
    rw [nlsDnoidalWave, normSq_mul, show I * ((2 - k ^ 2 : ℝ) : ℂ) * (T : ℂ) =
      ((((2 - k ^ 2) * T : ℝ) : ℂ)) * I by push_cast; ring, hexp, one_mul, normSq_ofReal, sq]
  rw [hT.deriv, hX2.deriv, hnorm, nlsDnoidalWave]
  have hdn_sq : jacobiDn k X ^ 2 = 1 - k ^ 2 * jacobiSn k X ^ 2 := jacobiDn_sq hk.le X
  have hsc : jacobiSn k X ^ 2 + jacobiCn k X ^ 2 = 1 := jacobiSn_sq_add_jacobiCn_sq k X
  have hid : -(2 - k ^ 2) + -k ^ 2 * (jacobiCn k X ^ 2 - jacobiSn k X ^ 2) +
      2 * jacobiDn k X ^ 2 = 0 := by
    linear_combination 2 * hdn_sq - k ^ 2 * hsc
  calc I * (I * ((2 - k ^ 2 : ℝ) : ℂ) *
          (exp (I * ((2 - k ^ 2 : ℝ) : ℂ) * (T : ℂ)) * (jacobiDn k X : ℂ))) +
        exp (I * ((2 - k ^ 2 : ℝ) : ℂ) * (T : ℂ)) *
          ((-k ^ 2 * (jacobiCn k X ^ 2 - jacobiSn k X ^ 2) * jacobiDn k X : ℝ) : ℂ) +
        2 * ((jacobiDn k X ^ 2 : ℝ) : ℂ) *
          (exp (I * ((2 - k ^ 2 : ℝ) : ℂ) * (T : ℂ)) * (jacobiDn k X : ℂ))
      = exp (I * ((2 - k ^ 2 : ℝ) : ℂ) * (T : ℂ)) * (jacobiDn k X : ℂ) *
          (I ^ 2 * ((2 - k ^ 2 : ℝ) : ℂ) +
            ((-k ^ 2 * (jacobiCn k X ^ 2 - jacobiSn k X ^ 2) + 2 * jacobiDn k X ^ 2 : ℝ) : ℂ)) := by
          push_cast
          ring
    _ = exp (I * ((2 - k ^ 2 : ℝ) : ℂ) * (T : ℂ)) * (jacobiDn k X : ℂ) *
          (((-(2 - k ^ 2) + -k ^ 2 * (jacobiCn k X ^ 2 - jacobiSn k X ^ 2) +
            2 * jacobiDn k X ^ 2 : ℝ) : ℂ)) := by
          rw [I_sq]
          push_cast
          ring
    _ = 0 := by rw [hid, ofReal_zero, mul_zero]

/-- The limiting cnoidal wave $\mathfrak{u}(X, T) = e^{i(2k^2 - 1)T} k\,\mathrm{cn}(X; k)$ solves
the continuous focusing NLS equation. -/
theorem isNLSSolution_nlsCnoidalWave {k : ℝ} (hk : k ^ 2 < 1) (X T : ℝ) :
    I * deriv (fun τ ↦ nlsCnoidalWave k X τ) T +
      deriv (deriv (fun ξ ↦ nlsCnoidalWave k ξ T)) X +
      2 * (normSq (nlsCnoidalWave k X T) : ℂ) * nlsCnoidalWave k X T = 0 := by
  have hT : HasDerivAt (fun τ : ℝ ↦ nlsCnoidalWave k X τ)
      (I * ((2 * k ^ 2 - 1 : ℝ) : ℂ) * nlsCnoidalWave k X T) T := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ I * ((2 * k ^ 2 - 1 : ℝ) : ℂ) * (τ : ℂ))
        (I * ((2 * k ^ 2 - 1 : ℝ) : ℂ)) T :=
      ((hasDerivAt_id T).ofReal_comp.const_mul (I * ((2 * k ^ 2 - 1 : ℝ) : ℂ))).congr_deriv
        (mul_one _)
    refine (hlin.cexp.mul_const ((k * jacobiCn k X : ℝ) : ℂ)).congr_deriv ?_
    rw [nlsCnoidalWave]
    ring
  have hX1 : ∀ ξ : ℝ, HasDerivAt (fun x : ℝ ↦ nlsCnoidalWave k x T)
      (exp (I * ((2 * k ^ 2 - 1 : ℝ) : ℂ) * (T : ℂ)) *
        ((-k * jacobiSn k ξ * jacobiDn k ξ : ℝ) : ℂ)) ξ := by
    intro ξ
    have hcn := (hasDerivAt_jacobiCn hk ξ).const_mul k
    refine (hcn.ofReal_comp.const_mul _).congr_deriv ?_
    push_cast
    ring
  have hderiv1 : (fun ξ : ℝ ↦ deriv (fun x : ℝ ↦ nlsCnoidalWave k x T) ξ) =
      fun ξ : ℝ ↦ exp (I * ((2 * k ^ 2 - 1 : ℝ) : ℂ) * (T : ℂ)) *
        ((-k * jacobiSn k ξ * jacobiDn k ξ : ℝ) : ℂ) :=
    funext fun ξ ↦ (hX1 ξ).deriv
  have hX2 : HasDerivAt (fun ξ : ℝ ↦ deriv (fun x : ℝ ↦ nlsCnoidalWave k x T) ξ)
      (exp (I * ((2 * k ^ 2 - 1 : ℝ) : ℂ) * (T : ℂ)) *
        ((-k * (jacobiDn k X ^ 2 - k ^ 2 * jacobiSn k X ^ 2) * jacobiCn k X : ℝ) : ℂ)) X := by
    rw [hderiv1]
    have hsn := hasDerivAt_jacobiSn hk X
    have hdn := hasDerivAt_jacobiDn hk X
    have hprod : HasDerivAt (fun ξ : ℝ ↦ -k * jacobiSn k ξ * jacobiDn k ξ)
        (-k * (jacobiCn k X * jacobiDn k X) * jacobiDn k X +
          -k * jacobiSn k X * (-k ^ 2 * jacobiSn k X * jacobiCn k X)) X :=
      (hsn.const_mul (-k)).mul hdn
    refine (hprod.ofReal_comp.const_mul _).congr_deriv ?_
    push_cast
    ring
  have hnorm : (normSq (nlsCnoidalWave k X T) : ℂ) = ((k ^ 2 * jacobiCn k X ^ 2 : ℝ) : ℂ) := by
    have hexp : normSq (exp (((((2 * k ^ 2 - 1) * T : ℝ) : ℂ)) * I)) = 1 := by
      rw [normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow]
    rw [nlsCnoidalWave, normSq_mul, show I * ((2 * k ^ 2 - 1 : ℝ) : ℂ) * (T : ℂ) =
      ((((2 * k ^ 2 - 1) * T : ℝ) : ℂ)) * I by push_cast; ring, hexp, one_mul, normSq_ofReal]
    push_cast
    ring
  rw [hT.deriv, hX2.deriv, hnorm, nlsCnoidalWave]
  have hdn_sq : jacobiDn k X ^ 2 = 1 - k ^ 2 * jacobiSn k X ^ 2 := jacobiDn_sq hk.le X
  have hsc : jacobiSn k X ^ 2 + jacobiCn k X ^ 2 = 1 := jacobiSn_sq_add_jacobiCn_sq k X
  have hid : -(2 * k ^ 2 - 1) - (jacobiDn k X ^ 2 - k ^ 2 * jacobiSn k X ^ 2) +
      2 * k ^ 2 * jacobiCn k X ^ 2 = 0 := by
    linear_combination -hdn_sq + 2 * k ^ 2 * hsc
  calc I * (I * ((2 * k ^ 2 - 1 : ℝ) : ℂ) *
          (exp (I * ((2 * k ^ 2 - 1 : ℝ) : ℂ) * (T : ℂ)) * ((k * jacobiCn k X : ℝ) : ℂ))) +
        exp (I * ((2 * k ^ 2 - 1 : ℝ) : ℂ) * (T : ℂ)) *
          ((-k * (jacobiDn k X ^ 2 - k ^ 2 * jacobiSn k X ^ 2) * jacobiCn k X : ℝ) : ℂ) +
        2 * ((k ^ 2 * jacobiCn k X ^ 2 : ℝ) : ℂ) *
          (exp (I * ((2 * k ^ 2 - 1 : ℝ) : ℂ) * (T : ℂ)) * ((k * jacobiCn k X : ℝ) : ℂ))
      = exp (I * ((2 * k ^ 2 - 1 : ℝ) : ℂ) * (T : ℂ)) * ((k * jacobiCn k X : ℝ) : ℂ) *
          (I ^ 2 * ((2 * k ^ 2 - 1 : ℝ) : ℂ) +
            ((-(jacobiDn k X ^ 2 - k ^ 2 * jacobiSn k X ^ 2) +
              2 * k ^ 2 * jacobiCn k X ^ 2 : ℝ) : ℂ)) := by
          push_cast
          ring
    _ = exp (I * ((2 * k ^ 2 - 1 : ℝ) : ℂ) * (T : ℂ)) * ((k * jacobiCn k X : ℝ) : ℂ) *
          (((-(2 * k ^ 2 - 1) - (jacobiDn k X ^ 2 - k ^ 2 * jacobiSn k X ^ 2) +
            2 * k ^ 2 * jacobiCn k X ^ 2 : ℝ) : ℂ)) := by
          rw [I_sq]
          push_cast
          ring
    _ = 0 := by rw [hid, ofReal_zero, mul_zero]

end Papers.arxiv_2303_17052

end
