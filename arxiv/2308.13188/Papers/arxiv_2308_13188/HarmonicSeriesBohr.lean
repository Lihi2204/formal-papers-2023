module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, "Generalized Bohr
   inequalities for certain classes of functions and their applications", arXiv:2308.13188 (v1),
   https://arxiv.org/abs/2308.13188. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13188.Defs
public import Papers.arxiv_2308_13188.HarmonicBohr
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2308_13188.HarmonicBounds

/-!
# Basis-Sequence Harmonic Bohr Inequalities and Power-Series Applications

Formalizes Theorem 3.6, Remark 3.1, the closed-form power-series identities,
and Corollaries 3.4–3.5 ($R_1(\beta), R_2(\beta), R_3(\beta), R_4(\beta)$) from Section 3 of
Molla Basir Ahamed, *Generalized Bohr inequalities for certain classes of functions and their
applications*, `arXiv:2308.13188v1`, under standard Lean axioms.

## Main declarations

- `harmonicSeqEq`, `harmonic_seq_bohr_ineq`, `harmonic_seq_bohr_sharp`,
  `remark_3_12_reduces_to_allu_halder`: basis-sequence harmonic Bohr theorem,
  sharpness on $[1/3, 1)$, and reduction to Allu–Halder's theorem (Remark 3.1).
- `harmonic_seq_eq_phi0_typo_counterexample`, `harmonic_seq_no_root_counterexample`:
  counterexamples to the printed $r \varphi_0(r)$ term in Eq. (3.5) (`main.tex:667`) and to root
  existence without a positivity/divergence condition on $F_\beta$.
- `tsum_succ_mul_pow_from_two`, `tsum_mul_pow_from_two`, `tsum_sq_mul_pow_from_two`,
  `tsum_cube_mul_pow_from_two`, `series_n_mul_pow_typo_counterexample`: closed-form identities for
  $\sum_{n=2}^\infty (n+1)r^n$, $\sum_{n=2}^\infty n^\alpha r^n$ ($\alpha = 1, 2, 3$), and
  counterexample to the missing factor of $r$ on `main.tex:693`.
- `harmonicR1Radius`, `harmonicR2Radius`, `harmonicR3Radius`, `harmonicR4Radius`,
  `harmonic_cor_3_13_bohr_ineq`, `harmonic_cor_3_13_sharp`,
  `harmonic_cor_3_14_i_bohr_ineq`, `harmonic_cor_3_14_i_sharp`, `cor_3_14_i_literal_root_not_sharp`,
  `harmonic_cor_3_14_ii_bohr_ineq`, `harmonic_cor_3_14_ii_sharp`,
  `harmonic_cor_3_14_iii_bohr_ineq`, `harmonic_cor_3_14_iii_sharp`,
  `harmonic_cor_3_13_no_root_beta_zero`: Corollaries 3.4 and 3.5(i)–(iii).

## Source correspondence

- `main.tex`: Section 3 (Question 3.1, Theorem 3.6, Remark 3.1, and Corollaries 3.4–3.5, lines
  650–734, 786–805).

## Formalization notes

- Eq. (3.5) (`main.tex:667`) prints $r \varphi_0(r)$ instead of $r \varphi_1(r)$
  (`harmonic_seq_eq_phi0_typo_counterexample`), and root existence in $(0, 1)$ requires $\beta > 0$
  (`harmonic_cor_3_13_no_root_beta_zero`) and $F_\beta(r_1) \ge 0$ for some $r_1 \in (0, 1)$
  (`harmonic_seq_no_root_counterexample`).
- `main.tex:693, 701` print $(2 - r) r / (1 - r)^2$ for $\sum_{n=2}^\infty n r^n =
  (2 - r) r^2 / (1 - r)^2$ (`series_n_mul_pow_typo_counterexample`,
  `cor_3_14_i_literal_root_not_sharp`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Real ENNReal NNReal BigOperators

namespace Papers.arxiv_2308_13188

/-! ### Basis-Sequence Harmonic Bohr Theorem, Remark 3.1, and Corollaries -/

section BasisSequenceHarmonicBohr

/-- Repaired defining function
$F_\beta(r) = r \varphi_1(r) + 2(1 - \beta) \sum_{n=2}^\infty \varphi_n(r) - \beta$
from Theorem 3.6 (`main.tex:664, 667, 793`). -/
noncomputable def harmonicSeqEq (φ : ℕ → ℝ → ℝ) (β r : ℝ) : ℝ :=
  r * φ 1 r + 2 * (1 - β) * (∑' k : ℕ, φ (k + 2) r) - β

theorem harmonicSeqEq_def (φ : ℕ → ℝ → ℝ) (β r : ℝ) :
    harmonicSeqEq φ β r = r * φ 1 r + 2 * (1 - β) * (∑' k : ℕ, φ (k + 2) r) - β := by
  rw [harmonicSeqEq]

/-- **Basis-sequence harmonic Bohr theorem** (Theorem 3.6, repaired `r * φ 1 r` and explicit
sign-change witness `0 ≤ F_β(r₁)`): if $0 < \beta < 1$, each $\varphi_n$ ($n \ge 1$) is
non-negative and monotone increasing on $[0, 1)$, $r \mapsto \sum_{n=2}^\infty \varphi_n(r)$ is
continuous and summable on $[0, 1)$, with $r \mapsto r \varphi_1(r) +
2(1 - \beta)\sum_{n=2}^\infty \varphi_n(r)$ strictly increasing on $[0, 1)$,
$\sum_{n=2}^\infty \varphi_n(0) < \frac{\beta}{2(1 - \beta)}$, and $0 \le F_\beta(r_1)$ for some
$r_1 \in (0, 1)$, then $F_\beta(r) = 0$ has a unique root $R_\beta \in (0, 1)$ and
$r \varphi_1(r) + \sum_{n=2}^\infty (|a_n| + |b_n|) \varphi_n(r) \le
d(f(0), \partial f(\mathbb{D}))$ holds for all $0 \le r \le R_\beta$. -/
theorem harmonic_seq_bohr_ineq {φ : ℕ → ℝ → ℝ} {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hφ_nn : ∀ n : ℕ, 1 ≤ n → ∀ r ∈ Ico (0 : ℝ) 1, 0 ≤ φ n r)
    (hsumm : ∀ r ∈ Ico (0 : ℝ) 1, Summable fun k : ℕ ↦ φ (k + 2) r)
    (hcont_F : ContinuousOn (harmonicSeqEq φ β) (Ico (0 : ℝ) 1))
    (hsmono_F : StrictMonoOn (harmonicSeqEq φ β) (Ico (0 : ℝ) 1))
    (h0_lt : (∑' k : ℕ, φ (k + 2) 0) < β / (2 * (1 - β)))
    (hex_pos : ∃ r₁ ∈ Ioo (0 : ℝ) 1, 0 ≤ harmonicSeqEq φ β r₁) :
    (∃! R : ℝ, R ∈ Ioo (0 : ℝ) 1 ∧ harmonicSeqEq φ β R = 0) ∧
      ∀ R ∈ Ioo (0 : ℝ) 1, harmonicSeqEq φ β R = 0 →
        ∀ h g : ℂ → ℂ, InClassGtilde0 β h g → (harmEval h g '' ball (0 : ℂ) 1)ᶜ.Nonempty →
          ∀ r ∈ Icc (0 : ℝ) R,
            r * φ 1 r + (∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (k + 2)‖ +
              ‖Complex.taylorCoeffAtZero g (k + 2)‖) *
              φ (k + 2) r) ≤ boundaryDist (harmEval h g '' ball (0 : ℂ) 1) (harmEval h g 0) := by
  have hF0 : harmonicSeqEq φ β 0 < 0 := by
    rw [harmonicSeqEq_def, zero_mul, zero_add]
    have h2β : 0 < 2 * (1 - β) := by linarith
    have := (lt_div_iff₀ h2β).mp h0_lt
    linarith
  obtain ⟨r₁, hr₁_mem, hFr₁⟩ := hex_pos
  have hcont_sub : ContinuousOn (harmonicSeqEq φ β) (Icc 0 r₁) :=
    hcont_F.mono fun x hx ↦ ⟨hx.1, lt_of_le_of_lt hx.2 hr₁_mem.2⟩
  obtain ⟨R, hR_icc, hFR⟩ := intermediate_value_Icc hr₁_mem.1.le hcont_sub ⟨hF0.le, hFr₁⟩
  have hR0 : 0 < R := lt_of_le_of_ne hR_icc.1 fun h ↦ by subst h; linarith
  have hR1 : R < 1 := lt_of_le_of_lt hR_icc.2 hr₁_mem.2
  have hex_uniq : ∃! R : ℝ, R ∈ Ioo (0 : ℝ) 1 ∧ harmonicSeqEq φ β R = 0 := by
    refine ⟨R, ⟨⟨hR0, hR1⟩, hFR⟩, fun y ⟨hy_mem, hFy⟩ ↦ ?_⟩
    rcases lt_trichotomy y R with hlt | rfl | hgt
    · have := hsmono_F ⟨hy_mem.1.le, hy_mem.2⟩ ⟨hR0.le, hR1⟩ hlt; linarith
    · rfl
    · have := hsmono_F ⟨hR0.le, hR1⟩ ⟨hy_mem.1.le, hy_mem.2⟩ hgt; linarith
  refine ⟨hex_uniq, fun R' hR'_mem hFR' h g hf hnc r hr ↦ ?_⟩
  have hr_ico : r ∈ Ico (0 : ℝ) 1 := ⟨hr.1, lt_of_le_of_lt hr.2 hR'_mem.2⟩
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hts_le : (∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (k + 2)‖ +
    ‖Complex.taylorCoeffAtZero g (k + 2)‖) * φ (k + 2) r) ≤
      2 * (1 - β) * ∑' k : ℕ, φ (k + 2) r := by
    rw [← tsum_mul_left]
    refine (((hsumm r hr_ico).mul_left (2 * (1 - β))).of_nonneg_of_le
      (fun k ↦ mul_nonneg (by positivity) (hφ_nn (k + 2) (by omega) r hr_ico))
      fun k ↦ mul_le_mul_of_nonneg_right (harmonic_coeff_sum_le hf (by omega))
        (hφ_nn (k + 2) (by omega) r hr_ico)).tsum_le_tsum
      (fun k ↦ mul_le_mul_of_nonneg_right (harmonic_coeff_sum_le hf (by omega))
        (hφ_nn (k + 2) (by omega) r hr_ico))
      ((hsumm r hr_ico).mul_left (2 * (1 - β)))
  have hFr_le : harmonicSeqEq φ β r ≤ 0 := by
    rcases eq_or_lt_of_le hr.2 with rfl | hlt
    · exact hFR'.le
    · exact (hsmono_F hr_ico ⟨hR'_mem.1.le, hR'_mem.2⟩ hlt).le.trans_eq hFR'
  rw [harmonicSeqEq_def] at hFr_le
  have hbd := beta_le_boundaryDist hβ0.le hf hnc
  linarith

/-- **Sharpness of $R_\beta$ in Theorem 3.6 for $\frac{1}{3} \le \beta < 1$**:
for $r \in (R_\beta, 1)$, $f_\beta$ exceeds $d(f_\beta(0), \partial f_\beta(\mathbb{D}))$. -/
theorem harmonic_seq_bohr_sharp {φ : ℕ → ℝ → ℝ} {β R : ℝ} (r : ℝ)
    (hβ_ge : 1 / 3 ≤ β) (hβ1 : β < 1)
    (hsmono_F : StrictMonoOn (harmonicSeqEq φ β) (Ico (0 : ℝ) 1))
    (hR_mem : R ∈ Ioo (0 : ℝ) 1) (hFR : harmonicSeqEq φ β R = 0)
    (hr_gt : R < r) (hr1 : r < 1) :
    let h := extremalHarmonicH β
    InClassGtilde0 β h 0 ∧ (harmEval h 0 '' ball (0 : ℂ) 1)ᶜ.Nonempty ∧
      boundaryDist (harmEval h 0 '' ball (0 : ℂ) 1) (harmEval h 0 0) <
        r * φ 1 r + ∑' k : ℕ,
          (‖Complex.taylorCoeffAtZero h (k + 2)‖ +
            ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (k + 2)‖) * φ (k + 2) r := by
  intro h
  obtain ⟨_, hnc, hbd_eq⟩ := extremalHarmonic_boundaryDist_eq_beta hβ_ge hβ1
  have hr0 : 0 < r := lt_trans hR_mem.1 hr_gt
  refine ⟨extremalHarmonicH_inClassGtilde0 hβ1, hnc, ?_⟩
  rw [hbd_eq]
  have hts_eq : (∑' k : ℕ,
        (‖Complex.taylorCoeffAtZero h (k + 2)‖ +
          ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (k + 2)‖) * φ (k + 2) r) =
      2 * (1 - β) * ∑' k : ℕ, φ (k + 2) r := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have h0 : Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (k + 2) = 0 :=
      (Complex.taylorCoeffAtZero_const 0 (k + 2)).trans (ite_self _)
    rw [taylorCoeff_extremalHarmonicH, ite_eq_right (by omega), ite_eq_right (by omega),
      h0, norm_zero, add_zero, Complex.norm_of_nonneg (by linarith : 0 ≤ 2 * (1 - β))]
  rw [hts_eq]
  have hpos : 0 < harmonicSeqEq φ β r := by
    have hs := hsmono_F ⟨hR_mem.1.le, hR_mem.2⟩ ⟨hr0.le, hr1⟩ hr_gt
    linarith [hFR]
  rw [harmonicSeqEq_def] at hpos
  linarith

/-- **Remark 3.1(i)** (`main.tex:674`): choosing $\varphi_1(r) = 1$ and $\varphi_n(r) = r^n$
($n \ge 2$) reduces `harmonicSeqEq` on $[0, 1)$ to the Allu–Halder quadratic equation, so for
$0 < \beta < 1/2$ its unique root in $(0, 1)$ equals `harmonicAlluHalderRadius β`. -/
theorem remark_3_12_reduces_to_allu_halder {β : ℝ} (hβ0 : 0 < β) (hβ_half : β < 1 / 2) :
    let φ : ℕ → ℝ → ℝ := fun n r ↦ if n = 1 then 1 else r ^ n
    harmonicSeqEq φ β (harmonicAlluHalderRadius β) = 0 := by
  intro φ
  obtain ⟨hr_mem, hr_eq, _⟩ := harmonicAlluHalderRadius_spec hβ0 hβ_half
  set r := harmonicAlluHalderRadius β
  rw [harmonicSeqEq_def]
  simp only [φ, ↓reduceIte, mul_one, show ∀ k : ℕ, ¬ (k + 2 = 1) by omega]
  have hts : (∑' k : ℕ, r ^ (k + 2)) = r ^ 2 / (1 - r) := by
    have hc : (fun k : ℕ ↦ r ^ (k + 2)) = fun k ↦ r ^ 2 * r ^ k := by
      ext k; rw [show k + 2 = 2 + k by omega, pow_add]
    rw [hc, tsum_mul_left, tsum_geometric_of_lt_one hr_mem.1.le hr_mem.2, div_eq_mul_inv]
  rw [hts]
  have h1r : 1 - r ≠ 0 := by linarith [hr_mem.2]
  field_simp [h1r]
  linarith

/-- **Counterexample to the printed `r * φ_0(r)` in Eq. (3.5) (`main.tex:667`)**:
taking $\beta = 1/2$, $\varphi_0(r) = 0$, $\varphi_1(r) = 1$, and $\varphi_n(r) = r^n$ ($n \ge 2$),
the literal formula $r \varphi_0(r) + 2(1 - \beta) \sum_{n=2}^\infty \varphi_n(r) - \beta = 0$
gives $R_{\mathrm{lit}} = 1/2 \in (0, 1)$, whereas at $r = R_{\mathrm{lit}}$ the extremal mapping
`extremalHarmonicH (1/2)` has boundary distance $1/2 < 1 =
R_{\mathrm{lit}} \varphi_1(R_{\mathrm{lit}}) + \sum_{n=2}^\infty (|a_n| + |b_n|)
\varphi_n(R_{\mathrm{lit}})$. -/
theorem harmonic_seq_eq_phi0_typo_counterexample :
    let φ : ℕ → ℝ → ℝ := fun n r ↦ if n = 0 then 0 else if n = 1 then 1 else r ^ n
    let β : ℝ := 1 / 2
    let R_lit : ℝ := 1 / 2
    R_lit ∈ Ioo (0 : ℝ) 1 ∧
      R_lit * φ 0 R_lit + 2 * (1 - β) * (∑' k : ℕ, φ (k + 2) R_lit) - β = 0 ∧
      let h := extremalHarmonicH β
      InClassGtilde0 β h 0 ∧ (harmEval h 0 '' ball (0 : ℂ) 1)ᶜ.Nonempty ∧
        boundaryDist (harmEval h 0 '' ball (0 : ℂ) 1) (harmEval h 0 0) <
          R_lit * φ 1 R_lit + ∑' k : ℕ,
            (‖Complex.taylorCoeffAtZero h (k + 2)‖ +
              ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (k + 2)‖) *
              φ (k + 2) R_lit := by
  intro φ β R_lit
  have hR_mem : R_lit ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [R_lit]; norm_num, by dsimp [R_lit]; norm_num⟩
  have hts : (∑' k : ℕ, φ (k + 2) R_lit) = 1 / 2 := by
    have hc : (fun k : ℕ ↦ φ (k + 2) R_lit) = fun k ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
      ext k; simp only [φ, show k + 2 ≠ 0 by omega, show k + 2 ≠ 1 by omega, ↓reduceIte]
      dsimp [R_lit]; rw [show k + 2 = 2 + k by omega, pow_add]; ring
    rw [hc, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hlit_eq : R_lit * φ 0 R_lit + 2 * (1 - β) * (∑' k : ℕ, φ (k + 2) R_lit) - β = 0 := by
    rw [hts]; simp only [φ, ↓reduceIte, mul_zero, zero_add]
    dsimp [β]; norm_num
  obtain ⟨_, hnc, hbd⟩ := extremalHarmonic_boundaryDist_eq_beta (β := β) (by dsimp [β]; norm_num)
    (by dsimp [β]; norm_num)
  refine ⟨hR_mem, hlit_eq, extremalHarmonicH_inClassGtilde0 (by dsimp [β]; norm_num), hnc, ?_⟩
  rw [hbd]
  have hsum_pos : (∑' k : ℕ,
        (‖Complex.taylorCoeffAtZero (extremalHarmonicH β) (k + 2)‖ +
          ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (k + 2)‖) *
          φ (k + 2) R_lit) = 1 / 2 := by
    have hc : (fun k : ℕ ↦
        (‖Complex.taylorCoeffAtZero (extremalHarmonicH β) (k + 2)‖ +
          ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (k + 2)‖) *
          φ (k + 2) R_lit) = fun k ↦ φ (k + 2) R_lit := by
      ext k
      have h0 : Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (k + 2) = 0 :=
        (Complex.taylorCoeffAtZero_const 0 (k + 2)).trans (ite_self _)
      rw [taylorCoeff_extremalHarmonicH, ite_eq_right (by omega), ite_eq_right (by omega),
        h0, norm_zero, add_zero]
      dsimp [β]; norm_num
    rw [hc, hts]
  rw [hsum_pos]
  simp only [φ, one_ne_zero, ↓reduceIte, mul_one]
  dsimp [β, R_lit]
  norm_num

/-- **Counterexample showing `harmonicSeqEq φ β` need not have a root in $(0, 1)$ without a
positivity/divergence condition as $r \to 1^-$** (`main.tex:655–668, 791`):
for $\beta = 9/10$, $\varphi_1(r) = 1/2$, and $\varphi_n(r) = (1/4)^n r$ ($n \ge 2$), each
$\varphi_n$ is non-negative, continuous, and monotone increasing on $[0, 1)$,
$\sum_{n=1}^\infty \varphi_n(r)$ converges uniformly on $[0, 1)$, and
$\sum_{n=2}^\infty \varphi_n(0) = 0 < \frac{\beta}{2(1-\beta)}$, yet $F_\beta(r) < 0$ for every
$r \in (0, 1)$. -/
theorem harmonic_seq_no_root_counterexample :
    let φ : ℕ → ℝ → ℝ := fun n r ↦ if n = 1 then 1 / 2 else (1 / 4 : ℝ) ^ n * r
    let β : ℝ := 9 / 10
    (∀ n : ℕ, 1 ≤ n → MonotoneOn (φ n) (Ico (0 : ℝ) 1)) ∧
      ((∑' k : ℕ, φ (k + 2) 0) < β / (2 * (1 - β))) ∧
      ¬ ∃ R ∈ Ioo (0 : ℝ) 1, harmonicSeqEq φ β R = 0 := by
  intro φ β
  refine ⟨fun n _ _ _ _ _ hxy ↦ ?_, ?_, ?_⟩
  · dsimp [φ]; split_ifs
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left hxy (by positivity)
  · have h0 : (∑' k : ℕ, φ (k + 2) 0) = 0 := by
      simp [φ]
    rw [h0]; dsimp [β]; norm_num
  · rintro ⟨R, hR_mem, hFR⟩
    rw [harmonicSeqEq_def] at hFR
    have hts : (∑' k : ℕ, φ (k + 2) R) = R / 12 := by
      have hc : (fun k : ℕ ↦ φ (k + 2) R) = fun k ↦ ((1 / 16 : ℝ) * R) * (1 / 4 : ℝ) ^ k := by
        ext k; simp only [φ, show k + 2 ≠ 1 by omega, ↓reduceIte]
        rw [show k + 2 = 2 + k by omega, pow_add]; ring
      rw [hc, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    rw [hts] at hFR
    simp only [φ, ↓reduceIte] at hFR
    dsimp [β] at hFR
    linarith [hR_mem.2]

/-! ### Closed-Form Power Series Identities (`main.tex:687, 693`) -/

private lemma summable_pow_mul_geom_add_two (p : ℕ) {r : ℝ} (hr : ‖r‖ < 1) :
    Summable fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) ^ p * r ^ (k + 2) :=
  (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ p * r ^ n) 2).mpr
    (summable_pow_mul_geometric_of_norm_lt_one p hr)

private lemma summable_mul_geom_add_two {r : ℝ} (hr : ‖r‖ < 1) :
    Summable fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * r ^ (k + 2) :=
  (summable_pow_mul_geom_add_two 1 hr).congr fun _ ↦ by rw [pow_one]

private lemma summable_geom_add_two {r : ℝ} (hr : ‖r‖ < 1) :
    Summable fun k : ℕ ↦ r ^ (k + 2) :=
  (summable_nat_add_iff (f := fun n : ℕ ↦ r ^ n) 2).mpr
    (summable_geometric_of_norm_lt_one hr)

private lemma summable_succ_mul_geom_add_two {r : ℝ} (hr : ‖r‖ < 1) :
    Summable fun k : ℕ ↦ ((k + 3 : ℕ) : ℝ) * r ^ (k + 2) :=
  ((summable_mul_geom_add_two hr).add (summable_geom_add_two hr)).congr fun _ ↦ by
    push_cast; ring

private lemma one_sub_mul_tsum_pow_mul_geom {p : ℕ} (hp : 1 ≤ p) {r : ℝ} (hr : ‖r‖ < 1) :
    (1 - r) * (∑' n : ℕ, (n : ℝ) ^ p * r ^ n) =
      r * ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ p - (k : ℝ) ^ p) * r ^ k := by
  have hs : Summable fun n : ℕ ↦ (n : ℝ) ^ p * r ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one p hr
  have hs_shift : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ p * r ^ (k + 1))
      (∑' n : ℕ, (n : ℝ) ^ p * r ^ n) := by
    have h := (hasSum_nat_add_iff' 1).mpr hs.hasSum
    simpa [Finset.sum_range_one, zero_pow (by omega : p ≠ 0)] using h
  have hs_mul : HasSum (fun k : ℕ ↦ (k : ℝ) ^ p * r ^ (k + 1))
      (r * ∑' n : ℕ, (n : ℝ) ^ p * r ^ n) :=
    (hs.hasSum.mul_left r).congr_fun fun k ↦ by rw [pow_succ']; ring
  have hsub := hs_shift.sub hs_mul
  have h1 : (∑' n : ℕ, (n : ℝ) ^ p * r ^ n) - r * (∑' n : ℕ, (n : ℝ) ^ p * r ^ n) =
      (1 - r) * ∑' n : ℕ, (n : ℝ) ^ p * r ^ n := by ring
  rw [← h1, ← hsub.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun k ↦ by rw [pow_succ']; ring

/-- Exact identity $\sum_{n=2}^\infty n r^n = \frac{(2 - r) r^2}{(1 - r)^2}$ for $|r| < 1$
(repairing the missing factor of $r$ on `main.tex:693`). -/
theorem tsum_mul_pow_from_two {r : ℝ} (hr : ‖r‖ < 1) :
    (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * r ^ (k + 2)) = (2 - r) * r ^ 2 / (1 - r) ^ 2 := by
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hr; exact lt_irrefl 1 hr
  have hs1 : Summable fun n : ℕ ↦ (n : ℝ) ^ 1 * r ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have hrec := one_sub_mul_tsum_pow_mul_geom (le_refl 1) hr
  have hrhs1 : (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 1 - (k : ℝ) ^ 1) * r ^ k) = (1 - r)⁻¹ := by
    refine (tsum_congr fun k ↦ ?_).trans (tsum_geometric_of_norm_lt_one hr)
    push_cast; ring
  rw [hrhs1] at hrec
  have hT1 : (∑' n : ℕ, (n : ℝ) ^ 1 * r ^ n) = r / (1 - r) ^ 2 := by
    refine mul_left_cancel₀ h1r ?_
    rw [hrec]; field_simp [h1r]
  rw [← hs1.sum_add_tsum_nat_add 2] at hT1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, pow_one,
    zero_mul, add_zero, Nat.cast_one, one_mul] at hT1
  have htail : (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * r ^ (k + 2)) = r / (1 - r) ^ 2 - r := by linarith
  rw [htail]; field_simp [h1r]; ring

/-- **Counterexample to printed $\sum_{n=2}^\infty n r^n = \frac{(2 - r) r}{(1 - r)^2}$**
(`main.tex:693`): at $r = 1/2$, $\sum_{n=2}^\infty n (1/2)^n = 3/2 \neq 3 =
\frac{(2 - 1/2)(1/2)}{(1 - 1/2)^2}$. -/
theorem series_n_mul_pow_typo_counterexample :
    let r : ℝ := 1 / 2
    (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * r ^ (k + 2)) = 3 / 2 ∧
      (2 - r) * r / (1 - r) ^ 2 = 3 ∧
      (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * r ^ (k + 2)) ≠ (2 - r) * r / (1 - r) ^ 2 := by
  intro r
  have h1 := tsum_mul_pow_from_two (r := r) (by dsimp [r]; norm_num)
  refine ⟨h1.trans (by dsimp [r]; norm_num), by dsimp [r]; norm_num, ?_⟩
  rw [h1]; dsimp [r]; norm_num

/-- Exact identity $\sum_{n=2}^\infty (n + 1) r^n = \frac{(3 - 2r) r^2}{(1 - r)^2}$ for $|r| < 1$
(`main.tex:687`). -/
theorem tsum_succ_mul_pow_from_two {r : ℝ} (hr : ‖r‖ < 1) :
    (∑' k : ℕ, ((k + 3 : ℕ) : ℝ) * r ^ (k + 2)) = (3 - 2 * r) * r ^ 2 / (1 - r) ^ 2 := by
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hr; exact lt_irrefl 1 hr
  have hs_n := summable_mul_geom_add_two hr
  have hs_g := summable_geom_add_two hr
  have hsplit : (∑' k : ℕ, ((k + 3 : ℕ) : ℝ) * r ^ (k + 2)) =
      (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * r ^ (k + 2)) + ∑' k : ℕ, r ^ (k + 2) := by
    rw [← hs_n.tsum_add hs_g]
    refine tsum_congr fun k ↦ by push_cast; ring
  have hg_val : (∑' k : ℕ, r ^ (k + 2)) = r ^ 2 / (1 - r) := by
    have hc : (fun k : ℕ ↦ r ^ (k + 2)) = fun k ↦ r ^ 2 * r ^ k := by
      ext k; rw [show k + 2 = 2 + k by omega, pow_add]
    rw [hc, tsum_mul_left, tsum_geometric_of_norm_lt_one hr, div_eq_mul_inv]
  rw [hsplit, tsum_mul_pow_from_two hr, hg_val]
  field_simp [h1r]; ring

/-- Exact identity $\sum_{n=2}^\infty n^2 r^n = \frac{(4 - 3r + r^2) r^2}{(1 - r)^3}$ for $|r| < 1$
(`main.tex:693`). -/
theorem tsum_sq_mul_pow_from_two {r : ℝ} (hr : ‖r‖ < 1) :
    (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ 2 * r ^ (k + 2)) =
      (4 - 3 * r + r ^ 2) * r ^ 2 / (1 - r) ^ 3 := by
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hr; exact lt_irrefl 1 hr
  have hs0 : Summable fun k : ℕ ↦ r ^ k := summable_geometric_of_norm_lt_one hr
  have hs1 : Summable fun k : ℕ ↦ (k : ℝ) ^ 1 * r ^ k :=
    summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have hs2 : Summable fun k : ℕ ↦ (k : ℝ) ^ 2 * r ^ k :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hr
  have hT1 : (∑' k : ℕ, (k : ℝ) ^ 1 * r ^ k) = r / (1 - r) ^ 2 := by
    have hrec1 := one_sub_mul_tsum_pow_mul_geom (le_refl 1) hr
    have hrhs1 : (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 1 - (k : ℝ) ^ 1) * r ^ k) = (1 - r)⁻¹ := by
      refine (tsum_congr fun k ↦ ?_).trans (tsum_geometric_of_norm_lt_one hr)
      push_cast; ring
    rw [hrhs1] at hrec1
    refine mul_left_cancel₀ h1r ?_
    rw [hrec1]; field_simp [h1r]
  have hrec2 := one_sub_mul_tsum_pow_mul_geom (p := 2) (by omega) hr
  have hrhs2 : (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2 - (k : ℝ) ^ 2) * r ^ k) =
      2 * (r / (1 - r) ^ 2) + (1 - r)⁻¹ := by
    rw [← hT1, ← tsum_geometric_of_norm_lt_one hr, ← tsum_mul_left,
      ← (hs1.mul_left 2).tsum_add hs0]
    refine tsum_congr fun k ↦ by push_cast; ring
  rw [hrhs2] at hrec2
  have hT2 : (∑' n : ℕ, (n : ℝ) ^ 2 * r ^ n) = r * (1 + r) / (1 - r) ^ 3 := by
    refine mul_left_cancel₀ h1r ?_
    rw [hrec2]; field_simp [h1r]; ring
  rw [← hs2.sum_add_tsum_nat_add 2] at hT2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero, Nat.cast_one, one_pow,
    pow_one, one_mul] at hT2
  have htail : (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ 2 * r ^ (k + 2)) =
      r * (1 + r) / (1 - r) ^ 3 - r := by linarith
  rw [htail]; field_simp [h1r]; ring

/-- Exact identity $\sum_{n=2}^\infty n^3 r^n = \frac{(8 - 5r + 4r^2 - r^3) r^2}{(1 - r)^4}$ for
$|r| < 1$ (`main.tex:693`). -/
theorem tsum_cube_mul_pow_from_two {r : ℝ} (hr : ‖r‖ < 1) :
    (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ 3 * r ^ (k + 2)) =
      (8 - 5 * r + 4 * r ^ 2 - r ^ 3) * r ^ 2 / (1 - r) ^ 4 := by
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hr; exact lt_irrefl 1 hr
  have hs0 : Summable fun k : ℕ ↦ r ^ k := summable_geometric_of_norm_lt_one hr
  have hs1 : Summable fun k : ℕ ↦ (k : ℝ) ^ 1 * r ^ k :=
    summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have hs2 : Summable fun k : ℕ ↦ (k : ℝ) ^ 2 * r ^ k :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hr
  have hs3 : Summable fun k : ℕ ↦ (k : ℝ) ^ 3 * r ^ k :=
    summable_pow_mul_geometric_of_norm_lt_one 3 hr
  have hT1 : (∑' k : ℕ, (k : ℝ) ^ 1 * r ^ k) = r / (1 - r) ^ 2 := by
    have hrec1 := one_sub_mul_tsum_pow_mul_geom (le_refl 1) hr
    have hrhs1 : (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 1 - (k : ℝ) ^ 1) * r ^ k) = (1 - r)⁻¹ := by
      refine (tsum_congr fun k ↦ ?_).trans (tsum_geometric_of_norm_lt_one hr)
      push_cast; ring
    rw [hrhs1] at hrec1
    refine mul_left_cancel₀ h1r ?_
    rw [hrec1]; field_simp [h1r]
  have hT2 : (∑' k : ℕ, (k : ℝ) ^ 2 * r ^ k) = r * (1 + r) / (1 - r) ^ 3 := by
    have hrec2 := one_sub_mul_tsum_pow_mul_geom (p := 2) (by omega) hr
    have hrhs2 : (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2 - (k : ℝ) ^ 2) * r ^ k) =
        2 * (r / (1 - r) ^ 2) + (1 - r)⁻¹ := by
      rw [← hT1, ← tsum_geometric_of_norm_lt_one hr, ← tsum_mul_left,
        ← (hs1.mul_left 2).tsum_add hs0]
      refine tsum_congr fun k ↦ by push_cast; ring
    rw [hrhs2] at hrec2
    refine mul_left_cancel₀ h1r ?_
    rw [hrec2]; field_simp [h1r]; ring
  have hrec3 := one_sub_mul_tsum_pow_mul_geom (p := 3) (by omega) hr
  have hrhs3 : (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 3 - (k : ℝ) ^ 3) * r ^ k) =
      3 * (r * (1 + r) / (1 - r) ^ 3) + 3 * (r / (1 - r) ^ 2) + (1 - r)⁻¹ := by
    rw [← hT2, ← hT1, ← tsum_geometric_of_norm_lt_one hr, ← tsum_mul_left, ← tsum_mul_left,
      ← (hs2.mul_left 3).tsum_add (hs1.mul_left 3),
      ← ((hs2.mul_left 3).add (hs1.mul_left 3)).tsum_add hs0]
    refine tsum_congr fun k ↦ by push_cast; ring
  rw [hrhs3] at hrec3
  have hT3 : (∑' n : ℕ, (n : ℝ) ^ 3 * r ^ n) = r * (1 + 4 * r + r ^ 2) / (1 - r) ^ 4 := by
    refine mul_left_cancel₀ h1r ?_
    rw [hrec3]; field_simp [h1r]; ring
  rw [← hs3.sum_add_tsum_nat_add 2] at hT3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero, Nat.cast_one, one_pow,
    pow_one, one_mul] at hT3
  have htail : (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ 3 * r ^ (k + 2)) =
      r * (1 + 4 * r + r ^ 2) / (1 - r) ^ 4 - r := by linarith
  rw [htail]; field_simp [h1r]; ring

/-! ### Corollaries 3.4 and 3.5 ($R_1(\beta), R_2(\beta), R_3(\beta), R_4(\beta)$) -/

private lemma existsUnique_harmonicPowerRoot (c : ℕ → ℝ)
    (hc_nn : ∀ k : ℕ, 0 ≤ c k)
    {S : ℝ → ℝ} (hS_cont : ContinuousOn S (Ico (0 : ℝ) 1))
    (hS_eq : ∀ r ∈ Ico (0 : ℝ) 1, (∑' k : ℕ, c k * r ^ (k + 2)) = S r)
    (hsumm : ∀ r ∈ Ico (0 : ℝ) 1, Summable fun k : ℕ ↦ c k * r ^ (k + 2))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃! r : ℝ, r ∈ Ioo (0 : ℝ) 1 ∧ r + 2 * (1 - β) * S r - β = 0 := by
  let F : ℝ → ℝ := fun r ↦ r + 2 * (1 - β) * S r - β
  have hS_mono : MonotoneOn S (Ico (0 : ℝ) 1) := by
    intro x hx y hy hxy
    rw [← hS_eq x hx, ← hS_eq y hy]
    exact (hsumm x hx).tsum_le_tsum
      (fun k ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hxy (k + 2)) (hc_nn k))
      (hsumm y hy)
  have hF_smono : StrictMonoOn F (Ico (0 : ℝ) 1) := fun x hx y hy hxy ↦ by
    dsimp [F]
    have hSm := mul_le_mul_of_nonneg_left (hS_mono hx hy hxy.le) (by linarith : 0 ≤ 2 * (1 - β))
    linarith
  have hF_cont : ContinuousOn F (Ico (0 : ℝ) 1) :=
    (continuousOn_id.add (continuousOn_const.mul hS_cont)).sub continuousOn_const
  have hS0 : S 0 = 0 := by
    rw [← hS_eq 0 ⟨le_rfl, zero_lt_one⟩]
    have hz : ∀ k : ℕ, c k * (0 : ℝ) ^ (k + 2) = 0 := fun k ↦ by
      rw [zero_pow (by omega), mul_zero]
    simp only [hz, tsum_zero]
  have hF0 : F 0 < 0 := by dsimp [F]; rw [hS0]; linarith
  let r₁ : ℝ := (1 + β) / 2
  have hr₁_mem : r₁ ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [r₁]; linarith, by dsimp [r₁]; linarith⟩
  have hS_r1_nn : 0 ≤ S r₁ := by
    rw [← hS_eq r₁ ⟨hr₁_mem.1.le, hr₁_mem.2⟩]
    exact tsum_nonneg fun k ↦ mul_nonneg (hc_nn k) (pow_nonneg hr₁_mem.1.le _)
  have hFr1 : 0 < F r₁ := by
    dsimp [F, r₁]; nlinarith
  obtain ⟨R, hR_icc, hFR⟩ := intermediate_value_Icc hr₁_mem.1.le
    (hF_cont.mono fun x hx ↦ ⟨hx.1, lt_of_le_of_lt hx.2 hr₁_mem.2⟩) ⟨hF0.le, hFr1.le⟩
  have hR0 : 0 < R := lt_of_le_of_ne hR_icc.1 fun h ↦ by subst h; linarith
  have hR1 : R < 1 := lt_of_le_of_lt hR_icc.2 hr₁_mem.2
  refine ⟨R, ⟨⟨hR0, hR1⟩, hFR⟩, fun y ⟨hy_mem, hFy⟩ ↦ ?_⟩
  rcases lt_trichotomy y R with hlt | rfl | hgt
  · have := hF_smono ⟨hy_mem.1.le, hy_mem.2⟩ ⟨hR0.le, hR1⟩ hlt; linarith
  · rfl
  · have := hF_smono ⟨hR0.le, hR1⟩ ⟨hy_mem.1.le, hy_mem.2⟩ hgt; linarith

private lemma harmonic_power_series_bohr_le (c : ℕ → ℝ) (hc_nn : ∀ k : ℕ, 0 ≤ c k)
    {β R r : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {S : ℝ} (hR0 : 0 ≤ R) (hr0 : 0 ≤ r) (hr : r ≤ R)
    (hsR : Summable fun k : ℕ ↦ c k * R ^ (k + 2))
    (hS_eq : (∑' k : ℕ, c k * R ^ (k + 2)) = S)
    (hroot : R + 2 * (1 - β) * S - β = 0)
    {h g : ℂ → ℂ} (hf : InClassGtilde0 β h g)
    (hnc : (harmEval h g '' ball (0 : ℂ) 1)ᶜ.Nonempty) :
    r + (∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (k + 2)‖ +
        ‖Complex.taylorCoeffAtZero g (k + 2)‖) * c k * r ^ (k + 2)) ≤
      boundaryDist (harmEval h g '' ball (0 : ℂ) 1) (harmEval h g 0) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hts_le : (∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (k + 2)‖ +
        ‖Complex.taylorCoeffAtZero g (k + 2)‖) * c k * r ^ (k + 2)) ≤ 2 * (1 - β) * S := by
    rw [← hS_eq, ← tsum_mul_left]
    refine Real.tsum_le_of_sum_range_le
      (fun k ↦ mul_nonneg (mul_nonneg (by positivity) (hc_nn k)) (pow_nonneg hr0 _)) fun K ↦ ?_
    refine (Finset.sum_le_sum (g := fun k ↦ 2 * (1 - β) * (c k * R ^ (k + 2))) fun k _ ↦ ?_).trans
      ((hsR.mul_left (2 * (1 - β))).sum_le_tsum (Finset.range K) fun k _ ↦
        mul_nonneg (by positivity) (mul_nonneg (hc_nn k) (pow_nonneg hR0 _)))
    have hc := harmonic_coeff_sum_le hf (n := k + 2) (by omega)
    have hp := pow_le_pow_left₀ hr0 hr (k + 2)
    calc (‖Complex.taylorCoeffAtZero h (k + 2)‖ +
          ‖Complex.taylorCoeffAtZero g (k + 2)‖) * c k * r ^ (k + 2)
        ≤ (2 * (1 - β)) * c k * R ^ (k + 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hc (hc_nn k)) hp (pow_nonneg hr0 _)
            (mul_nonneg (by positivity) (hc_nn k))
      _ = 2 * (1 - β) * (c k * R ^ (k + 2)) := by ring
  have hbd := beta_le_boundaryDist hβ0.le hf hnc
  linarith

private lemma harmonic_power_series_sharp_aux (c : ℕ → ℝ) (hc_nn : ∀ k : ℕ, 0 ≤ c k)
    {S : ℝ → ℝ} {β R r : ℝ} (hβ_ge : 1 / 3 ≤ β) (hβ1 : β < 1)
    (hr_gt : R < r) (hr1 : r < 1)
    (hsumm : ∀ x : ℝ, ‖x‖ < 1 → Summable fun k : ℕ ↦ c k * x ^ (k + 2))
    (hS_eq : ∀ x : ℝ, ‖x‖ < 1 → (∑' k : ℕ, c k * x ^ (k + 2)) = S x)
    (hR_spec : R ∈ Ioo (0 : ℝ) 1 ∧ R + 2 * (1 - β) * S R - β = 0) :
    let h := extremalHarmonicH β
    InClassGtilde0 β h 0 ∧ (harmEval h 0 '' ball (0 : ℂ) 1)ᶜ.Nonempty ∧
      boundaryDist (harmEval h 0 '' ball (0 : ℂ) 1) (harmEval h 0 0) <
        r + ∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (k + 2)‖ +
          ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (k + 2)‖) * c k * r ^ (k + 2) := by
  intro h
  obtain ⟨hR_mem, hroot⟩ := hR_spec
  obtain ⟨_, hnc, hbd⟩ := extremalHarmonic_boundaryDist_eq_beta hβ_ge hβ1
  have hr0 : 0 < r := lt_trans hR_mem.1 hr_gt
  have hR0 : 0 < R := hR_mem.1
  have hRN : ‖R‖ < 1 := by rw [Real.norm_of_nonneg hR0.le]; exact hR_mem.2
  have hr_n : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0.le]; exact hr1
  have hsr := hsumm r hr_n
  have hSR_eq := hS_eq R hRN
  have hSr_eq := hS_eq r hr_n
  refine ⟨extremalHarmonicH_inClassGtilde0 hβ1, hnc, ?_⟩
  rw [hbd]
  have hts_eq : (∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (k + 2)‖ +
        ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (k + 2)‖) * c k * r ^ (k + 2)) =
      2 * (1 - β) * S r := by
    rw [← hSr_eq, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have h0 : Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (k + 2) = 0 :=
      (Complex.taylorCoeffAtZero_const 0 (k + 2)).trans (ite_self _)
    rw [taylorCoeff_extremalHarmonicH, ite_eq_right (by omega), ite_eq_right (by omega),
      h0, norm_zero, add_zero, Complex.norm_of_nonneg (by linarith : 0 ≤ 2 * (1 - β))]
    ring
  rw [hts_eq]
  have hmono_S : S R ≤ S r := by
    rw [← hSR_eq, ← hSr_eq]
    refine Real.tsum_le_of_sum_range_le
      (fun k ↦ mul_nonneg (hc_nn k) (pow_nonneg hR0.le _)) fun K ↦
      (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hR0.le hr_gt.le (k + 2)) (hc_nn k)).trans
        (hsr.sum_le_tsum (Finset.range K) fun k _ ↦
          mul_nonneg (hc_nn k) (pow_nonneg hr0.le _))
  nlinarith

/-- Existence and uniqueness of $R_1(\beta) \in (0, 1)$ solving
$r + 2(1 - \beta) \frac{(3 - 2r) r^2}{(1 - r)^2} - \beta = 0$ for $0 < \beta < 1$
(Corollary 3.4, `main.tex:687`). -/
theorem existsUnique_harmonicR1Radius {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃! r : ℝ, r ∈ Ioo (0 : ℝ) 1 ∧
      r + 2 * (1 - β) * ((3 - 2 * r) * r ^ 2 / (1 - r) ^ 2) - β = 0 := by
  refine existsUnique_harmonicPowerRoot (fun k ↦ ((k + 3 : ℕ) : ℝ)) (fun _ ↦ by positivity)
    (fun x hx ↦ ContinuousAt.continuousWithinAt
      (by fun_prop (disch := exact pow_ne_zero _ (by linarith [hx.2]))))
    (fun r hr ↦ tsum_succ_mul_pow_from_two (by rw [Real.norm_of_nonneg hr.1]; exact hr.2))
    (fun r hr ↦ summable_succ_mul_geom_add_two (by rw [Real.norm_of_nonneg hr.1]; exact hr.2))
    hβ0 hβ1

/-- The radius $R_1(\beta) \in (0, 1)$ from Corollary 3.4 (`main.tex:685–688`). -/
noncomputable def harmonicR1Radius (β : ℝ) : ℝ :=
  if h : 0 < β ∧ β < 1 then (existsUnique_harmonicR1Radius h.1 h.2).choose else 0

theorem harmonicR1Radius_def (β : ℝ) :
    harmonicR1Radius β =
      if h : 0 < β ∧ β < 1 then (existsUnique_harmonicR1Radius h.1 h.2).choose else 0 := by
  rw [harmonicR1Radius]

theorem harmonicR1Radius_spec {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    harmonicR1Radius β ∈ Ioo (0 : ℝ) 1 ∧
      harmonicR1Radius β + 2 * (1 - β) *
        ((3 - 2 * harmonicR1Radius β) * harmonicR1Radius β ^ 2 /
          (1 - harmonicR1Radius β) ^ 2) - β = 0 := by
  rw [harmonicR1Radius_def, dite_eq_left ⟨hβ0, hβ1⟩]
  exact (existsUnique_harmonicR1Radius hβ0 hβ1).choose_spec.1

/-- **Corollary 3.4** (`main.tex:680–690`, for $0 < \beta < 1$):
$r + \sum_{n=2}^\infty (|a_n| + |b_n|) (n + 1) r^n \le d(f(0), \partial f(\mathbb{D}))$ for
$0 \le r \le R_1(\beta)$. -/
theorem harmonic_cor_3_13_bohr_ineq {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {h g : ℂ → ℂ} (hf : InClassGtilde0 β h g)
    (hnc : (harmEval h g '' ball (0 : ℂ) 1)ᶜ.Nonempty)
    (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ harmonicR1Radius β) :
    r + (∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (k + 2)‖ + ‖Complex.taylorCoeffAtZero g (k + 2)‖) *
        ((k + 3 : ℕ) : ℝ) * r ^ (k + 2)) ≤
      boundaryDist (harmEval h g '' ball (0 : ℂ) 1) (harmEval h g 0) := by
  obtain ⟨hR_mem, hR_eq⟩ := harmonicR1Radius_spec hβ0 hβ1
  have hRN : ‖harmonicR1Radius β‖ < 1 := by
    rw [Real.norm_of_nonneg hR_mem.1.le]; exact hR_mem.2
  exact harmonic_power_series_bohr_le (fun k ↦ ((k + 3 : ℕ) : ℝ)) (fun _ ↦ by positivity)
    hβ0 hβ1 hR_mem.1.le hr0 hr (summable_succ_mul_geom_add_two hRN)
    (tsum_succ_mul_pow_from_two hRN) hR_eq hf hnc

/-- **Sharpness of $R_1(\beta)$ in Corollary 3.4 for $\frac{1}{3} \le \beta < 1$**. -/
theorem harmonic_cor_3_13_sharp {β : ℝ} (r : ℝ) (hβ_ge : 1 / 3 ≤ β) (hβ1 : β < 1)
    (hr_gt : harmonicR1Radius β < r) (hr1 : r < 1) :
    let h := extremalHarmonicH β
    InClassGtilde0 β h 0 ∧ (harmEval h 0 '' ball (0 : ℂ) 1)ᶜ.Nonempty ∧
      boundaryDist (harmEval h 0 '' ball (0 : ℂ) 1) (harmEval h 0 0) <
        r + ∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (k + 2)‖ +
          ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (k + 2)‖) * ((k + 3 : ℕ) : ℝ) *
          r ^ (k + 2) := by
  exact harmonic_power_series_sharp_aux (fun k ↦ ((k + 3 : ℕ) : ℝ)) (fun _ ↦ by positivity)
    hβ_ge hβ1 hr_gt hr1 (fun _ ↦ summable_succ_mul_geom_add_two)
    (fun _ ↦ tsum_succ_mul_pow_from_two) (harmonicR1Radius_spec (by linarith) hβ1)

/-- **Root non-existence at $\beta = 0$ in Corollaries 3.4 and 3.5** (`main.tex:681, 697`):
at $\beta = 0$, $r + 2(1 - 0) \frac{(3 - 2r) r^2}{(1 - r)^2} - 0 > 0$ for every $r \in (0, 1)$, so
no root exists in $(0, 1)$. -/
theorem harmonic_cor_3_13_no_root_beta_zero :
    ¬ ∃ r ∈ Ioo (0 : ℝ) 1,
      r + 2 * (1 - (0 : ℝ)) * ((3 - 2 * r) * r ^ 2 / (1 - r) ^ 2) - 0 = 0 := by
  rintro ⟨r, hr, heq⟩
  have h1 : 0 < (3 - 2 * r) * r ^ 2 / (1 - r) ^ 2 :=
    div_pos (mul_pos (by linarith [hr.2]) (sq_pos_of_pos hr.1)) (sq_pos_of_pos (by linarith [hr.2]))
  linarith [hr.1]

/-- Existence and uniqueness of the repaired radius $R_2(\beta) \in (0, 1)$ solving
$r + 2(1 - \beta) \frac{(2 - r) r^2}{(1 - r)^2} - \beta = 0$ for $0 < \beta < 1$
(Corollary 3.5(i), repairing `main.tex:701`). -/
theorem existsUnique_harmonicR2Radius {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃! r : ℝ, r ∈ Ioo (0 : ℝ) 1 ∧
      r + 2 * (1 - β) * ((2 - r) * r ^ 2 / (1 - r) ^ 2) - β = 0 := by
  refine existsUnique_harmonicPowerRoot (fun k ↦ ((k + 2 : ℕ) : ℝ)) (fun _ ↦ by positivity)
    (fun x hx ↦ ContinuousAt.continuousWithinAt
      (by fun_prop (disch := exact pow_ne_zero _ (by linarith [hx.2]))))
    (fun r hr ↦ tsum_mul_pow_from_two (by rw [Real.norm_of_nonneg hr.1]; exact hr.2))
    (fun r hr ↦ summable_mul_geom_add_two (by rw [Real.norm_of_nonneg hr.1]; exact hr.2))
    hβ0 hβ1

/-- The repaired radius $R_2(\beta) \in (0, 1)$ for Corollary 3.5(i) ($\alpha = 1$). -/
noncomputable def harmonicR2Radius (β : ℝ) : ℝ :=
  if h : 0 < β ∧ β < 1 then (existsUnique_harmonicR2Radius h.1 h.2).choose else 0

theorem harmonicR2Radius_def (β : ℝ) :
    harmonicR2Radius β =
      if h : 0 < β ∧ β < 1 then (existsUnique_harmonicR2Radius h.1 h.2).choose else 0 := by
  rw [harmonicR2Radius]

theorem harmonicR2Radius_spec {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    harmonicR2Radius β ∈ Ioo (0 : ℝ) 1 ∧
      harmonicR2Radius β + 2 * (1 - β) *
        ((2 - harmonicR2Radius β) * harmonicR2Radius β ^ 2 /
          (1 - harmonicR2Radius β) ^ 2) - β = 0 := by
  rw [harmonicR2Radius_def, dite_eq_left ⟨hβ0, hβ1⟩]
  exact (existsUnique_harmonicR2Radius hβ0 hβ1).choose_spec.1

/-- **Corollary 3.5(i)** (`main.tex:699–703`, $\alpha = 1$, repaired root $R_2(\beta)$):
$r + \sum_{n=2}^\infty (|a_n| + |b_n|) n r^n \le d(f(0), \partial f(\mathbb{D}))$ for
$0 \le r \le R_2(\beta)$. -/
theorem harmonic_cor_3_14_i_bohr_ineq {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {h g : ℂ → ℂ} (hf : InClassGtilde0 β h g)
    (hnc : (harmEval h g '' ball (0 : ℂ) 1)ᶜ.Nonempty)
    (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ harmonicR2Radius β) :
    r + (∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (k + 2)‖ + ‖Complex.taylorCoeffAtZero g (k + 2)‖) *
        ((k + 2 : ℕ) : ℝ) * r ^ (k + 2)) ≤
      boundaryDist (harmEval h g '' ball (0 : ℂ) 1) (harmEval h g 0) := by
  obtain ⟨hR_mem, hR_eq⟩ := harmonicR2Radius_spec hβ0 hβ1
  have hRN : ‖harmonicR2Radius β‖ < 1 := by
    rw [Real.norm_of_nonneg hR_mem.1.le]; exact hR_mem.2
  exact harmonic_power_series_bohr_le (fun k ↦ ((k + 2 : ℕ) : ℝ)) (fun _ ↦ by positivity)
    hβ0 hβ1 hR_mem.1.le hr0 hr (summable_mul_geom_add_two hRN)
    (tsum_mul_pow_from_two hRN) hR_eq hf hnc

/-- **Sharpness of repaired $R_2(\beta)$ in Corollary 3.5(i) for $\frac{1}{3} \le \beta < 1$**. -/
theorem harmonic_cor_3_14_i_sharp {β : ℝ} (r : ℝ) (hβ_ge : 1 / 3 ≤ β) (hβ1 : β < 1)
    (hr_gt : harmonicR2Radius β < r) (hr1 : r < 1) :
    let h := extremalHarmonicH β
    InClassGtilde0 β h 0 ∧ (harmEval h 0 '' ball (0 : ℂ) 1)ᶜ.Nonempty ∧
      boundaryDist (harmEval h 0 '' ball (0 : ℂ) 1) (harmEval h 0 0) <
        r + ∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (k + 2)‖ +
          ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (k + 2)‖) * ((k + 2 : ℕ) : ℝ) *
          r ^ (k + 2) := by
  exact harmonic_power_series_sharp_aux (fun k ↦ ((k + 2 : ℕ) : ℝ)) (fun _ ↦ by positivity)
    hβ_ge hβ1 hr_gt hr1 (fun _ ↦ summable_mul_geom_add_two)
    (fun _ ↦ tsum_mul_pow_from_two) (harmonicR2Radius_spec (by linarith) hβ1)

/-- **Non-sharpness of the printed root in Corollary 3.5(i)** (`main.tex:701`):
for every $0 < \beta < 1$, any root $r_{\mathrm{lit}} \in (0, 1)$ of the printed equation
$r + 2(1 - \beta)\frac{(2 - r)r}{(1 - r)^2} - \beta = 0$ satisfies $r_{\mathrm{lit}} <
\text{harmonicR2Radius } \beta$, so the inequality of Corollary 3.5(i) continues to hold strictly
past $r_{\mathrm{lit}}$ up to `harmonicR2Radius β`. -/
theorem cor_3_14_i_literal_root_not_sharp {β r_lit : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hr_lit_mem : r_lit ∈ Ioo (0 : ℝ) 1)
    (hr_lit_eq : r_lit + 2 * (1 - β) * ((2 - r_lit) * r_lit / (1 - r_lit) ^ 2) - β = 0) :
    r_lit < harmonicR2Radius β := by
  obtain ⟨hR_mem, hR_eq⟩ := harmonicR2Radius_spec hβ0 hβ1
  have hR0 : 0 < harmonicR2Radius β := hR_mem.1
  have hrl0 : 0 < r_lit := hr_lit_mem.1
  by_contra hge
  push Not at hge
  have h1 : (2 - harmonicR2Radius β) * harmonicR2Radius β ^ 2 / (1 - harmonicR2Radius β) ^ 2 ≤
      (2 - r_lit) * r_lit ^ 2 / (1 - r_lit) ^ 2 := by
    have hRN : ‖harmonicR2Radius β‖ < 1 := by
      rw [Real.norm_of_nonneg hR0.le]; exact hR_mem.2
    have hRL : ‖r_lit‖ < 1 := by rw [Real.norm_of_nonneg hrl0.le]; exact hr_lit_mem.2
    rw [← tsum_mul_pow_from_two hRN, ← tsum_mul_pow_from_two hRL]
    have hsl := summable_mul_geom_add_two hRL
    refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun K ↦
      (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hR0.le hge (k + 2)) (by positivity)).trans
        (hsl.sum_le_tsum (Finset.range K) fun _ _ ↦ by positivity)
  have h2 : (2 - r_lit) * r_lit ^ 2 / (1 - r_lit) ^ 2 <
      (2 - r_lit) * r_lit / (1 - r_lit) ^ 2 := by
    refine div_lt_div_of_pos_right ?_ (sq_pos_of_pos (by linarith [hr_lit_mem.2]))
    have hpos : 0 < (2 - r_lit) * r_lit := mul_pos (by linarith [hr_lit_mem.2]) hrl0
    nlinarith [hr_lit_mem.2]
  nlinarith

/-- Existence and uniqueness of $R_3(\beta) \in (0, 1)$ solving
$r + 2(1 - \beta) \frac{(4 - 3r + r^2) r^2}{(1 - r)^3} - \beta = 0$ for $0 < \beta < 1$
(Corollary 3.5(ii), `main.tex:705`). -/
theorem existsUnique_harmonicR3Radius {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃! r : ℝ, r ∈ Ioo (0 : ℝ) 1 ∧
      r + 2 * (1 - β) * ((4 - 3 * r + r ^ 2) * r ^ 2 / (1 - r) ^ 3) - β = 0 := by
  refine existsUnique_harmonicPowerRoot (fun k ↦ ((k + 2 : ℕ) : ℝ) ^ 2) (fun _ ↦ by positivity)
    (fun x hx ↦ ContinuousAt.continuousWithinAt
      (by fun_prop (disch := exact pow_ne_zero _ (by linarith [hx.2]))))
    (fun r hr ↦ tsum_sq_mul_pow_from_two (by rw [Real.norm_of_nonneg hr.1]; exact hr.2))
    (fun r hr ↦ summable_pow_mul_geom_add_two 2 (by rw [Real.norm_of_nonneg hr.1]; exact hr.2))
    hβ0 hβ1

/-- The radius $R_3(\beta) \in (0, 1)$ from Corollary 3.5(ii) ($\alpha = 2$). -/
noncomputable def harmonicR3Radius (β : ℝ) : ℝ :=
  if h : 0 < β ∧ β < 1 then (existsUnique_harmonicR3Radius h.1 h.2).choose else 0

theorem harmonicR3Radius_def (β : ℝ) :
    harmonicR3Radius β =
      if h : 0 < β ∧ β < 1 then (existsUnique_harmonicR3Radius h.1 h.2).choose else 0 := by
  rw [harmonicR3Radius]

theorem harmonicR3Radius_spec {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    harmonicR3Radius β ∈ Ioo (0 : ℝ) 1 ∧
      harmonicR3Radius β + 2 * (1 - β) *
        ((4 - 3 * harmonicR3Radius β + harmonicR3Radius β ^ 2) * harmonicR3Radius β ^ 2 /
          (1 - harmonicR3Radius β) ^ 3) - β = 0 := by
  rw [harmonicR3Radius_def, dite_eq_left ⟨hβ0, hβ1⟩]
  exact (existsUnique_harmonicR3Radius hβ0 hβ1).choose_spec.1

/-- **Corollary 3.5(ii)** (`main.tex:704–708`, $\alpha = 2$, for $0 < \beta < 1$):
$r + \sum_{n=2}^\infty (|a_n| + |b_n|) n^2 r^n \le d(f(0), \partial f(\mathbb{D}))$ for
$0 \le r \le R_3(\beta)$. -/
theorem harmonic_cor_3_14_ii_bohr_ineq {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {h g : ℂ → ℂ} (hf : InClassGtilde0 β h g)
    (hnc : (harmEval h g '' ball (0 : ℂ) 1)ᶜ.Nonempty)
    (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ harmonicR3Radius β) :
    r + (∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (k + 2)‖ + ‖Complex.taylorCoeffAtZero g (k + 2)‖) *
        ((k + 2 : ℕ) : ℝ) ^ 2 * r ^ (k + 2)) ≤
      boundaryDist (harmEval h g '' ball (0 : ℂ) 1) (harmEval h g 0) := by
  obtain ⟨hR_mem, hR_eq⟩ := harmonicR3Radius_spec hβ0 hβ1
  have hRN : ‖harmonicR3Radius β‖ < 1 := by
    rw [Real.norm_of_nonneg hR_mem.1.le]; exact hR_mem.2
  exact harmonic_power_series_bohr_le (fun k ↦ ((k + 2 : ℕ) : ℝ) ^ 2) (fun _ ↦ by positivity)
    hβ0 hβ1 hR_mem.1.le hr0 hr (summable_pow_mul_geom_add_two 2 hRN)
    (tsum_sq_mul_pow_from_two hRN) hR_eq hf hnc

/-- **Sharpness of $R_3(\beta)$ in Corollary 3.5(ii) for $\frac{1}{3} \le \beta < 1$**. -/
theorem harmonic_cor_3_14_ii_sharp {β : ℝ} (r : ℝ) (hβ_ge : 1 / 3 ≤ β) (hβ1 : β < 1)
    (hr_gt : harmonicR3Radius β < r) (hr1 : r < 1) :
    let h := extremalHarmonicH β
    InClassGtilde0 β h 0 ∧ (harmEval h 0 '' ball (0 : ℂ) 1)ᶜ.Nonempty ∧
      boundaryDist (harmEval h 0 '' ball (0 : ℂ) 1) (harmEval h 0 0) <
        r + ∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (k + 2)‖ +
          ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (k + 2)‖) * ((k + 2 : ℕ) : ℝ) ^ 2 *
          r ^ (k + 2) := by
  exact harmonic_power_series_sharp_aux (fun k ↦ ((k + 2 : ℕ) : ℝ) ^ 2) (fun _ ↦ by positivity)
    hβ_ge hβ1 hr_gt hr1 (fun _ ↦ summable_pow_mul_geom_add_two 2)
    (fun _ ↦ tsum_sq_mul_pow_from_two) (harmonicR3Radius_spec (by linarith) hβ1)

/-- Existence and uniqueness of $R_4(\beta) \in (0, 1)$ solving
$r + 2(1 - \beta) \frac{(8 - 5r + 4r^2 - r^3) r^2}{(1 - r)^4} - \beta = 0$ for $0 < \beta < 1$
(Corollary 3.5(iii), `main.tex:711`). -/
theorem existsUnique_harmonicR4Radius {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃! r : ℝ, r ∈ Ioo (0 : ℝ) 1 ∧
      r + 2 * (1 - β) * ((8 - 5 * r + 4 * r ^ 2 - r ^ 3) * r ^ 2 / (1 - r) ^ 4) - β = 0 := by
  refine existsUnique_harmonicPowerRoot (fun k ↦ ((k + 2 : ℕ) : ℝ) ^ 3) (fun _ ↦ by positivity)
    (fun x hx ↦ ContinuousAt.continuousWithinAt
      (by fun_prop (disch := exact pow_ne_zero _ (by linarith [hx.2]))))
    (fun r hr ↦ tsum_cube_mul_pow_from_two (by rw [Real.norm_of_nonneg hr.1]; exact hr.2))
    (fun r hr ↦ summable_pow_mul_geom_add_two 3 (by rw [Real.norm_of_nonneg hr.1]; exact hr.2))
    hβ0 hβ1

/-- The radius $R_4(\beta) \in (0, 1)$ from Corollary 3.5(iii) ($\alpha = 3$). -/
noncomputable def harmonicR4Radius (β : ℝ) : ℝ :=
  if h : 0 < β ∧ β < 1 then (existsUnique_harmonicR4Radius h.1 h.2).choose else 0

theorem harmonicR4Radius_def (β : ℝ) :
    harmonicR4Radius β =
      if h : 0 < β ∧ β < 1 then (existsUnique_harmonicR4Radius h.1 h.2).choose else 0 := by
  rw [harmonicR4Radius]

theorem harmonicR4Radius_spec {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    harmonicR4Radius β ∈ Ioo (0 : ℝ) 1 ∧
      harmonicR4Radius β + 2 * (1 - β) *
        ((8 - 5 * harmonicR4Radius β + 4 * harmonicR4Radius β ^ 2 -
          harmonicR4Radius β ^ 3) *
          harmonicR4Radius β ^ 2 / (1 - harmonicR4Radius β) ^ 4) - β = 0 := by
  rw [harmonicR4Radius_def, dite_eq_left ⟨hβ0, hβ1⟩]
  exact (existsUnique_harmonicR4Radius hβ0 hβ1).choose_spec.1

/-- **Corollary 3.5(iii)** (`main.tex:709–714`, $\alpha = 3$, for $0 < \beta < 1$):
$r + \sum_{n=2}^\infty (|a_n| + |b_n|) n^3 r^n \le d(f(0), \partial f(\mathbb{D}))$ for
$0 \le r \le R_4(\beta)$. -/
theorem harmonic_cor_3_14_iii_bohr_ineq {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {h g : ℂ → ℂ} (hf : InClassGtilde0 β h g)
    (hnc : (harmEval h g '' ball (0 : ℂ) 1)ᶜ.Nonempty)
    (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ harmonicR4Radius β) :
    r + (∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (k + 2)‖ + ‖Complex.taylorCoeffAtZero g (k + 2)‖) *
        ((k + 2 : ℕ) : ℝ) ^ 3 * r ^ (k + 2)) ≤
      boundaryDist (harmEval h g '' ball (0 : ℂ) 1) (harmEval h g 0) := by
  obtain ⟨hR_mem, hR_eq⟩ := harmonicR4Radius_spec hβ0 hβ1
  have hRN : ‖harmonicR4Radius β‖ < 1 := by
    rw [Real.norm_of_nonneg hR_mem.1.le]; exact hR_mem.2
  exact harmonic_power_series_bohr_le (fun k ↦ ((k + 2 : ℕ) : ℝ) ^ 3) (fun _ ↦ by positivity)
    hβ0 hβ1 hR_mem.1.le hr0 hr (summable_pow_mul_geom_add_two 3 hRN)
    (tsum_cube_mul_pow_from_two hRN) hR_eq hf hnc

/-- **Sharpness of $R_4(\beta)$ in Corollary 3.5(iii) for $\frac{1}{3} \le \beta < 1$**. -/
theorem harmonic_cor_3_14_iii_sharp {β : ℝ} (r : ℝ) (hβ_ge : 1 / 3 ≤ β) (hβ1 : β < 1)
    (hr_gt : harmonicR4Radius β < r) (hr1 : r < 1) :
    let h := extremalHarmonicH β
    InClassGtilde0 β h 0 ∧ (harmEval h 0 '' ball (0 : ℂ) 1)ᶜ.Nonempty ∧
      boundaryDist (harmEval h 0 '' ball (0 : ℂ) 1) (harmEval h 0 0) <
        r + ∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (k + 2)‖ +
          ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (k + 2)‖) * ((k + 2 : ℕ) : ℝ) ^ 3 *
          r ^ (k + 2) := by
  exact harmonic_power_series_sharp_aux (fun k ↦ ((k + 2 : ℕ) : ℝ) ^ 3) (fun _ ↦ by positivity)
    hβ_ge hβ1 hr_gt hr1 (fun _ ↦ summable_pow_mul_geom_add_two 3)
    (fun _ ↦ tsum_cube_mul_pow_from_two) (harmonicR4Radius_spec (by linarith) hβ1)

end BasisSequenceHarmonicBohr

end Papers.arxiv_2308_13188
