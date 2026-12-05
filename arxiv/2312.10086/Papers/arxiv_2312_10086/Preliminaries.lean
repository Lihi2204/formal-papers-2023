module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Houssine Zine, El Mehdi Lotfi, Delfim F. M.
   Torres, Noura Yousfi, "A Necessary Optimality Condition for Extended Weighted Generalized
   Fractional Optimal Control Problems", arXiv:2312.10086, https://arxiv.org/abs/2312.10086,
   DOI: https://doi.org/10.1016/j.rico.2023.100356. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.WeightedGeneralized

/-!
# Preliminaries on Weighted Generalized Fractional Operators and $L^p$–$L^q$ Duality

Formalizes Section 2 of `arXiv:2312.10086v1` (*A Necessary Optimality
Condition for Extended Weighted Generalized Fractional Optimal Control Problems*):

- **Normalization weights** (`\label{sec:02}`, lines 176–182): definitional identities and algebraic
  relations for `MeasureTheory.genFracPhi`, `MeasureTheory.genFracPsi`, and
  `MeasureTheory.genFracMu`.
- **Canonical carriers imported** from
  `PaperLib.Analysis.FractionalCalculus.WeightedGeneralized`:
  real interval Sobolev space `MeasureTheory.MemIntervalH1`; left- and right-weighted
  Riemann–Liouville and generalized nonsingular-kernel fractional integrals and derivatives
  (`MeasureTheory.leftWeightedRLIntegral`, `MeasureTheory.rightWeightedRLIntegral`,
  `MeasureTheory.leftWeightedGenFracIntegral`, `MeasureTheory.rightWeightedGenFracIntegral`,
  `MeasureTheory.leftWeightedGenFracDeriv`, `MeasureTheory.rightWeightedGenFracDeriv`); and
  weighted generalized fractional integration by parts
  `MeasureTheory.integral_mul_rightWeightedGenFracDeriv` and
  `MeasureTheory.integral_mul_leftWeightedGenFracDeriv`.
- **Mittag–Leffler real power series**:
  `Papers.arxiv_2312_10086.mittagLefflerOne_eq_tsum_pow_div_Gamma`.
- **Remark 1 ($L^p$–$L^q$ Hölder pairing and state/costate $L^2$ regularity)**:
  `Papers.arxiv_2312_10086.integrableOn_mul_of_memLp_holderConjugate`,
  `Papers.arxiv_2312_10086.intervalIntegrable_mul_of_memLp_holderConjugate`,
  `Papers.arxiv_2312_10086.memLp_two_of_absolutelyContinuousOnInterval`,
  `Papers.arxiv_2312_10086.intervalIntegrable_mul_of_memIntervalH1_of_ac`,
  `Papers.arxiv_2312_10086.intervalIntegrable_ac_mul_leftWeightedGenFracDeriv`,
  `Papers.arxiv_2312_10086.intervalIntegrable_memIntervalH1_mul_rightWeightedGenFracDeriv`, and
  `Papers.arxiv_2312_10086.integral_ac_mul_leftWeightedGenFracDeriv`.

## Main declarations

- `Papers.arxiv_2312_10086.genFracPhi_eq`
- `Papers.arxiv_2312_10086.genFracPsi_eq`
- `Papers.arxiv_2312_10086.genFracMu_eq`
- `Papers.arxiv_2312_10086.mittagLefflerOne_eq_tsum_pow_div_Gamma`
- `Papers.arxiv_2312_10086.integrableOn_mul_of_memLp_holderConjugate`
- `Papers.arxiv_2312_10086.intervalIntegrable_mul_of_memLp_holderConjugate`
- `Papers.arxiv_2312_10086.memLp_two_of_absolutelyContinuousOnInterval`
- `Papers.arxiv_2312_10086.intervalIntegrable_mul_of_memIntervalH1_of_ac`
- `Papers.arxiv_2312_10086.intervalIntegrable_ac_mul_leftWeightedGenFracDeriv`
- `Papers.arxiv_2312_10086.intervalIntegrable_memIntervalH1_mul_rightWeightedGenFracDeriv`
- `Papers.arxiv_2312_10086.integral_ac_mul_leftWeightedGenFracDeriv`

## Source correspondence

- `main.tex` (`\label{sec:02}`, lines 169–273):
  - Normalization weights (`\phi`, `\psi`, `\mu_\alpha`, lines 176–182):
    `genFracPhi_eq`, `genFracPsi_eq`, `genFracMu_eq`, `genFracPhi_zero_eq_one`,
    `genFracPsi_div_phi`, `genFracPhi_mul_mu`.
  - Sobolev space $H^1(a, b)$ (lines 184–187), Definitions 1–2 (`\label{NGDR:g}`, lines
    189–245), and Theorem 1 (`\label{GIBP}`, lines 247–260): instantiated directly via canonical
    carriers
    in `PaperLib.Analysis.FractionalCalculus.WeightedGeneralized`.
  - `\label{mitag}` (line 203): `mittagLefflerOne_eq_tsum_pow_div_Gamma`.
  - Remark 1 (lines 262–272): `integrableOn_mul_of_memLp_holderConjugate`,
    `intervalIntegrable_mul_of_memLp_holderConjugate`,
    `memLp_two_of_absolutelyContinuousOnInterval`,
    `intervalIntegrable_mul_of_memIntervalH1_of_ac`,
    `intervalIntegrable_ac_mul_leftWeightedGenFracDeriv`,
    `intervalIntegrable_memIntervalH1_mul_rightWeightedGenFracDeriv`, and
    `integral_ac_mul_leftWeightedGenFracDeriv`.

## Formalization Notes

- **Formalization note on Definition 2 (`\label{NGI:d}`, line 242)**: In the right-weighted
  Riemann–Liouville fractional integral formula (line 242), the source prints $(x - s)^{\beta - 1}$
  instead of $(s - x)^{\beta - 1}$ on $s \in (x, b)$, whereas line 229 uses $(s - x)^\beta$.
  `MeasureTheory.rightWeightedRLIntegral` uses the standard positive kernel $(s - x)^{\beta - 1}$.
- **Formalization note on Theorem 1 (`\label{GIBP}`, line 249) and Remark 1 (lines 262–272)**:
  Theorem 1 states $\omega \in C^1(a, b)$ with $\omega > 0$ (while Definitions 1 and 2 state
  $w \in C^1([a, b])$ with $w > 0$), and Remark 1 justifies pairing an $H^1(a, b)$ state variation
  with an absolutely continuous costate $\lambda$ via $H^1 \subseteq L^2$ and
  $AC([a, b]) \subseteq L^2$. On bounded closed intervals $[a, b]$, absolute continuity of
  $\lambda$ gives continuity on $[a, b]$ rather than $\lambda' \in L^2$, so $\lambda / w^2$ is
  continuous (and in $L^2$) without necessarily lying in $H^1(a, b)$. Because the Volterra
  representation requires only continuity on $[a, b]$,
  `integral_ac_mul_leftWeightedGenFracDeriv` proves both integrability and eq. `\label{RDaw}`
  directly for $x \in H^1(a, b)$ and $\lambda$ absolutely continuous on $[a, b]$.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2312_10086

/-! ### Normalization Weights (`\label{sec:02}`, lines 176–182) -/

section NormalizationWeights

/-- Normalization coefficient $\phi(\alpha) = (1 - \alpha) / B(\alpha)$. -/
theorem genFracPhi_eq (B : ℝ → ℝ) (α : ℝ) :
    MeasureTheory.genFracPhi B α = (1 - α) / B α :=
  MeasureTheory.genFracPhi_def B α

/-- Normalization coefficient $\psi(\alpha) = \alpha / B(\alpha)$. -/
theorem genFracPsi_eq (B : ℝ → ℝ) (α : ℝ) :
    MeasureTheory.genFracPsi B α = α / B α :=
  MeasureTheory.genFracPsi_def B α

/-- Rate ratio $\mu_\alpha = \alpha / (1 - \alpha)$. -/
theorem genFracMu_eq (α : ℝ) :
    MeasureTheory.genFracMu α = α / (1 - α) :=
  MeasureTheory.genFracMu_def α

/-- Under the normalization condition $B(0) = 1$, $\phi(0) = 1$. -/
theorem genFracPhi_zero_eq_one {B : ℝ → ℝ} (hB : B 0 = 1) :
    MeasureTheory.genFracPhi B 0 = 1 :=
  MeasureTheory.genFracPhi_zero_of_eq_one hB

/-- Quotient identity $\psi(\alpha) / \phi(\alpha) = \mu_\alpha$ when $B(\alpha) \ne 0$. -/
theorem genFracPsi_div_phi {B : ℝ → ℝ} {α : ℝ} (hB : B α ≠ 0) :
    MeasureTheory.genFracPsi B α / MeasureTheory.genFracPhi B α = MeasureTheory.genFracMu α :=
  MeasureTheory.genFracPsi_div_genFracPhi hB

/-- Product identity $\phi(\alpha) \cdot \mu_\alpha = \psi(\alpha)$ when $\alpha \ne 1$. -/
theorem genFracPhi_mul_mu {B : ℝ → ℝ} {α : ℝ} (hα : α ≠ 1) :
    MeasureTheory.genFracPhi B α * MeasureTheory.genFracMu α = MeasureTheory.genFracPsi B α :=
  MeasureTheory.genFracPhi_mul_genFracMu hα

end NormalizationWeights

/-! ### Mittag–Leffler Real Power Series -/

section MittagLefflerSeries

/-- Real one-parameter Mittag–Leffler power series: for $\beta > 0$ and every
$z \in \mathbb{R}$, $E_\beta(z) = \sum_{j=0}^\infty z^j / \Gamma(\beta j + 1)$. -/
theorem mittagLefflerOne_eq_tsum_pow_div_Gamma {β : ℝ} (hβ : 0 < β) (z : ℝ) :
    Real.mittagLefflerOne β z = ∑' j : ℕ, z ^ j / Real.Gamma (β * j + 1) := by
  simpa only [Real.mittagLefflerOne_def] using (Real.hasSum_mittagLeffler hβ 1 z).tsum_eq.symm

end MittagLefflerSeries

/-! ### Hölder $L^p$–$L^q$ Pairing and State/Costate Regularity (Remark 1) -/

section HolderAndCostateRegularity

/-- Hölder $L^p$–$L^q$ pairing on $(a, b)$: if $p$ and $q$ are Hölder conjugate exponents in
`ℝ≥0∞`, $f \in L^p(a, b)$, and $g \in L^q(a, b)$, then $f \cdot g$ is integrable on $(a, b)$. -/
theorem integrableOn_mul_of_memLp_holderConjugate {a b : ℝ} {p q : ℝ≥0∞} [p.HolderConjugate q]
    {f g : ℝ → ℝ} (hf : MemLp f p (volume.restrict (Ioo a b)))
    (hg : MemLp g q (volume.restrict (Ioo a b))) :
    IntegrableOn (fun x ↦ f x * g x) (Ioo a b) volume :=
  hf.integrable_mul hg

/-- Hölder $L^p$–$L^q$ pairing as an interval integral on $a..b$ for $a \le b$: if $p$ and $q$ are
Hölder conjugate exponents in `ℝ≥0∞`, $f \in L^p(a, b)$, and $g \in L^q(a, b)$, then $f \cdot g$
is interval integrable on $a..b$. -/
theorem intervalIntegrable_mul_of_memLp_holderConjugate {a b : ℝ} (hab : a ≤ b)
    {p q : ℝ≥0∞} [p.HolderConjugate q] {f g : ℝ → ℝ}
    (hf : MemLp f p (volume.restrict (Ioo a b)))
    (hg : MemLp g q (volume.restrict (Ioo a b))) :
    IntervalIntegrable (fun x ↦ f x * g x) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
    (integrableOn_mul_of_memLp_holderConjugate hf hg)

/-- Every function absolutely continuous on $[a, b]$ ($a \le b$) belongs to $L^2(a, b)$. -/
theorem memLp_two_of_absolutelyContinuousOnInterval {a b : ℝ} (hab : a ≤ b) {lam : ℝ → ℝ}
    (hlam : AbsolutelyContinuousOnInterval lam a b) :
    MemLp lam 2 (volume.restrict (Ioo a b)) := by
  have hcont : ContinuousOn lam (Icc a b) := uIcc_of_le hab ▸ hlam.continuousOn
  rw [memLp_two_iff_integrable_sq_norm
    ((hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)]
  exact ((hcont.norm.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

/-- For $a \le b$, $x \in H^1(a, b)$, and $\lambda$ absolutely continuous on $[a, b]$, both $x$ and
$\lambda$ belong to $L^2(a, b)$ and their product $x \cdot \lambda$ is interval integrable on
$a..b$. -/
theorem intervalIntegrable_mul_of_memIntervalH1_of_ac {a b : ℝ}
    (hab : a ≤ b) {x lam : ℝ → ℝ} (hx : MemIntervalH1 a b x)
    (hlam : AbsolutelyContinuousOnInterval lam a b) :
    MemLp x 2 (volume.restrict (Ioo a b)) ∧ MemLp lam 2 (volume.restrict (Ioo a b)) ∧
      IntervalIntegrable (fun t ↦ x t * lam t) volume a b :=
  let hxL2 := hx.memLp
  let hlamL2 := memLp_two_of_absolutelyContinuousOnInterval hab hlam
  ⟨hxL2, hlamL2, intervalIntegrable_mul_of_memLp_holderConjugate hab hxL2 hlamL2⟩

/-- For $a < b$, $\beta > 0$, $w \in C^1([a, b])$ positive, $x \in H^1(a, b)$, and $\lambda$
absolutely continuous on $[a, b]$, the augmented-functional pairing integrand
$t \mapsto \lambda(t) \cdot ({}^R_{a, w} D^{\alpha, \beta} x)(t)$ is interval integrable on
$a..b$. -/
theorem intervalIntegrable_ac_mul_leftWeightedGenFracDeriv {B : ℝ → ℝ}
    {α β a b : ℝ} (hab : a < b) (hβ : 0 < β) {w x lam : ℝ → ℝ}
    (hw : ContDiffOn ℝ 1 w (Icc a b)) (hwpos : ∀ t ∈ Icc a b, 0 < w t)
    (hx : MemIntervalH1 a b x) (hlam : AbsolutelyContinuousOnInterval lam a b) :
    IntervalIntegrable (fun t ↦ lam t * leftWeightedGenFracDeriv B α β a b w x t) volume a b := by
  have hlam_cont : ContinuousOn lam (Icc a b) := uIcc_of_le hab.le ▸ hlam.continuousOn
  have hD_cont : ContinuousOn (leftWeightedGenFracDeriv B α β a b w x) (Icc a b) :=
    continuousOn_leftWeightedGenFracDeriv hab hβ hw.continuousOn
      (fun t ht ↦ (hwpos t ht).ne') hx.continuousOn
  exact ((hlam_cont.mul hD_cont).mono (by rw [uIcc_of_le hab.le])).intervalIntegrable

/-- For $a < b$, $\beta > 0$, $w \in C^1([a, b])$ positive, $x \in H^1(a, b)$, and $\lambda$
absolutely continuous on $[a, b]$, the dual-costate integrand
$t \mapsto w(t)^2 x(t) ({}^R D^{\alpha, \beta}_{b, w} (\lambda / w^2))(t)$ is interval
integrable on $a..b$. -/
theorem intervalIntegrable_memIntervalH1_mul_rightWeightedGenFracDeriv {B : ℝ → ℝ}
    {α β a b : ℝ} (hab : a < b) (hβ : 0 < β) {w x lam : ℝ → ℝ}
    (hw : ContDiffOn ℝ 1 w (Icc a b)) (hwpos : ∀ t ∈ Icc a b, 0 < w t)
    (hx : MemIntervalH1 a b x) (hlam : AbsolutelyContinuousOnInterval lam a b) :
    IntervalIntegrable
      (fun t ↦ w t ^ 2 * x t * rightWeightedGenFracDeriv B α β a b w (fun s ↦ lam s / w s ^ 2) t)
      volume a b := by
  have hw0 : ∀ t ∈ Icc a b, w t ≠ 0 := fun t ht ↦ (hwpos t ht).ne'
  have hlam_cont : ContinuousOn lam (Icc a b) := uIcc_of_le hab.le ▸ hlam.continuousOn
  have hq_cont : ContinuousOn (fun s ↦ lam s / w s ^ 2) (Icc a b) :=
    hlam_cont.div (hw.continuousOn.pow 2) fun t ht ↦ pow_ne_zero 2 (hw0 t ht)
  have hD_cont :
      ContinuousOn (rightWeightedGenFracDeriv B α β a b w (fun s ↦ lam s / w s ^ 2)) (Icc a b) :=
    continuousOn_rightWeightedGenFracDeriv hab hβ hw.continuousOn hw0 hq_cont
  exact (((((hw.continuousOn.pow 2).mul hx.continuousOn).mul hD_cont).mono
    (by rw [uIcc_of_le hab.le]))).intervalIntegrable

/-- Weighted generalized fractional integration by parts (eq. `\label{RDaw}`) for a state
$x \in H^1(a, b)$ and an absolutely continuous costate $\lambda$ on $[a, b]$: equality holds
without requiring $\lambda \in H^1(a, b)$. -/
theorem integral_ac_mul_leftWeightedGenFracDeriv {B : ℝ → ℝ}
    {α β a b : ℝ} (hab : a < b) (hα : α ∈ Ico 0 1) (hβ : 0 < β) (hB : B α ≠ 0)
    {w x lam : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc a b)) (hwpos : ∀ t ∈ Icc a b, 0 < w t)
    (hx : MemIntervalH1 a b x) (hlam : AbsolutelyContinuousOnInterval lam a b) :
    ∫ t in a..b, lam t * leftWeightedGenFracDeriv B α β a b w x t =
      ∫ t in a..b, w t ^ 2 * x t *
        rightWeightedGenFracDeriv B α β a b w (fun s ↦ lam s / w s ^ 2) t :=
  integral_mul_leftWeightedGenFracDeriv_of_continuousOn hab hα hβ hB hw.continuousOn
    (fun t ht ↦ (hwpos t ht).ne') (uIcc_of_le hab.le ▸ hlam.continuousOn) hx.continuousOn

end HolderAndCostateRegularity

end Papers.arxiv_2312_10086
