module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Pillichshammer, "The
   BMO-discrepancy suffers from the curse of dimensionality", arXiv:2301.06853,
   https://arxiv.org/abs/2301.06853v3, DOI: https://doi.org/10.1016/j.jco.2023.101739. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.DyadicHaar.Basic
public import PaperLib.NumberTheory.Discrepancy.RothLowerBound
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Foundational Discrepancy, Dyadic Haar, and BMO Definitions

Core definitions and definitional equations for normalized local, star $L_p$, extreme $L_p$, and
dyadic product $\mathrm{BMO}$ discrepancies on $[0, 1)^d$, together with $N$-th minimal
discrepancy, initial discrepancy, inverse minimal discrepancy, and multivariate tractability
predicates.

## Main declarations

* `Papers.arxiv_2301_06853.normalizedLocalDiscrepancy`,
  `Papers.arxiv_2301_06853.anchoredDiscrepancyFun`:
  normalized local discrepancy $\Delta_{\mathcal{P}}(B) = \frac{1}{N} A(\mathcal{P}, B) -
  \lambda_d(B)$ (with $\Delta_\emptyset(B) = -\lambda_d(B)$ for $N = 0$) and its anchored box
  specialization $t \mapsto \Delta_{\mathcal{P}}([0, t))$.
* `Papers.arxiv_2301_06853.normLinfStarDiscrepancy`,
  `Papers.arxiv_2301_06853.normLinfExtremeDiscrepancy`,
  `Papers.arxiv_2301_06853.lpStarDiscrepancy`,
  `Papers.arxiv_2301_06853.lpExtremeDiscrepancy`,
  `Papers.arxiv_2301_06853.normL2StarDiscrepancySq`,
  `Papers.arxiv_2301_06853.normL2StarDiscrepancy`,
  `Papers.arxiv_2301_06853.normL2ExtremeDiscrepancySq`,
  `Papers.arxiv_2301_06853.normL2ExtremeDiscrepancy`:
  normalized star and extreme $L_p$-discrepancies ($1 \le p \le \infty$).
* `Papers.arxiv_2301_06853.nthMinimalDiscrepancy`,
  `Papers.arxiv_2301_06853.initialDiscrepancy`,
  `Papers.arxiv_2301_06853.discAttainmentSet`,
  `Papers.arxiv_2301_06853.inverseDiscrepancy`,
  `Papers.arxiv_2301_06853.SuffersCurseOfDimensionality`,
  `Papers.arxiv_2301_06853.IsTractable`,
  `Papers.arxiv_2301_06853.IsPolynomiallyTractable`,
  `Papers.arxiv_2301_06853.IsWeaklyTractable`:
  $N$-th minimal discrepancy $\mathrm{disc}_\bullet(N, d)$, initial discrepancy
  $\|\Delta_\emptyset\|_\bullet$, inverse minimal discrepancy $N_\bullet(\varepsilon, d)$, curse of
  dimensionality, tractability, polynomial tractability, and weak tractability.
* `Papers.arxiv_2301_06853.levelToShape`, `Papers.arxiv_2301_06853.dyadicLevelBound`,
  `Papers.arxiv_2301_06853.coordOrder`, `Papers.arxiv_2301_06853.haarLevelOrder`,
  `Papers.arxiv_2301_06853.dyadicPosFinset`, `Papers.arxiv_2301_06853.dyadicInterval1DPair`,
  `Papers.arxiv_2301_06853.dyadicIntervalLeft`, `Papers.arxiv_2301_06853.dyadicIntervalRight`,
  `Papers.arxiv_2301_06853.dyadicIntervalBox`, `Papers.arxiv_2301_06853.dyadicHaar1D`,
  `Papers.arxiv_2301_06853.toHaarIndex`, `Papers.arxiv_2301_06853.dyadicHaarFun`,
  `Papers.arxiv_2301_06853.haarCoeffPair`:
  dyadic intervals $I_{j, m}, I_{j, m}^+, I_{j, m}^-, I_{\mathbf{j}, \mathbf{m}}$ and dyadic Haar
  functions $h_{\mathbf{j}, \mathbf{m}}$ indexed by $\mathbf{j} \in \mathbb{N}_{-1}^d$ and
  $\mathbf{m} \in \mathbb{D}_{\mathbf{j}}$, bridged to `MeasureTheory.HaarIndex`.
* `Papers.arxiv_2301_06853.eBMOSeminormSq`, `Papers.arxiv_2301_06853.eBMOSeminorm`,
  `Papers.arxiv_2301_06853.bmoSeminorm`, `Papers.arxiv_2301_06853.MemBMO`,
  `Papers.arxiv_2301_06853.bmoDiscrepancy`,
  `Papers.arxiv_2301_06853.inverseBMODiscrepancy`,
  `Papers.arxiv_2301_06853.inverseL2ExtremeDiscrepancy`:
  dyadic product $\mathrm{BMO}$ seminorm, $\mathrm{BMO}$ function space predicate, $\mathrm{BMO}$
  discrepancy $\|\Delta_{\mathcal{P}}\|_{\mathrm{BMO}}$, and inverse discrepancies
  $N_{\mathrm{BMO}}(\varepsilon, d)$ and $N_{L_2^{\mathrm{extr}}}(\varepsilon, d)$.

## Source correspondence

* `main.tex` (`arXiv:2301.06853v3`), lines 84–166:
  - Local, star $L_p$, and extreme $L_p$ discrepancies (, lines 84–95).
  - Minimal discrepancy, inverse discrepancy, and tractability notions (lines 98–116).
  - Dyadic intervals and Haar basis on $[0, 1)^d$ (lines 129–142).
  - Dyadic product $\mathrm{BMO}$ seminorm and $\mathrm{BMO}$-discrepancy (,
    lines 144–166).

## Formalization notes

None in this module; see `Papers/arxiv_2301_06853/README.md` (`## Formalization Notes`) for
proof-step notes on later sections.
-/

@[expose] public section

namespace Papers.arxiv_2301_06853

open MeasureTheory PaperLib.MeasureTheory Set NumberTheory.Discrepancy
open scoped BigOperators ENNReal

/-! ### 1. Normalized Local, Star $L_p$, and Extreme $L_p$ Discrepancies -/

/-- Normalized local discrepancy $\Delta_{\mathcal{P}}(B) = \frac{1}{N} A(\mathcal{P}, B) -
\lambda_d(B)$ for $N \ge 1$, and $-\lambda_d(B)$ for the empty configuration ($N = 0$). -/
noncomputable def normalizedLocalDiscrepancy {d N : ℕ}
    (P : Fin N → Fin d → ℝ) (B : Set (Fin d → ℝ)) : ℝ :=
  if N = 0 then -volume.real B else (pointCount P B : ℝ) / (N : ℝ) - volume.real B

/-- Definitional unfolding of `normalizedLocalDiscrepancy`. -/
theorem normalizedLocalDiscrepancy_def {d N : ℕ}
    (P : Fin N → Fin d → ℝ) (B : Set (Fin d → ℝ)) :
    normalizedLocalDiscrepancy P B =
      if N = 0 then -volume.real B else (pointCount P B : ℝ) / (N : ℝ) - volume.real B := rfl

/-- The anchored local discrepancy function $t \mapsto \Delta_{\mathcal{P}}([0, t))$. -/
noncomputable def anchoredDiscrepancyFun {d N : ℕ}
    (P : Fin N → Fin d → ℝ) (t : Fin d → ℝ) : ℝ :=
  normalizedLocalDiscrepancy P (axisBox 0 t)

/-- Definitional unfolding of `anchoredDiscrepancyFun`. -/
theorem anchoredDiscrepancyFun_def {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    anchoredDiscrepancyFun P = fun t ↦ normalizedLocalDiscrepancy P (axisBox 0 t) := rfl

@[simp] theorem anchoredDiscrepancyFun_apply {d N : ℕ}
    (P : Fin N → Fin d → ℝ) (t : Fin d → ℝ) :
    anchoredDiscrepancyFun P t = normalizedLocalDiscrepancy P (axisBox 0 t) := rfl

/-- Normalized star $L_\infty$-discrepancy (star-discrepancy)
$D_N^*(\mathcal{P}) = L_{\infty, N}(\mathcal{P}) = \sup_{t \in [0, 1]^d}
|\Delta_{\mathcal{P}}([0, t))|$. -/
noncomputable def normLinfStarDiscrepancy {d N : ℕ} (P : Fin N → Fin d → ℝ) : ℝ :=
  sSup ((fun t ↦ |anchoredDiscrepancyFun P t|) '' Set.Icc (0 : Fin d → ℝ) 1)

/-- Definitional unfolding of `normLinfStarDiscrepancy`. -/
theorem normLinfStarDiscrepancy_def {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    normLinfStarDiscrepancy P =
      sSup ((fun t ↦ |anchoredDiscrepancyFun P t|) '' Set.Icc (0 : Fin d → ℝ) 1) := rfl

/-- Normalized extreme $L_\infty$-discrepancy
$L_{\infty, N}^{\mathrm{extr}}(\mathcal{P}) = \sup_{x, y \in [0, 1]^d,\, x \le y}
|\Delta_{\mathcal{P}}([x, y))|$. -/
noncomputable def normLinfExtremeDiscrepancy {d N : ℕ} (P : Fin N → Fin d → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ Set.Icc (0 : Fin d → ℝ) 1, ∃ y ∈ Set.Icc (0 : Fin d → ℝ) 1,
    (∀ i, x i ≤ y i) ∧ r = |normalizedLocalDiscrepancy P (axisBox x y)|}

/-- Definitional unfolding of `normLinfExtremeDiscrepancy`. -/
theorem normLinfExtremeDiscrepancy_def {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    normLinfExtremeDiscrepancy P =
      sSup {r : ℝ | ∃ x ∈ Set.Icc (0 : Fin d → ℝ) 1, ∃ y ∈ Set.Icc (0 : Fin d → ℝ) 1,
        (∀ i, x i ≤ y i) ∧ r = |normalizedLocalDiscrepancy P (axisBox x y)|} := rfl

/-- Normalized (star) $L_p$-discrepancy $L_{p, N}(\mathcal{P})$ for $1 \le p \le \infty$. -/
noncomputable def lpStarDiscrepancy (p : ℝ≥0∞) {d N : ℕ} (P : Fin N → Fin d → ℝ) : ℝ :=
  if p = ⊤ then normLinfStarDiscrepancy P
  else (∫ t in Set.Icc (0 : Fin d → ℝ) 1,
    |anchoredDiscrepancyFun P t| ^ p.toReal) ^ (1 / p.toReal)

/-- Definitional unfolding of `lpStarDiscrepancy`. -/
theorem lpStarDiscrepancy_def (p : ℝ≥0∞) {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    lpStarDiscrepancy p P =
      if p = ⊤ then normLinfStarDiscrepancy P
      else (∫ t in Set.Icc (0 : Fin d → ℝ) 1,
        |anchoredDiscrepancyFun P t| ^ p.toReal) ^ (1 / p.toReal) := rfl

@[simp] theorem lpStarDiscrepancy_top {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    lpStarDiscrepancy ⊤ P = normLinfStarDiscrepancy P := rfl

/-- Normalized extreme (unanchored) $L_p$-discrepancy $L_{p, N}^{\mathrm{extr}}(\mathcal{P})$ for
$1 \le p \le \infty$. -/
noncomputable def lpExtremeDiscrepancy (p : ℝ≥0∞) {d N : ℕ} (P : Fin N → Fin d → ℝ) : ℝ :=
  if p = ⊤ then normLinfExtremeDiscrepancy P
  else (∫ x in Set.Icc (0 : Fin d → ℝ) 1,
    ∫ y in Set.Icc x 1, |normalizedLocalDiscrepancy P (axisBox x y)| ^ p.toReal) ^ (1 / p.toReal)

/-- Definitional unfolding of `lpExtremeDiscrepancy`. -/
theorem lpExtremeDiscrepancy_def (p : ℝ≥0∞) {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    lpExtremeDiscrepancy p P =
      if p = ⊤ then normLinfExtremeDiscrepancy P
      else (∫ x in Set.Icc (0 : Fin d → ℝ) 1,
        ∫ y in Set.Icc x 1,
          |normalizedLocalDiscrepancy P (axisBox x y)| ^ p.toReal) ^ (1 / p.toReal) := rfl

@[simp] theorem lpExtremeDiscrepancy_top {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    lpExtremeDiscrepancy ⊤ P = normLinfExtremeDiscrepancy P := rfl

/-- Squared normalized star $L_2$-discrepancy $(L_{2, N}(\mathcal{P}))^2$. -/
noncomputable def normL2StarDiscrepancySq {d N : ℕ} (P : Fin N → Fin d → ℝ) : ℝ :=
  ∫ t in unitCube d, (anchoredDiscrepancyFun P t) ^ 2

/-- Definitional unfolding of `normL2StarDiscrepancySq`. -/
theorem normL2StarDiscrepancySq_def {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    normL2StarDiscrepancySq P = ∫ t in unitCube d, (anchoredDiscrepancyFun P t) ^ 2 := rfl

/-- Normalized star $L_2$-discrepancy $L_{2, N}(\mathcal{P})$. -/
noncomputable def normL2StarDiscrepancy {d N : ℕ} (P : Fin N → Fin d → ℝ) : ℝ :=
  Real.sqrt (normL2StarDiscrepancySq P)

/-- Definitional unfolding of `normL2StarDiscrepancy`. -/
theorem normL2StarDiscrepancy_def {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    normL2StarDiscrepancy P = Real.sqrt (normL2StarDiscrepancySq P) := rfl

/-- Squared normalized extreme $L_2$-discrepancy $(L_{2, N}^{\mathrm{extr}}(\mathcal{P}))^2$. -/
noncomputable def normL2ExtremeDiscrepancySq {d N : ℕ} (P : Fin N → Fin d → ℝ) : ℝ :=
  ∫ x in Set.Icc (0 : Fin d → ℝ) 1,
    ∫ y in Set.Icc x 1, (normalizedLocalDiscrepancy P (axisBox x y)) ^ 2

/-- Definitional unfolding of `normL2ExtremeDiscrepancySq`. -/
theorem normL2ExtremeDiscrepancySq_def {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    normL2ExtremeDiscrepancySq P =
      ∫ x in Set.Icc (0 : Fin d → ℝ) 1,
        ∫ y in Set.Icc x 1, (normalizedLocalDiscrepancy P (axisBox x y)) ^ 2 := rfl

/-- Normalized extreme $L_2$-discrepancy $L_{2, N}^{\mathrm{extr}}(\mathcal{P})$. -/
noncomputable def normL2ExtremeDiscrepancy {d N : ℕ} (P : Fin N → Fin d → ℝ) : ℝ :=
  Real.sqrt (normL2ExtremeDiscrepancySq P)

/-- Definitional unfolding of `normL2ExtremeDiscrepancy`. -/
theorem normL2ExtremeDiscrepancy_def {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    normL2ExtremeDiscrepancy P = Real.sqrt (normL2ExtremeDiscrepancySq P) := rfl

/-! ### 2. Minimal Discrepancy, Inverse Discrepancy, and Multivariate Tractability -/

/-- The $N$-th minimal discrepancy $\mathrm{disc}_\bullet(N, d) =
\inf_{\mathcal{P} \subset [0, 1)^d,\, |\mathcal{P}| = N} \|\Delta_{\mathcal{P}}\|_\bullet$. -/
noncomputable def nthMinimalDiscrepancy
    (disc : ∀ {d N : ℕ}, (Fin N → Fin d → ℝ) → ℝ) (N d : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ P : Fin N → Fin d → ℝ, (∀ k, P k ∈ unitCube d) ∧ r = disc P}

/-- Definitional unfolding of `nthMinimalDiscrepancy`. -/
theorem nthMinimalDiscrepancy_def
    (disc : ∀ {d N : ℕ}, (Fin N → Fin d → ℝ) → ℝ) (N d : ℕ) :
    nthMinimalDiscrepancy disc N d =
      sInf {r : ℝ | ∃ P : Fin N → Fin d → ℝ, (∀ k, P k ∈ unitCube d) ∧ r = disc P} := rfl

/-- The initial discrepancy $\|\Delta_\emptyset\|_\bullet$ of the empty point set in dimension
$d$. -/
noncomputable def initialDiscrepancy
    (disc : ∀ {d N : ℕ}, (Fin N → Fin d → ℝ) → ℝ) (d : ℕ) : ℝ :=
  disc (Fin.elim0 : Fin 0 → Fin d → ℝ)

/-- Definitional unfolding of `initialDiscrepancy`. -/
theorem initialDiscrepancy_def
    (disc : ∀ {d N : ℕ}, (Fin N → Fin d → ℝ) → ℝ) (d : ℕ) :
    initialDiscrepancy disc d = disc (Fin.elim0 : Fin 0 → Fin d → ℝ) := rfl

/-- Set of positive sample sizes $N \in \mathbb{N}$ ($N \ge 1$) reducing the initial discrepancy
by at least $\varepsilon$. -/
def discAttainmentSet (disc : ∀ {d N : ℕ}, (Fin N → Fin d → ℝ) → ℝ)
    (ε : ℝ) (d : ℕ) : Set ℕ :=
  {N : ℕ | 1 ≤ N ∧ nthMinimalDiscrepancy disc N d ≤ ε * initialDiscrepancy disc d}

theorem mem_discAttainmentSet_iff {disc : ∀ {d N : ℕ}, (Fin N → Fin d → ℝ) → ℝ}
    {ε : ℝ} {d N : ℕ} :
    N ∈ discAttainmentSet disc ε d ↔
      1 ≤ N ∧ nthMinimalDiscrepancy disc N d ≤ ε * initialDiscrepancy disc d := Iff.rfl

/-- Inverse of the $N$-th minimal discrepancy
$N_\bullet(\varepsilon, d) = \min\{N \in \mathbb{N} : \mathrm{disc}_\bullet(N, d) \le
\varepsilon \|\Delta_\emptyset\|_\bullet\}$. -/
noncomputable def inverseDiscrepancy
    (disc : ∀ {d N : ℕ}, (Fin N → Fin d → ℝ) → ℝ) (ε : ℝ) (d : ℕ) : ℕ :=
  sInf (discAttainmentSet disc ε d)

/-- Definitional unfolding of `inverseDiscrepancy`. -/
theorem inverseDiscrepancy_def
    (disc : ∀ {d N : ℕ}, (Fin N → Fin d → ℝ) → ℝ) (ε : ℝ) (d : ℕ) :
    inverseDiscrepancy disc ε d = sInf (discAttainmentSet disc ε d) := rfl

/-- A discrepancy suffers from the curse of dimensionality if either some $(\varepsilon, d) \in
(0, 1) \times \mathbb{N}_{\ge 1}$ admits no finite attaining point set, or there exist
$C, \tau > 0$ and $\varepsilon_0 \in (0, 1)$ such that $N_\bullet(\varepsilon, d) \ge
C (1 + \tau)^d$ for all $\varepsilon \in (0, \varepsilon_0)$ and infinitely many $d \ge 1$. -/
def SuffersCurseOfDimensionality
    (disc : ∀ {d N : ℕ}, (Fin N → Fin d → ℝ) → ℝ) : Prop :=
  (∃ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ d : ℕ, 1 ≤ d ∧ discAttainmentSet disc ε d = ∅) ∨
    ∃ C > (0 : ℝ), ∃ τ > (0 : ℝ), ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        {d : ℕ | 1 ≤ d ∧ C * (1 + τ) ^ d ≤ (inverseDiscrepancy disc ε d : ℝ)}.Infinite

/-- Definitional unfolding of `SuffersCurseOfDimensionality`. -/
theorem suffersCurseOfDimensionality_def
    (disc : ∀ {d N : ℕ}, (Fin N → Fin d → ℝ) → ℝ) :
    SuffersCurseOfDimensionality disc ↔
      (∃ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ d : ℕ, 1 ≤ d ∧ discAttainmentSet disc ε d = ∅) ∨
        ∃ C > (0 : ℝ), ∃ τ > (0 : ℝ), ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1,
          ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
            {d : ℕ | 1 ≤ d ∧ C * (1 + τ) ^ d ≤ (inverseDiscrepancy disc ε d : ℝ)}.Infinite :=
  Iff.rfl

/-- A discrepancy is tractable if it does not suffer from the curse of dimensionality. -/
def IsTractable (disc : ∀ {d N : ℕ}, (Fin N → Fin d → ℝ) → ℝ) : Prop :=
  ¬ SuffersCurseOfDimensionality disc

/-- Definitional characterization of `IsTractable`. -/
theorem isTractable_def (disc : ∀ {d N : ℕ}, (Fin N → Fin d → ℝ) → ℝ) :
    IsTractable disc ↔ ¬ SuffersCurseOfDimensionality disc := Iff.rfl

/-- Polynomial tractability: there exist $C, \tau, \sigma \in (0, \infty)$ such that
$N_\bullet(\varepsilon, d) \le C d^\tau \varepsilon^{-\sigma}$ (with nonempty attainment) for all
$\varepsilon \in (0, 1)$ and all $d \ge 1$. -/
def IsPolynomiallyTractable (disc : ∀ {d N : ℕ}, (Fin N → Fin d → ℝ) → ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∃ τ > (0 : ℝ), ∃ σ > (0 : ℝ),
    ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ d : ℕ, 1 ≤ d →
      (discAttainmentSet disc ε d).Nonempty ∧
        (inverseDiscrepancy disc ε d : ℝ) ≤ C * (d : ℝ) ^ τ * ε ^ (-σ)

/-- Definitional characterization of `IsPolynomiallyTractable`. -/
theorem isPolynomiallyTractable_def
    (disc : ∀ {d N : ℕ}, (Fin N → Fin d → ℝ) → ℝ) :
    IsPolynomiallyTractable disc ↔
      ∃ C > (0 : ℝ), ∃ τ > (0 : ℝ), ∃ σ > (0 : ℝ),
        ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ d : ℕ, 1 ≤ d →
          (discAttainmentSet disc ε d).Nonempty ∧
            (inverseDiscrepancy disc ε d : ℝ) ≤ C * (d : ℝ) ^ τ * ε ^ (-σ) := Iff.rfl

/-- Weak tractability: $\lim_{d + \varepsilon^{-1} \to \infty}
\frac{\log N_\bullet(\varepsilon, d)}{d + \varepsilon^{-1}} = 0$ over $(\varepsilon, d) \in
(0, 1) \times \mathbb{N}_{\ge 1}$. -/
def IsWeaklyTractable (disc : ∀ {d N : ℕ}, (Fin N → Fin d → ℝ) → ℝ) : Prop :=
  (∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ d : ℕ, 1 ≤ d → (discAttainmentSet disc ε d).Nonempty) ∧
    Filter.Tendsto
      (fun q : ℝ × ℕ ↦
        Real.log (inverseDiscrepancy disc q.1 q.2 : ℝ) / ((q.2 : ℝ) + q.1⁻¹))
      (Filter.principal {q : ℝ × ℕ | q.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ 1 ≤ q.2} ⊓
        Filter.comap (fun q : ℝ × ℕ ↦ (q.2 : ℝ) + q.1⁻¹) Filter.atTop)
      (nhds 0)

/-- Definitional characterization of `IsWeaklyTractable`. -/
theorem isWeaklyTractable_def (disc : ∀ {d N : ℕ}, (Fin N → Fin d → ℝ) → ℝ) :
    IsWeaklyTractable disc ↔
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ d : ℕ, 1 ≤ d → (discAttainmentSet disc ε d).Nonempty) ∧
        Filter.Tendsto
          (fun q : ℝ × ℕ ↦
            Real.log (inverseDiscrepancy disc q.1 q.2 : ℝ) / ((q.2 : ℝ) + q.1⁻¹))
          (Filter.principal {q : ℝ × ℕ | q.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ 1 ≤ q.2} ⊓
            Filter.comap (fun q : ℝ × ℕ ↦ (q.2 : ℝ) + q.1⁻¹) Filter.atTop)
          (nhds 0) := Iff.rfl

/-! ### 3. Dyadic Intervals and Haar Basis Indexed by $\mathbb{N}_{-1}^d$ -/

/-- Maps a 1D level $j \in \mathbb{N}_{-1}$ to its `MeasureTheory.HaarIndex` coordinate shape
($0$ for $j < 0$, and $j + 1$ for $j \in \mathbb{N}_0$). -/
def levelToShape : ℤ → ℕ
  | Int.ofNat j => j + 1
  | Int.negSucc _ => 0

@[simp] theorem levelToShape_natCast (j : ℕ) : levelToShape (j : ℤ) = j + 1 := rfl
@[simp] theorem levelToShape_neg_one : levelToShape (-1) = 0 := rfl
@[simp] theorem levelToShape_negSucc (k : ℕ) : levelToShape (Int.negSucc k) = 0 := rfl

/-- Number of dyadic positions $|\mathbb{D}_j|$ at level $j$: $2^j$ for $j \in \mathbb{N}_0$, and
$1$ for $j = -1$. -/
def dyadicLevelBound : ℤ → ℕ
  | Int.ofNat j => 2 ^ j
  | Int.negSucc _ => 1

@[simp] theorem dyadicLevelBound_natCast (j : ℕ) : dyadicLevelBound (j : ℤ) = 2 ^ j := rfl
@[simp] theorem dyadicLevelBound_neg_one : dyadicLevelBound (-1) = 1 := rfl
@[simp] theorem dyadicLevelBound_negSucc (k : ℕ) : dyadicLevelBound (Int.negSucc k) = 1 := rfl

/-- Coordinate dyadic order $\max(j, 0) \in \mathbb{N}$ of $j \in \mathbb{Z}$. -/
def coordOrder : ℤ → ℕ
  | Int.ofNat j => j
  | Int.negSucc _ => 0

@[simp] theorem coordOrder_natCast (j : ℕ) : coordOrder (j : ℤ) = j := rfl
@[simp] theorem coordOrder_neg_one : coordOrder (-1) = 0 := rfl
@[simp] theorem coordOrder_negSucc (k : ℕ) : coordOrder (Int.negSucc k) = 0 := rfl

/-- Total order $|\mathbf{j}| = \sum_{i=1}^d \max(j_i, 0)$ of $\mathbf{j} \in \mathbb{N}_{-1}^d$. -/
def haarLevelOrder {d : ℕ} (j : Fin d → ℤ) : ℕ :=
  ∑ i : Fin d, coordOrder (j i)

/-- Definitional unfolding of `haarLevelOrder`. -/
theorem haarLevelOrder_def {d : ℕ} (j : Fin d → ℤ) :
    haarLevelOrder j = ∑ i : Fin d, coordOrder (j i) := rfl

/-- Finite set $\mathbb{D}_{\mathbf{j}} = \mathbb{D}_{j_1} \times \dots \times \mathbb{D}_{j_d}$ of
valid position tuples at level $\mathbf{j}$. -/
def dyadicPosFinset {d : ℕ} (j : Fin d → ℤ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun i : Fin d ↦ Finset.range (dyadicLevelBound (j i))

/-- Definitional unfolding of `dyadicPosFinset`. -/
theorem dyadicPosFinset_def {d : ℕ} (j : Fin d → ℤ) :
    dyadicPosFinset j =
      Fintype.piFinset fun i : Fin d ↦ Finset.range (dyadicLevelBound (j i)) := rfl

@[simp] theorem mem_dyadicPosFinset {d : ℕ} {j : Fin d → ℤ} {m : Fin d → ℕ} :
    m ∈ dyadicPosFinset j ↔ ∀ i, m i < dyadicLevelBound (j i) := by
  simp [dyadicPosFinset_def]

/-- The 1D dyadic interval $I_{j, m}$: $[2^{-j} m, 2^{-j}(m + 1))$ for $j \in \mathbb{N}_0$, and
$[0, 1)$ for $j = -1$. -/
noncomputable def dyadicInterval1DPair : ℤ → ℕ → Set ℝ
  | Int.ofNat j, m => dyadicInterval1D (j : ℤ) (m : ℤ)
  | Int.negSucc _, _ => Set.Ico (0 : ℝ) 1

@[simp] theorem dyadicInterval1DPair_natCast (j m : ℕ) :
    dyadicInterval1DPair (j : ℤ) m = dyadicInterval1D (j : ℤ) (m : ℤ) := rfl

@[simp] theorem dyadicInterval1DPair_neg_one (m : ℕ) :
    dyadicInterval1DPair (-1) m = Set.Ico (0 : ℝ) 1 := rfl

@[simp] theorem dyadicInterval1DPair_negSucc (k m : ℕ) :
    dyadicInterval1DPair (Int.negSucc k) m = Set.Ico (0 : ℝ) 1 := rfl

/-- Left half $I_{j, m}^+ = I_{j + 1, 2m}$ of a 1D dyadic interval of level $j \in \mathbb{N}_0$. -/
noncomputable def dyadicIntervalLeft (j m : ℕ) : Set ℝ :=
  dyadicInterval1DPair ((j + 1 : ℕ) : ℤ) (2 * m)

/-- Definitional unfolding of `dyadicIntervalLeft`. -/
theorem dyadicIntervalLeft_def (j m : ℕ) :
    dyadicIntervalLeft j m = dyadicInterval1DPair ((j + 1 : ℕ) : ℤ) (2 * m) := rfl

/-- Right half $I_{j, m}^- = I_{j + 1, 2m + 1}$ of a 1D dyadic interval of level
$j \in \mathbb{N}_0$. -/
noncomputable def dyadicIntervalRight (j m : ℕ) : Set ℝ :=
  dyadicInterval1DPair ((j + 1 : ℕ) : ℤ) (2 * m + 1)

/-- Definitional unfolding of `dyadicIntervalRight`. -/
theorem dyadicIntervalRight_def (j m : ℕ) :
    dyadicIntervalRight j m = dyadicInterval1DPair ((j + 1 : ℕ) : ℤ) (2 * m + 1) := rfl

/-- Multidimensional dyadic interval $I_{\mathbf{j}, \mathbf{m}} =
\prod_{i=1}^d I_{j_i, m_i} \subseteq [0, 1)^d$. -/
noncomputable def dyadicIntervalBox {d : ℕ} (j : Fin d → ℤ) (m : Fin d → ℕ) :
    Set (Fin d → ℝ) :=
  Set.pi Set.univ fun i : Fin d ↦ dyadicInterval1DPair (j i) (m i)

/-- Definitional unfolding of `dyadicIntervalBox`. -/
theorem dyadicIntervalBox_def {d : ℕ} (j : Fin d → ℤ) (m : Fin d → ℕ) :
    dyadicIntervalBox j m =
      Set.pi Set.univ fun i : Fin d ↦ dyadicInterval1DPair (j i) (m i) := rfl

@[simp] theorem dyadicIntervalBox_natCast {d : ℕ} (j m : Fin d → ℕ) :
    dyadicIntervalBox (fun i ↦ (j i : ℤ)) m =
      (⟨j, fun i ↦ (m i : ℤ)⟩ : DyadicBox d).toSet :=
  ((⟨j, fun i ↦ (m i : ℤ)⟩ : DyadicBox d).toSet_def).symm

/-- The 1D dyadic Haar function $h_{j, m}$ on $[0, 1)$. -/
noncomputable def dyadicHaar1D (j : ℤ) (m : ℕ) : ℝ → ℝ :=
  haar1D (levelToShape j) m

/-- Definitional unfolding of `dyadicHaar1D`. -/
theorem dyadicHaar1D_def (j : ℤ) (m : ℕ) :
    dyadicHaar1D j m = haar1D (levelToShape j) m := rfl

@[simp] theorem dyadicHaar1D_neg_one (m : ℕ) (x : ℝ) :
    dyadicHaar1D (-1) m x = (Set.Ico (0 : ℝ) 1).indicator 1 x :=
  haar1D_zero m x

/-- Canonical `MeasureTheory.HaarIndex` associated to $(\mathbf{j}, \mathbf{m})$. -/
def toHaarIndex {d : ℕ} (j : Fin d → ℤ) (m : Fin d → ℕ) : HaarIndex d :=
  ⟨fun i ↦ levelToShape (j i), m⟩

/-- Definitional unfolding of `toHaarIndex`. -/
theorem toHaarIndex_def {d : ℕ} (j : Fin d → ℤ) (m : Fin d → ℕ) :
    toHaarIndex j m = ⟨fun i ↦ levelToShape (j i), m⟩ := rfl

@[simp] theorem toHaarIndex_shape {d : ℕ} (j : Fin d → ℤ) (m : Fin d → ℕ) (i : Fin d) :
    (toHaarIndex j m).shape i = levelToShape (j i) := rfl

@[simp] theorem toHaarIndex_pos {d : ℕ} (j : Fin d → ℤ) (m : Fin d → ℕ) :
    (toHaarIndex j m).pos = m := rfl

/-- Tensor-product dyadic Haar function $h_{\mathbf{j}, \mathbf{m}}(x) =
\prod_{i=1}^d h_{j_i, m_i}(x_i)$ on $[0, 1)^d$. -/
noncomputable def dyadicHaarFun {d : ℕ} (j : Fin d → ℤ) (m : Fin d → ℕ)
    (x : Fin d → ℝ) : ℝ :=
  (toHaarIndex j m).haarFun x

/-- Tensor-product formula for `dyadicHaarFun`. -/
theorem dyadicHaarFun_def {d : ℕ} (j : Fin d → ℤ) (m : Fin d → ℕ) (x : Fin d → ℝ) :
    dyadicHaarFun j m x = ∏ i : Fin d, dyadicHaar1D (j i) (m i) (x i) :=
  (toHaarIndex j m).haarFun_def x

@[simp] theorem dyadicHaarFun_eq_haarFun {d : ℕ} (j : Fin d → ℤ) (m : Fin d → ℕ) :
    dyadicHaarFun j m = (toHaarIndex j m).haarFun := rfl

/-- Haar coefficient $\langle f, h_{\mathbf{j}, \mathbf{m}} \rangle =
\int_{[0, 1)^d} f(x) h_{\mathbf{j}, \mathbf{m}}(x)\,dx$. -/
noncomputable def haarCoeffPair {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (j : Fin d → ℤ) (m : Fin d → ℕ) : ℝ :=
  haarInner f (toHaarIndex j m)

/-- Integral formula for `haarCoeffPair`. -/
theorem haarCoeffPair_def {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (j : Fin d → ℤ) (m : Fin d → ℕ) :
    haarCoeffPair f j m = ∫ x in unitCube d, f x * dyadicHaarFun j m x :=
  haarInner_def f (toHaarIndex j m)

@[simp] theorem haarCoeffPair_eq_haarInner {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (j : Fin d → ℤ) (m : Fin d → ℕ) :
    haarCoeffPair f j m = haarInner f (toHaarIndex j m) := rfl

/-! ### 4. Dyadic Product BMO Seminorm and BMO-Discrepancy -/

/-- Extended-nonnegative-real squared dyadic product $\mathrm{BMO}$ seminorm
$\|f\|_{\mathrm{BMO}}^2 = \sup_{U \subseteq [0, 1)^d} \frac{1}{\lambda_d(U)}
\sum_{\mathbf{j} \in \mathbb{N}_0^d} 2^{|\mathbf{j}|}
\sum_{\mathbf{m} \in \mathbb{D}_{\mathbf{j}},\, I_{\mathbf{j}, \mathbf{m}} \subseteq U}
|\langle f, h_{\mathbf{j}, \mathbf{m}} \rangle|^2$. -/
noncomputable def eBMOSeminormSq {d : ℕ} (f : (Fin d → ℝ) → ℝ) : ℝ≥0∞ :=
  ⨆ (U : Set (Fin d → ℝ)) (_ : MeasurableSet U) (_ : U ⊆ unitCube d) (_ : volume U ≠ 0),
    (volume U)⁻¹ * ∑' j : Fin d → ℕ, (2 : ℝ≥0∞) ^ (∑ i : Fin d, j i) *
      ∑ m ∈ dyadicPosFinset (fun i ↦ (j i : ℤ)),
        ⨆ (_ : dyadicIntervalBox (fun i ↦ (j i : ℤ)) m ⊆ U),
          ENNReal.ofReal ((haarCoeffPair f (fun i ↦ (j i : ℤ)) m) ^ 2)

/-- Definitional unfolding of `eBMOSeminormSq`. -/
theorem eBMOSeminormSq_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    eBMOSeminormSq f =
      ⨆ (U : Set (Fin d → ℝ)) (_ : MeasurableSet U) (_ : U ⊆ unitCube d) (_ : volume U ≠ 0),
        (volume U)⁻¹ * ∑' j : Fin d → ℕ, (2 : ℝ≥0∞) ^ (∑ i : Fin d, j i) *
          ∑ m ∈ dyadicPosFinset (fun i ↦ (j i : ℤ)),
            ⨆ (_ : dyadicIntervalBox (fun i ↦ (j i : ℤ)) m ⊆ U),
              ENNReal.ofReal ((haarCoeffPair f (fun i ↦ (j i : ℤ)) m) ^ 2) := rfl

/-- Extended-nonnegative-real dyadic product $\mathrm{BMO}$ seminorm $\|f\|_{\mathrm{BMO}}$. -/
noncomputable def eBMOSeminorm {d : ℕ} (f : (Fin d → ℝ) → ℝ) : ℝ≥0∞ :=
  (eBMOSeminormSq f) ^ (1 / 2 : ℝ)

/-- Definitional unfolding of `eBMOSeminorm`. -/
theorem eBMOSeminorm_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    eBMOSeminorm f = (eBMOSeminormSq f) ^ (1 / 2 : ℝ) := rfl

/-- Real-valued dyadic product $\mathrm{BMO}$ seminorm $\|f\|_{\mathrm{BMO}}$ (finite on all
`MemBMO` functions, and in particular on all bounded and discrepancy functions on $[0, 1)^d$). -/
noncomputable def bmoSeminorm {d : ℕ} (f : (Fin d → ℝ) → ℝ) : ℝ :=
  (eBMOSeminorm f).toReal

/-- Definitional unfolding of `bmoSeminorm`. -/
theorem bmoSeminorm_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    bmoSeminorm f = (eBMOSeminorm f).toReal := rfl

/-- Membership in the dyadic product $\mathrm{BMO}$ space on $[0, 1)^d$: integrable functions $f$
with finite $\mathrm{BMO}$ seminorm. -/
def MemBMO {d : ℕ} (f : (Fin d → ℝ) → ℝ) : Prop :=
  IntegrableOn f (unitCube d) volume ∧ eBMOSeminorm f < ⊤

theorem memBMO_iff {d : ℕ} {f : (Fin d → ℝ) → ℝ} :
    MemBMO f ↔ IntegrableOn f (unitCube d) volume ∧ eBMOSeminorm f < ⊤ := Iff.rfl

/-- The $\mathrm{BMO}$-discrepancy $\|\Delta_{\mathcal{P}}\|_{\mathrm{BMO}}$ of an $N$-point
configuration $\mathcal{P}$ with respect to anchored subintervals of $[0, 1)^d$. -/
noncomputable def bmoDiscrepancy {d N : ℕ} (P : Fin N → Fin d → ℝ) : ℝ :=
  bmoSeminorm (anchoredDiscrepancyFun P)

/-- Definitional unfolding of `bmoDiscrepancy`. -/
theorem bmoDiscrepancy_def {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    bmoDiscrepancy P = bmoSeminorm (anchoredDiscrepancyFun P) := rfl

/-- Inverse of the $\mathrm{BMO}$-discrepancy $N_{\mathrm{BMO}}(\varepsilon, d)$. -/
noncomputable def inverseBMODiscrepancy (ε : ℝ) (d : ℕ) : ℕ :=
  inverseDiscrepancy bmoDiscrepancy ε d

/-- Definitional unfolding of `inverseBMODiscrepancy`. -/
theorem inverseBMODiscrepancy_def (ε : ℝ) (d : ℕ) :
    inverseBMODiscrepancy ε d = inverseDiscrepancy bmoDiscrepancy ε d := rfl

/-- Inverse of the extreme $L_2$-discrepancy $N_{L_2^{\mathrm{extr}}}(\varepsilon, d)$. -/
noncomputable def inverseL2ExtremeDiscrepancy (ε : ℝ) (d : ℕ) : ℕ :=
  inverseDiscrepancy normL2ExtremeDiscrepancy ε d

/-- Definitional unfolding of `inverseL2ExtremeDiscrepancy`. -/
theorem inverseL2ExtremeDiscrepancy_def (ε : ℝ) (d : ℕ) :
    inverseL2ExtremeDiscrepancy ε d = inverseDiscrepancy normL2ExtremeDiscrepancy ε d := rfl

end Papers.arxiv_2301_06853
