module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Continelli, Cristina Pignotti,
   "Hegselmann-Krause and Cucker-Smale type models with attractive-repulsive interaction",
   arXiv:2311.13238, https://arxiv.org/abs/2311.13238, DOI:
   https://doi.org/10.4310/CMS.250607103236. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2311_13238.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Interval Differential-Inequality Estimates for Attractive-Repulsive Alignment

Unified interval alignment estimates on $[a, b]$ for multi-agent trajectories
$y : \mathrm{Fin}\, N \to \mathbb{R} \to \mathbb{R}^d$ ($2 \le N$) evolving under positive
($+1$, attractive) or negative ($-1$, repulsive) pairwise interaction weights
$w : \mathrm{Fin}\, N \to \mathrm{Fin}\, N \to \mathbb{R} \to \mathbb{R}$. These abstract interval
lemmas simultaneously supply the differential-inequality machinery for the general
Hegselmann--Krause model (Section 3), the distance-dependent Hegselmann--Krause model (Section 5),
and the Cucker--Smale velocity subsystem (Section 7) of Continelli and Pignotti
(`main.tex`, `arXiv:2311.13238v1`).

## Main declarations

- **Snapshot configuration max-norm and diameter**:
  - `configMaxNorm`, `configMaxNorm_def`, `configMaxNorm_nonneg`, `configMaxNorm_apply_eq`,
    `norm_le_configMaxNorm`, `configMaxNorm_le_iff`, `exists_norm_eq_configMaxNorm`.
  - `configDiam`, `configDiam_def`, `configDiam_nonneg`, `configDiam_apply_eq`,
    `norm_sub_le_configDiam`, `configDiam_le_iff`, `exists_norm_sub_eq_configDiam`.
- **Interval alignment predicates and time-reversal duality**:
  - `IsPosAlignmentOn`, `isPosAlignmentOn_def`, `isPosAlignmentOn_iff`,
    `IsPosAlignmentOn.mono_Icc`.
  - `IsNegAlignmentOn`, `isNegAlignmentOn_def`, `isNegAlignmentOn_iff`,
    `IsNegAlignmentOn.mono_Icc`, `isPosAlignmentOn_timeReverse_iff`.
- **Scalar linear integrating-factor Grönwall inequalities on $[a, b]$**:
  - `scalar_gronwall_upper_Icc`, `scalar_gronwall_lower_Icc`,
    `scalar_gronwall_upper_const_Icc`, `scalar_gronwall_lower_const_Icc`.
- **Attractive and repulsive interval estimates**:
  - Directional projection bounds: `posAlignment_inner_le`, `posAlignment_inner_le_sup'`,
    `posAlignment_le_inner`, `posAlignment_inf'_le_inner`, `negAlignment_inner_le`,
    `negAlignment_inner_le_sup'`, `negAlignment_le_inner`,
    `negAlignment_inf'_le_inner`.
  - Cross-time difference and diameter bounds: `posAlignment_norm_sub_le`,
    `posAlignment_diam_le`, `negAlignment_norm_sub_le`, `negAlignment_diam_le`.
  - Euclidean max-norm bounds: `posAlignment_norm_le`, `negAlignment_norm_le_right`,
    `negAlignment_norm_le_exp_two`, `negAlignment_norm_le_badGrowth`.
  - Directional difference decay, positive-interval diameter contraction, and bad-interval diameter
    growth: `posAlignment_inner_sub_le`, `posAlignment_diam_contraction_var`,
    `posAlignment_diam_contraction_const`, `negAlignment_diam_growth`.

## Source correspondence

- Section 3 (`lines 158–578`) and Section 7 (`lines 754–975`) of
  `main.tex` (`arXiv:2311.13238v1`):
  - Lemma 3.1 & Lemma 7.1:
    `posAlignment_inner_le`, `posAlignment_inner_le_sup'`,
    `posAlignment_le_inner`, `posAlignment_inf'_le_inner`.
  - Lemma 3.2, equation `\eqref{dec}`, Lemma 7.2, &
    equation `\eqref{deccs}`: `posAlignment_norm_sub_le`, `posAlignment_diam_le`.
  - Lemma 3.4 & Lemma 7.4:
    `negAlignment_inner_le`, `negAlignment_inner_le_sup'`,
    `negAlignment_le_inner`, `negAlignment_inf'_le_inner`.
  - Lemma 3.5, equation `\eqref{cre}`, Lemma 7.5, &
    equation `\eqref{crecs}`: `negAlignment_norm_sub_le`, `negAlignment_diam_le`.
  - Lemma 3.7 & Lemma 7.7: `posAlignment_norm_le`.
  - Proposition 3.8 (`\label{14nov}`, `\eqref{boundsol2}`) & Lemma 7.8 (`\eqref{unifboundsolcs}`):
    `negAlignment_norm_le_right`, `negAlignment_norm_le_exp_two`,
    `negAlignment_norm_le_badGrowth`.
  - Proposition 3.10 & Proposition 7.9:
    `posAlignment_inner_sub_le`.
  - Proposition 3.11, Section 5 (`lines 696–698`), & Proposition 7.13:
    `posAlignment_diam_contraction_var`,
    `posAlignment_diam_contraction_const`.
  - Lemma 3.12 & Lemma 7.10:
    `negAlignment_diam_growth`.

## Formalization Notes

In the proof of Proposition 3.8 (`\label{14nov}`, `line 359`), the source drops the nonpositive
multiple $m_{t_{2n+2}}(1 - e^{K(t_{2n+2}-t_{2n+1})})$ as if $m_{t_{2n+2}} \ge 0$, which fails for
signed configurations such as $x_1 = 1, x_2 = -1$ ($N = 2$, $w \equiv K$, where
$\|x_i(b)\| = e^{2K(b-a)} \|x_i(a)\|$). On any repulsive interval $[a, b]$ with $0 \le w \le K$,
the sharp unconditional bound $\|y_i(s)\| \le e^{2K(b-a)} \max_k \|y_k(a)\|$ holds
(`negAlignment_norm_le_exp_two`), and under $b - a < \frac{\ln 2}{K}$ one also has
$\|y_i(s)\| \le \frac{e^{K(b-a)}}{2 - e^{K(b-a)}} \max_k \|y_k(a)\|$
(`negAlignment_norm_le_badGrowth`), either of which suffices for uniform boundedness whenever
the repulsive interval lengths are summable.
-/

public section

namespace Papers.arxiv_2311_13238

open scoped NNReal Topology

/-! ### 1. Snapshot Configuration Max-Norm and Diameter -/

/-- Maximum Euclidean norm $\max_{i} \|u_i\|$ of an $N$-agent configuration snapshot
$u : \mathrm{Fin}\, N \to \mathbb{R}^d$, equal to $0$ when $N = 0$. -/
noncomputable def configMaxNorm {N d : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((Finset.univ.sup fun i : Fin N ↦ ‖u i‖₊) : ℝ≥0)

theorem configMaxNorm_def {N d : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin d)) :
    configMaxNorm u = ((Finset.univ.sup fun i : Fin N ↦ ‖u i‖₊) : ℝ≥0) := by
  rfl

@[simp]
theorem configMaxNorm_apply_eq {N d : ℕ}
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    configMaxNorm (fun i ↦ x i s) = ensembleMaxNorm x s := by
  rw [configMaxNorm_def, ensembleMaxNorm_def]

@[simp, grind .]
theorem configMaxNorm_nonneg {N d : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ configMaxNorm u :=
  NNReal.coe_nonneg _

/-- Every agent's Euclidean norm is bounded above by `configMaxNorm u`. -/
theorem norm_le_configMaxNorm {N d : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    ‖u i‖ ≤ configMaxNorm u := by
  rw [configMaxNorm_def, ← coe_nnNorm]
  exact_mod_cast Finset.le_sup (f := fun j : Fin N ↦ ‖u j‖₊) (Finset.mem_univ i)

@[simp]
theorem configMaxNorm_le_iff {N d : ℕ} {u : Fin N → EuclideanSpace ℝ (Fin d)} {C : ℝ}
    (hC : 0 ≤ C) :
    configMaxNorm u ≤ C ↔ ∀ i : Fin N, ‖u i‖ ≤ C := by
  refine ⟨fun h i ↦ (norm_le_configMaxNorm u i).trans h, fun h ↦ ?_⟩
  rw [configMaxNorm_def, ← NNReal.coe_mk C hC, NNReal.coe_le_coe, Finset.sup_le_iff]
  exact fun i _ ↦ h i

/-- When $1 \le N$, some agent index $i$ attains `configMaxNorm u`. -/
theorem exists_norm_eq_configMaxNorm {N d : ℕ} (hN : 1 ≤ N)
    (u : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∃ i : Fin N, ‖u i‖ = configMaxNorm u := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun j : Fin N ↦ ‖u j‖₊)
  exact ⟨i, by rw [configMaxNorm_def, hi, coe_nnNorm]⟩

/-- Pairwise Euclidean diameter $\max_{i, j} \|u_i - u_j\|$ of an $N$-agent configuration
snapshot $u : \mathrm{Fin}\, N \to \mathbb{R}^d$, equal to $0$ when $N = 0$. -/
noncomputable def configDiam {N d : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (((Finset.univ ×ˢ Finset.univ).sup fun p : Fin N × Fin N ↦ ‖u p.1 - u p.2‖₊) : ℝ≥0)

theorem configDiam_def {N d : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin d)) :
    configDiam u =
      (((Finset.univ ×ˢ Finset.univ).sup fun p : Fin N × Fin N ↦ ‖u p.1 - u p.2‖₊) : ℝ≥0) := by
  rfl

@[simp]
theorem configDiam_apply_eq {N d : ℕ}
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    configDiam (fun i ↦ x i s) = ensembleDiam x s := by
  rw [configDiam_def, ensembleDiam_def]

@[simp, grind .]
theorem configDiam_nonneg {N d : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ configDiam u :=
  NNReal.coe_nonneg _

/-- Every pairwise Euclidean distance $\|u_i - u_j\|$ is bounded above by `configDiam u`. -/
theorem norm_sub_le_configDiam {N d : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    ‖u i - u j‖ ≤ configDiam u := by
  rw [configDiam_def, ← coe_nnNorm]
  have hmem : (i, j) ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin N × Fin N)) :=
    Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩
  exact_mod_cast Finset.le_sup (f := fun p : Fin N × Fin N ↦ ‖u p.1 - u p.2‖₊) hmem

@[simp]
theorem configDiam_le_iff {N d : ℕ} {u : Fin N → EuclideanSpace ℝ (Fin d)} {C : ℝ}
    (hC : 0 ≤ C) :
    configDiam u ≤ C ↔ ∀ i j : Fin N, ‖u i - u j‖ ≤ C := by
  refine ⟨fun h i j ↦ (norm_sub_le_configDiam u i j).trans h, fun h ↦ ?_⟩
  rw [configDiam_def, ← NNReal.coe_mk C hC, NNReal.coe_le_coe, Finset.sup_le_iff]
  rintro ⟨i, j⟩ _
  exact h i j

/-- When $1 \le N$, some pair of agent indices $(i, j)$ attains `configDiam u`. -/
theorem exists_norm_sub_eq_configDiam {N d : ℕ} (hN : 1 ≤ N)
    (u : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∃ i j : Fin N, ‖u i - u j‖ = configDiam u := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hne : (Finset.univ ×ˢ Finset.univ : Finset (Fin N × Fin N)).Nonempty :=
    Finset.univ_nonempty.product Finset.univ_nonempty
  obtain ⟨⟨i, j⟩, _, hij⟩ := Finset.exists_mem_eq_sup (Finset.univ ×ˢ Finset.univ) hne
    (fun p : Fin N × Fin N ↦ ‖u p.1 - u p.2‖₊)
  exact ⟨i, j, by rw [configDiam_def, hij, coe_nnNorm]⟩

/-! ### 2. Interval Alignment Predicates and Time Reversal -/

/-- Positive (attractive, $+1$) pairwise alignment dynamics on $[a, b]$: each trajectory $y_i$
is continuous on $[a, b]$ and satisfies
$y_i'(s) = \sum_{j \ne i} \frac{1}{N - 1} w_{ij}(s) (y_j(s) - y_i(s))$ on $(a, b)$. -/
def IsPosAlignmentOn {N d : ℕ} (w : Fin N → Fin N → ℝ → ℝ)
    (y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) : Prop :=
  (∀ i : Fin N, ContinuousOn (y i) (Set.Icc a b)) ∧
    ∀ i : Fin N, ∀ s ∈ Set.Ioo a b,
      HasDerivAt (y i)
        (∑ j ∈ Finset.univ.erase i, ((1 / ((N : ℝ) - 1)) * w i j s) • (y j s - y i s)) s

theorem isPosAlignmentOn_def {N d : ℕ} (w : Fin N → Fin N → ℝ → ℝ)
    (y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) :
    IsPosAlignmentOn w y a b =
      ((∀ i : Fin N, ContinuousOn (y i) (Set.Icc a b)) ∧
        ∀ i : Fin N, ∀ s ∈ Set.Ioo a b,
          HasDerivAt (y i)
            (∑ j ∈ Finset.univ.erase i, ((1 / ((N : ℝ) - 1)) * w i j s) • (y j s - y i s)) s) := by
  rfl

@[simp, grind =]
theorem isPosAlignmentOn_iff {N d : ℕ} {w : Fin N → Fin N → ℝ → ℝ}
    {y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ} :
    IsPosAlignmentOn w y a b ↔
      (∀ i : Fin N, ContinuousOn (y i) (Set.Icc a b)) ∧
        ∀ i : Fin N, ∀ s ∈ Set.Ioo a b,
          HasDerivAt (y i)
            (∑ j ∈ Finset.univ.erase i, ((1 / ((N : ℝ) - 1)) * w i j s) • (y j s - y i s)) s := by
  rfl

/-- Positive pairwise alignment on $[a, b]$ restricts to any subinterval
$[a', b'] \subseteq [a, b]$. -/
theorem IsPosAlignmentOn.mono_Icc {N d : ℕ} {w : Fin N → Fin N → ℝ → ℝ}
    {y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {a b a' b' : ℝ}
    (hy : IsPosAlignmentOn w y a b) (hsub : Set.Icc a' b' ⊆ Set.Icc a b) :
    IsPosAlignmentOn w y a' b' := by
  refine ⟨fun i ↦ (hy.1 i).mono hsub, fun i s hs ↦ ?_⟩
  have hab' : a' ≤ b' := (hs.1.trans hs.2).le
  exact hy.2 i s ⟨(hsub ⟨le_rfl, hab'⟩).1.trans_lt hs.1, hs.2.trans_le (hsub ⟨hab', le_rfl⟩).2⟩

/-- Negative (repulsive, $-1$) pairwise alignment dynamics on $[a, b]$: each trajectory $y_i$
is continuous on $[a, b]$ and satisfies
$y_i'(s) = \sum_{j \ne i} \left(-\frac{1}{N - 1} w_{ij}(s)\right) (y_j(s) - y_i(s))$ on $(a, b)$. -/
def IsNegAlignmentOn {N d : ℕ} (w : Fin N → Fin N → ℝ → ℝ)
    (y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) : Prop :=
  (∀ i : Fin N, ContinuousOn (y i) (Set.Icc a b)) ∧
    ∀ i : Fin N, ∀ s ∈ Set.Ioo a b,
      HasDerivAt (y i)
        (∑ j ∈ Finset.univ.erase i, (-(1 / ((N : ℝ) - 1)) * w i j s) • (y j s - y i s)) s

theorem isNegAlignmentOn_def {N d : ℕ} (w : Fin N → Fin N → ℝ → ℝ)
    (y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) :
    IsNegAlignmentOn w y a b =
      ((∀ i : Fin N, ContinuousOn (y i) (Set.Icc a b)) ∧
        ∀ i : Fin N, ∀ s ∈ Set.Ioo a b,
          HasDerivAt (y i)
            (∑ j ∈ Finset.univ.erase i, (-(1 / ((N : ℝ) - 1)) * w i j s) • (y j s - y i s)) s) := by
  rfl

@[simp, grind =]
theorem isNegAlignmentOn_iff {N d : ℕ} {w : Fin N → Fin N → ℝ → ℝ}
    {y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ} :
    IsNegAlignmentOn w y a b ↔
      (∀ i : Fin N, ContinuousOn (y i) (Set.Icc a b)) ∧
        ∀ i : Fin N, ∀ s ∈ Set.Ioo a b,
          HasDerivAt (y i)
            (∑ j ∈ Finset.univ.erase i, (-(1 / ((N : ℝ) - 1)) * w i j s) • (y j s - y i s)) s := by
  rfl

/-- Negative pairwise alignment on $[a, b]$ restricts to any subinterval
$[a', b'] \subseteq [a, b]$. -/
theorem IsNegAlignmentOn.mono_Icc {N d : ℕ} {w : Fin N → Fin N → ℝ → ℝ}
    {y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {a b a' b' : ℝ}
    (hy : IsNegAlignmentOn w y a b) (hsub : Set.Icc a' b' ⊆ Set.Icc a b) :
    IsNegAlignmentOn w y a' b' := by
  refine ⟨fun i ↦ (hy.1 i).mono hsub, fun i s hs ↦ ?_⟩
  have hab' : a' ≤ b' := (hs.1.trans hs.2).le
  exact hy.2 i s ⟨(hsub ⟨le_rfl, hab'⟩).1.trans_lt hs.1, hs.2.trans_le (hsub ⟨hab', le_rfl⟩).2⟩

/-- Affine time reversal $s \mapsto a + b - s$ on $[a, b]$ intertwines positive and negative
pairwise alignment dynamics. -/
theorem isPosAlignmentOn_timeReverse_iff {N d : ℕ} {w : Fin N → Fin N → ℝ → ℝ}
    {y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ} :
    IsPosAlignmentOn (fun i j s ↦ w i j (a + b - s)) (fun i s ↦ y i (a + b - s)) a b ↔
      IsNegAlignmentOn w y a b := by
  rw [isPosAlignmentOn_iff, isNegAlignmentOn_iff]
  have hmaps : Set.MapsTo (fun s ↦ a + b - s) (Set.Icc a b) (Set.Icc a b) := fun s hs ↦
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hcont : Continuous (fun s : ℝ ↦ a + b - s) := by fun_prop
  have hτ (s : ℝ) : HasDerivAt (fun r : ℝ ↦ a + b - r) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub (a + b)
  constructor
  · intro hy
    refine ⟨fun i ↦ ?_, fun i s hs ↦ ?_⟩
    · convert (hy.1 i).comp hcont.continuousOn hmaps using 1
      ext r
      simp [sub_sub_cancel]
    · have hs' : a + b - s ∈ Set.Ioo a b := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      convert (hy.2 i (a + b - s) hs').scomp s (hτ s) using 1
      · ext r
        simp [sub_sub_cancel]
      · rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul, sub_sub_cancel]
        congr 1
        ring
  · intro hy
    refine ⟨fun i ↦ (hy.1 i).comp hcont.continuousOn hmaps, fun i s hs ↦ ?_⟩
    have hs' : a + b - s ∈ Set.Ioo a b := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    convert (hy.2 i (a + b - s) hs').scomp s (hτ s) using 1
    · rfl
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul]
      congr 1
      ring

/-! ### 3. Scalar Linear Integrating-Factor Grönwall Inequalities on $[a, b]$ -/

/-- Integrating-factor upper Grönwall inequality on $[a, b]$ for any real rate
$\lambda \in \mathbb{R}$: if $f$ and $g$ are continuous on $[a, b]$ and
$f'(u) \le \lambda f(u) + g(u)$ on $(a, b)$, then
$f(t) \le e^{\lambda (t - s)} f(s) + \int_s^t e^{\lambda (t - u)} g(u)\, du$ for all
$a \le s \le t \le b$. -/
theorem scalar_gronwall_upper_Icc {f f' g : ℝ → ℝ} {lam a b s t : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hf' : ∀ u ∈ Set.Ioo a b, HasDerivAt f (f' u) u)
    (hbound : ∀ u ∈ Set.Ioo a b, f' u ≤ lam * f u + g u)
    (ha : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    f t ≤ Real.exp (lam * (t - s)) * f s + ∫ u in s..t, Real.exp (lam * (t - u)) * g u := by
  have hab : a ≤ b := ha.trans (hst.trans ht)
  let h : ℝ → ℝ := fun r ↦ Real.exp (-lam * r) * g r
  have hh : ContinuousOn h (Set.Icc a b) :=
    (by fun_prop : Continuous fun r ↦ Real.exp (-lam * r)).continuousOn.mul hg
  have hint : MeasureTheory.IntegrableOn h (Set.Icc a b) := hh.integrableOn_Icc
  let F : ℝ → ℝ := fun u ↦ Real.exp (-lam * u) * f u - ∫ r in a..u, h r
  have hprim : ContinuousOn (fun u ↦ ∫ r in a..u, h r) (Set.Icc a b) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := MeasureTheory.volume)
      (by rwa [Set.uIcc_of_le hab] : MeasureTheory.IntegrableOn h (Set.uIcc a b))
    rwa [Set.uIcc_of_le hab] at this
  have hFcont : ContinuousOn F (Set.Icc a b) :=
    ((by fun_prop : Continuous fun u ↦ Real.exp (-lam * u)).continuousOn.mul hf).sub hprim
  have hFderiv : ∀ u ∈ Set.Ioo a b,
      HasDerivAt F (Real.exp (-lam * u) * (f' u - (lam * f u + g u))) u := by
    intro u hu
    have hsub : Set.uIcc a u ⊆ Set.Icc a b := by
      rw [Set.uIcc_of_le hu.1.le]
      exact Set.Icc_subset_Icc_right hu.2.le
    have hcontAt : ContinuousAt h u :=
      (hh u (Set.Ioo_subset_Icc_self hu)).continuousAt (Icc_mem_nhds hu.1 hu.2)
    have hmeas : StronglyMeasurableAtFilter h (𝓝 u) MeasureTheory.volume :=
      (hh.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u hu
    have hd_int : HasDerivAt (fun x ↦ ∫ r in a..x, h r) (h u) u :=
      intervalIntegral.integral_hasDerivAt_right (hint.mono_set hsub).intervalIntegrable
        hmeas hcontAt
    have hd_exp : HasDerivAt (fun x ↦ Real.exp (-lam * x)) (Real.exp (-lam * u) * (-lam)) u := by
      simpa using ((hasDerivAt_id u).const_mul (-lam)).exp
    convert (hd_exp.mul (hf' u hu)).sub hd_int using 1
    dsimp [h]
    ring
  have hanti : AntitoneOn F (Set.Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hFcont ?_ ?_
    · rw [interior_Icc]
      exact fun u hu ↦ (hFderiv u hu).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro u hu
      rw [(hFderiv u hu).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by linarith [hbound u hu])
  have hFts : F t ≤ F s := hanti ⟨ha, hst.trans ht⟩ ⟨ha.trans hst, ht⟩ hst
  have hint_as : IntervalIntegrable h MeasureTheory.volume a s := by
    refine (hint.mono_set ?_).intervalIntegrable
    rw [Set.uIcc_of_le ha]
    exact Set.Icc_subset_Icc_right (hst.trans ht)
  have hint_st : IntervalIntegrable h MeasureTheory.volume s t := by
    refine (hint.mono_set ?_).intervalIntegrable
    rw [Set.uIcc_of_le hst]
    exact Set.Icc_subset_Icc ha ht
  have hsplit : (∫ r in a..s, h r) + ∫ r in s..t, h r = ∫ r in a..t, h r :=
    intervalIntegral.integral_add_adjacent_intervals hint_as hint_st
  have hle : Real.exp (-lam * t) * f t ≤ Real.exp (-lam * s) * f s + ∫ u in s..t, h u := by
    dsimp [F] at hFts
    linarith
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_nonneg (lam * t))
  calc
    f t = Real.exp (lam * t) * (Real.exp (-lam * t) * f t) := by
      rw [← mul_assoc, ← Real.exp_add]
      have hexp0 : lam * t + -lam * t = 0 := by ring
      rw [hexp0, Real.exp_zero, one_mul]
    _ ≤ Real.exp (lam * t) * (Real.exp (-lam * s) * f s + ∫ u in s..t, h u) := hmul
    _ = Real.exp (lam * (t - s)) * f s + Real.exp (lam * t) * ∫ u in s..t, h u := by
      rw [mul_add, ← mul_assoc, ← Real.exp_add]
      have hexp1 : lam * t + -lam * s = lam * (t - s) := by ring
      rw [hexp1]
    _ = Real.exp (lam * (t - s)) * f s + ∫ u in s..t, Real.exp (lam * (t - u)) * g u := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      dsimp [h]
      rw [← mul_assoc, ← Real.exp_add]
      have hexp2 : lam * t + -lam * u = lam * (t - u) := by ring
      rw [hexp2]

/-- Integrating-factor lower Grönwall inequality on $[a, b]$ for any real rate
$\lambda \in \mathbb{R}$: if $f$ and $g$ are continuous on $[a, b]$ and
$\lambda f(u) + g(u) \le f'(u)$ on $(a, b)$, then
$e^{\lambda (t - s)} f(s) + \int_s^t e^{\lambda (t - u)} g(u)\, du \le f(t)$ for all
$a \le s \le t \le b$. -/
theorem scalar_gronwall_lower_Icc {f f' g : ℝ → ℝ} {lam a b s t : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hf' : ∀ u ∈ Set.Ioo a b, HasDerivAt f (f' u) u)
    (hbound : ∀ u ∈ Set.Ioo a b, lam * f u + g u ≤ f' u)
    (ha : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    Real.exp (lam * (t - s)) * f s + ∫ u in s..t, Real.exp (lam * (t - u)) * g u ≤ f t := by
  have h := scalar_gronwall_upper_Icc (f := fun u ↦ -f u) (f' := fun u ↦ -f' u)
    (g := fun u ↦ -g u) (lam := lam) hf.neg hg.neg (fun u hu ↦ (hf' u hu).neg)
    (fun u hu ↦ by linarith [hbound u hu]) ha hst ht
  have hint : (∫ u in s..t, Real.exp (lam * (t - u)) * -g u) =
      -∫ u in s..t, Real.exp (lam * (t - u)) * g u := by
    simp only [mul_neg, intervalIntegral.integral_neg]
  linarith

private lemma integral_exp_mul_sub_eq {lam s t : ℝ} (hlam : lam ≠ 0) :
    (∫ u in s..t, Real.exp (lam * (t - u))) = (Real.exp (lam * (t - s)) - 1) / lam := by
  have hd : ∀ u ∈ Set.uIcc s t,
      HasDerivAt (fun x ↦ -(Real.exp (lam * (t - x)) / lam)) (Real.exp (lam * (t - u))) u := by
    intro u _
    have h1 : HasDerivAt (fun x ↦ lam * (t - x)) (-lam) u := by
      simpa using ((hasDerivAt_id u).const_sub t).const_mul lam
    convert (h1.exp.div_const lam).neg using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun u ↦ Real.exp (lam * (t - u))).intervalIntegrable s t)]
  simp only [sub_self, mul_zero, Real.exp_zero]
  ring

/-- Constant-forcing upper Grönwall inequality on $[a, b]$ for nonzero rate $\lambda \ne 0$:
if $f'(u) \le \lambda f(u) + c$ on $(a, b)$, then
$f(t) \le e^{\lambda (t - s)} f(s) + \frac{c}{\lambda} (e^{\lambda (t - s)} - 1)$ for all
$a \le s \le t \le b$. -/
theorem scalar_gronwall_upper_const_Icc {f f' : ℝ → ℝ} {lam c a b s t : ℝ}
    (hlam : lam ≠ 0) (hf : ContinuousOn f (Set.Icc a b))
    (hf' : ∀ u ∈ Set.Ioo a b, HasDerivAt f (f' u) u)
    (hbound : ∀ u ∈ Set.Ioo a b, f' u ≤ lam * f u + c)
    (ha : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    f t ≤ Real.exp (lam * (t - s)) * f s + (c / lam) * (Real.exp (lam * (t - s)) - 1) := by
  refine (scalar_gronwall_upper_Icc hf continuousOn_const hf' hbound ha hst ht).trans_eq ?_
  rw [intervalIntegral.integral_mul_const, integral_exp_mul_sub_eq hlam]
  ring

/-- Constant-forcing lower Grönwall inequality on $[a, b]$ for nonzero rate $\lambda \ne 0$:
if $\lambda f(u) + c \le f'(u)$ on $(a, b)$, then
$e^{\lambda (t - s)} f(s) + \frac{c}{\lambda} (e^{\lambda (t - s)} - 1) \le f(t)$ for all
$a \le s \le t \le b$. -/
theorem scalar_gronwall_lower_const_Icc {f f' : ℝ → ℝ} {lam c a b s t : ℝ}
    (hlam : lam ≠ 0) (hf : ContinuousOn f (Set.Icc a b))
    (hf' : ∀ u ∈ Set.Ioo a b, HasDerivAt f (f' u) u)
    (hbound : ∀ u ∈ Set.Ioo a b, lam * f u + c ≤ f' u)
    (ha : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    Real.exp (lam * (t - s)) * f s + (c / lam) * (Real.exp (lam * (t - s)) - 1) ≤ f t := by
  refine (le_of_eq ?_).trans (scalar_gronwall_lower_Icc hf continuousOn_const hf' hbound ha hst ht)
  rw [intervalIntegral.integral_mul_const, integral_exp_mul_sub_eq hlam]
  ring

/-! ### 4. Positive- and Negative-Interaction Interval Estimates -/

private lemma card_erase_cast_eq {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    ((Finset.univ.erase i).card : ℝ) = (N : ℝ) - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, Nat.cast_sub (by omega),
    Nat.cast_one]

private lemma one_div_pred_pos {N : ℕ} (hN : 2 ≤ N) : 0 < 1 / ((N : ℝ) - 1) := by
  have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  positivity

private lemma erase_weighted_sum_le {N : ℕ} (w δ : Fin N → ℝ) {K B : ℝ}
    (hN : 2 ≤ N) (i : Fin N) (hB : 0 ≤ B)
    (hw : ∀ j : Fin N, 0 ≤ w j ∧ w j ≤ K) (hδ : ∀ j : Fin N, δ j ≤ B) :
    (∑ j ∈ Finset.univ.erase i, ((1 / ((N : ℝ) - 1)) * w j) * δ j) ≤ K * B := by
  have hpos : 0 ≤ 1 / ((N : ℝ) - 1) := (one_div_pred_pos hN).le
  have hN1 : ((N : ℝ) - 1) ≠ 0 := (sub_pos.mpr (by exact_mod_cast hN)).ne'
  calc
    ∑ j ∈ Finset.univ.erase i, ((1 / ((N : ℝ) - 1)) * w j) * δ j
      ≤ ∑ _j ∈ Finset.univ.erase i, ((1 / ((N : ℝ) - 1)) * K) * B := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact (mul_le_mul_of_nonneg_left (hδ j) (mul_nonneg hpos (hw j).1)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw j).2 hpos) hB)
    _ = K * B := by
        rw [Finset.sum_const, nsmul_eq_mul, card_erase_cast_eq hN i]
        field_simp

private lemma exists_unit_inner_eq_norm {d : ℕ} {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧ inner ℝ z v = ‖z‖ := by
  have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  refine ⟨(‖z‖⁻¹) • z, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnz]
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp

private lemma inner_le_norm_of_norm_eq_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    inner ℝ x v ≤ ‖x‖ := by
  have h := real_inner_le_norm x v
  rwa [hv, mul_one] at h

private lemma abs_inner_le_norm_of_norm_eq_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    |inner ℝ x v| ≤ ‖x‖ := by
  have h := abs_real_inner_le_norm x v
  rwa [hv, mul_one] at h

private lemma hasDerivAt_posAlignment_inner {N d : ℕ} {w : Fin N → Fin N → ℝ → ℝ}
    {y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {a b u : ℝ}
    (hy : IsPosAlignmentOn w y a b) (v : EuclideanSpace ℝ (Fin d)) (i : Fin N)
    (hu : u ∈ Set.Ioo a b) :
    HasDerivAt (fun r ↦ inner ℝ (y i r) v)
      (∑ j ∈ Finset.univ.erase i,
        ((1 / ((N : ℝ) - 1)) * w i j u) * (inner ℝ (y j u) v - inner ℝ (y i u) v)) u := by
  convert (hy.2 i u hu).inner ℝ (hasDerivAt_const u v) using 1
  simp only [inner_zero_right, zero_add, sum_inner, real_inner_smul_left, inner_sub_left]

private lemma hasDerivAt_negAlignment_inner {N d : ℕ} {w : Fin N → Fin N → ℝ → ℝ}
    {y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {a b u : ℝ}
    (hy : IsNegAlignmentOn w y a b) (v : EuclideanSpace ℝ (Fin d)) (i : Fin N)
    (hu : u ∈ Set.Ioo a b) :
    HasDerivAt (fun r ↦ inner ℝ (y i r) v)
      (∑ j ∈ Finset.univ.erase i,
        ((1 / ((N : ℝ) - 1)) * w i j u) * (inner ℝ (y i u) v - inner ℝ (y j u) v)) u := by
  convert (hy.2 i u hu).inner ℝ (hasDerivAt_const u v) using 1
  simp only [inner_zero_right, zero_add, sum_inner, real_inner_smul_left, inner_sub_left]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sup'_sub_inf'_inner_le_configDiam {N d : ℕ}
    (u : Fin N → EuclideanSpace ℝ (Fin d)) (hne : (Finset.univ : Finset (Fin N)).Nonempty)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    Finset.univ.sup' hne (fun k ↦ inner ℝ (u k) v) -
        Finset.univ.inf' hne (fun k ↦ inner ℝ (u k) v) ≤
      configDiam u := by
  rw [sub_le_iff_le_add, Finset.sup'_le_iff]
  intro k _
  rw [← sub_le_iff_le_add', Finset.le_inf'_iff]
  intro l _
  rw [sub_le_comm, ← inner_sub_left]
  exact (inner_le_norm_of_norm_eq_one (u k - u l) hv).trans (norm_sub_le_configDiam u k l)

private lemma isPosAlignmentOn_timeReverse_of_neg {N d : ℕ} {w : Fin N → Fin N → ℝ → ℝ}
    {y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {a b K : ℝ}
    (hy : IsNegAlignmentOn w y a b)
    (hw : ∀ k l : Fin N, ∀ u ∈ Set.Ioo a b, 0 ≤ w k l u ∧ w k l u ≤ K) :
    IsPosAlignmentOn (fun k l u ↦ w k l (a + b - u)) (fun k u ↦ y k (a + b - u)) a b ∧
      ∀ k l : Fin N, ∀ u ∈ Set.Ioo a b,
        0 ≤ w k l (a + b - u) ∧ w k l (a + b - u) ≤ K :=
  ⟨isPosAlignmentOn_timeReverse_iff.mpr hy,
    fun k l u hu ↦ hw k l (a + b - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩⟩

/-- Under positive alignment on $[a, b]$ with $0 \le w_{ij} \le K$ on $(a, b)$ and $2 \le N$,
any upper bound $M$ on $\langle y_j(a), v \rangle$ across all agents $j$ propagates to every agent
$i$ at every time $s \in [a, b]$. -/
theorem posAlignment_inner_le {N d : ℕ} {w : Fin N → Fin N → ℝ → ℝ}
    {y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {a b K M s : ℝ}
    (hN : 2 ≤ N) (hK : 0 ≤ K) (hy : IsPosAlignmentOn w y a b)
    (hw : ∀ i j : Fin N, ∀ u ∈ Set.Ioo a b, 0 ≤ w i j u ∧ w i j u ≤ K)
    (v : EuclideanSpace ℝ (Fin d)) (hM : ∀ j : Fin N, inner ℝ (y j a) v ≤ M)
    (hs : s ∈ Set.Icc a b) (i : Fin N) :
    inner ℝ (y i s) v ≤ M := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := Finset.univ_nonempty
  let Φ : ℝ → ℝ := fun t ↦ Finset.univ.sup' hne (fun j ↦ inner ℝ (y j t) v)
  have hΦcont : ContinuousOn Φ (Set.Icc a b) :=
    ContinuousOn.finset_sup'_apply hne fun j _ ↦ (hy.1 j).inner continuousOn_const
  refine (Finset.le_sup' (fun j ↦ inner ℝ (y j s) v) (Finset.mem_univ i)).trans ?_
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  by_contra hnot
  push Not at hnot
  let B : Set ℝ := Set.Icc a b ∩ Φ ⁻¹' Set.Ici (M + ε)
  have hB_compact : IsCompact B := isCompact_Icc.of_isClosed_subset
    (hΦcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) Set.inter_subset_left
  obtain ⟨S, ⟨hS_Icc, hS_ge⟩, hS_min⟩ := hB_compact.exists_isLeast ⟨s, hs, hnot⟩
  have hS_ge' : M + ε ≤ Φ S := hS_ge
  have hΦa : Φ a ≤ M := Finset.sup'_le hne _ fun j _ ↦ hM j
  have haS : a < S := lt_of_le_of_ne hS_Icc.1 fun hEq ↦ by subst hEq; linarith
  let K' : ℝ := K + 1
  have hK' : 0 < K' := by linarith
  have hS_lt_each : ∀ k : Fin N, inner ℝ (y k S) v < M + ε := by
    intro k
    have hfk_cont : ContinuousOn (fun r ↦ inner ℝ (y k r) v) (Set.Icc a S) :=
      ((hy.1 k).mono (Set.Icc_subset_Icc_right hS_Icc.2)).inner continuousOn_const
    have hderiv_le : ∀ u ∈ Set.Ioo a S,
        (∑ j ∈ Finset.univ.erase k,
          ((1 / ((N : ℝ) - 1)) * w k j u) * (inner ℝ (y j u) v - inner ℝ (y k u) v)) ≤
          -K' * inner ℝ (y k u) v + K' * (M + ε) := by
      intro u hu
      have hu_ab : u ∈ Set.Ioo a b := ⟨hu.1, hu.2.trans_le hS_Icc.2⟩
      have hu_lt : Φ u < M + ε := by
        by_contra hge
        push Not at hge
        exact hu.2.not_ge (hS_min ⟨⟨hu.1.le, hu.2.le.trans hS_Icc.2⟩, hge⟩)
      have hk_lt : inner ℝ (y k u) v < M + ε :=
        (Finset.le_sup' (fun j ↦ inner ℝ (y j u) v) (Finset.mem_univ k)).trans_lt hu_lt
      have hsum := erase_weighted_sum_le (fun j ↦ w k j u)
        (fun j ↦ inner ℝ (y j u) v - inner ℝ (y k u) v) (K := K')
        (B := M + ε - inner ℝ (y k u) v) hN k (by linarith)
        (fun j ↦ ⟨(hw k j u hu_ab).1, (hw k j u hu_ab).2.trans (by dsimp [K']; linarith)⟩)
        fun j ↦ by
          have hj := (Finset.le_sup' (fun l ↦ inner ℝ (y l u) v) (Finset.mem_univ j)).trans_lt hu_lt
          linarith
      linarith
    have hgr := scalar_gronwall_upper_const_Icc (lam := -K') (c := K' * (M + ε))
      (neg_ne_zero.mpr hK'.ne') hfk_cont
      (fun u hu ↦ hasDerivAt_posAlignment_inner hy v k ⟨hu.1, hu.2.trans_le hS_Icc.2⟩)
      hderiv_le le_rfl haS.le le_rfl
    have hexp_pos : 0 < Real.exp (-K' * (S - a)) := Real.exp_pos _
    have hdiv : K' * (M + ε) / -K' = -(M + ε) := by field_simp [hK'.ne']
    rw [hdiv] at hgr
    nlinarith [hM k, mul_pos hε hexp_pos]
  exact ((Finset.sup'_lt_iff hne).mpr fun k _ ↦ hS_lt_each k).not_ge hS_ge'

/-- Maximum-projection form of `posAlignment_inner_le`: on $[a, b]$, every directional projection
$\langle y_i(s), v \rangle$ is bounded above by $\max_j \langle y_j(a), v \rangle$. -/
theorem posAlignment_inner_le_sup' {N d : ℕ} {w : Fin N → Fin N → ℝ → ℝ}
    {y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {a b K s : ℝ}
    (hN : 2 ≤ N) (hK : 0 ≤ K) (hy : IsPosAlignmentOn w y a b)
    (hw : ∀ i j : Fin N, ∀ u ∈ Set.Ioo a b, 0 ≤ w i j u ∧ w i j u ≤ K)
    (hne : (Finset.univ : Finset (Fin N)).Nonempty)
    (v : EuclideanSpace ℝ (Fin d)) (hs : s ∈ Set.Icc a b) (i : Fin N) :
    inner ℝ (y i s) v ≤ Finset.univ.sup' hne (fun j ↦ inner ℝ (y j a) v) :=
  posAlignment_inner_le hN hK hy hw v
    (fun j ↦ Finset.le_sup' (fun k ↦ inner ℝ (y k a) v) (Finset.mem_univ j)) hs i

/-- Under positive alignment on $[a, b]$ with $0 \le w_{ij} \le K$ on $(a, b)$ and $2 \le N$,
any lower bound $m$ on $\langle y_j(a), v \rangle$ across all agents $j$ propagates to every agent
$i$ at every time $s \in [a, b]$. -/
theorem posAlignment_le_inner {N d : ℕ} {w : Fin N → Fin N → ℝ → ℝ}
    {y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {a b K m s : ℝ}
    (hN : 2 ≤ N) (hK : 0 ≤ K) (hy : IsPosAlignmentOn w y a b)
    (hw : ∀ i j : Fin N, ∀ u ∈ Set.Ioo a b, 0 ≤ w i j u ∧ w i j u ≤ K)
    (v : EuclideanSpace ℝ (Fin d)) (hm : ∀ j : Fin N, m ≤ inner ℝ (y j a) v)
    (hs : s ∈ Set.Icc a b) (i : Fin N) :
    m ≤ inner ℝ (y i s) v := by
  have h := posAlignment_inner_le hN hK hy hw (-v) (M := -m)
    (fun j ↦ by rw [inner_neg_right]; linarith [hm j]) hs i
  rw [inner_neg_right] at h
  linarith

/-- Minimum-projection form of `posAlignment_le_inner`: on $[a, b]$, every directional projection
$\langle y_i(s), v \rangle$ is bounded below by $\min_j \langle y_j(a), v \rangle$. -/
theorem posAlignment_inf'_le_inner {N d : ℕ} {w : Fin N → Fin N → ℝ → ℝ}
    {y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {a b K s : ℝ}
    (hN : 2 ≤ N) (hK : 0 ≤ K) (hy : IsPosAlignmentOn w y a b)
    (hw : ∀ i j : Fin N, ∀ u ∈ Set.Ioo a b, 0 ≤ w i j u ∧ w i j u ≤ K)
    (hne : (Finset.univ : Finset (Fin N)).Nonempty)
    (v : EuclideanSpace ℝ (Fin d)) (hs : s ∈ Set.Icc a b) (i : Fin N) :
    Finset.univ.inf' hne (fun j ↦ inner ℝ (y j a) v) ≤ inner ℝ (y i s) v :=
  posAlignment_le_inner hN hK hy hw v
    (fun j ↦ Finset.inf'_le (fun k ↦ inner ℝ (y k a) v) (Finset.mem_univ j)) hs i

/-- Under negative alignment on $[a, b]$ with $0 \le w_{ij} \le K$ on $(a, b)$ and $2 \le N$,
any upper bound $M$ on $\langle y_j(b), v \rangle$ at the right endpoint propagates backward to
every agent $i$ at every time $s \in [a, b]$. -/
theorem negAlignment_inner_le {N d : ℕ} {w : Fin N → Fin N → ℝ → ℝ}
    {y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {a b K M s : ℝ}
    (hN : 2 ≤ N) (hK : 0 ≤ K) (hy : IsNegAlignmentOn w y a b)
    (hw : ∀ i j : Fin N, ∀ u ∈ Set.Ioo a b, 0 ≤ w i j u ∧ w i j u ≤ K)
    (v : EuclideanSpace ℝ (Fin d)) (hM : ∀ j : Fin N, inner ℝ (y j b) v ≤ M)
    (hs : s ∈ Set.Icc a b) (i : Fin N) :
    inner ℝ (y i s) v ≤ M := by
  obtain ⟨hy_rev, hw_rev⟩ := isPosAlignmentOn_timeReverse_of_neg hy hw
  have h := posAlignment_inner_le (s := a + b - s) hN hK hy_rev hw_rev v
    (fun j ↦ by simpa using hM j) ⟨by linarith [hs.2], by linarith [hs.1]⟩ i
  simpa [sub_sub_cancel] using h

/-- Maximum-projection form of `negAlignment_inner_le`: on $[a, b]$, every directional projection
$\langle y_i(s), v \rangle$ is bounded above by $\max_j \langle y_j(b), v \rangle$. -/
theorem negAlignment_inner_le_sup' {N d : ℕ} {w : Fin N → Fin N → ℝ → ℝ}
    {y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {a b K s : ℝ}
    (hN : 2 ≤ N) (hK : 0 ≤ K) (hy : IsNegAlignmentOn w y a b)
    (hw : ∀ i j : Fin N, ∀ u ∈ Set.Ioo a b, 0 ≤ w i j u ∧ w i j u ≤ K)
    (hne : (Finset.univ : Finset (Fin N)).Nonempty)
    (v : EuclideanSpace ℝ (Fin d)) (hs : s ∈ Set.Icc a b) (i : Fin N) :
    inner ℝ (y i s) v ≤ Finset.univ.sup' hne (fun j ↦ inner ℝ (y j b) v) :=
  negAlignment_inner_le hN hK hy hw v
    (fun j ↦ Finset.le_sup' (fun k ↦ inner ℝ (y k b) v) (Finset.mem_univ j)) hs i

/-- Under negative alignment on $[a, b]$ with $0 \le w_{ij} \le K$ on $(a, b)$ and $2 \le N$,
any lower bound $m$ on $\langle y_j(b), v \rangle$ at the right endpoint propagates backward to
every agent $i$ at every time $s \in [a, b]$. -/
theorem negAlignment_le_inner {N d : ℕ} {w : Fin N → Fin N → ℝ → ℝ}
    {y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {a b K m s : ℝ}
    (hN : 2 ≤ N) (hK : 0 ≤ K) (hy : IsNegAlignmentOn w y a b)
    (hw : ∀ i j : Fin N, ∀ u ∈ Set.Ioo a b, 0 ≤ w i j u ∧ w i j u ≤ K)
    (v : EuclideanSpace ℝ (Fin d)) (hm : ∀ j : Fin N, m ≤ inner ℝ (y j b) v)
    (hs : s ∈ Set.Icc a b) (i : Fin N) :
    m ≤ inner ℝ (y i s) v := by
  have h := negAlignment_inner_le hN hK hy hw (-v) (M := -m)
    (fun j ↦ by rw [inner_neg_right]; linarith [hm j]) hs i
  rw [inner_neg_right] at h
  linarith

/-- Minimum-projection form of `negAlignment_le_inner`: on $[a, b]$, every directional projection
$\langle y_i(s), v \rangle$ is bounded below by $\min_j \langle y_j(b), v \rangle$. -/
theorem negAlignment_inf'_le_inner {N d : ℕ} {w : Fin N → Fin N → ℝ → ℝ}
    {y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {a b K s : ℝ}
    (hN : 2 ≤ N) (hK : 0 ≤ K) (hy : IsNegAlignmentOn w y a b)
    (hw : ∀ i j : Fin N, ∀ u ∈ Set.Ioo a b, 0 ≤ w i j u ∧ w i j u ≤ K)
    (hne : (Finset.univ : Finset (Fin N)).Nonempty)
    (v : EuclideanSpace ℝ (Fin d)) (hs : s ∈ Set.Icc a b) (i : Fin N) :
    Finset.univ.inf' hne (fun j ↦ inner ℝ (y j b) v) ≤ inner ℝ (y i s) v :=
  negAlignment_le_inner hN hK hy hw v
    (fun j ↦ Finset.inf'_le (fun k ↦ inner ℝ (y k b) v) (Finset.mem_univ j)) hs i

/-- Under positive alignment on $[a, b]$ with $0 \le w_{ij} \le K$ on $(a, b)$ and $2 \le N$,
the distance $\|y_i(s_1) - y_j(s_2)\|$ between any two agents at any two times
$s_1, s_2 \in [a, b]$ is bounded above by the initial diameter at $a$. -/
theorem posAlignment_norm_sub_le {N d : ℕ} {w : Fin N → Fin N → ℝ → ℝ}
    {y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {a b K s₁ s₂ : ℝ}
    (hN : 2 ≤ N) (hK : 0 ≤ K) (hy : IsPosAlignmentOn w y a b)
    (hw : ∀ k l : Fin N, ∀ u ∈ Set.Ioo a b, 0 ≤ w k l u ∧ w k l u ≤ K)
    (hs₁ : s₁ ∈ Set.Icc a b) (hs₂ : s₂ ∈ Set.Icc a b) (i j : Fin N) :
    ‖y i s₁ - y j s₂‖ ≤ configDiam (fun k ↦ y k a) := by
  rcases eq_or_ne (y i s₁ - y j s₂) 0 with h0 | hne0
  · rw [h0, norm_zero]
    exact configDiam_nonneg _
  · have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
    have hne : (Finset.univ : Finset (Fin N)).Nonempty := Finset.univ_nonempty
    obtain ⟨v, hv, hinner⟩ := exists_unit_inner_eq_norm hne0
    calc
      ‖y i s₁ - y j s₂‖ = inner ℝ (y i s₁) v - inner ℝ (y j s₂) v := by
        rw [← hinner, inner_sub_left]
      _ ≤ Finset.univ.sup' hne (fun k ↦ inner ℝ (y k a) v) -
            Finset.univ.inf' hne (fun k ↦ inner ℝ (y k a) v) :=
        sub_le_sub (posAlignment_inner_le_sup' hN hK hy hw hne v hs₁ i)
          (posAlignment_inf'_le_inner hN hK hy hw hne v hs₂ j)
      _ ≤ configDiam (fun k ↦ y k a) :=
        sup'_sub_inf'_inner_le_configDiam (fun k ↦ y k a) hne hv

/-- Under positive alignment on $[a, b]$ with $0 \le w_{ij} \le K$ on $(a, b)$ and $2 \le N$,
the configuration diameter at any time $s \in [a, b]$ does not exceed the diameter at $a$. -/
theorem posAlignment_diam_le {N d : ℕ} {w : Fin N → Fin N → ℝ → ℝ}
    {y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {a b K s : ℝ}
    (hN : 2 ≤ N) (hK : 0 ≤ K) (hy : IsPosAlignmentOn w y a b)
    (hw : ∀ k l : Fin N, ∀ u ∈ Set.Ioo a b, 0 ≤ w k l u ∧ w k l u ≤ K)
    (hs : s ∈ Set.Icc a b) :
    configDiam (fun k ↦ y k s) ≤ configDiam (fun k ↦ y k a) :=
  (configDiam_le_iff (configDiam_nonneg _)).mpr fun i j ↦
    posAlignment_norm_sub_le hN hK hy hw hs hs i j

/-- Under negative alignment on $[a, b]$ with $0 \le w_{ij} \le K$ on $(a, b)$ and $2 \le N$,
the distance $\|y_i(s_1) - y_j(s_2)\|$ between any two agents at any two times
$s_1, s_2 \in [a, b]$ is bounded above by the terminal diameter at $b$. -/
theorem negAlignment_norm_sub_le {N d : ℕ} {w : Fin N → Fin N → ℝ → ℝ}
    {y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {a b K s₁ s₂ : ℝ}
    (hN : 2 ≤ N) (hK : 0 ≤ K) (hy : IsNegAlignmentOn w y a b)
    (hw : ∀ k l : Fin N, ∀ u ∈ Set.Ioo a b, 0 ≤ w k l u ∧ w k l u ≤ K)
    (hs₁ : s₁ ∈ Set.Icc a b) (hs₂ : s₂ ∈ Set.Icc a b) (i j : Fin N) :
    ‖y i s₁ - y j s₂‖ ≤ configDiam (fun k ↦ y k b) := by
  obtain ⟨hy_rev, hw_rev⟩ := isPosAlignmentOn_timeReverse_of_neg hy hw
  have h := posAlignment_norm_sub_le (s₁ := a + b - s₁) (s₂ := a + b - s₂) hN hK hy_rev hw_rev
    ⟨by linarith [hs₁.2], by linarith [hs₁.1]⟩ ⟨by linarith [hs₂.2], by linarith [hs₂.1]⟩ i j
  simpa [sub_sub_cancel] using h

/-- Under negative alignment on $[a, b]$ with $0 \le w_{ij} \le K$ on $(a, b)$ and $2 \le N$,
the configuration diameter at any time $s \in [a, b]$ does not exceed the terminal diameter
at $b$. -/
theorem negAlignment_diam_le {N d : ℕ} {w : Fin N → Fin N → ℝ → ℝ}
    {y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {a b K s : ℝ}
    (hN : 2 ≤ N) (hK : 0 ≤ K) (hy : IsNegAlignmentOn w y a b)
    (hw : ∀ k l : Fin N, ∀ u ∈ Set.Ioo a b, 0 ≤ w k l u ∧ w k l u ≤ K)
    (hs : s ∈ Set.Icc a b) :
    configDiam (fun k ↦ y k s) ≤ configDiam (fun k ↦ y k b) :=
  (configDiam_le_iff (configDiam_nonneg _)).mpr fun i j ↦
    negAlignment_norm_sub_le hN hK hy hw hs hs i j

/-- Under positive alignment on $[a, b]$ with $0 \le w_{ij} \le K$ on $(a, b)$ and $2 \le N$,
each agent's Euclidean norm at $s \in [a, b]$ is bounded above by the initial max-norm at $a$. -/
theorem posAlignment_norm_le {N d : ℕ} {w : Fin N → Fin N → ℝ → ℝ}
    {y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {a b K s : ℝ}
    (hN : 2 ≤ N) (hK : 0 ≤ K) (hy : IsPosAlignmentOn w y a b)
    (hw : ∀ k l : Fin N, ∀ u ∈ Set.Ioo a b, 0 ≤ w k l u ∧ w k l u ≤ K)
    (hs : s ∈ Set.Icc a b) (i : Fin N) :
    ‖y i s‖ ≤ configMaxNorm (fun k ↦ y k a) := by
  rcases eq_or_ne (y i s) 0 with h0 | hne0
  · rw [h0, norm_zero]
    exact configMaxNorm_nonneg _
  · obtain ⟨v, hv, hinner⟩ := exists_unit_inner_eq_norm hne0
    rw [← hinner]
    exact posAlignment_inner_le hN hK hy hw v
      (fun j ↦ (inner_le_norm_of_norm_eq_one (y j a) hv).trans
        (norm_le_configMaxNorm (fun k ↦ y k a) j)) hs i

/-- Under negative alignment on $[a, b]$ with $0 \le w_{ij} \le K$ on $(a, b)$ and $2 \le N$,
each agent's Euclidean norm at $s \in [a, b]$ is bounded above by the terminal max-norm at $b$. -/
theorem negAlignment_norm_le_right {N d : ℕ} {w : Fin N → Fin N → ℝ → ℝ}
    {y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {a b K s : ℝ}
    (hN : 2 ≤ N) (hK : 0 ≤ K) (hy : IsNegAlignmentOn w y a b)
    (hw : ∀ k l : Fin N, ∀ u ∈ Set.Ioo a b, 0 ≤ w k l u ∧ w k l u ≤ K)
    (hs : s ∈ Set.Icc a b) (i : Fin N) :
    ‖y i s‖ ≤ configMaxNorm (fun k ↦ y k b) := by
  obtain ⟨hy_rev, hw_rev⟩ := isPosAlignmentOn_timeReverse_of_neg hy hw
  have h := posAlignment_norm_le (s := a + b - s) hN hK hy_rev hw_rev
    ⟨by linarith [hs.2], by linarith [hs.1]⟩ i
  simpa [sub_sub_cancel] using h

/-- Unconditional repulsive-interval max-norm growth bound: under negative alignment on $[a, b]$
with $0 \le w_{ij} \le K$ on $(a, b)$ and $2 \le N$, every agent's Euclidean norm on $[a, b]$
satisfies $\|y_i(s)\| \le e^{2 K (b - a)} \max_k \|y_k(a)\|$. -/
theorem negAlignment_norm_le_exp_two {N d : ℕ} {w : Fin N → Fin N → ℝ → ℝ}
    {y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {a b K s : ℝ}
    (hN : 2 ≤ N) (hK : 0 ≤ K) (hy : IsNegAlignmentOn w y a b)
    (hw : ∀ k l : Fin N, ∀ u ∈ Set.Ioo a b, 0 ≤ w k l u ∧ w k l u ≤ K)
    (hs : s ∈ Set.Icc a b) (i : Fin N) :
    ‖y i s‖ ≤ Real.exp (2 * K * (b - a)) * configMaxNorm (fun k ↦ y k a) := by
  have hab : a ≤ b := hs.1.trans hs.2
  let Y : ℝ → Fin N → EuclideanSpace ℝ (Fin d) := fun u k ↦ y k u
  let Y' : ℝ → Fin N → EuclideanSpace ℝ (Fin d) := fun u k ↦
    ∑ j ∈ Finset.univ.erase k, (-(1 / ((N : ℝ) - 1)) * w k j u) • (y j u - y k u)
  have hYcont : ContinuousOn Y (Set.Icc a b) := continuousOn_pi.mpr hy.1
  have hYderiv : ∀ u ∈ Set.Ioo a b, HasDerivAt Y (Y' u) u :=
    fun u hu ↦ hasDerivAt_pi.mpr fun k ↦ hy.2 k u hu
  have hbound : ∀ u ∈ Set.Ioo a b, ‖Y' u‖ ≤ (2 * K) * ‖Y u‖ + 0 := by
    intro u hu
    rw [add_zero, pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (norm_nonneg (Y u)))]
    intro k
    have hpos_factor : 0 ≤ 1 / ((N : ℝ) - 1) := (one_div_pred_pos hN).le
    refine (norm_sum_le _ _).trans ?_
    have hsum := erase_weighted_sum_le (fun j ↦ w k j u) (fun j ↦ ‖y j u - y k u‖)
      (K := K) (B := 2 * ‖Y u‖) hN k (by positivity) (fun j ↦ hw k j u hu) fun j ↦ by
        linarith [norm_sub_le (y j u) (y k u), norm_le_pi_norm (Y u) j, norm_le_pi_norm (Y u) k]
    refine (Finset.sum_le_sum fun j _ ↦ le_of_eq ?_).trans (hsum.trans_eq (by ring))
    rw [norm_smul, Real.norm_eq_abs, neg_mul, abs_neg,
      abs_of_nonneg (mul_nonneg hpos_factor (hw k j u hu).1)]
  have hinit : ‖Y a‖ ≤ configMaxNorm (fun k ↦ y k a) := by
    rw [Pi.norm_def, configMaxNorm_def]
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le ⟨le_rfl, hab⟩ hYcont hYderiv
    hinit hbound s hs
  rw [gronwallBound_ε0, abs_of_nonneg (sub_nonneg.mpr hs.1)] at hgr
  calc
    ‖y i s‖ ≤ ‖Y s‖ := norm_le_pi_norm (Y s) i
    _ ≤ configMaxNorm (fun k ↦ y k a) * Real.exp (2 * K * (s - a)) := hgr
    _ ≤ configMaxNorm (fun k ↦ y k a) * Real.exp (2 * K * (b - a)) :=
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 a) (by positivity)))
        (configMaxNorm_nonneg _)
    _ = Real.exp (2 * K * (b - a)) * configMaxNorm (fun k ↦ y k a) := mul_comm _ _

private lemma negAlignment_inner_upper_bound {N d : ℕ} {w : Fin N → Fin N → ℝ → ℝ}
    {y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {a b K : ℝ}
    (hN : 2 ≤ N) (hab : a ≤ b) (hK : 0 < K)
    (hy : IsNegAlignmentOn w y a b)
    (hw : ∀ k l : Fin N, ∀ u ∈ Set.Ioo a b, 0 ≤ w k l u ∧ w k l u ≤ K)
    (hne : (Finset.univ : Finset (Fin N)).Nonempty)
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    inner ℝ (y i b) v ≤
      Real.exp (K * (b - a)) * inner ℝ (y i a) v -
        Finset.univ.inf' hne (fun k ↦ inner ℝ (y k b) v) * (Real.exp (K * (b - a)) - 1) := by
  let m_b : ℝ := Finset.univ.inf' hne (fun k ↦ inner ℝ (y k b) v)
  have hf_cont : ContinuousOn (fun u ↦ inner ℝ (y i u) v) (Set.Icc a b) :=
    (hy.1 i).inner continuousOn_const
  have hderiv : ∀ u ∈ Set.Ioo a b,
      (∑ j ∈ Finset.univ.erase i,
        ((1 / ((N : ℝ) - 1)) * w i j u) * (inner ℝ (y i u) v - inner ℝ (y j u) v)) ≤
        K * inner ℝ (y i u) v + (-K * m_b) := by
    intro u hu
    have hu_Icc : u ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hu
    have hi_ge : m_b ≤ inner ℝ (y i u) v :=
      negAlignment_inf'_le_inner hN hK.le hy hw hne v hu_Icc i
    have hsum := erase_weighted_sum_le (fun j ↦ w i j u)
      (fun j ↦ inner ℝ (y i u) v - inner ℝ (y j u) v) (K := K)
      (B := inner ℝ (y i u) v - m_b) hN i (by linarith) (fun j ↦ hw i j u hu) fun j ↦ by
        linarith [negAlignment_inf'_le_inner hN hK.le hy hw hne v hu_Icc j]
    linarith
  have hgr := scalar_gronwall_upper_const_Icc hK.ne' hf_cont
    (fun u hu ↦ hasDerivAt_negAlignment_inner hy v i hu) hderiv le_rfl hab le_rfl
  refine hgr.trans_eq ?_
  have : -K * m_b / K = -m_b := by field_simp [hK.ne']
  rw [this]
  ring

/-- Repulsive-interval max-norm bound under the short-interval condition
$b - a < \frac{\ln 2}{K}$: for every $s \in [a, b]$ and $i$,
$\|y_i(s)\| \le \frac{e^{K (b - a)}}{2 - e^{K (b - a)}} \max_k \|y_k(a)\|$. -/
theorem negAlignment_norm_le_badGrowth {N d : ℕ} {w : Fin N → Fin N → ℝ → ℝ}
    {y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {a b K s : ℝ}
    (hN : 2 ≤ N) (hK : 0 < K) (hlen : b - a < Real.log 2 / K)
    (hy : IsNegAlignmentOn w y a b)
    (hw : ∀ k l : Fin N, ∀ u ∈ Set.Ioo a b, 0 ≤ w k l u ∧ w k l u ≤ K)
    (hs : s ∈ Set.Icc a b) (i : Fin N) :
    ‖y i s‖ ≤
      (Real.exp (K * (b - a)) / (2 - Real.exp (K * (b - a)))) *
        configMaxNorm (fun k ↦ y k a) := by
  have hab : a ≤ b := hs.1.trans hs.2
  have hexp_lt : Real.exp (K * (b - a)) < 2 := by
    have hKba : K * (b - a) < Real.log 2 := by linarith [(lt_div_iff₀ hK).mp hlen]
    simpa [Real.exp_log (zero_lt_two' ℝ)] using Real.exp_lt_exp.mpr hKba
  have hdenom : 0 < 2 - Real.exp (K * (b - a)) := sub_pos.mpr hexp_lt
  refine (negAlignment_norm_le_right hN hK.le hy hw hs i).trans ?_
  obtain ⟨i₀, hi₀⟩ := exists_norm_eq_configMaxNorm (by omega : 1 ≤ N) (fun k ↦ y k b)
  let M_a : ℝ := configMaxNorm (fun k ↦ y k a)
  let M_b : ℝ := configMaxNorm (fun k ↦ y k b)
  rcases eq_or_ne (y i₀ b) 0 with h0 | hne0
  · have hMb0 : configMaxNorm (fun k ↦ y k b) = 0 := by rw [← hi₀, h0, norm_zero]
    rw [hMb0]
    exact mul_nonneg (div_nonneg (Real.exp_nonneg _) hdenom.le) (configMaxNorm_nonneg _)
  · have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
    have hne : (Finset.univ : Finset (Fin N)).Nonempty := Finset.univ_nonempty
    obtain ⟨v, hv, hinner⟩ := exists_unit_inner_eq_norm hne0
    have hup := negAlignment_inner_upper_bound hN hab hK hy hw hne v i₀
    have hfa_le : inner ℝ (y i₀ a) v ≤ M_a :=
      (inner_le_norm_of_norm_eq_one (y i₀ a) hv).trans
        (norm_le_configMaxNorm (fun k ↦ y k a) i₀)
    have hmb_ge : -M_b ≤ Finset.univ.inf' hne (fun k ↦ inner ℝ (y k b) v) := by
      rw [Finset.le_inf'_iff]
      intro k _
      exact neg_le_of_abs_le ((abs_inner_le_norm_of_norm_eq_one (y k b) hv).trans
        (norm_le_configMaxNorm (fun l ↦ y l b) k))
    have hexp_ge_one : 1 ≤ Real.exp (K * (b - a)) :=
      Real.one_le_exp (mul_nonneg hK.le (sub_nonneg.mpr hab))
    have hMb_eq : inner ℝ (y i₀ b) v = M_b := by dsimp [M_b]; rw [hinner, hi₀]
    have hlin : (2 - Real.exp (K * (b - a))) * M_b ≤ Real.exp (K * (b - a)) * M_a := by
      have h1 : Real.exp (K * (b - a)) * inner ℝ (y i₀ a) v ≤ Real.exp (K * (b - a)) * M_a :=
        mul_le_mul_of_nonneg_left hfa_le (Real.exp_nonneg _)
      have h2 : -Finset.univ.inf' hne (fun k ↦ inner ℝ (y k b) v) *
          (Real.exp (K * (b - a)) - 1) ≤ M_b * (Real.exp (K * (b - a)) - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    change M_b ≤ (Real.exp (K * (b - a)) / (2 - Real.exp (K * (b - a)))) * M_a
    rw [div_mul_eq_mul_div, le_div_iff₀ hdenom]
    linarith

private lemma posAlignment_inner_step_le {N d : ℕ} {w : Fin N → Fin N → ℝ → ℝ}
    {y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {a b K s t : ℝ}
    (hN : 2 ≤ N) (hK : 0 ≤ K) (hy : IsPosAlignmentOn w y a b)
    (hw : ∀ k l : Fin N, ∀ u ∈ Set.Ioo a b, 0 ≤ w k l u ∧ w k l u ≤ K)
    (hne : (Finset.univ : Finset (Fin N)).Nonempty)
    (v : EuclideanSpace ℝ (Fin d)) (ha : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) (i : Fin N) :
    inner ℝ (y i t) v ≤
      Real.exp (-K * (t - s)) * inner ℝ (y i s) v +
        (1 - Real.exp (-K * (t - s))) * Finset.univ.sup' hne (fun k ↦ inner ℝ (y k a) v) := by
  let M_a : ℝ := Finset.univ.sup' hne (fun k ↦ inner ℝ (y k a) v)
  have hf_cont : ContinuousOn (fun u ↦ inner ℝ (y i u) v) (Set.Icc a b) :=
    (hy.1 i).inner continuousOn_const
  rcases hK.eq_or_lt with rfl | hKpos
  · have hderiv0 : ∀ u ∈ Set.Ioo a b,
        (∑ j ∈ Finset.univ.erase i,
          ((1 / ((N : ℝ) - 1)) * w i j u) * (inner ℝ (y j u) v - inner ℝ (y i u) v)) ≤
          0 * inner ℝ (y i u) v + 0 := by
      intro u hu
      have hw0 : ∀ j, w i j u = 0 := fun j ↦ le_antisymm (hw i j u hu).2 (hw i j u hu).1
      simp [hw0]
    simpa using scalar_gronwall_upper_Icc hf_cont continuousOn_const
      (fun u hu ↦ hasDerivAt_posAlignment_inner hy v i hu) hderiv0 ha hst ht
  · have hderiv : ∀ u ∈ Set.Ioo a b,
        (∑ j ∈ Finset.univ.erase i,
          ((1 / ((N : ℝ) - 1)) * w i j u) * (inner ℝ (y j u) v - inner ℝ (y i u) v)) ≤
          -K * inner ℝ (y i u) v + K * M_a := by
      intro u hu
      have hu_Icc : u ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hu
      have hi_le : inner ℝ (y i u) v ≤ M_a :=
        posAlignment_inner_le_sup' hN hKpos.le hy hw hne v hu_Icc i
      have hsum := erase_weighted_sum_le (fun j ↦ w i j u)
        (fun j ↦ inner ℝ (y j u) v - inner ℝ (y i u) v) (K := K)
        (B := M_a - inner ℝ (y i u) v) hN i (by linarith) (fun j ↦ hw i j u hu) fun j ↦ by
          linarith [posAlignment_inner_le_sup' hN hKpos.le hy hw hne v hu_Icc j]
      linarith
    have hgr := scalar_gronwall_upper_const_Icc (neg_ne_zero.mpr hKpos.ne') hf_cont
      (fun u hu ↦ hasDerivAt_posAlignment_inner hy v i hu) hderiv ha hst ht
    refine hgr.trans_eq ?_
    have : K * M_a / -K = -M_a := by field_simp [hKpos.ne']
    rw [this]
    ring

private lemma sup'_neg_eq_neg_inf' {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → ℝ) :
    s.sup' hs (fun k ↦ -f k) = -s.inf' hs f := by
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]
    exact fun k hk ↦ neg_le_neg (Finset.inf'_le f hk)
  · rw [neg_le, Finset.le_inf'_iff]
    exact fun k hk ↦ neg_le.mp (Finset.le_sup' (fun l ↦ -f l) hk)

/-- Under positive alignment on $[a, b]$ with $0 \le w_{ij} \le K$ on $(a, b)$ and $2 \le N$,
for any unit vector $v \in \mathbb{R}^d$ and intermediate times $a \le s \le t \le b$,
$\langle y_i(t) - y_j(t), v \rangle \le e^{-K (t - s)} \langle y_i(s) - y_j(s), v \rangle
+ (1 - e^{-K (t - s)}) \mathrm{diam}(y(a))$. -/
theorem posAlignment_inner_sub_le {N d : ℕ} {w : Fin N → Fin N → ℝ → ℝ}
    {y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {a b K s t : ℝ}
    (hN : 2 ≤ N) (hK : 0 ≤ K) (hy : IsPosAlignmentOn w y a b)
    (hw : ∀ k l : Fin N, ∀ u ∈ Set.Ioo a b, 0 ≤ w k l u ∧ w k l u ≤ K)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    (ha : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) (i j : Fin N) :
    inner ℝ (y i t - y j t) v ≤
      Real.exp (-K * (t - s)) * inner ℝ (y i s - y j s) v +
        (1 - Real.exp (-K * (t - s))) * configDiam (fun k ↦ y k a) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := Finset.univ_nonempty
  have hi := posAlignment_inner_step_le hN hK hy hw hne v ha hst ht i
  have hj := posAlignment_inner_step_le hN hK hy hw hne (-v) ha hst ht j
  simp only [inner_neg_right, sup'_neg_eq_neg_inf'] at hj
  have h1_nonneg : 0 ≤ 1 - Real.exp (-K * (t - s)) := by
    linarith [Real.exp_le_one_iff.mpr (by nlinarith : -K * (t - s) ≤ 0)]
  have hdiam := sup'_sub_inf'_inner_le_configDiam (fun k ↦ y k a) hne hv
  calc
    inner ℝ (y i t - y j t) v = inner ℝ (y i t) v + -inner ℝ (y j t) v := by
      rw [inner_sub_left]; ring
    _ ≤ Real.exp (-K * (t - s)) * inner ℝ (y i s - y j s) v +
          (1 - Real.exp (-K * (t - s))) *
            (Finset.univ.sup' hne (fun k ↦ inner ℝ (y k a) v) -
              Finset.univ.inf' hne (fun k ↦ inner ℝ (y k a) v)) := by
      rw [inner_sub_left]; linarith
    _ ≤ Real.exp (-K * (t - s)) * inner ℝ (y i s - y j s) v +
          (1 - Real.exp (-K * (t - s))) * configDiam (fun k ↦ y k a) := by
      gcongr

/-- Variable-lower-bound positive-interval diameter contraction: under positive alignment on
$[a, b]$ with $2 \le N$, $a \le b$, $0 < K$, and a continuous lower-bound profile
$\psi_{\mathrm{low}} : \mathbb{R} \to \mathbb{R}$ satisfying
$0 \le \psi_{\mathrm{low}}(s) \le w_{ij}(s) \le K$ on $(a, b)$, the diameter at $b$ contracts by
at most
$\max\!\left(1 - e^{-K(b-a)},\, 1 - \int_a^b \psi_{\mathrm{low}}(s) e^{-K(b-s)}\, ds\right)$. -/
theorem posAlignment_diam_contraction_var {N d : ℕ} {w : Fin N → Fin N → ℝ → ℝ}
    {y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {ψ_low : ℝ → ℝ} {a b K : ℝ}
    (hN : 2 ≤ N) (hab : a ≤ b) (hK : 0 < K)
    (hy : IsPosAlignmentOn w y a b) (hψ : ContinuousOn ψ_low (Set.Icc a b))
    (hw : ∀ i j : Fin N, ∀ s ∈ Set.Ioo a b,
      0 ≤ ψ_low s ∧ ψ_low s ≤ w i j s ∧ w i j s ≤ K) :
    configDiam (fun k ↦ y k b) ≤
      max (1 - Real.exp (-K * (b - a)))
        (1 - ∫ s in a..b, ψ_low s * Real.exp (-K * (b - s))) *
        configDiam (fun k ↦ y k a) := by
  let D_a : ℝ := configDiam (fun k ↦ y k a)
  let D_b : ℝ := configDiam (fun k ↦ y k b)
  let C : ℝ := max (1 - Real.exp (-K * (b - a)))
    (1 - ∫ s in a..b, ψ_low s * Real.exp (-K * (b - s)))
  change D_b ≤ C * D_a
  rcases hab.eq_or_lt with rfl | hab_lt
  · have h1 : 1 ≤ C := by
      dsimp [C]
      rw [intervalIntegral.integral_same, sub_zero]
      exact le_max_right _ _
    exact (one_mul D_a).symm.trans_le (mul_le_mul_of_nonneg_right h1 (configDiam_nonneg _))
  have hw0 : ∀ k l : Fin N, ∀ u ∈ Set.Ioo a b, 0 ≤ w k l u ∧ w k l u ≤ K :=
    fun k l u hu ↦ ⟨(hw k l u hu).1.trans (hw k l u hu).2.1, (hw k l u hu).2.2⟩
  have hC_nonneg : 0 ≤ C := by
    have : 0 ≤ 1 - Real.exp (-K * (b - a)) := by
      linarith [Real.exp_le_one_iff.mpr (by nlinarith [hab_lt.le, hK.le] : -K * (b - a) ≤ 0)]
    exact this.trans (le_max_left _ _)
  obtain ⟨i, j, hij⟩ := exists_norm_sub_eq_configDiam (by omega : 1 ≤ N) (fun k ↦ y k b)
  rcases eq_or_ne (y i b - y j b) 0 with h0 | hne0
  · have hDb0 : D_b = 0 := by dsimp [D_b]; rw [← hij, h0, norm_zero]
    rw [hDb0]
    exact mul_nonneg hC_nonneg (configDiam_nonneg _)
  obtain ⟨v, hv, hinner⟩ := exists_unit_inner_eq_norm hne0
  have hDb_eq : inner ℝ (y i b - y j b) v = D_b := by dsimp [D_b]; rw [hinner, hij]
  by_cases hneg : ∃ s ∈ Set.Ico a b, inner ℝ (y i s - y j s) v < 0
  · obtain ⟨s, ⟨has, hsb⟩, hs_neg⟩ := hneg
    have hstep := posAlignment_inner_sub_le hN hK.le hy hw0 hv has hsb.le le_rfl i j
    have hexp_pos : 0 < Real.exp (-K * (b - s)) := Real.exp_pos _
    have hexp_mono : Real.exp (-K * (b - a)) ≤ Real.exp (-K * (b - s)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h1_le : 1 - Real.exp (-K * (b - s)) ≤ C :=
      (sub_le_sub_left hexp_mono 1).trans (le_max_left _ _)
    calc
      D_b = inner ℝ (y i b - y j b) v := hDb_eq.symm
      _ ≤ (1 - Real.exp (-K * (b - s))) * D_a := by dsimp [D_a] at *; nlinarith
      _ ≤ C * D_a := mul_le_mul_of_nonneg_right h1_le (configDiam_nonneg _)
  · push Not at hneg
    have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
    have hne : (Finset.univ : Finset (Fin N)).Nonempty := Finset.univ_nonempty
    let M_a : ℝ := Finset.univ.sup' hne (fun k ↦ inner ℝ (y k a) v)
    let m_a : ℝ := Finset.univ.inf' hne (fun k ↦ inner ℝ (y k a) v)
    let φ : ℝ → ℝ := fun u ↦ inner ℝ (y i u - y j u) v
    have hφ_cont : ContinuousOn φ (Set.Icc a b) :=
      ((hy.1 i).sub (hy.1 j)).inner continuousOn_const
    have hg_cont : ContinuousOn (fun u ↦ (K - ψ_low u) * (M_a - m_a)) (Set.Icc a b) :=
      (continuousOn_const.sub hψ).mul continuousOn_const
    have hφ_deriv : ∀ u ∈ Set.Ioo a b,
        HasDerivAt φ
          ((∑ l ∈ Finset.univ.erase i,
              ((1 / ((N : ℝ) - 1)) * w i l u) * (inner ℝ (y l u) v - inner ℝ (y i u) v)) -
            ∑ l ∈ Finset.univ.erase j,
              ((1 / ((N : ℝ) - 1)) * w j l u) * (inner ℝ (y l u) v - inner ℝ (y j u) v)) u := by
      intro u hu
      convert (hasDerivAt_posAlignment_inner hy v i hu).sub
        (hasDerivAt_posAlignment_inner hy v j hu) using 1
      ext r
      exact inner_sub_left (y i r) (y j r) v
    have hφ_bound : ∀ u ∈ Set.Ioo a b,
        ((∑ l ∈ Finset.univ.erase i,
            ((1 / ((N : ℝ) - 1)) * w i l u) * (inner ℝ (y l u) v - inner ℝ (y i u) v)) -
          ∑ l ∈ Finset.univ.erase j,
            ((1 / ((N : ℝ) - 1)) * w j l u) * (inner ℝ (y l u) v - inner ℝ (y j u) v)) ≤
          -K * φ u + (K - ψ_low u) * (M_a - m_a) := by
      intro u hu
      have hu_Icc : u ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hu
      have hpos_factor : 0 ≤ 1 / ((N : ℝ) - 1) := (one_div_pred_pos hN).le
      have hN1 : ((N : ℝ) - 1) ≠ 0 := (sub_pos.mpr (by exact_mod_cast hN)).ne'
      have h_upper : ∀ k : Fin N, inner ℝ (y k u) v ≤ M_a :=
        fun k ↦ posAlignment_inner_le_sup' hN hK.le hy hw0 hne v hu_Icc k
      have h_lower : ∀ k : Fin N, m_a ≤ inner ℝ (y k u) v :=
        fun k ↦ posAlignment_inf'_le_inner hN hK.le hy hw0 hne v hu_Icc k
      have hS1 : (∑ l ∈ Finset.univ.erase i,
          ((1 / ((N : ℝ) - 1)) * w i l u) * (inner ℝ (y l u) v - inner ℝ (y i u) v)) ≤
          ((1 / ((N : ℝ) - 1)) * ψ_low u) *
            (∑ l ∈ Finset.univ.erase i, (inner ℝ (y l u) v - M_a)) +
            K * (M_a - inner ℝ (y i u) v) := by
        calc
          ∑ l ∈ Finset.univ.erase i,
              ((1 / ((N : ℝ) - 1)) * w i l u) * (inner ℝ (y l u) v - inner ℝ (y i u) v)
            ≤ ∑ l ∈ Finset.univ.erase i,
                (((1 / ((N : ℝ) - 1)) * ψ_low u) * (inner ℝ (y l u) v - M_a) +
                  ((1 / ((N : ℝ) - 1)) * K) * (M_a - inner ℝ (y i u) v)) := by
              refine Finset.sum_le_sum fun l _ ↦ ?_
              have h1 := mul_le_mul_of_nonpos_right
                (mul_le_mul_of_nonneg_left (hw i l u hu).2.1 hpos_factor)
                (by linarith [h_upper l] : inner ℝ (y l u) v - M_a ≤ 0)
              have h2 := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hw i l u hu).2.2 hpos_factor)
                (by linarith [h_upper i] : 0 ≤ M_a - inner ℝ (y i u) v)
              linarith
          _ = ((1 / ((N : ℝ) - 1)) * ψ_low u) *
                (∑ l ∈ Finset.univ.erase i, (inner ℝ (y l u) v - M_a)) +
                K * (M_a - inner ℝ (y i u) v) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
                card_erase_cast_eq hN i]
              field_simp
      have hS2 : -(∑ l ∈ Finset.univ.erase j,
          ((1 / ((N : ℝ) - 1)) * w j l u) * (inner ℝ (y l u) v - inner ℝ (y j u) v)) ≤
          K * (inner ℝ (y j u) v - m_a) +
            ((1 / ((N : ℝ) - 1)) * ψ_low u) *
              (∑ l ∈ Finset.univ.erase j, (m_a - inner ℝ (y l u) v)) := by
        rw [← Finset.sum_neg_distrib]
        calc
          ∑ l ∈ Finset.univ.erase j,
              -((1 / ((N : ℝ) - 1)) * w j l u * (inner ℝ (y l u) v - inner ℝ (y j u) v))
            ≤ ∑ l ∈ Finset.univ.erase j,
                (((1 / ((N : ℝ) - 1)) * K) * (inner ℝ (y j u) v - m_a) +
                  ((1 / ((N : ℝ) - 1)) * ψ_low u) * (m_a - inner ℝ (y l u) v)) := by
              refine Finset.sum_le_sum fun l _ ↦ ?_
              have h1 := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hw j l u hu).2.2 hpos_factor)
                (by linarith [h_lower j] : 0 ≤ inner ℝ (y j u) v - m_a)
              have h2 := mul_le_mul_of_nonpos_right
                (mul_le_mul_of_nonneg_left (hw j l u hu).2.1 hpos_factor)
                (by linarith [h_lower l] : m_a - inner ℝ (y l u) v ≤ 0)
              linarith
          _ = K * (inner ℝ (y j u) v - m_a) +
                ((1 / ((N : ℝ) - 1)) * ψ_low u) *
                  (∑ l ∈ Finset.univ.erase j, (m_a - inner ℝ (y l u) v)) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, card_erase_cast_eq hN j,
                ← Finset.mul_sum]
              field_simp
      have hcancel : (∑ l ∈ Finset.univ.erase i, (inner ℝ (y l u) v - M_a)) +
          (∑ l ∈ Finset.univ.erase j, (m_a - inner ℝ (y l u) v)) =
          -((N : ℝ) - 1) * (M_a - m_a) - φ u := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
          card_erase_cast_eq hN i, card_erase_cast_eq hN j,
          Finset.sum_erase_eq_sub (Finset.mem_univ i),
          Finset.sum_erase_eq_sub (Finset.mem_univ j)]
        dsimp [φ]
        rw [inner_sub_left]
        ring
      have hmul_cancel := congrArg (((1 / ((N : ℝ) - 1)) * ψ_low u) * ·) hcancel
      rw [mul_add] at hmul_cancel
      have hφu_nonneg : 0 ≤ φ u := hneg u ⟨hu.1.le, hu.2⟩
      have hψ_term : ((1 / ((N : ℝ) - 1)) * ψ_low u) *
          (-((N : ℝ) - 1) * (M_a - m_a) - φ u) ≤ -ψ_low u * (M_a - m_a) := by
        have hdrop : ((1 / ((N : ℝ) - 1)) * ψ_low u) *
            (-((N : ℝ) - 1) * (M_a - m_a) - φ u) ≤
            ((1 / ((N : ℝ) - 1)) * ψ_low u) * (-((N : ℝ) - 1) * (M_a - m_a)) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hpos_factor (hw i j u hu).1)
        refine hdrop.trans_eq ?_
        field_simp
      have hK_term : K * (M_a - inner ℝ (y i u) v) + K * (inner ℝ (y j u) v - m_a) =
          -K * φ u + K * (M_a - m_a) := by dsimp [φ]; rw [inner_sub_left]; ring
      have hfinal : -K * φ u + K * (M_a - m_a) + -ψ_low u * (M_a - m_a) =
          -K * φ u + (K - ψ_low u) * (M_a - m_a) := by ring
      linarith
    have hgr := scalar_gronwall_upper_Icc hφ_cont hg_cont hφ_deriv hφ_bound le_rfl hab le_rfl
    have hψ_le_K_Icc : ∀ u ∈ Set.Icc a b, ψ_low u ≤ K := fun u hu ↦
      ContinuousWithinAt.closure_le (by rwa [closure_Ioo hab_lt.ne])
        ((hψ u hu).mono Set.Ioo_subset_Icc_self) continuousWithinAt_const
        fun r hr ↦ (hw i j r hr).2.1.trans (hw i j r hr).2.2
    have hMa_sub_ma : M_a - m_a ≤ D_a :=
      sup'_sub_inf'_inner_le_configDiam (fun k ↦ y k a) hne hv
    have hφa_le : φ a ≤ D_a :=
      (inner_le_norm_of_norm_eq_one (y i a - y j a) hv).trans
        (norm_sub_le_configDiam (fun k ↦ y k a) i j)
    have hint1 :
        IntervalIntegrable (fun u ↦ Real.exp (-K * (b - u)) * ((K - ψ_low u) * (M_a - m_a)))
          MeasureTheory.volume a b :=
      (((by fun_prop : Continuous fun u ↦ Real.exp (-K * (b - u))).continuousOn).mul
        hg_cont).intervalIntegrable_of_Icc hab
    have hint2 :
        IntervalIntegrable (fun u ↦ Real.exp (-K * (b - u)) * ((K - ψ_low u) * D_a))
          MeasureTheory.volume a b :=
      (((by fun_prop : Continuous fun u ↦ Real.exp (-K * (b - u))).continuousOn).mul
        ((continuousOn_const.sub hψ).mul continuousOn_const)).intervalIntegrable_of_Icc hab
    have hint_mono : (∫ u in a..b, Real.exp (-K * (b - u)) * ((K - ψ_low u) * (M_a - m_a))) ≤
        ∫ u in a..b, Real.exp (-K * (b - u)) * ((K - ψ_low u) * D_a) :=
      intervalIntegral.integral_mono_on hab hint1 hint2 fun u hu ↦
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hMa_sub_ma (sub_nonneg.mpr (hψ_le_K_Icc u hu)))
          (Real.exp_nonneg _)
    have hint_eval : (∫ u in a..b, Real.exp (-K * (b - u)) * ((K - ψ_low u) * D_a)) =
        ((1 - Real.exp (-K * (b - a))) -
          ∫ u in a..b, ψ_low u * Real.exp (-K * (b - u))) * D_a := by
      have hcongr : (∫ u in a..b, Real.exp (-K * (b - u)) * ((K - ψ_low u) * D_a)) =
          ∫ u in a..b, (Real.exp (-K * (b - u)) * K - ψ_low u * Real.exp (-K * (b - u))) * D_a :=
        intervalIntegral.integral_congr fun u _ ↦ by ring
      have hiA : IntervalIntegrable (fun u ↦ Real.exp (-K * (b - u)) * K)
          MeasureTheory.volume a b :=
        (by fun_prop : Continuous fun u ↦ Real.exp (-K * (b - u)) * K).intervalIntegrable a b
      have hiB : IntervalIntegrable (fun u ↦ ψ_low u * Real.exp (-K * (b - u)))
          MeasureTheory.volume a b :=
        (hψ.mul (by fun_prop : Continuous fun u ↦ Real.exp (-K * (b - u))).continuousOn
          ).intervalIntegrable_of_Icc hab
      rw [hcongr, intervalIntegral.integral_mul_const, intervalIntegral.integral_sub hiA hiB,
        intervalIntegral.integral_mul_const, integral_exp_mul_sub_eq (neg_ne_zero.mpr hK.ne')]
      have : (Real.exp (-K * (b - a)) - 1) / -K * K = 1 - Real.exp (-K * (b - a)) := by
        field_simp [hK.ne']; ring
      rw [this]
    have hDb_le : D_b ≤ (1 - ∫ u in a..b, ψ_low u * Real.exp (-K * (b - u))) * D_a := by
      have hexp_a : Real.exp (-K * (b - a)) * φ a ≤ Real.exp (-K * (b - a)) * D_a :=
        mul_le_mul_of_nonneg_left hφa_le (Real.exp_nonneg _)
      have hcancel_exp : Real.exp (-K * (b - a)) * D_a +
          ((1 - Real.exp (-K * (b - a))) -
            ∫ u in a..b, ψ_low u * Real.exp (-K * (b - u))) * D_a =
          (1 - ∫ u in a..b, ψ_low u * Real.exp (-K * (b - u))) * D_a := by ring
      linarith [hDb_eq, hgr, hint_mono, hint_eval]
    exact hDb_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (configDiam_nonneg _))

/-- Constant-lower-bound positive-interval diameter contraction: when
$0 \le \psi_0 \le w_{ij}(s) \le K$ on $(a, b)$ with $0 < K$ and $2 \le N$, the diameter at $b$
contracts by at most
$\max\!\left(1 - e^{-K(b-a)},\, 1 - \frac{\psi_0}{K}(1 - e^{-K(b-a)})\right)$. -/
theorem posAlignment_diam_contraction_const {N d : ℕ} {w : Fin N → Fin N → ℝ → ℝ}
    {y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {ψ₀ a b K : ℝ}
    (hN : 2 ≤ N) (hab : a ≤ b) (hK : 0 < K) (hψ₀ : 0 ≤ ψ₀)
    (hy : IsPosAlignmentOn w y a b)
    (hw : ∀ i j : Fin N, ∀ s ∈ Set.Ioo a b, ψ₀ ≤ w i j s ∧ w i j s ≤ K) :
    configDiam (fun k ↦ y k b) ≤
      max (1 - Real.exp (-K * (b - a)))
        (1 - (ψ₀ / K) * (1 - Real.exp (-K * (b - a)))) *
        configDiam (fun k ↦ y k a) := by
  have h := posAlignment_diam_contraction_var hN hab hK hy (ψ_low := fun _ ↦ ψ₀)
    continuousOn_const fun i j s hs ↦ ⟨hψ₀, (hw i j s hs).1, (hw i j s hs).2⟩
  refine h.trans_eq ?_
  rw [intervalIntegral.integral_const_mul, integral_exp_mul_sub_eq (neg_ne_zero.mpr hK.ne')]
  have : ψ₀ * ((Real.exp (-K * (b - a)) - 1) / -K) =
      (ψ₀ / K) * (1 - Real.exp (-K * (b - a))) := by
    field_simp [hK.ne']; ring
  rw [this]

private lemma inf'_neg_eq_neg_sup' {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → ℝ) :
    s.inf' hs (fun k ↦ -f k) = -s.sup' hs f := by
  have h := sup'_neg_eq_neg_inf' hs (fun k ↦ -f k)
  simp only [neg_neg] at h
  linarith

/-- Repulsive-interval diameter growth bound: under negative alignment on $[a, b]$ with $2 \le N$,
$a \le b$, $0 < K$, $b - a < \frac{\ln 2}{K}$, and $0 \le w_{ij}(s) \le K$ on $(a, b)$,
$\mathrm{diam}(y(b)) \le \frac{e^{K (b - a)}}{2 - e^{K (b - a)}} \mathrm{diam}(y(a))$. -/
theorem negAlignment_diam_growth {N d : ℕ} {w : Fin N → Fin N → ℝ → ℝ}
    {y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {a b K : ℝ}
    (hN : 2 ≤ N) (hab : a ≤ b) (hK : 0 < K) (hlen : b - a < Real.log 2 / K)
    (hy : IsNegAlignmentOn w y a b)
    (hw : ∀ k l : Fin N, ∀ u ∈ Set.Ioo a b, 0 ≤ w k l u ∧ w k l u ≤ K) :
    configDiam (fun k ↦ y k b) ≤
      (Real.exp (K * (b - a)) / (2 - Real.exp (K * (b - a)))) *
        configDiam (fun k ↦ y k a) := by
  have hexp_lt : Real.exp (K * (b - a)) < 2 := by
    have hKba : K * (b - a) < Real.log 2 := by linarith [(lt_div_iff₀ hK).mp hlen]
    simpa [Real.exp_log (zero_lt_two' ℝ)] using Real.exp_lt_exp.mpr hKba
  have hdenom : 0 < 2 - Real.exp (K * (b - a)) := sub_pos.mpr hexp_lt
  let D_a : ℝ := configDiam (fun k ↦ y k a)
  let D_b : ℝ := configDiam (fun k ↦ y k b)
  change D_b ≤ (Real.exp (K * (b - a)) / (2 - Real.exp (K * (b - a)))) * D_a
  obtain ⟨i, j, hij⟩ := exists_norm_sub_eq_configDiam (by omega : 1 ≤ N) (fun k ↦ y k b)
  rcases eq_or_ne (y i b - y j b) 0 with h0 | hne0
  · have hDb0 : D_b = 0 := by dsimp [D_b]; rw [← hij, h0, norm_zero]
    rw [hDb0]
    exact mul_nonneg (div_nonneg (Real.exp_nonneg _) hdenom.le) (configDiam_nonneg _)
  · have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
    have hne : (Finset.univ : Finset (Fin N)).Nonempty := Finset.univ_nonempty
    obtain ⟨v, hv, hinner⟩ := exists_unit_inner_eq_norm hne0
    have hi := negAlignment_inner_upper_bound hN hab hK hy hw hne v i
    have hj := negAlignment_inner_upper_bound hN hab hK hy hw hne (-v) j
    simp only [inner_neg_right, inf'_neg_eq_neg_sup'] at hj
    have hDb_eq : inner ℝ (y i b - y j b) v = D_b := by dsimp [D_b]; rw [hinner, hij]
    have hfa_le : inner ℝ (y i a - y j a) v ≤ D_a :=
      (inner_le_norm_of_norm_eq_one (y i a - y j a) hv).trans
        (norm_sub_le_configDiam (fun k ↦ y k a) i j)
    have hMb_sub_mb :
        Finset.univ.sup' hne (fun k ↦ inner ℝ (y k b) v) -
          Finset.univ.inf' hne (fun k ↦ inner ℝ (y k b) v) ≤ D_b :=
      sup'_sub_inf'_inner_le_configDiam (fun k ↦ y k b) hne hv
    have hexp_ge_one : 1 ≤ Real.exp (K * (b - a)) :=
      Real.one_le_exp (mul_nonneg hK.le (sub_nonneg.mpr hab))
    have hsum : D_b ≤
        Real.exp (K * (b - a)) * inner ℝ (y i a - y j a) v +
          (Finset.univ.sup' hne (fun k ↦ inner ℝ (y k b) v) -
            Finset.univ.inf' hne (fun k ↦ inner ℝ (y k b) v)) *
            (Real.exp (K * (b - a)) - 1) := by
      rw [← hDb_eq, inner_sub_left, inner_sub_left]
      linarith
    have hlin : (2 - Real.exp (K * (b - a))) * D_b ≤ Real.exp (K * (b - a)) * D_a := by
      have h1 : Real.exp (K * (b - a)) * inner ℝ (y i a - y j a) v ≤ Real.exp (K * (b - a)) * D_a :=
        mul_le_mul_of_nonneg_left hfa_le (Real.exp_nonneg _)
      have h2 : (Finset.univ.sup' hne (fun k ↦ inner ℝ (y k b) v) -
          Finset.univ.inf' hne (fun k ↦ inner ℝ (y k b) v)) *
          (Real.exp (K * (b - a)) - 1) ≤ D_b * (Real.exp (K * (b - a)) - 1) :=
        mul_le_mul_of_nonneg_right hMb_sub_mb (by linarith)
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hdenom]
    linarith

end Papers.arxiv_2311_13238
