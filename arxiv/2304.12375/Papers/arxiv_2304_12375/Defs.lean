module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena E. Berdysheva, Nira Dyn, Elza Farkhi,
   Alona Mokhov, "The pointwise limit of metric integral operators approximating set-valued
   functions", arXiv:2304.12375, https://arxiv.org/abs/2304.12375. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.Hyperspace.CompactLimits
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
public import Mathlib.Topology.MetricSpace.Closeds

/-!
# Core Definitions for Pointwise Limits of Metric Integral Operators

This module defines the fundamental objects used to study pointwise limits of metric integral
operators approximating set-valued functions of bounded variation:

- Metric projections onto subsets, metric pairs $\Pi(A, B)$, metric chains
  $\mathrm{CH}(A_0, \ldots, A_n)$, and metric linear combinations
  $\bigoplus_{i=0}^n \lambda_i A_i$ on nonempty compact subsets of a normed space.
- Kuratowski limits for set-valued maps and pairs of set-valued maps on a compact interval.
- Finite partitions, partition variation, total variation, the cumulative variation function,
  local moduli of continuity, one-sided limits, and left/right local quasi-moduli.
- Set-valued functions of bounded variation with compact graph ($\mathcal{F}[a, b]$),
  piecewise-constant chain functions $c_{\chi, \phi}$, and metric selections $\mathcal{S}(F)$.
- The limit set $A_F(x)$ and the two structural properties (Property 1 and Property 2)
  characterizing $A_F(x) = \frac{1}{2} F(x-) \oplus \frac{1}{2} F(x+)$.

## Main declarations

- `Papers.«arxiv-2304.12375».setNorm`, `Papers.«arxiv-2304.12375».metricProj`,
  `Papers.«arxiv-2304.12375».metricPairs`
- `Papers.«arxiv-2304.12375».isMetricChain`, `Papers.«arxiv-2304.12375».metricComb`,
  `Papers.«arxiv-2304.12375».metricLinearComb2`
- `Papers.«arxiv-2304.12375».kuratowskiLiminfFn`, `Papers.«arxiv-2304.12375».kuratowskiLimsupFn`,
  `Papers.«arxiv-2304.12375».kuratowskiPairLimsup`
- `Papers.«arxiv-2304.12375».Partition`, `Papers.«arxiv-2304.12375».mesh`,
  `Papers.«arxiv-2304.12375».partVar`, `Papers.«arxiv-2304.12375».totalVar`,
  `Papers.«arxiv-2304.12375».varFunc`
- `Papers.«arxiv-2304.12375».localMod`, `Papers.«arxiv-2304.12375».leftLocalMod`,
  `Papers.«arxiv-2304.12375».rightLocalMod`, `Papers.«arxiv-2304.12375».leftLimOn`,
  `Papers.«arxiv-2304.12375».rightLimOn`, `Papers.«arxiv-2304.12375».leftQuasiMod`,
  `Papers.«arxiv-2304.12375».rightQuasiMod`
- `Papers.«arxiv-2304.12375».svfGraph`, `Papers.«arxiv-2304.12375».IsInClassF`,
  `Papers.«arxiv-2304.12375».svfSupNorm`, `Papers.«arxiv-2304.12375».IsSelection`,
  `Papers.«arxiv-2304.12375».chainFunc`, `Papers.«arxiv-2304.12375».IsMetricSelection`
- `Papers.«arxiv-2304.12375».limitSet`, `Papers.«arxiv-2304.12375».HasProperty1`,
  `Papers.«arxiv-2304.12375».HasProperty2`

## Source correspondence

- `main.tex` (`arXiv:2304.12375`):
  - Section 2.1 (`\label{Sect_Prelim_OnSets}`): `setNorm`, `metricProj`, `metricPairs`,
    `kuratowskiLiminfFn`, `kuratowskiLimsupFn`
  - Definition (`\label{Def_MetChain_MetCombination}`): `isMetricChain`, `metricComb`,
    `metricLinearComb2`
  - Section 2.2 (`\label{Sect_Prelim_Regularuty}`): `Partition`, `mesh`, `partVar`, `totalVar`,
    `varFunc`, `localMod`, `leftLocalMod`, `rightLocalMod`, `leftLimOn`, `rightLimOn`,
    `leftQuasiMod`, `rightQuasiMod`
  - Section 2.3 (`\label{Sect_MS_MetIntegral}`, `\eqref{def_ChainFunc}`): `svfGraph`,
    `IsInClassF`, `svfSupNorm`, `IsSelection`, `chainFunc`, `IsMetricSelection`
  - Section 4 (`\label{Sect_LimitSet}`, `\label{prop1}`, `\label{Remark_Prop2}`):
    `limitSet`, `HasProperty1`, `HasProperty2`, `kuratowskiPairLimsup`
-/

@[expose] public section

noncomputable section

open Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2304_12375

/-! ### Metric Projections, Metric Pairs, Metric Chains, and Metric Combinations -/

section MetricPairs

variable {E : Type*} [NormedAddCommGroup E]

/-- The Hausdorff norm $\lvert A \rvert = \mathrm{haus}(A, \{0\})$ of a nonempty compact subset
$A$ of a normed additive commutative group. -/
def setNorm (A : NonemptyCompacts E) : ℝ :=
  Metric.hausdorffDist (A : Set E) {0}

lemma setNorm_def (A : NonemptyCompacts E) :
    setNorm A = Metric.hausdorffDist (A : Set E) {0} :=
  rfl

/-- The set of metric projections $\Pi_B(a) = \{b \in B : \mathrm{dist}(a, b) =
\mathrm{dist}(a, B)\}$ of a point $a$ onto a subset $B$. -/
def metricProj (B : Set E) (a : E) : Set E :=
  {b ∈ B | dist a b = Metric.infDist a B}

lemma metricProj_def (B : Set E) (a : E) :
    metricProj B a = {b ∈ B | dist a b = Metric.infDist a B} :=
  rfl

@[simp, grind =]
lemma mem_metricProj_iff {B : Set E} {a b : E} :
    b ∈ metricProj B a ↔ b ∈ B ∧ dist a b = Metric.infDist a B :=
  Iff.rfl

/-- The set of metric pairs $\Pi(A, B) = \{(a, b) \in A \times B : a \in \Pi_A(b) \text{ or }
b \in \Pi_B(a)\}$ between two subsets $A$ and $B$. -/
def metricPairs (A B : Set E) : Set (E × E) :=
  {p ∈ A ×ˢ B | p.1 ∈ metricProj A p.2 ∨ p.2 ∈ metricProj B p.1}

lemma metricPairs_def (A B : Set E) :
    metricPairs A B = {p ∈ A ×ˢ B | p.1 ∈ metricProj A p.2 ∨ p.2 ∈ metricProj B p.1} :=
  rfl

@[simp, grind =]
lemma mem_metricPairs_iff {A B : Set E} {p : E × E} :
    p ∈ metricPairs A B ↔
      p.1 ∈ A ∧ p.2 ∈ B ∧ (p.1 ∈ metricProj A p.2 ∨ p.2 ∈ metricProj B p.1) := by
  simp only [metricPairs, mem_ofPred_eq, mem_prod, and_assoc]

/-- Predicate stating that a tuple $a = (a_0, \ldots, a_n)$ is a metric chain of the finite
sequence of nonempty compact sets $A_0, \ldots, A_n$, i.e., $a_i \in A_i$ for all $i$ and
$(a_i, a_{i+1}) \in \Pi(A_i, A_{i+1})$ for each adjacent index pair. -/
def isMetricChain {n : ℕ} (A : Fin (n + 1) → NonemptyCompacts E) (a : Fin (n + 1) → E) : Prop :=
  (∀ i, a i ∈ (A i : Set E)) ∧
    ∀ i : Fin n, (a i.castSucc, a i.succ) ∈ metricPairs (A i.castSucc : Set E) (A i.succ : Set E)

lemma isMetricChain_def {n : ℕ} (A : Fin (n + 1) → NonemptyCompacts E) (a : Fin (n + 1) → E) :
    isMetricChain A a ↔ (∀ i, a i ∈ (A i : Set E)) ∧
      ∀ i : Fin n,
        (a i.castSucc, a i.succ) ∈ metricPairs (A i.castSucc : Set E) (A i.succ : Set E) :=
  Iff.rfl

@[simp, grind =]
lemma isMetricChain_iff {n : ℕ} {A : Fin (n + 1) → NonemptyCompacts E} {a : Fin (n + 1) → E} :
    isMetricChain A a ↔ (∀ i, a i ∈ (A i : Set E)) ∧
      ∀ i : Fin n,
        (a i.castSucc, a i.succ) ∈ metricPairs (A i.castSucc : Set E) (A i.succ : Set E) :=
  Iff.rfl

end MetricPairs

section MetricCombinations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The metric linear combination $\bigoplus_{i=0}^n \lambda_i A_i$ of a finite sequence of
nonempty compact subsets $A_0, \ldots, A_n$ with real coefficients $\lambda_0, \ldots, \lambda_n$.
-/
def metricComb {n : ℕ} (lam : Fin (n + 1) → ℝ) (A : Fin (n + 1) → NonemptyCompacts E) : Set E :=
  {y | ∃ a : Fin (n + 1) → E, isMetricChain A a ∧ ∑ i, lam i • a i = y}

lemma metricComb_def {n : ℕ} (lam : Fin (n + 1) → ℝ) (A : Fin (n + 1) → NonemptyCompacts E) :
    metricComb lam A = {y | ∃ a : Fin (n + 1) → E, isMetricChain A a ∧ ∑ i, lam i • a i = y} :=
  rfl

@[simp, grind =]
lemma mem_metricComb_iff {n : ℕ} {lam : Fin (n + 1) → ℝ} {A : Fin (n + 1) → NonemptyCompacts E}
    {y : E} :
    y ∈ metricComb lam A ↔ ∃ a : Fin (n + 1) → E, isMetricChain A a ∧ ∑ i, lam i • a i = y :=
  Iff.rfl

/-- Binary metric linear combination $\lambda_0 A_0 \oplus \lambda_1 A_1$ of two nonempty compact
subsets $A_0, A_1$ with real weights $\lambda_0, \lambda_1$. -/
def metricLinearComb2 (lam0 lam1 : ℝ) (A0 A1 : NonemptyCompacts E) : Set E :=
  {y | ∃ a0 a1 : E, (a0, a1) ∈ metricPairs (A0 : Set E) (A1 : Set E) ∧ lam0 • a0 + lam1 • a1 = y}

lemma metricLinearComb2_def (lam0 lam1 : ℝ) (A0 A1 : NonemptyCompacts E) :
    metricLinearComb2 lam0 lam1 A0 A1 =
      {y | ∃ a0 a1 : E,
        (a0, a1) ∈ metricPairs (A0 : Set E) (A1 : Set E) ∧ lam0 • a0 + lam1 • a1 = y} :=
  rfl

@[simp, grind =]
lemma mem_metricLinearComb2_iff {lam0 lam1 : ℝ} {A0 A1 : NonemptyCompacts E} {y : E} :
    y ∈ metricLinearComb2 lam0 lam1 A0 A1 ↔
      ∃ a0 a1 : E, (a0, a1) ∈ metricPairs (A0 : Set E) (A1 : Set E) ∧ lam0 • a0 + lam1 • a1 = y :=
  Iff.rfl

end MetricCombinations

/-! ### Kuratowski Limits for Set-Valued Functions -/

section KuratowskiFn

variable {E : Type*} [TopologicalSpace E]

/-- The Kuratowski upper limit $\limsup_{x \to \tilde{x}} F(x)$ of a set-valued function $F$ on
$[a, b]$ at $\tilde{x}$. -/
def kuratowskiLimsupFn (F : ℝ → NonemptyCompacts E) (a b xtilde : ℝ) : Set E :=
  {y | ∃ (x : ℕ → ℝ) (z : ℕ → E),
    (∀ k, x k ∈ Icc a b) ∧ Tendsto x atTop (𝓝 xtilde) ∧
    (∀ k, z k ∈ (F (x k) : Set E)) ∧ Tendsto z atTop (𝓝 y)}

lemma kuratowskiLimsupFn_def (F : ℝ → NonemptyCompacts E) (a b xtilde : ℝ) :
    kuratowskiLimsupFn F a b xtilde =
      {y | ∃ (x : ℕ → ℝ) (z : ℕ → E),
        (∀ k, x k ∈ Icc a b) ∧ Tendsto x atTop (𝓝 xtilde) ∧
        (∀ k, z k ∈ (F (x k) : Set E)) ∧ Tendsto z atTop (𝓝 y)} :=
  rfl

@[simp, grind =]
lemma mem_kuratowskiLimsupFn_iff {F : ℝ → NonemptyCompacts E} {a b xtilde : ℝ} {y : E} :
    y ∈ kuratowskiLimsupFn F a b xtilde ↔
      ∃ (x : ℕ → ℝ) (z : ℕ → E),
        (∀ k, x k ∈ Icc a b) ∧ Tendsto x atTop (𝓝 xtilde) ∧
        (∀ k, z k ∈ (F (x k) : Set E)) ∧ Tendsto z atTop (𝓝 y) :=
  Iff.rfl

/-- The Kuratowski lower limit $\liminf_{x \to \tilde{x}} F(x)$ of a set-valued function $F$ on
$[a, b]$ at $\tilde{x}$. -/
def kuratowskiLiminfFn (F : ℝ → NonemptyCompacts E) (a b xtilde : ℝ) : Set E :=
  {y | ∀ x : ℕ → ℝ, (∀ k, x k ∈ Icc a b) → Tendsto x atTop (𝓝 xtilde) →
    ∃ z : ℕ → E, (∀ k, z k ∈ (F (x k) : Set E)) ∧ Tendsto z atTop (𝓝 y)}

lemma kuratowskiLiminfFn_def (F : ℝ → NonemptyCompacts E) (a b xtilde : ℝ) :
    kuratowskiLiminfFn F a b xtilde =
      {y | ∀ x : ℕ → ℝ, (∀ k, x k ∈ Icc a b) → Tendsto x atTop (𝓝 xtilde) →
        ∃ z : ℕ → E, (∀ k, z k ∈ (F (x k) : Set E)) ∧ Tendsto z atTop (𝓝 y)} :=
  rfl

@[simp, grind =]
lemma mem_kuratowskiLiminfFn_iff {F : ℝ → NonemptyCompacts E} {a b xtilde : ℝ} {y : E} :
    y ∈ kuratowskiLiminfFn F a b xtilde ↔
      ∀ x : ℕ → ℝ, (∀ k, x k ∈ Icc a b) → Tendsto x atTop (𝓝 xtilde) →
        ∃ z : ℕ → E, (∀ k, z k ∈ (F (x k) : Set E)) ∧ Tendsto z atTop (𝓝 y) :=
  Iff.rfl

end KuratowskiFn

section KuratowskiPair

variable {E : Type*} [NormedAddCommGroup E]

/-- The one-sided Kuratowski upper limit $\limsup_{(x, z) \to (\xi^-, \xi^+)} \Pi(F(x), F(z))$ of
metric pairs along sequences approaching $\xi$ strictly from the left and right inside $[a, b]$. -/
def kuratowskiPairLimsup (F : ℝ → NonemptyCompacts E) (a b xi : ℝ) : Set (E × E) :=
  {p | ∃ (xm xp : ℕ → ℝ) (ym yp : ℕ → E),
    (∀ n, xm n ∈ Ico a xi ∧ xp n ∈ Ioc xi b ∧
      (ym n, yp n) ∈ metricPairs (F (xm n) : Set E) (F (xp n) : Set E)) ∧
    Tendsto xm atTop (𝓝 xi) ∧ Tendsto xp atTop (𝓝 xi) ∧
    Tendsto ym atTop (𝓝 p.1) ∧ Tendsto yp atTop (𝓝 p.2)}

lemma kuratowskiPairLimsup_def (F : ℝ → NonemptyCompacts E) (a b xi : ℝ) :
    kuratowskiPairLimsup F a b xi =
      {p | ∃ (xm xp : ℕ → ℝ) (ym yp : ℕ → E),
        (∀ n, xm n ∈ Ico a xi ∧ xp n ∈ Ioc xi b ∧
          (ym n, yp n) ∈ metricPairs (F (xm n) : Set E) (F (xp n) : Set E)) ∧
        Tendsto xm atTop (𝓝 xi) ∧ Tendsto xp atTop (𝓝 xi) ∧
        Tendsto ym atTop (𝓝 p.1) ∧ Tendsto yp atTop (𝓝 p.2)} :=
  rfl

@[simp, grind =]
lemma mem_kuratowskiPairLimsup_iff {F : ℝ → NonemptyCompacts E} {a b xi : ℝ} {p : E × E} :
    p ∈ kuratowskiPairLimsup F a b xi ↔
      ∃ (xm xp : ℕ → ℝ) (ym yp : ℕ → E),
        (∀ n, xm n ∈ Ico a xi ∧ xp n ∈ Ioc xi b ∧
          (ym n, yp n) ∈ metricPairs (F (xm n) : Set E) (F (xp n) : Set E)) ∧
        Tendsto xm atTop (𝓝 xi) ∧ Tendsto xp atTop (𝓝 xi) ∧
        Tendsto ym atTop (𝓝 p.1) ∧ Tendsto yp atTop (𝓝 p.2) :=
  Iff.rfl

end KuratowskiPair

/-! ### Partitions, Variation, Moduli of Continuity, and One-Sided Limits -/

section VariationAndModuli

/-- A finite partition $\chi = \{a = x_0 < x_1 < \cdots < x_n = b\}$ of $[a, b]$ with $n \ge 1$. -/
@[ext]
structure Partition (a b : ℝ) where
  /-- Number of subintervals $n \ge 1$. -/
  n : ℕ
  /-- Positivity of the number of subintervals. -/
  n_pos : 0 < n
  /-- Strictly increasing grid points $x_0, \ldots, x_n$. -/
  pts : Fin (n + 1) → ℝ
  /-- Strict monotonicity of the grid points. -/
  strictMono : StrictMono pts
  /-- Left endpoint condition $x_0 = a$. -/
  left_eq : pts 0 = a
  /-- Right endpoint condition $x_n = b$. -/
  right_eq : pts (Fin.last n) = b

/-- The mesh norm $\lvert \chi \rvert = \max_{0 \le i \le n - 1} (x_{i+1} - x_i)$ of a finite
partition $\chi$ of $[a, b]$. -/
def mesh {a b : ℝ} (chi : Partition a b) : ℝ :=
  Finset.univ.sup'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp chi.n_pos))
    (fun i : Fin chi.n ↦ chi.pts i.succ - chi.pts i.castSucc)

lemma mesh_def {a b : ℝ} (chi : Partition a b) :
    mesh chi = Finset.univ.sup'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp chi.n_pos))
      (fun i : Fin chi.n ↦ chi.pts i.succ - chi.pts i.castSucc) :=
  rfl

variable {X : Type*} [MetricSpace X]

/-- The variation $V(f, \chi) = \sum_{i=0}^{n-1} \rho(f(x_{i+1}), f(x_i))$ of a map $f$ along a
partition $\chi$. -/
def partVar (f : ℝ → X) {a b : ℝ} (chi : Partition a b) : ℝ :=
  ∑ i : Fin chi.n, dist (f (chi.pts i.succ)) (f (chi.pts i.castSucc))

lemma partVar_def (f : ℝ → X) {a b : ℝ} (chi : Partition a b) :
    partVar f chi = ∑ i : Fin chi.n, dist (f (chi.pts i.succ)) (f (chi.pts i.castSucc)) :=
  rfl

/-- The total variation $V_a^b(f)$ of $f$ on $[a, b]$ as a real number. -/
def totalVar (f : ℝ → X) (a b : ℝ) : ℝ :=
  (eVariationOn f (Icc a b)).toReal

lemma totalVar_def (f : ℝ → X) (a b : ℝ) :
    totalVar f a b = (eVariationOn f (Icc a b)).toReal :=
  rfl

/-- The cumulative variation function $v_f(x) = V_a^x(f)$ on $[a, b]$, defined via
`variationOnFromTo f (Icc a b) a x`. -/
def varFunc (f : ℝ → X) (a b x : ℝ) : ℝ :=
  variationOnFromTo f (Icc a b) a x

lemma varFunc_def (f : ℝ → X) (a b x : ℝ) :
    varFunc f a b x = variationOnFromTo f (Icc a b) a x :=
  rfl

/-- The local modulus of continuity $\omega(f, x^*, \delta)$ on $[a, b]$. -/
def localMod (f : ℝ → X) (a b xstar delta : ℝ) : ℝ :=
  sSup {d : ℝ | ∃ x1 ∈ Icc (xstar - delta / 2) (xstar + delta / 2) ∩ Icc a b,
    ∃ x2 ∈ Icc (xstar - delta / 2) (xstar + delta / 2) ∩ Icc a b, dist (f x1) (f x2) = d}

lemma localMod_def (f : ℝ → X) (a b xstar delta : ℝ) :
    localMod f a b xstar delta =
      sSup {d : ℝ | ∃ x1 ∈ Icc (xstar - delta / 2) (xstar + delta / 2) ∩ Icc a b,
        ∃ x2 ∈ Icc (xstar - delta / 2) (xstar + delta / 2) ∩ Icc a b, dist (f x1) (f x2) = d} :=
  rfl

/-- The left local modulus of continuity $\omega^-(f, x^*, \delta)$ on $[a, b]$. -/
def leftLocalMod (f : ℝ → X) (a b xstar delta : ℝ) : ℝ :=
  sSup {d : ℝ | ∃ x ∈ Icc (xstar - delta) xstar ∩ Icc a b, dist (f x) (f xstar) = d}

lemma leftLocalMod_def (f : ℝ → X) (a b xstar delta : ℝ) :
    leftLocalMod f a b xstar delta =
      sSup {d : ℝ | ∃ x ∈ Icc (xstar - delta) xstar ∩ Icc a b, dist (f x) (f xstar) = d} :=
  rfl

/-- The right local modulus of continuity $\omega^+(f, x^*, \delta)$ on $[a, b]$. -/
def rightLocalMod (f : ℝ → X) (a b xstar delta : ℝ) : ℝ :=
  sSup {d : ℝ | ∃ x ∈ Icc xstar (xstar + delta) ∩ Icc a b, dist (f x) (f xstar) = d}

lemma rightLocalMod_def (f : ℝ → X) (a b xstar delta : ℝ) :
    rightLocalMod f a b xstar delta =
      sSup {d : ℝ | ∃ x ∈ Icc xstar (xstar + delta) ∩ Icc a b, dist (f x) (f xstar) = d} :=
  rfl

/-- The left-hand limit $f(x-)$ of a function $f : \mathbb{R} \to X$ at $x$. -/
def leftLimOn [Nonempty X] (f : ℝ → X) (x : ℝ) : X :=
  limUnder (𝓝[<] x) f

lemma leftLimOn_def [Nonempty X] (f : ℝ → X) (x : ℝ) :
    leftLimOn f x = limUnder (𝓝[<] x) f :=
  rfl

/-- The right-hand limit $f(x+)$ of a function $f : \mathbb{R} \to X$ at $x$. -/
def rightLimOn [Nonempty X] (f : ℝ → X) (x : ℝ) : X :=
  limUnder (𝓝[>] x) f

lemma rightLimOn_def [Nonempty X] (f : ℝ → X) (x : ℝ) :
    rightLimOn f x = limUnder (𝓝[>] x) f :=
  rfl

/-- The left local quasi-modulus $\varpi^-(f, x^*, \delta)$ on $[a, b]$. -/
def leftQuasiMod [Nonempty X] (f : ℝ → X) (a b xstar delta : ℝ) : ℝ :=
  sSup {d : ℝ | ∃ x ∈ Ico (xstar - delta) xstar ∩ Icc a b, dist (leftLimOn f xstar) (f x) = d}

lemma leftQuasiMod_def [Nonempty X] (f : ℝ → X) (a b xstar delta : ℝ) :
    leftQuasiMod f a b xstar delta =
      sSup {d : ℝ |
        ∃ x ∈ Ico (xstar - delta) xstar ∩ Icc a b, dist (leftLimOn f xstar) (f x) = d} :=
  rfl

/-- The right local quasi-modulus $\varpi^+(f, x^*, \delta)$ on $[a, b]$. -/
def rightQuasiMod [Nonempty X] (f : ℝ → X) (a b xstar delta : ℝ) : ℝ :=
  sSup {d : ℝ | ∃ x ∈ Ioc xstar (xstar + delta) ∩ Icc a b, dist (rightLimOn f xstar) (f x) = d}

lemma rightQuasiMod_def [Nonempty X] (f : ℝ → X) (a b xstar delta : ℝ) :
    rightQuasiMod f a b xstar delta =
      sSup {d : ℝ |
        ∃ x ∈ Ioc xstar (xstar + delta) ∩ Icc a b, dist (rightLimOn f xstar) (f x) = d} :=
  rfl

end VariationAndModuli

/-! ### Class $\mathcal{F}[a, b]$, Chain Functions, and Metric Selections -/

section MetricSelections

variable {E : Type*} [NormedAddCommGroup E]

/-- The graph $\mathrm{Graph}(F) = \{(x, y) \in [a, b] \times E : y \in F(x)\}$ of a set-valued
function $F : \mathbb{R} \to \mathrm{NonemptyCompacts}\, E$ on $[a, b]$. -/
def svfGraph (F : ℝ → NonemptyCompacts E) (a b : ℝ) : Set (ℝ × E) :=
  {p | p.1 ∈ Icc a b ∧ p.2 ∈ (F p.1 : Set E)}

lemma svfGraph_def (F : ℝ → NonemptyCompacts E) (a b : ℝ) :
    svfGraph F a b = {p | p.1 ∈ Icc a b ∧ p.2 ∈ (F p.1 : Set E)} :=
  rfl

@[simp, grind =]
lemma mem_svfGraph_iff {F : ℝ → NonemptyCompacts E} {a b : ℝ} {p : ℝ × E} :
    p ∈ svfGraph F a b ↔ p.1 ∈ Icc a b ∧ p.2 ∈ (F p.1 : Set E) :=
  Iff.rfl

/-- Membership of a set-valued function $F : \mathbb{R} \to \mathrm{NonemptyCompacts}\, E$ in the
class $\mathcal{F}[a, b]$ of set-valued functions of bounded variation with compact graph on
$[a, b]$ ($a < b$). -/
def IsInClassF (F : ℝ → NonemptyCompacts E) (a b : ℝ) : Prop :=
  a < b ∧ BoundedVariationOn F (Icc a b) ∧ IsCompact (svfGraph F a b)

lemma isInClassF_def (F : ℝ → NonemptyCompacts E) (a b : ℝ) :
    IsInClassF F a b ↔ a < b ∧ BoundedVariationOn F (Icc a b) ∧ IsCompact (svfGraph F a b) :=
  Iff.rfl

@[simp, grind =]
lemma isInClassF_iff {F : ℝ → NonemptyCompacts E} {a b : ℝ} :
    IsInClassF F a b ↔ a < b ∧ BoundedVariationOn F (Icc a b) ∧ IsCompact (svfGraph F a b) :=
  Iff.rfl

/-- The supremum norm $\|F\|_\infty = \sup_{x \in [a, b]} \lvert F(x) \rvert$ of a set-valued
function $F$ on $[a, b]$. -/
def svfSupNorm (F : ℝ → NonemptyCompacts E) (a b : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ Icc a b, setNorm (F x) = r}

lemma svfSupNorm_def (F : ℝ → NonemptyCompacts E) (a b : ℝ) :
    svfSupNorm F a b = sSup {r : ℝ | ∃ x ∈ Icc a b, setNorm (F x) = r} :=
  rfl

/-- A single-valued function $s : \mathbb{R} \to E$ is a selection of $F$ on $[a, b]$ if
$s(x) \in F(x)$ for every $x \in [a, b]$. -/
def IsSelection (F : ℝ → NonemptyCompacts E) (a b : ℝ) (s : ℝ → E) : Prop :=
  ∀ x ∈ Icc a b, s x ∈ (F x : Set E)

lemma isSelection_def (F : ℝ → NonemptyCompacts E) (a b : ℝ) (s : ℝ → E) :
    IsSelection F a b s ↔ ∀ x ∈ Icc a b, s x ∈ (F x : Set E) :=
  Iff.rfl

@[simp, grind =]
lemma isSelection_iff {F : ℝ → NonemptyCompacts E} {a b : ℝ} {s : ℝ → E} :
    IsSelection F a b s ↔ ∀ x ∈ Icc a b, s x ∈ (F x : Set E) :=
  Iff.rfl

/-- Every point $x \in [a, b)$ lies in a unique half-open subinterval $[x_i, x_{i+1})$ of a
partition $\chi$ of $[a, b]$. -/
lemma exists_subinterval_of_mem_Ico {a b x : ℝ} (chi : Partition a b)
    (hx0 : a ≤ x) (hxb : x < b) :
    ∃ i : Fin chi.n, x ∈ Ico (chi.pts i.castSucc) (chi.pts i.succ) := by
  have hlt : x < chi.pts (Fin.last chi.n) := by
    rw [chi.right_eq]; exact hxb
  have h0 : chi.pts 0 ≤ x := by
    rw [chi.left_eq]; exact hx0
  suffices H : ∀ (k : ℕ) (hk : k ≤ chi.n), x < chi.pts ⟨k, Nat.lt_succ_of_le hk⟩ →
      ∃ i : Fin chi.n, x ∈ Ico (chi.pts i.castSucc) (chi.pts i.succ) from
    H chi.n le_rfl hlt
  intro k
  induction k with
  | zero =>
      intro _ hlt0
      exact absurd hlt0 (not_lt_of_ge h0)
  | succ m ih =>
      intro hm hltm
      by_cases hle : chi.pts ⟨m, by omega⟩ ≤ x
      · exact ⟨⟨m, by omega⟩, hle, hltm⟩
      · exact ih (by omega) (lt_of_not_ge hle)

/-- The piecewise-constant chain function $c_{\chi, \phi}$ on $[a, b]$ based on a partition
$\chi = \{x_0, \ldots, x_n\}$ and tuple $\phi = (y_0, \ldots, y_n)$, taking value $y_i$ on
$[x_i, x_{i+1})$ for $0 \le i < n$ and $y_n$ at $x_n = b$ (and $0$ outside $[a, b]$). -/
def chainFunc {a b : ℝ} (chi : Partition a b) (phi : Fin (chi.n + 1) → E) (x : ℝ) : E :=
  if hx : x ∈ Icc a b then
    if hxb : x = b then
      phi (Fin.last chi.n)
    else
      phi (exists_subinterval_of_mem_Ico chi hx.1 (lt_of_le_of_ne hx.2 hxb)).choose.castSucc
  else
    0

lemma chainFunc_def {a b : ℝ} (chi : Partition a b) (phi : Fin (chi.n + 1) → E) (x : ℝ) :
    chainFunc chi phi x =
      if hx : x ∈ Icc a b then
        if hxb : x = b then
          phi (Fin.last chi.n)
        else
          phi (exists_subinterval_of_mem_Ico chi hx.1 (lt_of_le_of_ne hx.2 hxb)).choose.castSucc
      else
        0 :=
  rfl

/-- Evaluation of `chainFunc` at the right endpoint $b$. -/
@[simp]
lemma chainFunc_right {a b : ℝ} (hab : a ≤ b) (chi : Partition a b) (phi : Fin (chi.n + 1) → E) :
    chainFunc chi phi b = phi (Fin.last chi.n) := by
  simp [chainFunc_def, hab]

/-- Evaluation of `chainFunc` on a half-open subinterval $[x_i, x_{i+1})$ of $\chi$. -/
lemma chainFunc_of_mem_Ico {a b : ℝ} (chi : Partition a b) (phi : Fin (chi.n + 1) → E)
    (i : Fin chi.n) {x : ℝ} (hx : x ∈ Ico (chi.pts i.castSucc) (chi.pts i.succ)) :
    chainFunc chi phi x = phi i.castSucc := by
  have hxab : x ∈ Icc a b := by
    refine ⟨?_, ?_⟩
    · rw [← chi.left_eq]
      exact (chi.strictMono.monotone (Fin.zero_le _)).trans hx.1
    · rw [← chi.right_eq]
      exact hx.2.le.trans (chi.strictMono.monotone (Fin.le_last _))
  have hxb : x ≠ b := by
    rw [← chi.right_eq]
    exact ne_of_lt (hx.2.trans_le (chi.strictMono.monotone (Fin.le_last _)))
  rw [chainFunc_def, dite_eq_left hxab, dite_eq_right hxb]
  congr 2
  have hspec := (exists_subinterval_of_mem_Ico chi hxab.1 (lt_of_le_of_ne hxab.2 hxb)).choose_spec
  ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (exists_subinterval_of_mem_Ico chi hxab.1
        (lt_of_le_of_ne hxab.2 hxb)).choose.succ ≤ i.castSucc :=
      Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hlt)
    linarith [hspec.2, hx.1, chi.strictMono.monotone hle]
  · have hle : i.succ ≤ (exists_subinterval_of_mem_Ico chi hxab.1
        (lt_of_le_of_ne hxab.2 hxb)).choose.castSucc :=
      Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hgt)
    linarith [hx.2, hspec.1, chi.strictMono.monotone hle]

/-- Evaluation of `chainFunc` at any grid node $x_k$ of $\chi$. -/
@[simp]
lemma chainFunc_pts {a b : ℝ} (chi : Partition a b) (phi : Fin (chi.n + 1) → E)
    (k : Fin (chi.n + 1)) :
    chainFunc chi phi (chi.pts k) = phi k := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · rw [chi.right_eq]
    have hab : a ≤ b := by
      have h0 : chi.pts 0 ≤ chi.pts (Fin.last chi.n) := chi.strictMono.monotone (Fin.zero_le _)
      simpa only [chi.left_eq, chi.right_eq] using h0
    exact chainFunc_right hab chi phi
  · exact chainFunc_of_mem_Ico chi phi i ⟨le_rfl, chi.strictMono Fin.castSucc_lt_succ⟩

/-- A selection $s$ of $F$ on $[a, b]$ is a metric selection ($s \in \mathcal{S}(F)$) if there is
a sequence of chain functions $c_{\chi_k, \phi_k}$ of $F$ with $\lvert \chi_k \rvert \to 0$
converging pointwisely to $s$ on $[a, b]$. -/
def IsMetricSelection (F : ℝ → NonemptyCompacts E) (a b : ℝ) (s : ℝ → E) : Prop :=
  IsSelection F a b s ∧
    ∃ (chi : ℕ → Partition a b) (phi : ∀ k, Fin ((chi k).n + 1) → E),
      (∀ k, isMetricChain (fun i ↦ F ((chi k).pts i)) (phi k)) ∧
      Tendsto (fun k ↦ mesh (chi k)) atTop (𝓝 0) ∧
      ∀ x ∈ Icc a b, Tendsto (fun k ↦ chainFunc (chi k) (phi k) x) atTop (𝓝 (s x))

lemma isMetricSelection_def (F : ℝ → NonemptyCompacts E) (a b : ℝ) (s : ℝ → E) :
    IsMetricSelection F a b s ↔
      IsSelection F a b s ∧
        ∃ (chi : ℕ → Partition a b) (phi : ∀ k, Fin ((chi k).n + 1) → E),
          (∀ k, isMetricChain (fun i ↦ F ((chi k).pts i)) (phi k)) ∧
          Tendsto (fun k ↦ mesh (chi k)) atTop (𝓝 0) ∧
          ∀ x ∈ Icc a b, Tendsto (fun k ↦ chainFunc (chi k) (phi k) x) atTop (𝓝 (s x)) :=
  Iff.rfl

@[simp, grind =]
lemma isMetricSelection_iff {F : ℝ → NonemptyCompacts E} {a b : ℝ} {s : ℝ → E} :
    IsMetricSelection F a b s ↔
      IsSelection F a b s ∧
        ∃ (chi : ℕ → Partition a b) (phi : ∀ k, Fin ((chi k).n + 1) → E),
          (∀ k, isMetricChain (fun i ↦ F ((chi k).pts i)) (phi k)) ∧
          Tendsto (fun k ↦ mesh (chi k)) atTop (𝓝 0) ∧
          ∀ x ∈ Icc a b, Tendsto (fun k ↦ chainFunc (chi k) (phi k) x) atTop (𝓝 (s x)) :=
  Iff.rfl

end MetricSelections

/-! ### The Limit Set $A_F(x)$, Property 1, and Property 2 -/

section LimitSet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The limit set $A_F(x) = \{\frac{1}{2}(s(x-) + s(x+)) : s \in \mathcal{S}(F)\}$ of a
set-valued function $F$ on $[a, b]$ at an interior point $x \in (a, b)$. -/
def limitSet (F : ℝ → NonemptyCompacts E) (a b x : ℝ) : Set E :=
  {y | ∃ s : ℝ → E, IsMetricSelection F a b s ∧
    ((1 / 2 : ℝ) • (leftLimOn s x + rightLimOn s x)) = y}

lemma limitSet_def (F : ℝ → NonemptyCompacts E) (a b x : ℝ) :
    limitSet F a b x =
      {y | ∃ s : ℝ → E, IsMetricSelection F a b s ∧
        ((1 / 2 : ℝ) • (leftLimOn s x + rightLimOn s x)) = y} :=
  rfl

@[simp, grind =]
lemma mem_limitSet_iff {F : ℝ → NonemptyCompacts E} {a b x : ℝ} {y : E} :
    y ∈ limitSet F a b x ↔
      ∃ s : ℝ → E, IsMetricSelection F a b s ∧
        ((1 / 2 : ℝ) • (leftLimOn s x + rightLimOn s x)) = y :=
  Iff.rfl

end LimitSet

section Properties

variable {E : Type*} [NormedAddCommGroup E]

private instance instNonemptyNonemptyCompacts : Nonempty (NonemptyCompacts E) :=
  ⟨⟨⟨{0}, isCompact_singleton⟩, singleton_nonempty 0⟩⟩

/-- Property 1 (minimality of $F$) at $\xi \in (a, b)$: $F(\xi) = F(\xi-) \cup F(\xi+)$. -/
def HasProperty1 (F : ℝ → NonemptyCompacts E) (xi : ℝ) : Prop :=
  (F xi : Set E) =
    ((leftLimOn F xi : NonemptyCompacts E) : Set E) ∪
      ((rightLimOn F xi : NonemptyCompacts E) : Set E)

lemma hasProperty1_def (F : ℝ → NonemptyCompacts E) (xi : ℝ) :
    HasProperty1 F xi ↔
      (F xi : Set E) =
        ((leftLimOn F xi : NonemptyCompacts E) : Set E) ∪
          ((rightLimOn F xi : NonemptyCompacts E) : Set E) :=
  Iff.rfl

@[simp, grind =]
lemma hasProperty1_iff {F : ℝ → NonemptyCompacts E} {xi : ℝ} :
    HasProperty1 F xi ↔
      (F xi : Set E) =
        ((leftLimOn F xi : NonemptyCompacts E) : Set E) ∪
          ((rightLimOn F xi : NonemptyCompacts E) : Set E) :=
  Iff.rfl

/-- Property 2 at $\xi \in (a, b)$: every metric pair $(y^-, y^+) \in \Pi(F(\xi-), F(\xi+))$ is
the limit of metric pairs $(y_n^-, y_n^+) \in \Pi(F(\xi_n^-), F(\xi_n^+))$ along sequences
$\xi_n^- \in [a, \xi)$ and $\xi_n^+ \in (\xi, b]$ converging to $\xi$. -/
def HasProperty2 (F : ℝ → NonemptyCompacts E) (a b xi : ℝ) : Prop :=
  ∀ p ∈ metricPairs
      ((leftLimOn F xi : NonemptyCompacts E) : Set E)
      ((rightLimOn F xi : NonemptyCompacts E) : Set E),
    ∃ (xm xp : ℕ → ℝ) (ym yp : ℕ → E),
      (∀ n, xm n ∈ Ico a xi ∧ xp n ∈ Ioc xi b ∧
        (ym n, yp n) ∈ metricPairs (F (xm n) : Set E) (F (xp n) : Set E)) ∧
      Tendsto xm atTop (𝓝 xi) ∧ Tendsto xp atTop (𝓝 xi) ∧
      Tendsto ym atTop (𝓝 p.1) ∧ Tendsto yp atTop (𝓝 p.2)

lemma hasProperty2_def (F : ℝ → NonemptyCompacts E) (a b xi : ℝ) :
    HasProperty2 F a b xi ↔
      ∀ p ∈ metricPairs
          ((leftLimOn F xi : NonemptyCompacts E) : Set E)
          ((rightLimOn F xi : NonemptyCompacts E) : Set E),
        ∃ (xm xp : ℕ → ℝ) (ym yp : ℕ → E),
          (∀ n, xm n ∈ Ico a xi ∧ xp n ∈ Ioc xi b ∧
            (ym n, yp n) ∈ metricPairs (F (xm n) : Set E) (F (xp n) : Set E)) ∧
          Tendsto xm atTop (𝓝 xi) ∧ Tendsto xp atTop (𝓝 xi) ∧
          Tendsto ym atTop (𝓝 p.1) ∧ Tendsto yp atTop (𝓝 p.2) :=
  Iff.rfl

@[simp, grind =]
lemma hasProperty2_iff {F : ℝ → NonemptyCompacts E} {a b xi : ℝ} :
    HasProperty2 F a b xi ↔
      ∀ p ∈ metricPairs
          ((leftLimOn F xi : NonemptyCompacts E) : Set E)
          ((rightLimOn F xi : NonemptyCompacts E) : Set E),
        ∃ (xm xp : ℕ → ℝ) (ym yp : ℕ → E),
          (∀ n, xm n ∈ Ico a xi ∧ xp n ∈ Ioc xi b ∧
            (ym n, yp n) ∈ metricPairs (F (xm n) : Set E) (F (xp n) : Set E)) ∧
          Tendsto xm atTop (𝓝 xi) ∧ Tendsto xp atTop (𝓝 xi) ∧
          Tendsto ym atTop (𝓝 p.1) ∧ Tendsto yp atTop (𝓝 p.2) :=
  Iff.rfl

end Properties

end Papers.arxiv_2304_12375
