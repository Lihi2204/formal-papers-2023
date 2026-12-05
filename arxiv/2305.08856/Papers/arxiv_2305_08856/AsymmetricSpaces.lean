module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Benítez-Babilonia, R. Felipe, L. Rubio,
   "Some results of fixed point of non-expansive mappings on asymmetric spaces",
   arXiv:2305.08856, https://arxiv.org/abs/2305.08856. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_08856/README.md.
-/

public import PaperLib.Topology.MetricSpace.QuasiMetric.Wilson
public import Mathlib.Topology.Sequences

/-!
# Section 2: Asymmetric Spaces, Topologies, Cauchy Sequences, Compactness, and Completeness

This module formalizes Section 2 of L. Benítez-Babilonia, R. Felipe, and L. Rubio,
*Some results of fixed point of non-expansive mappings on asymmetric spaces* (`arXiv:2305.08856v1`)
on top of the canonical shared carrier `Metric.IsT0QuasiMetric` from
`PaperLib.Topology.QuasiMetric.Basic`.

## Main definitions and results

- `IsAsymmetricDistance` (`\label{def1}`, `main.tex:195–204`): Asymmetric distance axioms AD1–AD3
  and their equivalence with `Metric.IsT0QuasiMetric`.
- `forwardOpenBall`, `backwardOpenBall`, `forwardTopology`, `backwardTopology`, `IsForwardOpen`,
  `IsBackwardOpen`, `ForwardConvergesTo`, `BackwardConvergesTo`, `ForwardImpBackwardConvergence`,
  `IsForwardForwardContinuous`, `IsForwardContinuous` (`main.tex:206–214`): Open $f$- and $b$-balls,
  forward and backward topologies $\tau^f$ and $\tau^b$, sequential $f$- and $b$-convergence, and
  equivalence of topological and sequential continuity.
- `exampleUpperDistance` (`main.tex:216–226`): Example 2.2 ($d(x, y) = y - x$ for $y > x$ and $0$
  for $y \le x$), its identification with `Metric.upperQuasiMetric`, and strict asymmetry for
  $x < y$.
- `IsForwardCauchy`, `IsBackwardCauchy`, `forwardConvergesTo_of_isBackwardCauchy_of_subseq`
  (`\label{cauchy}`, `main.tex:230–251`): $f$- and $b$-Cauchy sequences and
  Proposition 2.4 showing that a $b$-Cauchy sequence with an $f$-convergent subsequence is
  $f$-convergent.
- `IsForwardCompact`, `IsBackwardCompact`, `IsRelativelyForwardCompact`,
  `IsRelativelyBackwardCompact`, `IsSeqForwardCompact`, `IsSeqBackwardCompact`,
  `IsForwardComplete`, `IsBackwardComplete`, `IsTotallyForwardBounded`,
  `IsTotallyBackwardBounded` (`\label{comp}`, `main.tex:255–262`): Forward and backward
  compactness, relative compactness, sequential compactness, completeness, total boundedness, and
  completeness of sequentially $f$-compact spaces and $f$-closed subsets.
- `isCompact_image_of_isForwardCompact`, `isCompact_range_of_isForwardCompact`,
  `exists_eq_sSup_and_sInf_of_isForwardCompact` (`\label{prop4}`,
  `main.tex:267–286`): Proposition 2.7 and Proposition 2.8 (asymmetric Weierstrass extreme value
  theorem).
-/

public section

noncomputable section

open Filter Function Set Topology TopologicalSpace PaperLib

namespace Papers.arxiv_2305_08856

variable {X Y : Type*}

/-! ### Section 2: Asymmetric distances, balls, topologies, and sequential convergence -/

/-- **Definition 2.1** (`\label{def1}`, `main.tex:195–204`): A function $p : X \to X \to \mathbb{R}$
is an *asymmetric distance* on $X$ if it satisfies:
- AD1: $p(x, y) \ge 0$ for all $x, y \in X$;
- AD2: $p(x, y) = 0 \wedge p(y, x) = 0 \iff x = y$ for all $x, y \in X$;
- AD3: $p(x, z) \le p(x, y) + p(y, z)$ for all $x, y, z \in X$.
This coincides with the canonical shared carrier `Metric.IsT0QuasiMetric p`. -/
def IsAsymmetricDistance (p : X → X → ℝ) : Prop :=
  (∀ x y : X, 0 ≤ p x y) ∧
  (∀ x y : X, (p x y = 0 ∧ p y x = 0) ↔ x = y) ∧
  (∀ x y z : X, p x z ≤ p x y + p y z)

theorem isAsymmetricDistance_def (p : X → X → ℝ) :
    IsAsymmetricDistance p =
      ((∀ x y : X, 0 ≤ p x y) ∧
        (∀ x y : X, (p x y = 0 ∧ p y x = 0) ↔ x = y) ∧
        (∀ x y z : X, p x z ≤ p x y + p y z)) := by rfl

/-- `IsAsymmetricDistance p` is equivalent to the canonical typeclass
`Metric.IsT0QuasiMetric p`. -/
@[simp]
theorem isAsymmetricDistance_iff_isT0QuasiMetric {p : X → X → ℝ} :
    IsAsymmetricDistance p ↔ Metric.IsT0QuasiMetric p := by
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨⟨h1, fun x ↦ ((h2 x x).mpr rfl).1⟩, h3⟩,
    fun x y hx hy ↦ (h2 x y).mp ⟨hx, hy⟩⟩,
    fun hp ↦ ⟨Metric.IsT0QuasiMetric.nonneg p,
      fun x y ↦ Metric.IsT0QuasiMetric.eq_zero_and_eq_zero_iff,
      Metric.IsT0QuasiMetric.triangle p⟩⟩

/-- The open $f$-ball $B^f(x, r) = \{u \in X : p(x, u) < r\}$ (`main.tex:208`), backed by
`QuasiUniformity.forwardOpenBall`. -/
def forwardOpenBall (p : X → X → ℝ) (x : X) (r : ℝ) : Set X :=
  QuasiUniformity.forwardOpenBall p x r

theorem forwardOpenBall_def (p : X → X → ℝ) (x : X) (r : ℝ) :
    forwardOpenBall p x r = QuasiUniformity.forwardOpenBall p x r := by rfl

@[simp]
theorem mem_forwardOpenBall {p : X → X → ℝ} {x u : X} {r : ℝ} :
    u ∈ forwardOpenBall p x r ↔ p x u < r := by exact Iff.rfl

/-- The open $b$-ball $B^b(x, r) = \{v \in X : p(v, x) < r\}$ (`main.tex:209`), backed by
`QuasiUniformity.forwardOpenBall (QuasiUniformity.dualPremetric p)`. -/
def backwardOpenBall (p : X → X → ℝ) (x : X) (r : ℝ) : Set X :=
  QuasiUniformity.forwardOpenBall (QuasiUniformity.dualPremetric p) x r

theorem backwardOpenBall_def (p : X → X → ℝ) (x : X) (r : ℝ) :
    backwardOpenBall p x r =
      QuasiUniformity.forwardOpenBall (QuasiUniformity.dualPremetric p) x r := by rfl

@[simp]
theorem mem_backwardOpenBall {p : X → X → ℝ} {x v : X} {r : ℝ} :
    v ∈ backwardOpenBall p x r ↔ p v x < r := by exact Iff.rfl

/-- The forward topology $\tau^f$ on $X$ generated by the open $f$-balls (`main.tex:206–211`),
backed by `Metric.weakMetricTopology p`. -/
@[expose, instance_reducible]
def forwardTopology (p : X → X → ℝ) : TopologicalSpace X :=
  Metric.weakMetricTopology p

theorem forwardTopology_def (p : X → X → ℝ) :
    forwardTopology p = Metric.weakMetricTopology p := by rfl

/-- The backward topology $\tau^b$ on $X$ generated by the open $b$-balls (`main.tex:206–211`),
backed by `Metric.weakMetricTopology (QuasiUniformity.dualPremetric p)`. -/
@[expose, instance_reducible]
def backwardTopology (p : X → X → ℝ) : TopologicalSpace X :=
  Metric.weakMetricTopology (QuasiUniformity.dualPremetric p)

theorem backwardTopology_def (p : X → X → ℝ) :
    backwardTopology p = Metric.weakMetricTopology (QuasiUniformity.dualPremetric p) := by rfl

/-- A subset $A \subseteq X$ is *$f$-open* if it is open in $\tau^f$ (`main.tex:211`). -/
def IsForwardOpen (p : X → X → ℝ) (A : Set X) : Prop :=
  @IsOpen X (forwardTopology p) A

theorem isForwardOpen_def (p : X → X → ℝ) (A : Set X) :
    IsForwardOpen p A = @IsOpen X (forwardTopology p) A := by rfl

@[simp]
theorem isForwardOpen_iff {p : X → X → ℝ} {A : Set X} :
    IsForwardOpen p A ↔ ∀ x ∈ A, ∃ r > 0, forwardOpenBall p x r ⊆ A := by exact Iff.rfl

/-- A subset $A \subseteq X$ is *$b$-open* if it is open in $\tau^b$ (`main.tex:211`). -/
def IsBackwardOpen (p : X → X → ℝ) (A : Set X) : Prop :=
  @IsOpen X (backwardTopology p) A

theorem isBackwardOpen_def (p : X → X → ℝ) (A : Set X) :
    IsBackwardOpen p A = @IsOpen X (backwardTopology p) A := by rfl

@[simp]
theorem isBackwardOpen_iff {p : X → X → ℝ} {A : Set X} :
    IsBackwardOpen p A ↔ ∀ x ∈ A, ∃ r > 0, backwardOpenBall p x r ⊆ A := by exact Iff.rfl

/-- A subset $C \subseteq X$ is *$f$-closed* if it is closed in $\tau^f$. -/
def IsForwardClosed (p : X → X → ℝ) (C : Set X) : Prop :=
  @IsClosed X (forwardTopology p) C

theorem isForwardClosed_def (p : X → X → ℝ) (C : Set X) :
    IsForwardClosed p C = @IsClosed X (forwardTopology p) C := by rfl

@[simp]
theorem isForwardClosed_iff {p : X → X → ℝ} {C : Set X} :
    IsForwardClosed p C ↔ @IsClosed X (forwardTopology p) C := by exact Iff.rfl

/-- A subset $C \subseteq X$ is *$b$-closed* if it is closed in $\tau^b$. -/
def IsBackwardClosed (p : X → X → ℝ) (C : Set X) : Prop :=
  @IsClosed X (backwardTopology p) C

theorem isBackwardClosed_def (p : X → X → ℝ) (C : Set X) :
    IsBackwardClosed p C = @IsClosed X (backwardTopology p) C := by rfl

@[simp]
theorem isBackwardClosed_iff {p : X → X → ℝ} {C : Set X} :
    IsBackwardClosed p C ↔ @IsClosed X (backwardTopology p) C := by exact Iff.rfl

/-- The $f$-closure $\mathrm{cl}^f(K)$ of $K \subseteq X$ in $\tau^f$ (`main.tex:256`). -/
def forwardClosure (p : X → X → ℝ) (K : Set X) : Set X :=
  @closure X (forwardTopology p) K

theorem forwardClosure_def (p : X → X → ℝ) (K : Set X) :
    forwardClosure p K = @closure X (forwardTopology p) K := by rfl

/-- The $b$-closure $\mathrm{cl}^b(K)$ of $K \subseteq X$ in $\tau^b$ (`main.tex:256`). -/
def backwardClosure (p : X → X → ℝ) (K : Set X) : Set X :=
  @closure X (backwardTopology p) K

theorem backwardClosure_def (p : X → X → ℝ) (K : Set X) :
    backwardClosure p K = @closure X (backwardTopology p) K := by rfl

/-- A sequence $x : \mathbb{N} \to X$ is *$f$-convergent* to $x_0 \in X$ ($x_n \xrightarrow{f} x_0$,
`main.tex:213`) if $p(x_0, x_n) \to 0$ as $n \to \infty$. -/
def ForwardConvergesTo (p : X → X → ℝ) (x : ℕ → X) (x₀ : X) : Prop :=
  Tendsto (fun n ↦ p x₀ (x n)) atTop (𝓝 0)

theorem forwardConvergesTo_def (p : X → X → ℝ) (x : ℕ → X) (x₀ : X) :
    ForwardConvergesTo p x x₀ = Tendsto (fun n ↦ p x₀ (x n)) atTop (𝓝 0) := by rfl

@[simp]
theorem forwardConvergesTo_iff {p : X → X → ℝ} {x : ℕ → X} {x₀ : X} :
    ForwardConvergesTo p x x₀ ↔ Tendsto (fun n ↦ p x₀ (x n)) atTop (𝓝 0) := by exact Iff.rfl

/-- On an asymmetric space $(X, p)$, $f$-convergence $p(x_0, x_n) \to 0$ is equivalent to
convergence in the forward topology $\tau^f$ and to $\forall \varepsilon > 0, \exists N, \forall n
\ge N, p(x_0, x_n) < \varepsilon$. -/
theorem forwardConvergesTo_iff_tendsto_forwardTopology {p : X → X → ℝ}
    [hp : Metric.IsT0QuasiMetric p] {x : ℕ → X} {x₀ : X} :
    ForwardConvergesTo p x x₀ ↔
      Tendsto x atTop (@nhds X (forwardTopology p) x₀) :=
  (Metric.tendsto_nhds_weakMetricTopology_iff hp.isQuasiPseudometric).symm

theorem forwardConvergesTo_iff_forall_pos {p : X → X → ℝ}
    [hp : Metric.IsT0QuasiMetric p] {x : ℕ → X} {x₀ : X} :
    ForwardConvergesTo p x x₀ ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, p x₀ (x n) < ε := by
  rw [forwardConvergesTo_iff_tendsto_forwardTopology, forwardTopology_def,
    Metric.tendsto_nhds_weakMetricTopology_iff_forall_lt hp.isQuasiPseudometric]
  simp only [eventually_atTop]

/-- A sequence $x : \mathbb{N} \to X$ is *$b$-convergent* to $x_0 \in X$ ($x_n \xrightarrow{b} x_0$,
`main.tex:213`) if $p(x_n, x_0) \to 0$ as $n \to \infty$. -/
def BackwardConvergesTo (p : X → X → ℝ) (x : ℕ → X) (x₀ : X) : Prop :=
  Tendsto (fun n ↦ p (x n) x₀) atTop (𝓝 0)

theorem backwardConvergesTo_def (p : X → X → ℝ) (x : ℕ → X) (x₀ : X) :
    BackwardConvergesTo p x x₀ = Tendsto (fun n ↦ p (x n) x₀) atTop (𝓝 0) := by rfl

@[simp]
theorem backwardConvergesTo_iff {p : X → X → ℝ} {x : ℕ → X} {x₀ : X} :
    BackwardConvergesTo p x x₀ ↔ Tendsto (fun n ↦ p (x n) x₀) atTop (𝓝 0) := by exact Iff.rfl

theorem backwardConvergesTo_iff_forwardConvergesTo_dual {p : X → X → ℝ} {x : ℕ → X} {x₀ : X} :
    BackwardConvergesTo p x x₀ ↔
      ForwardConvergesTo (QuasiUniformity.dualPremetric p) x x₀ := by exact Iff.rfl

theorem backwardConvergesTo_iff_forall_pos {p : X → X → ℝ}
    [Metric.IsT0QuasiMetric p] {x : ℕ → X} {x₀ : X} :
    BackwardConvergesTo p x x₀ ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, p (x n) x₀ < ε :=
  forwardConvergesTo_iff_forall_pos (p := QuasiUniformity.dualPremetric p)

/-- The standing hypothesis of Section 5 (`main.tex:501`): in $(X, p)$, *$f$-convergence implies
$b$-convergence*, i.e., every sequence that $f$-converges to $x_0$ also $b$-converges to $x_0$. -/
def ForwardImpBackwardConvergence (p : X → X → ℝ) : Prop :=
  ∀ (x : ℕ → X) (x₀ : X), ForwardConvergesTo p x x₀ → BackwardConvergesTo p x x₀

theorem forwardImpBackwardConvergence_def (p : X → X → ℝ) :
    ForwardImpBackwardConvergence p =
      (∀ (x : ℕ → X) (x₀ : X), ForwardConvergesTo p x x₀ → BackwardConvergesTo p x x₀) := by
  rfl

@[simp]
theorem forwardImpBackwardConvergence_iff {p : X → X → ℝ} :
    ForwardImpBackwardConvergence p ↔
      ∀ (x : ℕ → X) (x₀ : X), ForwardConvergesTo p x x₀ → BackwardConvergesTo p x x₀ := by
  exact Iff.rfl

/-- If $f$-convergence implies $b$-convergence in an asymmetric space $(X, p)$, then $f$-limits are
unique. -/
theorem ForwardConvergesTo.unique_of_forwardImpBackward {p : X → X → ℝ}
    [Metric.IsT0QuasiMetric p] (hfb : ForwardImpBackwardConvergence p)
    {x : ℕ → X} {a b : X} (ha : ForwardConvergesTo p x a) (hb : ForwardConvergesTo p x b) :
    a = b := by
  have hab : p a b = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (Metric.IsT0QuasiMetric.nonneg p a b)
    obtain ⟨N₁, hN₁⟩ := forwardConvergesTo_iff_forall_pos.mp ha (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := backwardConvergesTo_iff_forall_pos.mp (hfb x b hb) (ε / 2) (half_pos hε)
    have htri := Metric.IsT0QuasiMetric.triangle p a (x (max N₁ N₂)) b
    have h1 := hN₁ (max N₁ N₂) (le_max_left _ _)
    have h2 := hN₂ (max N₁ N₂) (le_max_right _ _)
    linarith
  have hba : p b a = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (Metric.IsT0QuasiMetric.nonneg p b a)
    obtain ⟨N₁, hN₁⟩ := forwardConvergesTo_iff_forall_pos.mp hb (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := backwardConvergesTo_iff_forall_pos.mp (hfb x a ha) (ε / 2) (half_pos hε)
    have htri := Metric.IsT0QuasiMetric.triangle p b (x (max N₁ N₂)) a
    have h1 := hN₁ (max N₁ N₂) (le_max_left _ _)
    have h2 := hN₂ (max N₁ N₂) (le_max_right _ _)
    linarith
  exact Metric.IsT0QuasiMetric.eq_of_eq_zero hab hba

/-- If $x \in \mathrm{cl}^f(K)$ in an asymmetric space $(X, p)$, then for every $\varepsilon > 0$
there exists $y \in K$ with $p(x, y) < \varepsilon$. -/
theorem mem_forwardClosure_iff {p : X → X → ℝ} [hp : Metric.IsT0QuasiMetric p]
    {K : Set X} {x : X} :
    x ∈ forwardClosure p K ↔ ∀ ε > 0, ∃ y ∈ K, p x y < ε := by
  let _ : TopologicalSpace X := forwardTopology p
  rw [forwardClosure_def, mem_closure_iff_nhds]
  refine ⟨fun h ε hε ↦ ?_, fun h U hU ↦ ?_⟩
  · have hball : forwardOpenBall p x ε ∈ 𝓝 x :=
      (Metric.mem_nhds_weakMetricTopology_iff hp.isQuasiPseudometric).mpr ⟨ε, hε, Subset.rfl⟩
    obtain ⟨y, hyB, hyK⟩ := h (forwardOpenBall p x ε) hball
    exact ⟨y, hyK, hyB⟩
  · obtain ⟨ε, hε, hsub⟩ := (Metric.mem_nhds_weakMetricTopology_iff hp.isQuasiPseudometric).mp hU
    obtain ⟨y, hyK, hy⟩ := h ε hε
    exact ⟨y, hsub hy, hyK⟩

/-- If a sequence $x : \mathbb{N} \to X$ in $K$ $f$-converges to $x_0$ and $K$ is $f$-closed, then
$x_0 \in K$. -/
theorem IsForwardClosed.mem_of_forwardConvergesTo {p : X → X → ℝ}
    [Metric.IsT0QuasiMetric p] {K : Set X} (hK : IsForwardClosed p K)
    {x : ℕ → X} {x₀ : X} (hxK : ∀ n, x n ∈ K) (hx : ForwardConvergesTo p x x₀) :
    x₀ ∈ K := by
  let _ : TopologicalSpace X := forwardTopology p
  exact hK.mem_of_tendsto (forwardConvergesTo_iff_tendsto_forwardTopology.mp hx)
    (Eventually.of_forall hxK)

/-- Directional continuity between asymmetric spaces (`main.tex:213`): $(f, f)$-continuity from
$(X, p_1)$ to $(Y, p_2)$ is topological continuity from $(X, \tau^f)$ to $(Y, \tau^f)$ and is
characterized by sequential continuity $x_n \xrightarrow{f} x_0 \implies g(x_n) \xrightarrow{f}
g(x_0)$. -/
def IsForwardForwardContinuous (p₁ : X → X → ℝ) (p₂ : Y → Y → ℝ) (g : X → Y) : Prop :=
  @Continuous X Y (forwardTopology p₁) (forwardTopology p₂) g

theorem isForwardForwardContinuous_def (p₁ : X → X → ℝ) (p₂ : Y → Y → ℝ) (g : X → Y) :
    IsForwardForwardContinuous p₁ p₂ g =
      @Continuous X Y (forwardTopology p₁) (forwardTopology p₂) g := by rfl

@[simp]
theorem isForwardForwardContinuous_iff_seq {p₁ : X → X → ℝ} {p₂ : Y → Y → ℝ}
    [Metric.IsT0QuasiMetric p₁] [Metric.IsT0QuasiMetric p₂] {g : X → Y} :
    IsForwardForwardContinuous p₁ p₂ g ↔
      ∀ (x : ℕ → X) (x₀ : X), ForwardConvergesTo p₁ x x₀ →
        ForwardConvergesTo p₂ (g ∘ x) (g x₀) := by
  let _ : TopologicalSpace X := forwardTopology p₁
  let _ : TopologicalSpace Y := forwardTopology p₂
  have _ : FirstCountableTopology X := Metric.firstCountableTopology_weakMetricTopology p₁
  simp only [IsForwardForwardContinuous, forwardConvergesTo_iff_tendsto_forwardTopology]
  exact ⟨fun hg x x₀ hx ↦ (hg.tendsto x₀).comp hx, SeqContinuous.continuous⟩

/-- A real-valued function $f : X \to \mathbb{R}$ (with $\mathbb{R}$ carrying the usual metric,
`main.tex:264–269`) is *$f$-continuous* on $X$ if it is continuous from $(X, \tau^f)$ to
$\mathbb{R}$. -/
def IsForwardContinuous (p : X → X → ℝ) (f : X → ℝ) : Prop :=
  @Continuous X ℝ (forwardTopology p) _ f

theorem isForwardContinuous_def (p : X → X → ℝ) (f : X → ℝ) :
    IsForwardContinuous p f = @Continuous X ℝ (forwardTopology p) _ f := by rfl

@[simp]
theorem isForwardContinuous_iff_seq {p : X → X → ℝ} [Metric.IsT0QuasiMetric p] {f : X → ℝ} :
    IsForwardContinuous p f ↔
      ∀ (x : ℕ → X) (x₀ : X), ForwardConvergesTo p x x₀ →
        Tendsto (f ∘ x) atTop (𝓝 (f x₀)) := by
  let _ : TopologicalSpace X := forwardTopology p
  have _ : FirstCountableTopology X := Metric.firstCountableTopology_weakMetricTopology p
  simp only [IsForwardContinuous, forwardConvergesTo_iff_tendsto_forwardTopology]
  exact ⟨fun hf x x₀ hx ↦ (hf.tendsto x₀).comp hx, SeqContinuous.continuous⟩

/-- **Example 2.2** (`main.tex:216–226`): The asymmetric distance $d : \mathbb{R} \to \mathbb{R} \to
\mathbb{R}$ defined by $d(x, y) = y - x$ if $y > x$ and $0$ if $y \le x$. -/
def exampleUpperDistance (x y : ℝ) : ℝ :=
  if x < y then y - x else 0

theorem exampleUpperDistance_def :
    exampleUpperDistance = fun x y : ℝ ↦ if x < y then y - x else 0 := by rfl

@[simp]
theorem exampleUpperDistance_eq_upperQuasiMetric (x y : ℝ) :
    exampleUpperDistance x y = Metric.upperQuasiMetric x y := by
  simp only [exampleUpperDistance, Metric.upperQuasiMetric_apply]
  split_ifs with h
  · exact (max_eq_left (sub_nonneg.mpr h.le)).symm
  · push Not at h
    exact (max_eq_right (sub_nonpos.mpr h)).symm

/-- **Example 2.2** (`main.tex:216–226`): `exampleUpperDistance` is an asymmetric distance on
$\mathbb{R}$, and if $x < y$ then $d(x, y) > 0$ and $d(y, x) = 0$. -/
instance instIsT0QuasiMetricExampleUpperDistance :
    Metric.IsT0QuasiMetric exampleUpperDistance := by
  have heq : exampleUpperDistance = Metric.upperQuasiMetric := by
    ext x y; exact exampleUpperDistance_eq_upperQuasiMetric x y
  rw [heq]
  infer_instance

theorem isAsymmetricDistance_exampleUpperDistance :
    IsAsymmetricDistance exampleUpperDistance :=
  isAsymmetricDistance_iff_isT0QuasiMetric.mpr inferInstance

theorem exampleUpperDistance_pos_and_symm_zero_of_lt {x y : ℝ} (hxy : x < y) :
    0 < exampleUpperDistance x y ∧ exampleUpperDistance y x = 0 := by
  have hnot : ¬ y < x := not_lt_of_gt hxy
  simp [exampleUpperDistance, hxy, hnot]

/-! ### Cauchy sequences, Proposition 2.4, compactness, and completeness -/

/-- **Definition 2.3** (`\label{cauchy}`, `main.tex:230–232`): A sequence $x : \mathbb{N} \to X$ is
*$f$-Cauchy* if for all $\varepsilon > 0$ there exists $N \in \mathbb{N}$ such that for all
$m \ge n \ge N$, $p(x_n, x_m) < \varepsilon$. -/
def IsForwardCauchy (p : X → X → ℝ) (x : ℕ → X) : Prop :=
  Metric.IsForwardCauchySeq p x

theorem isForwardCauchy_def (p : X → X → ℝ) (x : ℕ → X) :
    IsForwardCauchy p x = Metric.IsForwardCauchySeq p x := by rfl

@[simp]
theorem isForwardCauchy_iff {p : X → X → ℝ} {x : ℕ → X} :
    IsForwardCauchy p x ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → n ≤ m → p (x n) (x m) < ε := by
  exact Iff.rfl

/-- **Definition 2.3** (`\label{cauchy}`, `main.tex:230–232`): A sequence $x : \mathbb{N} \to X$ is
*$b$-Cauchy* if for all $\varepsilon > 0$ there exists $N \in \mathbb{N}$ such that for all
$m \ge n \ge N$, $p(x_m, x_n) < \varepsilon$. -/
def IsBackwardCauchy (p : X → X → ℝ) (x : ℕ → X) : Prop :=
  Metric.IsForwardCauchySeq (QuasiUniformity.dualPremetric p) x

theorem isBackwardCauchy_def (p : X → X → ℝ) (x : ℕ → X) :
    IsBackwardCauchy p x = Metric.IsForwardCauchySeq (QuasiUniformity.dualPremetric p) x := by rfl

@[simp]
theorem isBackwardCauchy_iff {p : X → X → ℝ} {x : ℕ → X} :
    IsBackwardCauchy p x ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → n ≤ m → p (x m) (x n) < ε := by
  exact Iff.rfl

/-- **Proposition 2.4** (`\label{k12}`, `main.tex:235–251`): Let $(X, p)$ be an asymmetric space
and $\{x_n\}$ be a $b$-Cauchy sequence on $X$. If $\{x_n\}$ has an $f$-convergent subsequence
$x_{n_k} \xrightarrow{f} x_0$, then $\{x_n\}$ is $f$-convergent to $x_0$. -/
theorem forwardConvergesTo_of_isBackwardCauchy_of_subseq {p : X → X → ℝ}
    [Metric.IsT0QuasiMetric p] {x : ℕ → X} (hbc : IsBackwardCauchy p x)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {x₀ : X} (hsub : ForwardConvergesTo p (x ∘ φ) x₀) :
    ForwardConvergesTo p x x₀ := by
  rw [forwardConvergesTo_iff_forall_pos] at hsub ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hsub (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := isBackwardCauchy_iff.mp hbc (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn₁ : N₁ ≤ n := (le_max_left N₁ N₂).trans hn
  have hn₂ : N₂ ≤ n := (le_max_right N₁ N₂).trans hn
  have h1 : p x₀ (x (φ n)) < ε / 2 := hN₁ n hn₁
  have h2 : p (x (φ n)) (x n) < ε / 2 := hN₂ n (φ n) hn₂ (hφ.id_le n)
  have htri : p x₀ (x n) ≤ p x₀ (x (φ n)) + p (x (φ n)) (x n) :=
    Metric.IsT0QuasiMetric.triangle p x₀ (x (φ n)) (x n)
  linarith

/-- Symmetric companion to Proposition 2.4 (Collins-Zimmer [6], Proposition 4.8, cited at
`main.tex:598`): an $f$-Cauchy sequence with an $f$-convergent subsequence $x_{n_k}
\xrightarrow{f} x_0$ is $f$-convergent to $x_0$. -/
theorem forwardConvergesTo_of_isForwardCauchy_of_subseq {p : X → X → ℝ}
    [Metric.IsT0QuasiMetric p] {x : ℕ → X} (hfc : IsForwardCauchy p x)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {x₀ : X} (hsub : ForwardConvergesTo p (x ∘ φ) x₀) :
    ForwardConvergesTo p x x₀ := by
  rw [forwardConvergesTo_iff_forall_pos] at hsub ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hsub (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := isForwardCauchy_iff.mp hfc (ε / 2) (half_pos hε)
  let k := max N₁ N₂
  refine ⟨φ k, fun n hn ↦ ?_⟩
  have h1 : p x₀ (x (φ k)) < ε / 2 := hN₁ k (le_max_left N₁ N₂)
  have h2 : p (x (φ k)) (x n) < ε / 2 :=
    hN₂ (φ k) n ((le_max_right N₁ N₂).trans (hφ.id_le k)) hn
  have htri : p x₀ (x n) ≤ p x₀ (x (φ k)) + p (x (φ k)) (x n) :=
    Metric.IsT0QuasiMetric.triangle p x₀ (x (φ k)) (x n)
  linarith

/-- **Definition 2.5** (`\label{comp}`, `main.tex:255–257`): A subset $K \subseteq X$ is
*$f$-compact* if every open cover of $K$ in $\tau^f$ has a finite subcover. -/
def IsForwardCompact (p : X → X → ℝ) (K : Set X) : Prop :=
  @IsCompact X (forwardTopology p) K

theorem isForwardCompact_def (p : X → X → ℝ) (K : Set X) :
    IsForwardCompact p K = @IsCompact X (forwardTopology p) K := by rfl

@[simp]
theorem isForwardCompact_iff {p : X → X → ℝ} {K : Set X} :
    IsForwardCompact p K ↔ @IsCompact X (forwardTopology p) K := by exact Iff.rfl

/-- **Definition 2.5** (`\label{comp}`, `main.tex:255–257`): A subset $K \subseteq X$ is
*$b$-compact* if every open cover of $K$ in $\tau^b$ has a finite subcover. -/
def IsBackwardCompact (p : X → X → ℝ) (K : Set X) : Prop :=
  @IsCompact X (backwardTopology p) K

theorem isBackwardCompact_def (p : X → X → ℝ) (K : Set X) :
    IsBackwardCompact p K = @IsCompact X (backwardTopology p) K := by rfl

@[simp]
theorem isBackwardCompact_iff {p : X → X → ℝ} {K : Set X} :
    IsBackwardCompact p K ↔ @IsCompact X (backwardTopology p) K := by exact Iff.rfl

/-- **Definition 2.5** (`\label{comp}`, `main.tex:255–257`): A subset $K \subseteq X$ is
*relatively $f$-compact* if $\mathrm{cl}^f(K)$ is $f$-compact. -/
def IsRelativelyForwardCompact (p : X → X → ℝ) (K : Set X) : Prop :=
  IsForwardCompact p (forwardClosure p K)

theorem isRelativelyForwardCompact_def (p : X → X → ℝ) (K : Set X) :
    IsRelativelyForwardCompact p K = IsForwardCompact p (forwardClosure p K) := by rfl

/-- **Definition 2.5** (`\label{comp}`, `main.tex:255–257`): A subset $K \subseteq X$ is
*relatively $b$-compact* if $\mathrm{cl}^b(K)$ is $b$-compact. -/
def IsRelativelyBackwardCompact (p : X → X → ℝ) (K : Set X) : Prop :=
  IsBackwardCompact p (backwardClosure p K)

theorem isRelativelyBackwardCompact_def (p : X → X → ℝ) (K : Set X) :
    IsRelativelyBackwardCompact p K = IsBackwardCompact p (backwardClosure p K) := by rfl

/-- **Definition 2.5** (`\label{comp}`, `main.tex:255–257`): A subset $K \subseteq X$ is
*sequentially $f$-compact* if every sequence in $K$ has an $f$-convergent subsequence with limit
in $K$. -/
def IsSeqForwardCompact (p : X → X → ℝ) (K : Set X) : Prop :=
  ∀ u : ℕ → X, (∀ n, u n ∈ K) →
    ∃ x ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ForwardConvergesTo p (u ∘ φ) x

theorem isSeqForwardCompact_def (p : X → X → ℝ) (K : Set X) :
    IsSeqForwardCompact p K =
      (∀ u : ℕ → X, (∀ n, u n ∈ K) →
        ∃ x ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ForwardConvergesTo p (u ∘ φ) x) := by rfl

@[simp]
theorem isSeqForwardCompact_iff {p : X → X → ℝ} [Metric.IsT0QuasiMetric p] {K : Set X} :
    IsSeqForwardCompact p K ↔ @IsSeqCompact X (forwardTopology p) K := by
  simp only [IsSeqForwardCompact, IsSeqCompact, forwardConvergesTo_iff_tendsto_forwardTopology]

/-- Since $\tau^f$ is first-countable (`Metric.firstCountableTopology_weakMetricTopology`), every
$f$-compact subset $K \subseteq X$ is sequentially $f$-compact. -/
theorem IsForwardCompact.isSeqForwardCompact {p : X → X → ℝ} [Metric.IsT0QuasiMetric p]
    {K : Set X} (hK : IsForwardCompact p K) : IsSeqForwardCompact p K := by
  let _ : TopologicalSpace X := forwardTopology p
  have _ : FirstCountableTopology X := Metric.firstCountableTopology_weakMetricTopology p
  exact isSeqForwardCompact_iff.mpr hK.isSeqCompact

/-- **Definition 2.5** (`\label{comp}`, `main.tex:255–257`): A subset $K \subseteq X$ is
*sequentially $b$-compact* if every sequence in $K$ has a $b$-convergent subsequence with limit
in $K$. -/
def IsSeqBackwardCompact (p : X → X → ℝ) (K : Set X) : Prop :=
  ∀ u : ℕ → X, (∀ n, u n ∈ K) →
    ∃ x ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ BackwardConvergesTo p (u ∘ φ) x

theorem isSeqBackwardCompact_def (p : X → X → ℝ) (K : Set X) :
    IsSeqBackwardCompact p K =
      (∀ u : ℕ → X, (∀ n, u n ∈ K) →
        ∃ x ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ BackwardConvergesTo p (u ∘ φ) x) := by rfl

/-- **Definition 2.6** (`main.tex:260–262`): An asymmetric space $(X, p)$ is *$f$-complete* if every
$f$-Cauchy sequence is $f$-convergent on $X$. -/
def IsForwardComplete (p : X → X → ℝ) : Prop :=
  Metric.IsWeakComplete p

theorem isForwardComplete_def (p : X → X → ℝ) :
    IsForwardComplete p = Metric.IsWeakComplete p := by rfl

@[simp]
theorem isForwardComplete_iff {p : X → X → ℝ} :
    IsForwardComplete p ↔ ∀ u : ℕ → X, IsForwardCauchy p u → ∃ x : X, ForwardConvergesTo p u x := by
  exact Iff.rfl

/-- Subset-localized $f$-completeness: every $f$-Cauchy sequence in $K$ $f$-converges to a limit in
$K$. -/
def IsForwardCompleteSet (p : X → X → ℝ) (K : Set X) : Prop :=
  ∀ u : ℕ → X, (∀ n, u n ∈ K) → IsForwardCauchy p u →
    ∃ x ∈ K, ForwardConvergesTo p u x

theorem isForwardCompleteSet_def (p : X → X → ℝ) (K : Set X) :
    IsForwardCompleteSet p K =
      (∀ u : ℕ → X, (∀ n, u n ∈ K) → IsForwardCauchy p u →
        ∃ x ∈ K, ForwardConvergesTo p u x) := by rfl

@[simp]
theorem isForwardCompleteSet_iff_restrict {p : X → X → ℝ} {K : Set X} :
    IsForwardCompleteSet p K ↔ IsForwardComplete (Metric.restrictQuasiMetric p K) := by
  constructor
  · intro hK u hu
    have hu' : IsForwardCauchy p (fun n ↦ (u n).1) := hu
    obtain ⟨x, hxK, hx⟩ := hK (fun n ↦ (u n).1) (fun n ↦ (u n).2) hu'
    exact ⟨⟨x, hxK⟩, hx⟩
  · intro hK u huK hu
    obtain ⟨⟨x, hxK⟩, hx⟩ := hK (fun n ↦ ⟨u n, huK n⟩) hu
    exact ⟨x, hxK, hx⟩

/-- Every $f$-closed subset of an $f$-complete asymmetric space is $f$-complete. -/
theorem IsForwardClosed.isForwardCompleteSet {p : X → X → ℝ} [Metric.IsT0QuasiMetric p]
    {K : Set X} (hcomp : IsForwardComplete p) (hK : IsForwardClosed p K) :
    IsForwardCompleteSet p K := by
  intro u huK hu
  obtain ⟨x, hx⟩ := hcomp u hu
  exact ⟨x, hK.mem_of_forwardConvergesTo huK hx, hx⟩

/-- Proposition 4.8 of Collins-Zimmer [6] (`main.tex:598`): every sequentially $f$-compact subset
$K$ of an asymmetric space $(X, p)$ is $f$-complete. -/
theorem IsSeqForwardCompact.isForwardCompleteSet {p : X → X → ℝ} [Metric.IsT0QuasiMetric p]
    {K : Set X} (hK : IsSeqForwardCompact p K) : IsForwardCompleteSet p K := by
  intro u huK hu
  obtain ⟨x, hxK, φ, hφ, hsub⟩ := hK u huK
  exact ⟨x, hxK, forwardConvergesTo_of_isForwardCauchy_of_subseq hu hφ hsub⟩

theorem IsForwardCompact.isForwardCompleteSet {p : X → X → ℝ} [Metric.IsT0QuasiMetric p]
    {K : Set X} (hK : IsForwardCompact p K) : IsForwardCompleteSet p K :=
  hK.isSeqForwardCompact.isForwardCompleteSet

/-- **Definition 2.6** (`main.tex:260–262`): An asymmetric space $(X, p)$ is *$b$-complete* if every
$b$-Cauchy sequence is $b$-convergent on $X$. -/
def IsBackwardComplete (p : X → X → ℝ) : Prop :=
  Metric.IsWeakComplete (QuasiUniformity.dualPremetric p)

theorem isBackwardComplete_def (p : X → X → ℝ) :
    IsBackwardComplete p = Metric.IsWeakComplete (QuasiUniformity.dualPremetric p) := by rfl

@[simp]
theorem isBackwardComplete_iff {p : X → X → ℝ} :
    IsBackwardComplete p ↔
      ∀ u : ℕ → X, IsBackwardCauchy p u → ∃ x : X, BackwardConvergesTo p u x := by exact Iff.rfl

/-- **Definition 2.6** (`main.tex:260–262`): A subset $K \subseteq X$ is *totally $f$-bounded* if
for every $\varepsilon > 0$, $K$ can be covered by a finite number of $f$-open balls of radius
$\varepsilon$. -/
def IsTotallyForwardBounded (p : X → X → ℝ) (K : Set X) : Prop :=
  ∀ ε > 0, ∃ t : Finset X, K ⊆ ⋃ x ∈ t, forwardOpenBall p x ε

theorem isTotallyForwardBounded_def (p : X → X → ℝ) (K : Set X) :
    IsTotallyForwardBounded p K =
      (∀ ε > 0, ∃ t : Finset X, K ⊆ ⋃ x ∈ t, forwardOpenBall p x ε) := by rfl

/-- **Definition 2.6** (`main.tex:260–262`): A subset $K \subseteq X$ is *totally $b$-bounded* if
for every $\varepsilon > 0$, $K$ can be covered by a finite number of $b$-open balls of radius
$\varepsilon$. -/
def IsTotallyBackwardBounded (p : X → X → ℝ) (K : Set X) : Prop :=
  ∀ ε > 0, ∃ t : Finset X, K ⊆ ⋃ x ∈ t, backwardOpenBall p x ε

theorem isTotallyBackwardBounded_def (p : X → X → ℝ) (K : Set X) :
    IsTotallyBackwardBounded p K =
      (∀ ε > 0, ∃ t : Finset X, K ⊆ ⋃ x ∈ t, backwardOpenBall p x ε) := by rfl

/-- **Proposition 2.7** (`\label{prop4}`, `main.tex:267–269`): If $K \subseteq X$ is an $f$-compact
subset of an asymmetric space $(X, p)$ and $f : X \to \mathbb{R}$ is $f$-continuous, then $f(K)$ is
compact in $\mathbb{R}$. -/
theorem isCompact_image_of_isForwardCompact {p : X → X → ℝ} {K : Set X}
    (hK : IsForwardCompact p K) {f : X → ℝ} (hf : IsForwardContinuous p f) :
    IsCompact (f '' K) := by
  let _ : TopologicalSpace X := forwardTopology p
  exact hK.image hf

/-- Whole-space form of **Proposition 2.7** (`\label{prop4}`, `main.tex:267–269`): if $(X, p)$ is
$f$-compact (`IsForwardCompact p Set.univ`) and $f : X \to \mathbb{R}$ is $f$-continuous, then
$f(X) = \mathrm{range}\,f$ is compact in $\mathbb{R}$. -/
theorem isCompact_range_of_isForwardCompact {p : X → X → ℝ}
    (hX : IsForwardCompact p (Set.univ : Set X)) {f : X → ℝ} (hf : IsForwardContinuous p f) :
    IsCompact (Set.range f) := by
  rw [← image_univ]
  exact isCompact_image_of_isForwardCompact hX hf

/-- **Proposition 2.8** (`\label{prop6}`, `main.tex:277–286`, Weierstrass extreme value theorem for
$f$-compact asymmetric spaces): Let $(X, p)$ be a non-empty $f$-compact asymmetric space and
$f : X \to \mathbb{R}$ be $f$-continuous on $X$, with $M = \sup_{x \in X} f(x)$ (`sSup (range f)`)
and $m = \inf_{x \in X} f(x)$ (`sInf (range f)`). Then there exist $x_1, x_2 \in X$ such that
$f(x_1) = M$ and $f(x_2) = m$ (and $m \le f(x) \le M$ for all $x \in X$). -/
theorem exists_eq_sSup_and_sInf_of_isForwardCompact {p : X → X → ℝ} [Nonempty X]
    (hX : IsForwardCompact p (Set.univ : Set X)) {f : X → ℝ} (hf : IsForwardContinuous p f) :
    (∃ x₁ : X, f x₁ = sSup (Set.range f)) ∧
    (∃ x₂ : X, f x₂ = sInf (Set.range f)) ∧
    (∀ x : X, sInf (Set.range f) ≤ f x ∧ f x ≤ sSup (Set.range f)) := by
  have hcomp : IsCompact (Set.range f) := isCompact_range_of_isForwardCompact hX hf
  have hne : (Set.range f).Nonempty := Set.range_nonempty f
  have hmax : sSup (Set.range f) ∈ Set.range f := hcomp.sSup_mem hne
  have hmin : sInf (Set.range f) ∈ Set.range f := hcomp.sInf_mem hne
  obtain ⟨x₁, hx₁⟩ := hmax
  obtain ⟨x₂, hx₂⟩ := hmin
  refine ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, fun x ↦ ⟨?_, ?_⟩⟩
  · exact csInf_le hcomp.bddBelow (Set.mem_range_self x)
  · exact le_csSup hcomp.bddAbove (Set.mem_range_self x)

end Papers.arxiv_2305_08856

end
