module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Serra, Photios A. Stavrou, Marios
   Kountouris, "Computation of Rate-Distortion-Perception Function under f-Divergence Perception
   Constraints", arXiv:2305.04604 (v1), https://arxiv.org/abs/2305.04604. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.InformationTheory.FDivergence.Csiszar
public import PaperLib.InformationTheory.FDivergence.Finite
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Core Definitions for `arXiv:2305.04604v1`

Canonical-carrier definitions for Giuseppe Serra, Photios A. Stavrou, and Marios Kountouris,
*Computation of Rate-Distortion-Perception Function under $f$-Divergence Perception Constraints*
(`arXiv:2305.04604v1`), built directly on Mathlib's `PMF` (`X → PMF Y` stochastic kernels,
`p.bind Q` induced output marginals, `PMF.pi` i.i.d. product laws, `Real.binEntropy`,
`MeasureTheory.etvDist`) and `PaperLib`'s `InformationTheory.csiszarFDiv`, `klDiv`, `chiSqDiv`,
`hellingerSq`, `discreteKLDiv`, and `pmfShannonEntropyReal`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_04604

open InformationTheory MeasureTheory
open scoped BigOperators ENNReal NNReal

section BasicDefs

variable {X : Type*}

/-- Strict positivity predicate on a probability mass function: $p(x) > 0$ for every $x$. -/
def IsStrictlyPositive (p : PMF X) : Prop :=
  ∀ x : X, 0 < p x

theorem isStrictlyPositive_def (p : PMF X) :
    IsStrictlyPositive p = ∀ x : X, 0 < p x := by rfl

@[simp]
theorem isStrictlyPositive_iff (p : PMF X) :
    IsStrictlyPositive p ↔ ∀ x : X, 0 < p x := by rfl

theorem IsStrictlyPositive.ne_zero {p : PMF X} (hp : IsStrictlyPositive p) (x : X) :
    p x ≠ 0 := (hp x).ne'

theorem IsStrictlyPositive.toReal_pos {p : PMF X} (hp : IsStrictlyPositive p) (x : X) :
    0 < (p x).toReal :=
  ENNReal.toReal_pos (hp.ne_zero x) (p.apply_ne_top x)

theorem IsStrictlyPositive.toReal_ne_zero {p : PMF X} (hp : IsStrictlyPositive p) (x : X) :
    (p x).toReal ≠ 0 := (hp.toReal_pos x).ne'

/-- Real-parameterized Bernoulli `PMF` on `Bool` assigning mass $\theta$ to `true` and
$1 - \theta$ to `false`. -/
def bernoulliPMF (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then θ else 1 - θ)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, ← ENNReal.ofReal_add hθ0 (sub_nonneg.mpr hθ1),
      add_sub_cancel, ENNReal.ofReal_one])

theorem bernoulliPMF_apply (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (b : Bool) :
    bernoulliPMF θ hθ0 hθ1 b = ENNReal.ofReal (if b then θ else 1 - θ) := by
  simp [bernoulliPMF]

@[simp]
theorem toReal_bernoulliPMF_true (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (bernoulliPMF θ hθ0 hθ1 true).toReal = θ := by
  simp [bernoulliPMF_apply, ENNReal.toReal_ofReal hθ0]

@[simp]
theorem toReal_bernoulliPMF_false (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (bernoulliPMF θ hθ0 hθ1 false).toReal = 1 - θ := by
  simp [bernoulliPMF_apply, ENNReal.toReal_ofReal (sub_nonneg.mpr hθ1)]

theorem bernoulliPMF_isStrictlyPositive {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    IsStrictlyPositive (bernoulliPMF θ hθ0.le hθ1.le) := by
  intro b; rw [bernoulliPMF_apply]; cases b
  · simp [ENNReal.ofReal_pos, sub_pos.mpr hθ1]
  · simp [ENNReal.ofReal_pos, hθ0]

/-- Induced output marginal $Q_{\hat{x}} = p_x \gg\!\!= Q_{\hat{x}|x}$ of a discrete transition
kernel `Q : X → PMF Y` under source distribution `p : PMF X`. -/
def inducedMarginal {Y : Type*} (p : PMF X) (Q : X → PMF Y) : PMF Y :=
  p.bind Q

theorem inducedMarginal_def {Y : Type*} (p : PMF X) (Q : X → PMF Y) :
    inducedMarginal p Q = p.bind Q := by rfl

/-- Convex mixture of two discrete transition kernels `Q₀ Q₁ : X → PMF Y`. -/
def channelMix {Y : Type*} {a b : ℝ≥0} (hab : a + b = 1) (Q₀ Q₁ : X → PMF Y) : X → PMF Y :=
  fun x ↦ (Q₀ x).mix hab (Q₁ x)

theorem channelMix_def {Y : Type*} {a b : ℝ≥0} (hab : a + b = 1) (Q₀ Q₁ : X → PMF Y) :
    channelMix hab Q₀ Q₁ = fun x ↦ (Q₀ x).mix hab (Q₁ x) := by rfl

@[simp]
theorem channelMix_apply {Y : Type*} {a b : ℝ≥0} (hab : a + b = 1) (Q₀ Q₁ : X → PMF Y) (x : X) :
    channelMix hab Q₀ Q₁ x = (Q₀ x).mix hab (Q₁ x) := by rfl

/-- Hamming distortion $d_H(x, \hat{x}) = \mathbf{1}_{x \ne \hat{x}}$. -/
def hammingDistortion [DecidableEq X] (x xh : X) : ℝ :=
  if x = xh then 0 else 1

@[simp]
theorem hammingDistortion_apply [DecidableEq X] (x xh : X) :
    hammingDistortion x xh = if x = xh then 0 else 1 := by rfl

/-- Extended Csiszár $f$-divergence $D_f(p \Vert q) \in [0, \infty]$ on `PMF X`, including the
recession term on $\{x : q(x) = 0 < p(x)\}$, built directly from `InformationTheory.csiszarFDiv`.
-/
def pmfCsiszarFDiv (f : ℝ → ℝ) (p q : PMF X) : ℝ≥0∞ :=
  @InformationTheory.csiszarFDiv X ⊤ f (@PMF.toMeasure X ⊤ p) (@PMF.toMeasure X ⊤ q)

theorem pmfCsiszarFDiv_def (f : ℝ → ℝ) (p q : PMF X) :
    pmfCsiszarFDiv f p q =
      @InformationTheory.csiszarFDiv X ⊤ f (@PMF.toMeasure X ⊤ p) (@PMF.toMeasure X ⊤ q) := by rfl

/-- Total variation distance $TV(p \Vert q) = \frac{1}{2} \|p - q\|_1 \in [0, \infty]$ on `PMF X`.
-/
def pmfTV (p q : PMF X) : ℝ≥0∞ :=
  @MeasureTheory.etvDist X ⊤ (@PMF.toMeasure X ⊤ p) (@PMF.toMeasure X ⊤ q) / 2

theorem pmfTV_def (p q : PMF X) :
    pmfTV p q =
      @MeasureTheory.etvDist X ⊤ (@PMF.toMeasure X ⊤ p) (@PMF.toMeasure X ⊤ q) / 2 := by rfl

/-- Kullback–Leibler divergence $D_{KL}(p \Vert q) \in [0, \infty]$ on `PMF X`. -/
def pmfKL (p q : PMF X) : ℝ≥0∞ :=
  @InformationTheory.klDiv X ⊤ (@PMF.toMeasure X ⊤ p) (@PMF.toMeasure X ⊤ q)

theorem pmfKL_def (p q : PMF X) :
    pmfKL p q = @InformationTheory.klDiv X ⊤ (@PMF.toMeasure X ⊤ p) (@PMF.toMeasure X ⊤ q) := by
  rfl

/-- Pearson $\chi^2$-divergence $D_{\chi^2}(p \Vert q) \in [0, \infty]$ on `PMF X`. -/
def pmfChiSq (p q : PMF X) : ℝ≥0∞ :=
  @InformationTheory.chiSqDiv X ⊤ (@PMF.toMeasure X ⊤ p) (@PMF.toMeasure X ⊤ q)

theorem pmfChiSq_def (p q : PMF X) :
    pmfChiSq p q =
      @InformationTheory.chiSqDiv X ⊤ (@PMF.toMeasure X ⊤ p) (@PMF.toMeasure X ⊤ q) := by rfl

/-- A deterministic block lossy source code of blocklength `n` and codebook size `M`, consisting
of encoder `enc : (Fin n → X) → Fin M` and decoder `dec : Fin M → (Fin n → X)`. -/
@[ext]
structure DeterministicCode (X : Type*) (n M : ℕ) where
  /-- Deterministic encoder mapping source blocks to codeword indices. -/
  enc : (Fin n → X) → Fin M
  /-- Deterministic decoder mapping codeword indices to reconstructed blocks. -/
  dec : Fin M → (Fin n → X)

/-- The $i$-th coordinate reconstruction marginal $q_{\hat{x}_i}$ of a deterministic block code
under i.i.d. source blocks `PMF.pi (fun _ : Fin n ↦ p)`. -/
def coordMarginal {n M : ℕ} (p : PMF X) (code : DeterministicCode X n M) (i : Fin n) : PMF X :=
  (PMF.pi fun _ : Fin n ↦ p).map fun ω ↦ code.dec (code.enc ω) i

theorem coordMarginal_def {n M : ℕ} (p : PMF X) (code : DeterministicCode X n M) (i : Fin n) :
    coordMarginal p code i =
      (PMF.pi fun _ : Fin n ↦ p).map fun ω ↦ code.dec (code.enc ω) i := by rfl

/-- Expected per-symbol perception divergence $\Phi = \frac{1}{n} \sum_{i=1}^n
D_{\mathrm{div}}(p_x \Vert q_{\hat{x}_i}) \in [0, \infty]$ of a deterministic block code. -/
def codeDivergence {n M : ℕ} (p : PMF X) (D_div : PMF X → PMF X → ℝ≥0∞)
    (code : DeterministicCode X n M) : ℝ≥0∞ :=
  (∑ i : Fin n, D_div p (coordMarginal p code i)) / (n : ℝ≥0∞)

theorem codeDivergence_def {n M : ℕ} (p : PMF X) (D_div : PMF X → PMF X → ℝ≥0∞)
    (code : DeterministicCode X n M) :
    codeDivergence p D_div code =
      (∑ i : Fin n, D_div p (coordMarginal p code i)) / (n : ℝ≥0∞) := by rfl

/-- Convexity subgradient condition on $(0, \infty)$: $f(v) + \partial f(v)(u - v) \le f(u)$. -/
def IsGeneratorSubgrad (f df : ℝ → ℝ) : Prop :=
  ∀ u > 0, ∀ v > 0, f v + df v * (u - v) ≤ f u

theorem isGeneratorSubgrad_def (f df : ℝ → ℝ) :
    IsGeneratorSubgrad f df = (∀ u > 0, ∀ v > 0, f v + df v * (u - v) ≤ f u) := by rfl

@[simp]
theorem isGeneratorSubgrad_iff (f df : ℝ → ℝ) :
    IsGeneratorSubgrad f df ↔ ∀ u > 0, ∀ v > 0, f v + df v * (u - v) ≤ f u := by rfl

/-- Perception conjugate gradient term
$g(p_x, v, \hat{x}) = f(p_x(\hat{x}) / v(\hat{x})) - (p_x(\hat{x}) / v(\hat{x}))
\partial f(p_x(\hat{x}) / v(\hat{x}))$ (eq. (6)–(7)). -/
def perceptionGradTerm (f df : ℝ → ℝ) (p v : PMF X) (xh : X) : ℝ :=
  f ((p xh).toReal / (v xh).toReal) -
    ((p xh).toReal / (v xh).toReal) * df ((p xh).toReal / (v xh).toReal)

theorem perceptionGradTerm_def (f df : ℝ → ℝ) (p v : PMF X) (xh : X) :
    perceptionGradTerm f df p v xh =
      f ((p xh).toReal / (v xh).toReal) -
        ((p xh).toReal / (v xh).toReal) * df ((p xh).toReal / (v xh).toReal) := by rfl

/-- Boltzmann factor $A(x, \hat{x}, s) = \exp(-s_1 d(x, \hat{x}) - s_2 g(p_x, v, \hat{x}))$. -/
def boltzmannKernel (f df : ℝ → ℝ) (p v : PMF X) (d : X → X → ℝ) (s₁ s₂ : ℝ) (x xh : X) : ℝ :=
  Real.exp (-s₁ * d x xh - s₂ * perceptionGradTerm f df p v xh)

theorem boltzmannKernel_def (f df : ℝ → ℝ) (p v : PMF X) (d : X → X → ℝ) (s₁ s₂ : ℝ) (x xh : X) :
    boltzmannKernel f df p v d s₁ s₂ x xh =
      Real.exp (-s₁ * d x xh - s₂ * perceptionGradTerm f df p v xh) := by rfl

theorem boltzmannKernel_pos (f df : ℝ → ℝ) (p v : PMF X) (d : X → X → ℝ) (s₁ s₂ : ℝ) (x xh : X) :
    0 < boltzmannKernel f df p v d s₁ s₂ x xh := Real.exp_pos _

theorem boltzmannKernel_ne_zero (f df : ℝ → ℝ) (p v : PMF X) (d : X → X → ℝ) (s₁ s₂ : ℝ)
    (x xh : X) : boltzmannKernel f df p v d s₁ s₂ x xh ≠ 0 :=
  (boltzmannKernel_pos f df p v d s₁ s₂ x xh).ne'

@[simp]
theorem log_boltzmannKernel (f df : ℝ → ℝ) (p v : PMF X) (d : X → X → ℝ) (s₁ s₂ : ℝ) (x xh : X) :
    Real.log (boltzmannKernel f df p v d s₁ s₂ x xh) =
      -s₁ * d x xh - s₂ * perceptionGradTerm f df p v xh := Real.log_exp _

end BasicDefs

section FiniteAlphabetDefs

variable {X : Type*} [Fintype X]

theorem toReal_inducedMarginal_apply {Y : Type*} (p : PMF X) (Q : X → PMF Y) (y : Y) :
    (inducedMarginal p Q y).toReal = ∑ x : X, (p x).toReal * (Q x y).toReal := by
  rw [inducedMarginal_def, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun x _ ↦ ENNReal.mul_ne_top (p.apply_ne_top x) ((Q x).apply_ne_top y)]
  exact Finset.sum_congr rfl fun x _ ↦ ENNReal.toReal_mul

/-- Expected single-letter distortion $\mathbb{E}_{p_x, Q}[d(X, \hat{X})]$. -/
def expectedDistortion {Y : Type*} [Fintype Y] (p : PMF X) (Q : X → PMF Y) (d : X → Y → ℝ) : ℝ :=
  ∑ x : X, ∑ y : Y, (p x).toReal * (Q x y).toReal * d x y

theorem expectedDistortion_def {Y : Type*} [Fintype Y] (p : PMF X) (Q : X → PMF Y)
    (d : X → Y → ℝ) :
    expectedDistortion p Q d = ∑ x : X, ∑ y : Y, (p x).toReal * (Q x y).toReal * d x y := by rfl

/-- Natural-logarithm mutual information $I(p_x, Q_{\hat{x}|x})$ in nats. -/
def mutualInfo {Y : Type*} [Fintype Y] (p : PMF X) (Q : X → PMF Y) : ℝ :=
  ∑ x : X, ∑ y : Y,
    (p x).toReal * (Q x y).toReal * Real.log ((Q x y).toReal / (inducedMarginal p Q y).toReal)

theorem mutualInfo_def {Y : Type*} [Fintype Y] (p : PMF X) (Q : X → PMF Y) :
    mutualInfo p Q =
      ∑ x : X, ∑ y : Y,
        (p x).toReal * (Q x y).toReal *
          Real.log ((Q x y).toReal / (inducedMarginal p Q y).toReal) := by rfl

/-- Joint relative entropy $D_{KL}(p_x Q_{\hat{x}|x} \Vert p_x q_{\hat{x}})$ (in nats). -/
def jointKLDivergence {Y : Type*} [Fintype Y] (p : PMF X) (Q : X → PMF Y) (q : PMF Y) : ℝ :=
  ∑ x : X, ∑ y : Y, (p x).toReal * (Q x y).toReal * Real.log ((Q x y).toReal / (q y).toReal)

theorem jointKLDivergence_def {Y : Type*} [Fintype Y] (p : PMF X) (Q : X → PMF Y) (q : PMF Y) :
    jointKLDivergence p Q q =
      ∑ x : X, ∑ y : Y,
        (p x).toReal * (Q x y).toReal * Real.log ((Q x y).toReal / (q y).toReal) := by rfl

@[simp]
theorem jointKLDivergence_self {Y : Type*} [Fintype Y] (p : PMF X) (Q : X → PMF Y) :
    jointKLDivergence p Q (inducedMarginal p Q) = mutualInfo p Q := by rfl

/-- Feasible channel set $\mathcal{L}_{(D, P)}$. -/
def feasibleSet (p : PMF X) (d : X → X → ℝ) (D_div : PMF X → PMF X → ℝ≥0∞) (D P : ℝ) :
    Set (X → PMF X) :=
  {Q | expectedDistortion p Q d ≤ D ∧ D_div p (inducedMarginal p Q) ≤ ENNReal.ofReal P}

theorem feasibleSet_def (p : PMF X) (d : X → X → ℝ) (D_div : PMF X → PMF X → ℝ≥0∞) (D P : ℝ) :
    feasibleSet p d D_div D P =
      {Q | expectedDistortion p Q d ≤ D ∧ D_div p (inducedMarginal p Q) ≤ ENNReal.ofReal P} := by
  rfl

@[simp]
theorem mem_feasibleSet_iff (p : PMF X) (d : X → X → ℝ) (D_div : PMF X → PMF X → ℝ≥0∞)
    (D P : ℝ) (Q : X → PMF X) :
    Q ∈ feasibleSet p d D_div D P ↔
      expectedDistortion p Q d ≤ D ∧ D_div p (inducedMarginal p Q) ≤ ENNReal.ofReal P := by rfl

/-- Feasible channel set specialized to the Csiszár $f$-divergence perception constraint. -/
def fFeasibleSet (p : PMF X) (d : X → X → ℝ) (f : ℝ → ℝ) (D P : ℝ) : Set (X → PMF X) :=
  feasibleSet p d (pmfCsiszarFDiv f) D P

theorem fFeasibleSet_def (p : PMF X) (d : X → X → ℝ) (f : ℝ → ℝ) (D P : ℝ) :
    fFeasibleSet p d f D P = feasibleSet p d (pmfCsiszarFDiv f) D P := by rfl

@[simp]
theorem mem_fFeasibleSet_iff (p : PMF X) (d : X → X → ℝ) (f : ℝ → ℝ) (D P : ℝ) (Q : X → PMF X) :
    Q ∈ fFeasibleSet p d f D P ↔
      expectedDistortion p Q d ≤ D ∧
        pmfCsiszarFDiv f p (inducedMarginal p Q) ≤ ENNReal.ofReal P := by rfl

/-- Information-theoretic rate-distortion-perception function $R(D, P)$ (Definition 2). -/
def rdpf (p : PMF X) (d : X → X → ℝ) (D_div : PMF X → PMF X → ℝ≥0∞) (D P : ℝ) : ℝ :=
  sInf (mutualInfo p '' feasibleSet p d D_div D P)

theorem rdpf_def (p : PMF X) (d : X → X → ℝ) (D_div : PMF X → PMF X → ℝ≥0∞) (D P : ℝ) :
    rdpf p d D_div D P = sInf (mutualInfo p '' feasibleSet p d D_div D P) := by rfl

/-- Information-theoretic rate-distortion-perception function specialized to $D_f$. -/
def fRdpf (p : PMF X) (d : X → X → ℝ) (f : ℝ → ℝ) (D P : ℝ) : ℝ :=
  rdpf p d (pmfCsiszarFDiv f) D P

theorem fRdpf_def (p : PMF X) (d : X → X → ℝ) (f : ℝ → ℝ) (D P : ℝ) :
    fRdpf p d f D P = rdpf p d (pmfCsiszarFDiv f) D P := by rfl

/-- Expected per-symbol distortion $\Delta$ of a deterministic block code. -/
def codeDistortion {n M : ℕ} (p : PMF X) (d : X → X → ℝ) (code : DeterministicCode X n M) : ℝ :=
  ∑ ω : Fin n → X,
    ((PMF.pi fun _ : Fin n ↦ p) ω).toReal *
      ((∑ i : Fin n, d (ω i) (code.dec (code.enc ω) i)) / (n : ℝ))

theorem codeDistortion_def {n M : ℕ} (p : PMF X) (d : X → X → ℝ) (code : DeterministicCode X n M) :
    codeDistortion p d code =
      ∑ ω : Fin n → X,
        ((PMF.pi fun _ : Fin n ↦ p) ω).toReal *
          ((∑ i : Fin n, d (ω i) (code.dec (code.enc ω) i)) / (n : ℝ)) := by rfl

/-- Operational $(D, P)$-achievability of rate $R$ (in nats per symbol) by deterministic block
lossy source codes (Definition 1). -/
def IsAchievableRate (p : PMF X) (d : X → X → ℝ) (D_div : PMF X → PMF X → ℝ≥0∞)
    (D P R : ℝ) : Prop :=
  ∀ ε > 0, ∃ N ≥ 1, ∀ n ≥ N, ∃ M ≥ 1, ∃ code : DeterministicCode X n M,
    (M : ℝ) ≤ Real.exp ((n : ℝ) * (R + ε)) ∧
      codeDistortion p d code ≤ D + ε ∧
      codeDivergence p D_div code ≤ ENNReal.ofReal (P + ε)

theorem isAchievableRate_def (p : PMF X) (d : X → X → ℝ) (D_div : PMF X → PMF X → ℝ≥0∞)
    (D P R : ℝ) :
    IsAchievableRate p d D_div D P R =
      (∀ ε > 0, ∃ N ≥ 1, ∀ n ≥ N, ∃ M ≥ 1, ∃ code : DeterministicCode X n M,
        (M : ℝ) ≤ Real.exp ((n : ℝ) * (R + ε)) ∧
          codeDistortion p d code ≤ D + ε ∧
          codeDivergence p D_div code ≤ ENNReal.ofReal (P + ε)) := by rfl

/-- Operational rate-distortion-perception function $R_{nr}(D, P)$ (Definition 1, eq. (1)). -/
def operationalRDPF (p : PMF X) (d : X → X → ℝ) (D_div : PMF X → PMF X → ℝ≥0∞) (D P : ℝ) : ℝ :=
  sInf {R | IsAchievableRate p d D_div D P R}

theorem operationalRDPF_def (p : PMF X) (d : X → X → ℝ) (D_div : PMF X → PMF X → ℝ≥0∞)
    (D P : ℝ) :
    operationalRDPF p d D_div D P = sInf {R | IsAchievableRate p d D_div D P R} := by rfl

/-- Real-valued $f$-divergence Bregman residual
$B_f(p_x; q, v) = D_f(p_x \Vert q) - D_f(p_x \Vert v) - \sum_{\hat{x}} (q(\hat{x}) - v(\hat{x}))
g(p_x, v, \hat{x})$. -/
def fBregmanDiv (f df : ℝ → ℝ) (p q v : PMF X) : ℝ :=
  (pmfCsiszarFDiv f p q).toReal - (pmfCsiszarFDiv f p v).toReal -
    ∑ xh : X, ((q xh).toReal - (v xh).toReal) * perceptionGradTerm f df p v xh

theorem fBregmanDiv_def (f df : ℝ → ℝ) (p q v : PMF X) :
    fBregmanDiv f df p q v =
      (pmfCsiszarFDiv f p q).toReal - (pmfCsiszarFDiv f p v).toReal -
        ∑ xh : X, ((q xh).toReal - (v xh).toReal) * perceptionGradTerm f df p v xh := by rfl

@[simp]
theorem fBregmanDiv_self (f df : ℝ → ℝ) (p v : PMF X) :
    fBregmanDiv f df p v v = 0 := by simp [fBregmanDiv]

/-- Partition sum $Z(x) = \sum_{i \in \mathcal{X}} q(i) A(x, i, s)$. -/
def partitionSum (f df : ℝ → ℝ) (p q v : PMF X) (d : X → X → ℝ) (s₁ s₂ : ℝ) (x : X) : ℝ :=
  ∑ i : X, (q i).toReal * boltzmannKernel f df p v d s₁ s₂ x i

theorem partitionSum_def (f df : ℝ → ℝ) (p q v : PMF X) (d : X → X → ℝ) (s₁ s₂ : ℝ) (x : X) :
    partitionSum f df p q v d s₁ s₂ x =
      ∑ i : X, (q i).toReal * boltzmannKernel f df p v d s₁ s₂ x i := by rfl

theorem partitionSum_pos (f df : ℝ → ℝ) (p q v : PMF X) (d : X → X → ℝ) (s₁ s₂ : ℝ) (x : X) :
    0 < partitionSum f df p q v d s₁ s₂ x := by
  obtain ⟨i, hi⟩ := q.support_nonempty
  have hi_pos : 0 < (q i).toReal := ENNReal.toReal_pos hi (q.apply_ne_top i)
  exact lt_of_lt_of_le (mul_pos hi_pos (boltzmannKernel_pos f df p v d s₁ s₂ x i))
    (Finset.single_le_sum (fun j _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (boltzmannKernel_pos f df p v d s₁ s₂ x j).le) (Finset.mem_univ i))

theorem partitionSum_ne_zero (f df : ℝ → ℝ) (p q v : PMF X) (d : X → X → ℝ) (s₁ s₂ : ℝ) (x : X) :
    partitionSum f df p q v d s₁ s₂ x ≠ 0 :=
  (partitionSum_pos f df p q v d s₁ s₂ x).ne'

/-- Parametric tilted transition kernel $Q(\hat{x}|x) = q(\hat{x}) A(x, \hat{x}, s) / Z(x)$
(eq. (5)). -/
def tiltedChannel (f df : ℝ → ℝ) (p q v : PMF X) (d : X → X → ℝ) (s₁ s₂ : ℝ) : X → PMF X :=
  fun x ↦ PMF.ofFintype
    (fun xh ↦ ENNReal.ofReal ((q xh).toReal * boltzmannKernel f df p v d s₁ s₂ x xh /
      partitionSum f df p q v d s₁ s₂ x))
    (by
      have hZ := partitionSum_pos f df p q v d s₁ s₂ x
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ div_nonneg
        (mul_nonneg ENNReal.toReal_nonneg (boltzmannKernel_pos f df p v d s₁ s₂ x i).le) hZ.le),
        ← Finset.sum_div, ← partitionSum_def, div_self hZ.ne', ENNReal.ofReal_one])

@[simp]
theorem toReal_tiltedChannel_apply (f df : ℝ → ℝ) (p q v : PMF X) (d : X → X → ℝ) (s₁ s₂ : ℝ)
    (x xh : X) :
    (tiltedChannel f df p q v d s₁ s₂ x xh).toReal =
      (q xh).toReal * boltzmannKernel f df p v d s₁ s₂ x xh /
        partitionSum f df p q v d s₁ s₂ x := by
  have hZ := partitionSum_pos f df p q v d s₁ s₂ x
  simp only [tiltedChannel, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (div_nonneg
    (mul_nonneg ENNReal.toReal_nonneg (boltzmannKernel_pos f df p v d s₁ s₂ x xh).le) hZ.le)

theorem tiltedChannel_pos (f df : ℝ → ℝ) (p q v : PMF X) (hq : IsStrictlyPositive q)
    (d : X → X → ℝ) (s₁ s₂ : ℝ) (x xh : X) :
    0 < (tiltedChannel f df p q v d s₁ s₂ x xh).toReal := by
  rw [toReal_tiltedChannel_apply]
  exact div_pos (mul_pos (hq.toReal_pos xh) (boltzmannKernel_pos f df p v d s₁ s₂ x xh))
    (partitionSum_pos f df p q v d s₁ s₂ x)

/-- Multiplicative scaling factor $c(\hat{x}) = \sum_x p_x(x) A(x, \hat{x}, s) / Z(x)$. -/
def scalingFactor (f df : ℝ → ℝ) (p q v : PMF X) (d : X → X → ℝ) (s₁ s₂ : ℝ) (xh : X) : ℝ :=
  ∑ x : X, (p x).toReal * boltzmannKernel f df p v d s₁ s₂ x xh /
    partitionSum f df p q v d s₁ s₂ x

theorem scalingFactor_def (f df : ℝ → ℝ) (p q v : PMF X) (d : X → X → ℝ) (s₁ s₂ : ℝ) (xh : X) :
    scalingFactor f df p q v d s₁ s₂ xh =
      ∑ x : X, (p x).toReal * boltzmannKernel f df p v d s₁ s₂ x xh /
        partitionSum f df p q v d s₁ s₂ x := by rfl

theorem scalingFactor_pos (f df : ℝ → ℝ) (p q v : PMF X) (d : X → X → ℝ) (s₁ s₂ : ℝ) (xh : X) :
    0 < scalingFactor f df p q v d s₁ s₂ xh := by
  obtain ⟨x, hx⟩ := p.support_nonempty
  have hx_pos : 0 < (p x).toReal := ENNReal.toReal_pos hx (p.apply_ne_top x)
  exact lt_of_lt_of_le
    (div_pos (mul_pos hx_pos (boltzmannKernel_pos f df p v d s₁ s₂ x xh))
      (partitionSum_pos f df p q v d s₁ s₂ x))
    (Finset.single_le_sum (fun y _ ↦ div_nonneg
      (mul_nonneg ENNReal.toReal_nonneg (boltzmannKernel_pos f df p v d s₁ s₂ y xh).le)
      (partitionSum_pos f df p q v d s₁ s₂ y).le) (Finset.mem_univ x))

theorem toReal_inducedMarginal_tiltedChannel (f df : ℝ → ℝ) (p q v : PMF X) (d : X → X → ℝ)
    (s₁ s₂ : ℝ) (xh : X) :
    (inducedMarginal p (tiltedChannel f df p q v d s₁ s₂) xh).toReal =
      (q xh).toReal * scalingFactor f df p q v d s₁ s₂ xh := by
  rw [toReal_inducedMarginal_apply, scalingFactor_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [toReal_tiltedChannel_apply]; ring

/-- Double-minimization objective (Lemma 1, eq. (3)). -/
def doubleMinObj (f : ℝ → ℝ) (p : PMF X) (d : X → X → ℝ) (s₁ s₂ : ℝ)
    (Q : X → PMF X) (q : PMF X) : ℝ :=
  s₁ * expectedDistortion p Q d + s₂ * (pmfCsiszarFDiv f p (inducedMarginal p Q)).toReal +
    jointKLDivergence p Q q

theorem doubleMinObj_def (f : ℝ → ℝ) (p : PMF X) (d : X → X → ℝ) (s₁ s₂ : ℝ)
    (Q : X → PMF X) (q : PMF X) :
    doubleMinObj f p d s₁ s₂ Q q =
      s₁ * expectedDistortion p Q d + s₂ * (pmfCsiszarFDiv f p (inducedMarginal p Q)).toReal +
        jointKLDivergence p Q q := by rfl

/-- Single-minimization Lagrangian objective. -/
def lagrangianObj (f : ℝ → ℝ) (p : PMF X) (d : X → X → ℝ) (s₁ s₂ : ℝ) (Q : X → PMF X) : ℝ :=
  s₁ * expectedDistortion p Q d + s₂ * (pmfCsiszarFDiv f p (inducedMarginal p Q)).toReal +
    mutualInfo p Q

theorem lagrangianObj_def (f : ℝ → ℝ) (p : PMF X) (d : X → X → ℝ) (s₁ s₂ : ℝ) (Q : X → PMF X) :
    lagrangianObj f p d s₁ s₂ Q =
      s₁ * expectedDistortion p Q d + s₂ * (pmfCsiszarFDiv f p (inducedMarginal p Q)).toReal +
        mutualInfo p Q := by rfl

@[simp]
theorem doubleMinObj_self (f : ℝ → ℝ) (p : PMF X) (d : X → X → ℝ) (s₁ s₂ : ℝ) (Q : X → PMF X) :
    doubleMinObj f p d s₁ s₂ Q (inducedMarginal p Q) = lagrangianObj f p d s₁ s₂ Q := by
  rw [doubleMinObj_def, lagrangianObj_def, jointKLDivergence_self]

/-- Reduced dual objective over $q_{\hat{x}}$ (Corollary 1, eq. (9)). -/
def dualReducedObj (f df : ℝ → ℝ) (p q v : PMF X) (d : X → X → ℝ) (s₁ s₂ : ℝ) : ℝ :=
  s₂ * (∑ xh : X, (p xh).toReal * df ((p xh).toReal / (v xh).toReal)) -
    ∑ x : X, (p x).toReal * Real.log (partitionSum f df p q v d s₁ s₂ x)

theorem dualReducedObj_def (f df : ℝ → ℝ) (p q v : PMF X) (d : X → X → ℝ) (s₁ s₂ : ℝ) :
    dualReducedObj f df p q v d s₁ s₂ =
      s₂ * (∑ xh : X, (p xh).toReal * df ((p xh).toReal / (v xh).toReal)) -
        ∑ x : X, (p x).toReal * Real.log (partitionSum f df p q v d s₁ s₂ x) := by rfl

end FiniteAlphabetDefs

end Papers.arxiv_2305_04604
end
