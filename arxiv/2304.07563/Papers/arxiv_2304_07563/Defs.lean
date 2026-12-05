module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qifeng Zhang, Jiyuan Zhang, Zhimin Zhang,
   "Error estimates of invariant-preserving difference schemes for the rotation-two-component
   Camassa--Holm system with small energy", arXiv:2304.07563 (v1),
   https://arxiv.org/abs/2304.07563v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2304_07563/README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.WaveDispersion
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions for the Rotation-Two-Component Camassa--Holm Difference Scheme

Core continuous and discrete definitions for `arXiv:2304.07563v1` (*Error estimates of
invariant-preserving difference schemes for the rotation-two-component Camassa--Holm system with
small energy*, by Qifeng Zhang, Jiyuan Zhang, and Zhimin Zhang):

1. Continuous periodic rotation-two-component Camassa--Holm (R2CH) initial-boundary value problem,
   mixed partial smoothness $C^{p,q}(\mathbb{R} \times [0, T])$, continuous energy, momentum, and
   mass invariants over one spatial period $[0, L]$, and exact derivative supremum constants $c_0$
   and $c_{\max}$.
2. Periodic spatial grid spaces, index sets $\mathbb{I}_M$, temporal midpoint/difference operators,
   spatial difference wrappers reusing `NumericalAnalysis.backwardDiff`,
   `NumericalAnalysis.centralFirstDiff`, and `NumericalAnalysis.centralSecondDiff`, discrete $L^2$,
   $H^1$-seminorm, and $L^\infty$ grid norms, and the skew-symmetric bilinear operator $\psi$.
3. The two-level coupled nonlinear invariant-preserving difference scheme, discrete energy $E^n$,
   momentum $H^n$, and mass $I^n$, local truncation residuals $Q_i^{n+1/2}$ and $R_i^{n+1/2}$,
   convergence constants for zero and nonzero rotation parameters, and the two-level linearized
   iteration scheme.

## Main declarations

- `Papers.arxiv_2304_07563.IsMixedContDiff`, `Papers.arxiv_2304_07563.IsExactR2CHSolution`
- `Papers.arxiv_2304_07563.contEnergy`, `Papers.arxiv_2304_07563.contMomentum`,
  `Papers.arxiv_2304_07563.contMass`
- `Papers.arxiv_2304_07563.c0Val`, `Papers.arxiv_2304_07563.cMaxVal`
- `Papers.arxiv_2304_07563.psiOp`, `Papers.arxiv_2304_07563.gridInner`,
  `Papers.arxiv_2304_07563.gradInner`, `Papers.arxiv_2304_07563.gridNorm`,
  `Papers.arxiv_2304_07563.gridSeminorm1`, `Papers.arxiv_2304_07563.gridSupNorm`
- `Papers.arxiv_2304_07563.IsDifferenceSchemeStep`,
  `Papers.arxiv_2304_07563.IsDifferenceSchemeSolution`
- `Papers.arxiv_2304_07563.discreteEnergy`, `Papers.arxiv_2304_07563.discreteMomentum`,
  `Papers.arxiv_2304_07563.discreteMass`
- `Papers.arxiv_2304_07563.truncResidualQ`, `Papers.arxiv_2304_07563.truncResidualR`,
  `Papers.arxiv_2304_07563.HasTruncationBound`
- `Papers.arxiv_2304_07563.c2Val`, `Papers.arxiv_2304_07563.c3Val`,
  `Papers.arxiv_2304_07563.c4Val`, `Papers.arxiv_2304_07563.c5Val`,
  `Papers.arxiv_2304_07563.c6Val`, `Papers.arxiv_2304_07563.c7Val`,
  `Papers.arxiv_2304_07563.c8Val`, `Papers.arxiv_2304_07563.c9Val`,
  `Papers.arxiv_2304_07563.c10Val`
- `Papers.arxiv_2304_07563.c4Repaired`, `Papers.arxiv_2304_07563.c5Repaired`,
  `Papers.arxiv_2304_07563.c6Repaired`, `Papers.arxiv_2304_07563.c7Repaired`,
  `Papers.arxiv_2304_07563.c8Repaired`, `Papers.arxiv_2304_07563.c9Repaired`
- `Papers.arxiv_2304_07563.IsLinearizedIterStep`,
  `Papers.arxiv_2304_07563.IsLinearizedIterSequence`

## Source correspondence

- Source file: `Manuscript.tex` (`arXiv:2304.07563v1`)
- , , , , :
  `IsExactR2CHSolution`
- , , : `contEnergy`, `contMomentum`, `contMass`
- , : `gridStep`, `timeStep`, `gridNode`, `timeNode`,
  `spatialIdx`, `timeAvg`, `timeDiff`, `prodTimeAvg`, `psiOp`, `gridInner`, `gradInner`,
  `gridNorm`, `gridSeminorm1`, `gridSupNorm`
- , : `c0Val`, `cMaxVal`
- , , , , ,
  , , , : `exactGridU`,
  `exactGridRho`, `truncResidualQ`, `truncResidualR`, `HasTruncationBound`
- , , , , :
  `IsDifferenceSchemeStep`, `IsDifferenceSchemeSolution`
- , , : `discreteEnergy`,
  `discreteMomentum`, `discreteMass`
- , , , , :
  `IsLinearizedIterStep`, `IsLinearizedIterSequence`

## Formalization Notes

See `README.md#formalization-notes` for formalization notes on Section 4.2 constant formulas.
-/

public section

namespace Papers.arxiv_2304_07563

open NumericalAnalysis

noncomputable section

/-! ### Continuous PDE, Mixed Smoothness, and Continuous Invariants -/

/-- Iterated $k$-th partial derivative in the spatial variable $x$ of $u : \mathbb{R} \times
\mathbb{R} \to \mathbb{R}$ at $(x, t)$. -/
def partialX (k : ℕ) (u : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  iteratedDeriv k (fun y ↦ u (y, t)) x

lemma partialX_def (k : ℕ) (u : ℝ × ℝ → ℝ) :
    partialX k u = fun x t ↦ iteratedDeriv k (fun y ↦ u (y, t)) x := by rfl

@[simp]
lemma partialX_apply (k : ℕ) (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialX k u x t = iteratedDeriv k (fun y ↦ u (y, t)) x := by rfl

lemma partialX_zero (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialX 0 u x t = u (x, t) := by
  simp [partialX]

/-- Iterated $m$-th partial derivative in the temporal variable $t$ within $[0, T]$ of
$u : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ at $(x, t)$. -/
def partialT (m : ℕ) (T : ℝ) (u : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  iteratedDerivWithin m (fun s ↦ u (x, s)) (Set.Icc 0 T) t

lemma partialT_def (m : ℕ) (T : ℝ) (u : ℝ × ℝ → ℝ) :
    partialT m T u = fun x t ↦ iteratedDerivWithin m (fun s ↦ u (x, s)) (Set.Icc 0 T) t := by
  rfl

@[simp]
lemma partialT_apply (m : ℕ) (T : ℝ) (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialT m T u x t = iteratedDerivWithin m (fun s ↦ u (x, s)) (Set.Icc 0 T) t := by rfl

lemma partialT_zero (T : ℝ) (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialT 0 T u x t = u (x, t) := by
  simp [partialT]

/-- Mixed partial smoothness $u \in C^{p,q}(\mathbb{R} \times [0, T])$: spatial smoothness of order
$p$ for each $t \in [0, T]$, temporal smoothness of order $q$ on $[0, T]$ for each spatial partial
of order $\le p$, spatial smoothness of order $p$ of each temporal partial of order $\le q$ with
commuting mixed partials $\partial_x^j \partial_t^k u = \partial_t^k \partial_x^j u$, and joint
continuity of all mixed partials on $\mathbb{R} \times [0, T]$. -/
def IsMixedContDiff (p q : ℕ) (T : ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T, ContDiff ℝ p (fun x ↦ u (x, t))) ∧
  (∀ j ≤ p, ∀ x : ℝ, ContDiffOn ℝ q (fun t ↦ partialX j u x t) (Set.Icc 0 T)) ∧
  (∀ k ≤ q, ∀ t ∈ Set.Icc 0 T, ContDiff ℝ p (fun x ↦ partialT k T u x t)) ∧
  (∀ j ≤ p, ∀ k ≤ q, ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
    partialX j (fun xt ↦ partialT k T u xt.1 xt.2) x t =
      partialT k T (fun xt ↦ partialX j u xt.1 xt.2) x t) ∧
  (∀ j ≤ p, ∀ k ≤ q,
    ContinuousOn (fun xt : ℝ × ℝ ↦ partialT k T (fun y ↦ partialX j u y.1 y.2) xt.1 xt.2)
      (Set.univ ×ˢ Set.Icc 0 T))

lemma isMixedContDiff_def (p q : ℕ) (T : ℝ) (u : ℝ × ℝ → ℝ) :
    IsMixedContDiff p q T u ↔
      (∀ t ∈ Set.Icc 0 T, ContDiff ℝ p (fun x ↦ u (x, t))) ∧
      (∀ j ≤ p, ∀ x : ℝ, ContDiffOn ℝ q (fun t ↦ partialX j u x t) (Set.Icc 0 T)) ∧
      (∀ k ≤ q, ∀ t ∈ Set.Icc 0 T, ContDiff ℝ p (fun x ↦ partialT k T u x t)) ∧
      (∀ j ≤ p, ∀ k ≤ q, ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
        partialX j (fun xt ↦ partialT k T u xt.1 xt.2) x t =
          partialT k T (fun xt ↦ partialX j u xt.1 xt.2) x t) ∧
      (∀ j ≤ p, ∀ k ≤ q,
        ContinuousOn (fun xt : ℝ × ℝ ↦ partialT k T (fun y ↦ partialX j u y.1 y.2) xt.1 xt.2)
          (Set.univ ×ˢ Set.Icc 0 T)) := by rfl

/-- Classical $L$-periodic solution $(u, \rho)$ of the rotation-two-component Camassa--Holm (R2CH)
initial-boundary value problem on $\mathbb{R} \times [0, T]$ with parameters
$(\kappa, \sigma, \mu, \Omega)$ and initial data $(u^0, \rho^0)$. -/
def IsExactR2CHSolution (L T κ σ μ Ω : ℝ) (u0 ρ0 : ℝ → ℝ) (u ρ : ℝ × ℝ → ℝ) : Prop :=
  (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
    partialT 1 T u x t - partialX 2 (fun xt ↦ partialT 1 T u xt.1 xt.2) x t -
        κ * partialX 1 u x t + 3 * u (x, t) * partialX 1 u x t =
      σ * (2 * partialX 1 u x t * partialX 2 u x t + u (x, t) * partialX 3 u x t) -
        μ * partialX 3 u x t - (1 - 2 * Ω * κ) * ρ (x, t) * partialX 1 ρ x t +
        2 * Ω * ρ (x, t) * partialX 1 (fun xt ↦ ρ xt * u xt) x t) ∧
  (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
    partialT 1 T ρ x t + partialX 1 (fun xt ↦ ρ xt * u xt) x t = 0) ∧
  (∀ x : ℝ, u (x, 0) = u0 x ∧ ρ (x, 0) = ρ0 x) ∧
  (∀ t ∈ Set.Icc 0 T,
    Function.Periodic (fun x ↦ u (x, t)) L ∧ Function.Periodic (fun x ↦ ρ (x, t)) L)

lemma isExactR2CHSolution_def (L T κ σ μ Ω : ℝ) (u0 ρ0 : ℝ → ℝ) (u ρ : ℝ × ℝ → ℝ) :
    IsExactR2CHSolution L T κ σ μ Ω u0 ρ0 u ρ ↔
      (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
        partialT 1 T u x t - partialX 2 (fun xt ↦ partialT 1 T u xt.1 xt.2) x t -
            κ * partialX 1 u x t + 3 * u (x, t) * partialX 1 u x t =
          σ * (2 * partialX 1 u x t * partialX 2 u x t + u (x, t) * partialX 3 u x t) -
            μ * partialX 3 u x t - (1 - 2 * Ω * κ) * ρ (x, t) * partialX 1 ρ x t +
            2 * Ω * ρ (x, t) * partialX 1 (fun xt ↦ ρ xt * u xt) x t) ∧
      (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
        partialT 1 T ρ x t + partialX 1 (fun xt ↦ ρ xt * u xt) x t = 0) ∧
      (∀ x : ℝ, u (x, 0) = u0 x ∧ ρ (x, 0) = ρ0 x) ∧
      (∀ t ∈ Set.Icc 0 T,
        Function.Periodic (fun x ↦ u (x, t)) L ∧ Function.Periodic (fun x ↦ ρ (x, t)) L) := by
  rfl

/-- Continuous energy functional $\frac{1}{2} \int_0^L [u^2 + u_x^2 + (1 - 2\Omega\kappa)(\rho -
1)^2]\,\mathrm{d}x$ over one spatial period $[0, L]$. -/
def contEnergy (L Ω κ : ℝ) (u ρ : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, (u x ^ 2 + deriv u x ^ 2 + (1 - 2 * Ω * κ) * (ρ x - 1) ^ 2)

lemma contEnergy_def (L Ω κ : ℝ) (u ρ : ℝ → ℝ) :
    contEnergy L Ω κ u ρ =
      (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L,
        (u x ^ 2 + deriv u x ^ 2 + (1 - 2 * Ω * κ) * (ρ x - 1) ^ 2) := by rfl

/-- Continuous momentum functional $\int_0^L [u + \Omega(\rho - 1)^2]\,\mathrm{d}x$ over one
spatial period $[0, L]$. -/
def contMomentum (L Ω : ℝ) (u ρ : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, (u x + Ω * (ρ x - 1) ^ 2)

lemma contMomentum_def (L Ω : ℝ) (u ρ : ℝ → ℝ) :
    contMomentum L Ω u ρ = ∫ x in (0 : ℝ)..L, (u x + Ω * (ρ x - 1) ^ 2) := by rfl

/-- Continuous mass functional $\int_0^L (\rho - 1)\,\mathrm{d}x$ over one spatial period
$[0, L]$. -/
def contMass (L : ℝ) (ρ : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, (ρ x - 1)

lemma contMass_def (L : ℝ) (ρ : ℝ → ℝ) :
    contMass L ρ = ∫ x in (0 : ℝ)..L, (ρ x - 1) := by rfl

/-- Compact space-time fundamental rectangle $[0, L] \times [0, T]$. -/
def boxLT (L T : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc 0 L ×ˢ Set.Icc 0 T

lemma boxLT_def (L T : ℝ) : boxLT L T = Set.Icc 0 L ×ˢ Set.Icc 0 T := by rfl

@[simp]
lemma mem_boxLT {L T : ℝ} {xt : ℝ × ℝ} :
    xt ∈ boxLT L T ↔ xt.1 ∈ Set.Icc 0 L ∧ xt.2 ∈ Set.Icc 0 T := by rfl

/-- Supremum of $|f|$ over the space-time rectangle $[0, L] \times [0, T]$. -/
def supOnBox (L T : ℝ) (f : ℝ × ℝ → ℝ) : ℝ :=
  sSup ((fun xt ↦ |f xt|) '' boxLT L T)

lemma supOnBox_def (L T : ℝ) (f : ℝ × ℝ → ℝ) :
    supOnBox L T f = sSup ((fun xt ↦ |f xt|) '' boxLT L T) := by rfl

/-- Derivative bound constant $c_0 = \max_{[0, L] \times [0, T]} \{|u_x|, |u_{xx}|, |u_t|, |\rho|,
|\rho_x|\}$ for the exact solution $(u, \rho)$. -/
def c0Val (L T : ℝ) (u ρ : ℝ × ℝ → ℝ) : ℝ :=
  max (supOnBox L T (fun xt ↦ partialX 1 u xt.1 xt.2))
    (max (supOnBox L T (fun xt ↦ partialX 2 u xt.1 xt.2))
      (max (supOnBox L T (fun xt ↦ partialT 1 T u xt.1 xt.2))
        (max (supOnBox L T ρ) (supOnBox L T (fun xt ↦ partialX 1 ρ xt.1 xt.2)))))

lemma c0Val_def (L T : ℝ) (u ρ : ℝ × ℝ → ℝ) :
    c0Val L T u ρ =
      max (supOnBox L T (fun xt ↦ partialX 1 u xt.1 xt.2))
        (max (supOnBox L T (fun xt ↦ partialX 2 u xt.1 xt.2))
          (max (supOnBox L T (fun xt ↦ partialT 1 T u xt.1 xt.2))
            (max (supOnBox L T ρ) (supOnBox L T (fun xt ↦ partialX 1 ρ xt.1 xt.2))))) := by rfl

/-- Velocity amplitude constant $c_{\max} = \max_{[0, L] \times [0, T]} |u(x, t)|$. -/
def cMaxVal (L T : ℝ) (u : ℝ × ℝ → ℝ) : ℝ :=
  supOnBox L T u

lemma cMaxVal_def (L T : ℝ) (u : ℝ × ℝ → ℝ) :
    cMaxVal L T u = supOnBox L T u := by rfl

/-! ### Spatial and Temporal Grid Notations, Operators, and Norms -/

/-- Spatial mesh size $h = L / M$. -/
def gridStep (L : ℝ) (M : ℕ) : ℝ :=
  L / (M : ℝ)

lemma gridStep_def (L : ℝ) (M : ℕ) : gridStep L M = L / (M : ℝ) := by rfl

/-- Temporal step size $\tau = T / N$. -/
def timeStep (T : ℝ) (N : ℕ) : ℝ :=
  T / (N : ℝ)

lemma timeStep_def (T : ℝ) (N : ℕ) : timeStep T N = T / (N : ℝ) := by rfl

/-- Spatial grid node $x_i = i h$ for $i \in \mathbb{Z}$. -/
def gridNode (h : ℝ) (i : ℤ) : ℝ :=
  (i : ℝ) * h

lemma gridNode_def (h : ℝ) : gridNode h = fun i : ℤ ↦ (i : ℝ) * h := by rfl

@[simp]
lemma gridNode_apply (h : ℝ) (i : ℤ) : gridNode h i = (i : ℝ) * h := by rfl

/-- Temporal grid node $t_n = n \tau$ for $n \in \mathbb{N}$. -/
def timeNode (τ : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * τ

lemma timeNode_def (τ : ℝ) : timeNode τ = fun n : ℕ ↦ (n : ℝ) * τ := by rfl

@[simp]
lemma timeNode_apply (τ : ℝ) (n : ℕ) : timeNode τ n = (n : ℝ) * τ := by rfl

/-- Spatial index set $\mathbb{I}_M = \{1, 2, \dots, M\} \subseteq \mathbb{Z}$. -/
def spatialIdx (M : ℕ) : Finset ℤ :=
  Finset.Icc 1 (M : ℤ)

lemma spatialIdx_def (M : ℕ) : spatialIdx M = Finset.Icc 1 (M : ℤ) := by rfl

@[simp]
lemma mem_spatialIdx {M : ℕ} {i : ℤ} :
    i ∈ spatialIdx M ↔ 1 ≤ i ∧ i ≤ (M : ℤ) := by
  simp [spatialIdx]

/-- Temporal midpoint average $v_i^{n+1/2} = \frac{1}{2}(v_i^n + v_i^{n+1})$. -/
def timeAvg (v : ℕ → ℤ → ℝ) (n : ℕ) (i : ℤ) : ℝ :=
  (1 / 2 : ℝ) * (v n i + v (n + 1) i)

lemma timeAvg_def (v : ℕ → ℤ → ℝ) (n : ℕ) :
    timeAvg v n = fun i ↦ (1 / 2 : ℝ) * (v n i + v (n + 1) i) := by rfl

@[simp]
lemma timeAvg_apply (v : ℕ → ℤ → ℝ) (n : ℕ) (i : ℤ) :
    timeAvg v n i = (1 / 2 : ℝ) * (v n i + v (n + 1) i) := by rfl

/-- Temporal forward difference quotient $\delta_t v_i^{n+1/2} = \frac{1}{\tau}(v_i^{n+1} -
v_i^n)$. -/
def timeDiff (τ : ℝ) (v : ℕ → ℤ → ℝ) (n : ℕ) (i : ℤ) : ℝ :=
  (v (n + 1) i - v n i) / τ

lemma timeDiff_def (τ : ℝ) (v : ℕ → ℤ → ℝ) (n : ℕ) :
    timeDiff τ v n = fun i ↦ (v (n + 1) i - v n i) / τ := by rfl

@[simp]
lemma timeDiff_apply (τ : ℝ) (v : ℕ → ℤ → ℝ) (n : ℕ) (i : ℤ) :
    timeDiff τ v n i = (v (n + 1) i - v n i) / τ := by rfl

/-- Temporal product average $(u v)_i^{n+1/2} = \frac{1}{2}(u_i^n v_i^n + u_i^{n+1} v_i^{n+1})$. -/
def prodTimeAvg (u v : ℕ → ℤ → ℝ) (n : ℕ) (i : ℤ) : ℝ :=
  (u n i * v n i + u (n + 1) i * v (n + 1) i) / 2

lemma prodTimeAvg_def (u v : ℕ → ℤ → ℝ) (n : ℕ) :
    prodTimeAvg u v n = fun i ↦ (u n i * v n i + u (n + 1) i * v (n + 1) i) / 2 := by rfl

@[simp]
lemma prodTimeAvg_apply (u v : ℕ → ℤ → ℝ) (n : ℕ) (i : ℤ) :
    prodTimeAvg u v n i = (u n i * v n i + u (n + 1) i * v (n + 1) i) / 2 := by rfl

/-- Skew-symmetric discrete bilinear operator $\psi(u, v)_i = \frac{1}{3}[u_i \Delta_x v_i +
\Delta_x(u v)_i]$, defined via `NumericalAnalysis.centralFirstDiff`. -/
def psiOp (h : ℝ) (u v : ℤ → ℝ) (i : ℤ) : ℝ :=
  (1 / 3 : ℝ) * (u i * centralFirstDiff h v i + centralFirstDiff h (fun j ↦ u j * v j) i)

lemma psiOp_def (h : ℝ) (u v : ℤ → ℝ) :
    psiOp h u v = fun i ↦
      (1 / 3 : ℝ) * (u i * centralFirstDiff h v i + centralFirstDiff h (fun j ↦ u j * v j) i) := by
  rfl

@[simp]
lemma psiOp_apply (h : ℝ) (u v : ℤ → ℝ) (i : ℤ) :
    psiOp h u v i =
      (1 / 3 : ℝ) * (u i * centralFirstDiff h v i + centralFirstDiff h (fun j ↦ u j * v j) i) := by
  rfl

/-- Discrete $L^2$ inner product $(u, v) = h \sum_{i \in \mathbb{I}_M} u_i v_i$. -/
def gridInner (M : ℕ) (h : ℝ) (u v : ℤ → ℝ) : ℝ :=
  h * ∑ i ∈ spatialIdx M, u i * v i

lemma gridInner_def (M : ℕ) (h : ℝ) (u v : ℤ → ℝ) :
    gridInner M h u v = h * ∑ i ∈ spatialIdx M, u i * v i := by rfl

/-- Discrete gradient inner product $\langle \delta_x u, \delta_x v \rangle = h \sum_{i \in
\mathbb{I}_M} (\delta_x u_{i-1/2})(\delta_x v_{i-1/2})$, using `NumericalAnalysis.backwardDiff`. -/
def gradInner (M : ℕ) (h : ℝ) (u v : ℤ → ℝ) : ℝ :=
  h * ∑ i ∈ spatialIdx M, backwardDiff h u i * backwardDiff h v i

lemma gradInner_def (M : ℕ) (h : ℝ) (u v : ℤ → ℝ) :
    gradInner M h u v = h * ∑ i ∈ spatialIdx M, backwardDiff h u i * backwardDiff h v i := by rfl

/-- Discrete $L^2$ norm $\|v\| = \sqrt{(v, v)}$. -/
def gridNorm (M : ℕ) (h : ℝ) (v : ℤ → ℝ) : ℝ :=
  Real.sqrt (gridInner M h v v)

lemma gridNorm_def (M : ℕ) (h : ℝ) (v : ℤ → ℝ) :
    gridNorm M h v = Real.sqrt (gridInner M h v v) := by rfl

/-- Discrete $H^1$ seminorm $|v|_1 = \sqrt{\langle \delta_x v, \delta_x v \rangle}$. -/
def gridSeminorm1 (M : ℕ) (h : ℝ) (v : ℤ → ℝ) : ℝ :=
  Real.sqrt (gradInner M h v v)

lemma gridSeminorm1_def (M : ℕ) (h : ℝ) (v : ℤ → ℝ) :
    gridSeminorm1 M h v = Real.sqrt (gradInner M h v v) := by rfl

/-- Discrete maximum norm $\|v\|_\infty = \max_{i \in \mathbb{I}_M} |v_i|$ (equal to $0$ when
$M = 0$). -/
def gridSupNorm (M : ℕ) (v : ℤ → ℝ) : ℝ :=
  if hM : (spatialIdx M).Nonempty then (spatialIdx M).sup' hM (fun i ↦ |v i|) else 0

lemma gridSupNorm_def (M : ℕ) (v : ℤ → ℝ) :
    gridSupNorm M v =
      if hM : (spatialIdx M).Nonempty then (spatialIdx M).sup' hM (fun i ↦ |v i|) else 0 := by rfl

/-! ### Difference Scheme, Discrete Invariants, and Truncation Residuals -/

/-- Exact velocity grid evaluation $U_i^n = u(x_i, t_n)$. -/
def exactGridU (h τ : ℝ) (u : ℝ × ℝ → ℝ) (n : ℕ) (i : ℤ) : ℝ :=
  u (gridNode h i, timeNode τ n)

lemma exactGridU_def (h τ : ℝ) (u : ℝ × ℝ → ℝ) :
    exactGridU h τ u = fun n i ↦ u (gridNode h i, timeNode τ n) := by rfl

@[simp]
lemma exactGridU_apply (h τ : ℝ) (u : ℝ × ℝ → ℝ) (n : ℕ) (i : ℤ) :
    exactGridU h τ u n i = u (gridNode h i, timeNode τ n) := by rfl

/-- Exact surface-elevation grid evaluation $\Pi_i^n = \rho(x_i, t_n)$. -/
def exactGridRho (h τ : ℝ) (ρ : ℝ × ℝ → ℝ) (n : ℕ) (i : ℤ) : ℝ :=
  ρ (gridNode h i, timeNode τ n)

lemma exactGridRho_def (h τ : ℝ) (ρ : ℝ × ℝ → ℝ) :
    exactGridRho h τ ρ = fun n i ↦ ρ (gridNode h i, timeNode τ n) := by rfl

@[simp]
lemma exactGridRho_apply (h τ : ℝ) (ρ : ℝ × ℝ → ℝ) (n : ℕ) (i : ℤ) :
    exactGridRho h τ ρ n i = ρ (gridNode h i, timeNode τ n) := by rfl

/-- Spatial nonlinear operator in the discrete momentum equation at midpoint functions $(u_m,
\rho_m)$, namely $-\kappa \Delta_x u_m + 3\psi(u_m, u_m) - 3\sigma\psi(\delta_x^2 u_m, u_m) + \mu
\Delta_x \delta_x^2 u_m + (1 - 2\Omega\kappa)\rho_m \Delta_x \rho_m - 2\Omega \rho_m \Delta_x(\rho_m
u_m)$. -/
def spatialMomOp (h κ σ μ Ω : ℝ) (um ρm : ℤ → ℝ) (i : ℤ) : ℝ :=
  -κ * centralFirstDiff h um i + 3 * psiOp h um um i -
    3 * σ * psiOp h (centralSecondDiff h um) um i +
    μ * centralFirstDiff h (centralSecondDiff h um) i +
    (1 - 2 * Ω * κ) * ρm i * centralFirstDiff h ρm i -
    2 * Ω * ρm i * centralFirstDiff h (fun j ↦ ρm j * um j) i

lemma spatialMomOp_def (h κ σ μ Ω : ℝ) (um ρm : ℤ → ℝ) :
    spatialMomOp h κ σ μ Ω um ρm = fun i ↦
      -κ * centralFirstDiff h um i + 3 * psiOp h um um i -
        3 * σ * psiOp h (centralSecondDiff h um) um i +
        μ * centralFirstDiff h (centralSecondDiff h um) i +
        (1 - 2 * Ω * κ) * ρm i * centralFirstDiff h ρm i -
        2 * Ω * ρm i * centralFirstDiff h (fun j ↦ ρm j * um j) i := by rfl

@[simp]
lemma spatialMomOp_apply (h κ σ μ Ω : ℝ) (um ρm : ℤ → ℝ) (i : ℤ) :
    spatialMomOp h κ σ μ Ω um ρm i =
      -κ * centralFirstDiff h um i + 3 * psiOp h um um i -
        3 * σ * psiOp h (centralSecondDiff h um) um i +
        μ * centralFirstDiff h (centralSecondDiff h um) i +
        (1 - 2 * Ω * κ) * ρm i * centralFirstDiff h ρm i -
        2 * Ω * ρm i * centralFirstDiff h (fun j ↦ ρm j * um j) i := by rfl

/-- Single-step coupled nonlinear difference equations from level $n$ to $n + 1$ across
$i \in \mathbb{I}_M$. -/
def IsDifferenceSchemeStep (M : ℕ) (h τ κ σ μ Ω : ℝ) (u ρ : ℕ → ℤ → ℝ) (n : ℕ) : Prop :=
  (∀ i ∈ spatialIdx M,
    timeDiff τ u n i - centralSecondDiff h (timeDiff τ u n) i +
      spatialMomOp h κ σ μ Ω (timeAvg u n) (timeAvg ρ n) i = 0) ∧
  (∀ i ∈ spatialIdx M,
    timeDiff τ ρ n i + centralFirstDiff h (fun j ↦ timeAvg ρ n j * timeAvg u n j) i = 0)

lemma isDifferenceSchemeStep_def (M : ℕ) (h τ κ σ μ Ω : ℝ) (u ρ : ℕ → ℤ → ℝ) (n : ℕ) :
    IsDifferenceSchemeStep M h τ κ σ μ Ω u ρ n ↔
      (∀ i ∈ spatialIdx M,
        timeDiff τ u n i - centralSecondDiff h (timeDiff τ u n) i +
          spatialMomOp h κ σ μ Ω (timeAvg u n) (timeAvg ρ n) i = 0) ∧
      (∀ i ∈ spatialIdx M,
        timeDiff τ ρ n i +
          centralFirstDiff h (fun j ↦ timeAvg ρ n j * timeAvg u n j) i = 0) := by rfl

/-- Full numerical solution $\{u_i^n, \rho_i^n\}$ of the two-level invariant-preserving difference
scheme on $\mathbb{I}_M \times \mathbb{K}_N$ with initial functions $(u^0, \rho^0)$ and
$M$-periodicity in space. -/
def IsDifferenceSchemeSolution (M N : ℕ) (h τ κ σ μ Ω : ℝ)
    (u0 ρ0 : ℝ → ℝ) (u ρ : ℕ → ℤ → ℝ) : Prop :=
  (∀ n < N, IsDifferenceSchemeStep M h τ κ σ μ Ω u ρ n) ∧
  (∀ i ∈ spatialIdx M, u 0 i = u0 (gridNode h i) ∧ ρ 0 i = ρ0 (gridNode h i)) ∧
  (∀ n ≤ N, Function.Periodic (u n) (M : ℤ) ∧ Function.Periodic (ρ n) (M : ℤ))

lemma isDifferenceSchemeSolution_def (M N : ℕ) (h τ κ σ μ Ω : ℝ)
    (u0 ρ0 : ℝ → ℝ) (u ρ : ℕ → ℤ → ℝ) :
    IsDifferenceSchemeSolution M N h τ κ σ μ Ω u0 ρ0 u ρ ↔
      (∀ n < N, IsDifferenceSchemeStep M h τ κ σ μ Ω u ρ n) ∧
      (∀ i ∈ spatialIdx M, u 0 i = u0 (gridNode h i) ∧ ρ 0 i = ρ0 (gridNode h i)) ∧
      (∀ n ≤ N, Function.Periodic (u n) (M : ℤ) ∧ Function.Periodic (ρ n) (M : ℤ)) := by rfl

/-- Discrete energy $E^n = \frac{1}{2}[\|u^n\|^2 + |u^n|_1^2 + (1 - 2\Omega\kappa)\|\rho^n\|^2]$. -/
def discreteEnergy (M : ℕ) (h Ω κ : ℝ) (u ρ : ℤ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (gridNorm M h u ^ 2 + gridSeminorm1 M h u ^ 2 +
    (1 - 2 * Ω * κ) * gridNorm M h ρ ^ 2)

lemma discreteEnergy_def (M : ℕ) (h Ω κ : ℝ) (u ρ : ℤ → ℝ) :
    discreteEnergy M h Ω κ u ρ =
      (1 / 2 : ℝ) * (gridNorm M h u ^ 2 + gridSeminorm1 M h u ^ 2 +
        (1 - 2 * Ω * κ) * gridNorm M h ρ ^ 2) := by rfl

/-- Discrete momentum $H^n = (u^n, 1) + \Omega \|\rho^n\|^2$. -/
def discreteMomentum (M : ℕ) (h Ω : ℝ) (u ρ : ℤ → ℝ) : ℝ :=
  gridInner M h u (fun _ ↦ 1) + Ω * gridNorm M h ρ ^ 2

lemma discreteMomentum_def (M : ℕ) (h Ω : ℝ) (u ρ : ℤ → ℝ) :
    discreteMomentum M h Ω u ρ = gridInner M h u (fun _ ↦ 1) + Ω * gridNorm M h ρ ^ 2 := by rfl

/-- Discrete mass $I^n = (\rho^n, 1)$. -/
def discreteMass (M : ℕ) (h : ℝ) (ρ : ℤ → ℝ) : ℝ :=
  gridInner M h ρ (fun _ ↦ 1)

lemma discreteMass_def (M : ℕ) (h : ℝ) (ρ : ℤ → ℝ) :
    discreteMass M h ρ = gridInner M h ρ (fun _ ↦ 1) := by rfl

/-- First local truncation error residual $Q_i^{n+1/2}$ of grid functions $(U, \Pi)$. -/
def truncResidualQ (h τ κ σ μ Ω : ℝ) (U PiGrid : ℕ → ℤ → ℝ) (n : ℕ) (i : ℤ) : ℝ :=
  timeDiff τ U n i - centralSecondDiff h (timeDiff τ U n) i +
    spatialMomOp h κ σ μ Ω (timeAvg U n) (timeAvg PiGrid n) i

lemma truncResidualQ_def (h τ κ σ μ Ω : ℝ) (U PiGrid : ℕ → ℤ → ℝ) (n : ℕ) :
    truncResidualQ h τ κ σ μ Ω U PiGrid n = fun i ↦
      timeDiff τ U n i - centralSecondDiff h (timeDiff τ U n) i +
        spatialMomOp h κ σ μ Ω (timeAvg U n) (timeAvg PiGrid n) i := by rfl

@[simp]
lemma truncResidualQ_apply (h τ κ σ μ Ω : ℝ) (U PiGrid : ℕ → ℤ → ℝ) (n : ℕ) (i : ℤ) :
    truncResidualQ h τ κ σ μ Ω U PiGrid n i =
      timeDiff τ U n i - centralSecondDiff h (timeDiff τ U n) i +
        spatialMomOp h κ σ μ Ω (timeAvg U n) (timeAvg PiGrid n) i := by rfl

/-- Second local truncation error residual $R_i^{n+1/2}$ of grid functions $(U, \Pi)$. -/
def truncResidualR (h τ : ℝ) (U PiGrid : ℕ → ℤ → ℝ) (n : ℕ) (i : ℤ) : ℝ :=
  timeDiff τ PiGrid n i + centralFirstDiff h (fun j ↦ timeAvg PiGrid n j * timeAvg U n j) i

lemma truncResidualR_def (h τ : ℝ) (U PiGrid : ℕ → ℤ → ℝ) (n : ℕ) :
    truncResidualR h τ U PiGrid n = fun i ↦
      timeDiff τ PiGrid n i + centralFirstDiff h (fun j ↦ timeAvg PiGrid n j * timeAvg U n j) i :=
  by rfl

@[simp]
lemma truncResidualR_apply (h τ : ℝ) (U PiGrid : ℕ → ℤ → ℝ) (n : ℕ) (i : ℤ) :
    truncResidualR h τ U PiGrid n i =
      timeDiff τ PiGrid n i + centralFirstDiff h (fun j ↦ timeAvg PiGrid n j * timeAvg U n j) i :=
  by rfl

/-- Second-order local truncation error bound $|Q_i^{n+1/2}| \le c_1(\tau^2 + h^2)$ and
$|R_i^{n+1/2}| \le c_1(\tau^2 + h^2)$ on $\mathbb{I}_M \times \mathbb{K}_N^0$. -/
def HasTruncationBound (M N : ℕ) (h τ κ σ μ Ω c1 : ℝ) (U PiGrid : ℕ → ℤ → ℝ) : Prop :=
  ∀ n < N, ∀ i ∈ spatialIdx M,
    |truncResidualQ h τ κ σ μ Ω U PiGrid n i| ≤ c1 * (τ ^ 2 + h ^ 2) ∧
    |truncResidualR h τ U PiGrid n i| ≤ c1 * (τ ^ 2 + h ^ 2)

lemma hasTruncationBound_def (M N : ℕ) (h τ κ σ μ Ω c1 : ℝ) (U PiGrid : ℕ → ℤ → ℝ) :
    HasTruncationBound M N h τ κ σ μ Ω c1 U PiGrid ↔
      ∀ n < N, ∀ i ∈ spatialIdx M,
        |truncResidualQ h τ κ σ μ Ω U PiGrid n i| ≤ c1 * (τ ^ 2 + h ^ 2) ∧
        |truncResidualR h τ U PiGrid n i| ≤ c1 * (τ ^ 2 + h ^ 2) := by rfl

/-! ### Convergence Constants ($\Omega = 0$ and $\Omega \ne 0$) and Linearized Iteration -/

/-- Zero-rotation Gronwall rate constant $c_2 = \frac{1}{2}\max\{1 + c_{\max} + 3c_0 + \sigma c_0,
c_{\max} + 4\sigma c_0\}$. -/
def c2Val (σ c0 cMax : ℝ) : ℝ :=
  (1 / 2 : ℝ) * max (1 + cMax + 3 * c0 + σ * c0) (cMax + 4 * σ * c0)

lemma c2Val_def (σ c0 cMax : ℝ) :
    c2Val σ c0 cMax = (1 / 2 : ℝ) * max (1 + cMax + 3 * c0 + σ * c0) (cMax + 4 * σ * c0) := by
  rfl

/-- Zero-rotation error constant $c_3 = c_1 \exp(\frac{3}{2} c_2 T) \sqrt{L / c_2}$. -/
def c3Val (L T c1 c2 : ℝ) : ℝ :=
  c1 * Real.exp ((3 / 2 : ℝ) * c2 * T) * Real.sqrt (L / c2)

lemma c3Val_def (L T c1 c2 : ℝ) :
    c3Val L T c1 c2 = c1 * Real.exp ((3 / 2 : ℝ) * c2 * T) * Real.sqrt (L / c2) := by rfl

/-- Nonzero-rotation constant $c_4 = \frac{1}{2}(3c_0 + \sigma c_0 + 1)$ as printed in Section
4.2. -/
def c4Val (σ c0 : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (3 * c0 + σ * c0 + 1)

lemma c4Val_def (σ c0 : ℝ) : c4Val σ c0 = (1 / 2 : ℝ) * (3 * c0 + σ * c0 + 1) := by rfl

/-- Nonzero-rotation constant $c_5 = \frac{c_0}{2}(4\sigma + 1 - 2\Omega\kappa + c_0)$ as printed in
Section 4.2. -/
def c5Val (σ Ω κ c0 : ℝ) : ℝ :=
  (c0 / 2) * (4 * σ + 1 - 2 * Ω * κ + c0)

lemma c5Val_def (σ Ω κ c0 : ℝ) :
    c5Val σ Ω κ c0 = (c0 / 2) * (4 * σ + 1 - 2 * Ω * κ + c0) := by rfl

/-- Nonzero-rotation constant $c_6 = \frac{1}{2}[(2c_0 + 1)(1 - 2\Omega\kappa) + 2(c_0 +
c_{\max})\Omega]$ as printed in Section 4.2. -/
def c6Val (Ω κ c0 cMax : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((2 * c0 + 1) * (1 - 2 * Ω * κ) + 2 * (c0 + cMax) * Ω)

lemma c6Val_def (Ω κ c0 cMax : ℝ) :
    c6Val Ω κ c0 cMax =
      (1 / 2 : ℝ) * ((2 * c0 + 1) * (1 - 2 * Ω * κ) + 2 * (c0 + cMax) * Ω) := by rfl

/-- Nonzero-rotation constant $c_7 = \frac{1}{2}(2 - \Omega\kappa + 2\Omega c_0)$ as printed in
Section 4.2. -/
def c7Val (Ω κ c0 : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (2 - Ω * κ + 2 * Ω * c0)

lemma c7Val_def (Ω κ c0 : ℝ) :
    c7Val Ω κ c0 = (1 / 2 : ℝ) * (2 - Ω * κ + 2 * Ω * c0) := by rfl

/-- Nonzero-rotation constant $c_8 = \frac{1}{2}\max\{c_4, c_5, \frac{c_6 + 3c_0\Omega}{1 -
2\Omega(\kappa + c_0)}\}$ as printed in Section 4.2. -/
def c8Val (Ω κ c0 c4 c5 c6 : ℝ) : ℝ :=
  (1 / 2 : ℝ) * max c4 (max c5 ((c6 + 3 * c0 * Ω) / (1 - 2 * Ω * (κ + c0))))

lemma c8Val_def (Ω κ c0 c4 c5 c6 : ℝ) :
    c8Val Ω κ c0 c4 c5 c6 =
      (1 / 2 : ℝ) * max c4 (max c5 ((c6 + 3 * c0 * Ω) / (1 - 2 * Ω * (κ + c0)))) := by rfl

/-- Nonzero-rotation constant $c_9 = c_1 \exp(3 c_8 T) \sqrt{\frac{L}{2} \cdot \frac{c_7}{c_8}}$ as
printed in Section 4.2. -/
def c9Val (L T c1 c7 c8 : ℝ) : ℝ :=
  c1 * Real.exp (3 * c8 * T) * Real.sqrt ((L / 2) * (c7 / c8))

lemma c9Val_def (L T c1 c7 c8 : ℝ) :
    c9Val L T c1 c7 c8 = c1 * Real.exp (3 * c8 * T) * Real.sqrt ((L / 2) * (c7 / c8)) := by rfl

/-- Small-energy threshold constant $c_{10} = \sqrt{\frac{1 + \sqrt{1 + 4L^2}}{L} \cdot E(0)}$. -/
def c10Val (L Ω κ : ℝ) (u0 ρ0 : ℝ → ℝ) : ℝ :=
  Real.sqrt (((1 + Real.sqrt (1 + 4 * L ^ 2)) / L) * contEnergy L Ω κ u0 ρ0)

lemma c10Val_def (L Ω κ : ℝ) (u0 ρ0 : ℝ → ℝ) :
    c10Val L Ω κ u0 ρ0 =
      Real.sqrt (((1 + Real.sqrt (1 + 4 * L ^ 2)) / L) * contEnergy L Ω κ u0 ρ0) := by rfl

/-- Repaired velocity-$L^2$ energy-estimate constant for Section 4.2, accounting for the full
product-rule bound on $P_9$ and Young's inequality on $P_5$. -/
def c4Repaired (σ Ω κ c0 cMax : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (3 * c0 + σ * c0 + (1 - 2 * Ω * κ) * c0 + 1) + Ω * c0 * (c0 + cMax)

lemma c4Repaired_def (σ Ω κ c0 cMax : ℝ) :
    c4Repaired σ Ω κ c0 cMax =
      (1 / 2 : ℝ) * (3 * c0 + σ * c0 + (1 - 2 * Ω * κ) * c0 + 1) + Ω * c0 * (c0 + cMax) := by rfl

/-- Repaired velocity-$H^1$ seminorm energy-estimate constant $2 \sigma c_0$ for Section 4.2 (using
summation by parts on $P_2 = (e^{n+1/2} U^{n+1/2}, \Delta_x e^{n+1/2})$). -/
def c5Repaired (σ c0 : ℝ) : ℝ :=
  2 * σ * c0

lemma c5Repaired_def (σ c0 : ℝ) : c5Repaired σ c0 = 2 * σ * c0 := by rfl

/-- Repaired elevation-$L^2$ energy-estimate constant for Section 4.2. -/
def c6Repaired (Ω κ c0 cMax : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (2 * c0 + 1) * (1 - 2 * Ω * κ) + Ω * (c0 * (c0 + cMax) + cMax)

lemma c6Repaired_def (Ω κ c0 cMax : ℝ) :
    c6Repaired Ω κ c0 cMax =
      (1 / 2 : ℝ) * (2 * c0 + 1) * (1 - 2 * Ω * κ) + Ω * (c0 * (c0 + cMax) + cMax) := by rfl

/-- Repaired truncation-residual weight $\frac{1}{2}\max\{1, 1 - 2\Omega\kappa + 2\Omega c_{\max}\}$
for Section 4.2. -/
def c7Repaired (Ω κ cMax : ℝ) : ℝ :=
  (1 / 2 : ℝ) * max 1 (1 - 2 * Ω * κ + 2 * Ω * cMax)

lemma c7Repaired_def (Ω κ cMax : ℝ) :
    c7Repaired Ω κ cMax = (1 / 2 : ℝ) * max 1 (1 - 2 * Ω * κ + 2 * Ω * cMax) := by rfl

/-- Repaired Gronwall rate constant for Section 4.2 with coercivity denominator $1 - 2\Omega(\kappa
+ c_{10}) > 0$. -/
def c8Repaired (Ω κ c0 c10 c4R c5R c6R : ℝ) : ℝ :=
  (1 / 2 : ℝ) * max c4R (max c5R ((c6R + 3 * c0 * Ω) / (1 - 2 * Ω * (κ + c10))))

lemma c8Repaired_def (Ω κ c0 c10 c4R c5R c6R : ℝ) :
    c8Repaired Ω κ c0 c10 c4R c5R c6R =
      (1 / 2 : ℝ) * max c4R (max c5R ((c6R + 3 * c0 * Ω) / (1 - 2 * Ω * (κ + c10)))) := by rfl

/-- Repaired error-bound constant $c_1 \exp(3 c_8 T) \sqrt{L \cdot c_7 / c_8}$ matching the discrete
Gronwall derivation in Section 4.2. -/
def c9Repaired (L T c1 c7R c8R : ℝ) : ℝ :=
  c1 * Real.exp (3 * c8R * T) * Real.sqrt (L * (c7R / c8R))

lemma c9Repaired_def (L T c1 c7R c8R : ℝ) :
    c9Repaired L T c1 c7R c8R = c1 * Real.exp (3 * c8R * T) * Real.sqrt (L * (c7R / c8R)) := by rfl

/-- Modified discrete energy functional $G^n = \|e^n\|^2 + |e^n|_1^2 + (1 - 2\Omega\kappa)\|f^n\|^2
- 2\Omega(f^n, f^n U^n)$ for the nonzero-rotation error analysis. -/
def modifiedErrorEnergy (M : ℕ) (h Ω κ : ℝ) (e f U : ℤ → ℝ) : ℝ :=
  gridNorm M h e ^ 2 + gridSeminorm1 M h e ^ 2 + (1 - 2 * Ω * κ) * gridNorm M h f ^ 2 -
    2 * Ω * gridInner M h f (fun i ↦ f i * U i)

lemma modifiedErrorEnergy_def (M : ℕ) (h Ω κ : ℝ) (e f U : ℤ → ℝ) :
    modifiedErrorEnergy M h Ω κ e f U =
      gridNorm M h e ^ 2 + gridSeminorm1 M h e ^ 2 + (1 - 2 * Ω * κ) * gridNorm M h f ^ 2 -
        2 * Ω * gridInner M h f (fun i ↦ f i * U i) := by rfl

/-- Single linearized iteration step from $(u^{(l)}, \rho^{(l)})$ to $(u^{(l+1)}, \rho^{(l+1)})$
given known level-$n$ state $(u^n, \rho^n)$ (Section 5, equation (5.1)). -/
def IsLinearizedIterStep (M : ℕ) (h τ κ σ μ Ω : ℝ)
    (un ρn ul ρl ul1 ρl1 : ℤ → ℝ) : Prop :=
  (∀ i ∈ spatialIdx M,
    (2 / τ) * (ul1 i - un i) - (2 / τ) * (centralSecondDiff h ul1 i - centralSecondDiff h un i) -
      κ * centralFirstDiff h ul1 i + 3 * psiOp h ul ul1 i -
      3 * σ * psiOp h (centralSecondDiff h ul) ul1 i +
      μ * centralFirstDiff h (centralSecondDiff h ul1) i +
      (1 - 2 * Ω * κ) * ρl i * centralFirstDiff h ρl1 i -
      2 * Ω * ρl i * centralFirstDiff h (fun j ↦ ρl j * ul1 j) i = 0) ∧
  (∀ i ∈ spatialIdx M,
    (2 / τ) * (ρl1 i - ρn i) + centralFirstDiff h (fun j ↦ ρl j * ul1 j) i = 0)

lemma isLinearizedIterStep_def (M : ℕ) (h τ κ σ μ Ω : ℝ)
    (un ρn ul ρl ul1 ρl1 : ℤ → ℝ) :
    IsLinearizedIterStep M h τ κ σ μ Ω un ρn ul ρl ul1 ρl1 ↔
      (∀ i ∈ spatialIdx M,
        (2 / τ) * (ul1 i - un i) -
          (2 / τ) * (centralSecondDiff h ul1 i - centralSecondDiff h un i) -
          κ * centralFirstDiff h ul1 i + 3 * psiOp h ul ul1 i -
          3 * σ * psiOp h (centralSecondDiff h ul) ul1 i +
          μ * centralFirstDiff h (centralSecondDiff h ul1) i +
          (1 - 2 * Ω * κ) * ρl i * centralFirstDiff h ρl1 i -
          2 * Ω * ρl i * centralFirstDiff h (fun j ↦ ρl j * ul1 j) i = 0) ∧
      (∀ i ∈ spatialIdx M,
        (2 / τ) * (ρl1 i - ρn i) + centralFirstDiff h (fun j ↦ ρl j * ul1 j) i = 0) := by rfl

/-- Full $M$-periodic linearized iteration sequence initialized at $(u^{(0)}, \rho^{(0)}) = (u^n,
\rho^n)$ (Section 5, equations (5.1a)--(5.1d)). -/
def IsLinearizedIterSequence (M : ℕ) (h τ κ σ μ Ω : ℝ)
    (un ρn : ℤ → ℝ) (uIter ρIter : ℕ → ℤ → ℝ) : Prop :=
  (∀ l : ℕ, IsLinearizedIterStep M h τ κ σ μ Ω un ρn (uIter l) (ρIter l)
    (uIter (l + 1)) (ρIter (l + 1))) ∧
  (∀ i ∈ spatialIdx M, uIter 0 i = un i ∧ ρIter 0 i = ρn i) ∧
  (∀ l : ℕ, Function.Periodic (uIter l) (M : ℤ) ∧ Function.Periodic (ρIter l) (M : ℤ))

lemma isLinearizedIterSequence_def (M : ℕ) (h τ κ σ μ Ω : ℝ)
    (un ρn : ℤ → ℝ) (uIter ρIter : ℕ → ℤ → ℝ) :
    IsLinearizedIterSequence M h τ κ σ μ Ω un ρn uIter ρIter ↔
      (∀ l : ℕ, IsLinearizedIterStep M h τ κ σ μ Ω un ρn (uIter l) (ρIter l)
        (uIter (l + 1)) (ρIter (l + 1))) ∧
      (∀ i ∈ spatialIdx M, uIter 0 i = un i ∧ ρIter 0 i = ρn i) ∧
      (∀ l : ℕ, Function.Periodic (uIter l) (M : ℤ) ∧ Function.Periodic (ρIter l) (M : ℤ)) := by
  rfl

end

end Papers.arxiv_2304_07563
