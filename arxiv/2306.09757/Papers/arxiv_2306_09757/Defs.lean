module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacopo Piccini, Elias August, Sigurdur
   Hafstein, Stefania Andersen, "Sufficient Stability Conditions for a Class of Switched Systems
   with Multiple Steady States", arXiv:2306.09757 (v1), https://arxiv.org/abs/2306.09757, DOI:
   https://doi.org/10.1109/LCSYS.2023.3288735. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Switched Dynamical Systems, Absorbing Sets, and Sum-of-Squares Polynomials

Core definitions and polynomial-calculus infrastructure for `arXiv:2306.09757v1` (*Sufficient
Stability Conditions for a Class of Switched Systems with Multiple Steady States*):

1. **Continuous-time dynamical systems and limit/invariant sets (Section II-A, Definitions 1–2)**:
   `IsODESolution`, `IsPositiveLimitPoint`, `IsInvariantSet`, and time-translation characterization
   `isInvariantSet_iff_exists_mem`.
2. **Switched systems under arbitrary switching and absorbing sets (Section I, Eq. (1);
   Section II-A, Definition 3)**:
   `IsSwitchingSignal`, `IsSwitchedSolution`, time-shift invariance
   (`IsSwitchingSignal.comp_add_right`, `IsSwitchedSolution.comp_add_right`),
   `IsSwitchedPositivelyInvariant`, `IsAbsorbingSet`, `IsUltimatelyBounded`, and the
   piecewise-differentiable monotonicity lemma `antitone_Icc_of_hasDerivAt_nonpos_except_finset`.
3. **Multivariate Sum-of-Squares (SOS) polynomials and polynomial vector fields (Section II-B,
   Appendix)**:
   Built on Mathlib's canonical `IsSumSq` predicate on `MvPolynomial (Fin n) ℝ`, together with
   `polyEval`, `polyVecEval`, `polyGrad`, `polyDirectionalDeriv`, `normSqPoly`, `lpEvenPoly`,
   `lpEvenNormPow`, and the Fréchet gradient bridge `gradient_polyEval` and
   `inner_gradient_polyEval`.

## Main declarations

- `Papers.arxiv_2306_09757.IsODESolution`
- `Papers.arxiv_2306_09757.IsPositiveLimitPoint`
- `Papers.arxiv_2306_09757.IsInvariantSet`
- `Papers.arxiv_2306_09757.IsSwitchingSignal`
- `Papers.arxiv_2306_09757.IsSwitchedSolution`
- `Papers.arxiv_2306_09757.IsSwitchedPositivelyInvariant`
- `Papers.arxiv_2306_09757.IsAbsorbingSet`
- `Papers.arxiv_2306_09757.IsUltimatelyBounded`
- `Papers.arxiv_2306_09757.antitone_Icc_of_hasDerivAt_nonpos_except_finset`
- `Papers.arxiv_2306_09757.polyEval`
- `Papers.arxiv_2306_09757.polyEval_nonneg_of_isSumSq`
- `Papers.arxiv_2306_09757.polyVecEval`
- `Papers.arxiv_2306_09757.polyGrad`
- `Papers.arxiv_2306_09757.polyDirectionalDeriv`
- `Papers.arxiv_2306_09757.normSqPoly`
- `Papers.arxiv_2306_09757.lpEvenPoly`
- `Papers.arxiv_2306_09757.lpEvenNormPow`
- `Papers.arxiv_2306_09757.gradient_polyEval`
- `Papers.arxiv_2306_09757.inner_gradient_polyEval`

## Source correspondence

- Eq. (1) (`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:50-57`,
  `arXiv:2306.09757v1`): `IsSwitchingSignal`, `IsSwitchedSolution`.
- Definition 1 (`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:85-90`,
  `arXiv:2306.09757v1`): `IsODESolution`, `IsPositiveLimitPoint`.
- Definition 2 (`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:91-98`,
  `arXiv:2306.09757v1`): `IsInvariantSet`, `isInvariantSet_iff_exists_mem`.
- Definition 3
  (`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:99-109`, `arXiv:2306.09757v1`):
  `IsSwitchedPositivelyInvariant`, `IsAbsorbingSet`, `IsUltimatelyBounded`.
- Section II-B and Appendix (`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:157-165`,
  `411-418`, `arXiv:2306.09757v1`): `IsSumSq`, `polyEval_nonneg_of_isSumSq`, `polyEval`,
  `polyVecEval`, `polyGrad`, `polyDirectionalDeriv`, `normSqPoly`, `lpEvenPoly`, `lpEvenNormPow`,
  `gradient_polyEval`, `inner_gradient_polyEval`.
-/

public section

namespace Papers.arxiv_2306_09757

open Filter Topology Set MvPolynomial
open scoped InnerProductSpace

/-! ### Section II-A: Autonomous ODE Solutions, Positive Limit Points, and Invariant Sets -/

/-- A global solution $x : \mathbb{R} \to \mathbb{R}^n$ of the autonomous dynamical system
$\dot{x} = f(x)$, satisfying $\frac{d}{dt} x(t) = f(x(t))$ for all $t \in \mathbb{R}$. -/
def IsODESolution {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t : ℝ, HasDerivAt x (f (x t)) t

lemma isODESolution_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsODESolution f x = ∀ t : ℝ, HasDerivAt x (f (x t)) t := by rfl

@[simp, grind =]
lemma isODESolution_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsODESolution f x ↔ ∀ t : ℝ, HasDerivAt x (f (x t)) t := by rfl

/-- Time-translation invariance of autonomous ODE solutions: if $x(t)$ solves $\dot{x} = f(x)$,
then $t \mapsto x(t + t_0)$ also solves $\dot{x} = f(x)$. -/
theorem IsODESolution.comp_add_right {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsODESolution f x) (t₀ : ℝ) :
    IsODESolution f (fun t ↦ x (t + t₀)) := by
  intro t
  have h1 : HasDerivAt (fun s : ℝ ↦ s + t₀) 1 t := (hasDerivAt_id' t).add_const t₀
  have h2 : HasDerivAt (fun s : ℝ ↦ x (s + t₀)) ((1 : ℝ) • f (x (t + t₀))) t :=
    (hx (t + t₀)).scomp t h1
  rwa [one_smul] at h2

/-- Definition 1 (`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:85-90`):
A point $p \in \mathbb{R}^n$ is a positive limit point of a trajectory
$x : \mathbb{R} \to \mathbb{R}^n$ if there exists a sequence $(t_k)_{k \in \mathbb{N}}$ with
$t_k \to \infty$ as $k \to \infty$ such that $x(t_k) \to p$ as $k \to \infty$. -/
def IsPositiveLimitPoint {n : ℕ}
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (x ∘ t) atTop (𝓝 p)

lemma isPositiveLimitPoint_def {n : ℕ}
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n)) :
    IsPositiveLimitPoint x p =
      ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (x ∘ t) atTop (𝓝 p) := by rfl

@[simp, grind =]
lemma isPositiveLimitPoint_iff {n : ℕ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin n)} :
    IsPositiveLimitPoint x p ↔
      ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (x ∘ t) atTop (𝓝 p) := by rfl

/-- Every constant trajectory $x(t) \equiv p$ has $p$ as its unique positive limit point. -/
theorem isPositiveLimitPoint_const {n : ℕ} (p q : EuclideanSpace ℝ (Fin n)) :
    IsPositiveLimitPoint (fun _ : ℝ ↦ p) q ↔ q = p := by
  constructor
  · rintro ⟨t, _, hxt⟩
    have hconst : (fun _ : ℝ ↦ p) ∘ t = fun _ : ℕ ↦ p := rfl
    rw [hconst] at hxt
    exact tendsto_nhds_unique hxt tendsto_const_nhds
  · rintro rfl
    exact ⟨fun k : ℕ ↦ (k : ℝ), tendsto_natCast_atTop_atTop, tendsto_const_nhds⟩

/-- Definition 2 (`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:91-98`):
A set $M \subseteq \mathbb{R}^n$ is invariant with respect to $\dot{x} = f(x)$ if every global
solution $x(t)$ of $\dot{x} = f(x)$ with $x(0) \in M$ satisfies $x(t) \in M$ for all
$t \in \mathbb{R}$. -/
def IsInvariantSet {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (M : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x : ℝ → EuclideanSpace ℝ (Fin n), IsODESolution f x → x 0 ∈ M → ∀ t : ℝ, x t ∈ M

lemma isInvariantSet_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (M : Set (EuclideanSpace ℝ (Fin n))) :
    IsInvariantSet f M =
      ∀ x : ℝ → EuclideanSpace ℝ (Fin n), IsODESolution f x → x 0 ∈ M → ∀ t : ℝ, x t ∈ M := by rfl

@[simp, grind =]
lemma isInvariantSet_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {M : Set (EuclideanSpace ℝ (Fin n))} :
    IsInvariantSet f M ↔
      ∀ x : ℝ → EuclideanSpace ℝ (Fin n), IsODESolution f x → x 0 ∈ M → ∀ t : ℝ, x t ∈ M := by
  rfl

/-- Equivalence stated in Definition 2
(`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:96-97`): a set $M$ is invariant with
respect to $\dot{x} = f(x)$ if and only if any solution belonging to $M$ at some time instant
$t_0 \in \mathbb{R}$ belongs to $M$ for all time $t \in \mathbb{R}$. -/
theorem isInvariantSet_iff_exists_mem {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {M : Set (EuclideanSpace ℝ (Fin n))} :
    IsInvariantSet f M ↔
      ∀ x : ℝ → EuclideanSpace ℝ (Fin n), IsODESolution f x →
        (∃ t₀ : ℝ, x t₀ ∈ M) → ∀ t : ℝ, x t ∈ M := by
  constructor
  · rintro hinv x hx ⟨t₀, hxt₀⟩ t
    have hshift := hx.comp_add_right t₀
    have h0 : (fun s ↦ x (s + t₀)) 0 ∈ M := by simpa using hxt₀
    have ht := hinv (fun s ↦ x (s + t₀)) hshift h0 (t - t₀)
    simpa [sub_add_cancel] using ht
  · intro h x hx hx0 t
    exact h x hx ⟨0, hx0⟩ t

/-! ### Section I & II-A: Switched Systems and Absorbing Sets (Equation (1) & Definition 3) -/

/-- A switching signal $\sigma : \mathbb{R} \to \mathrm{Fin}\ N$ for equation (1)
(`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:50-56`), having only a finite number
of discontinuity points (switchings) on every finite time interval $[0, T]$. -/
def IsSwitchingSignal {N : ℕ} (σ : ℝ → Fin N) : Prop :=
  ∀ T ≥ 0, ({t ∈ Icc 0 T | ¬ ContinuousWithinAt σ (Ici 0) t}).Finite

lemma isSwitchingSignal_def {N : ℕ} (σ : ℝ → Fin N) :
    IsSwitchingSignal σ =
      ∀ T ≥ 0, ({t ∈ Icc 0 T | ¬ ContinuousWithinAt σ (Ici 0) t}).Finite := by rfl

@[simp, grind =]
lemma isSwitchingSignal_iff {N : ℕ} {σ : ℝ → Fin N} :
    IsSwitchingSignal σ ↔
      ∀ T ≥ 0, ({t ∈ Icc 0 T | ¬ ContinuousWithinAt σ (Ici 0) t}).Finite := by rfl

/-- A constant switching signal $\sigma(t) \equiv i$ has zero discontinuity points and hence is a
valid switching signal. -/
theorem isSwitchingSignal_const {N : ℕ} (i : Fin N) :
    IsSwitchingSignal (fun _ : ℝ ↦ i) := by
  intro T _
  refine Set.Finite.subset Set.finite_empty ?_
  intro t ht
  exact False.elim (ht.2 continuousWithinAt_const)

/-- A solution trajectory $t \mapsto \phi(t)$ on $[0, \infty)$ of the switched dynamical system
$\dot{x} = f_{\sigma(t)}(x)$ (equation (1),
`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:50-57`, `99-101`) starting at
$\phi(0) = x_0$: $\phi$ is continuous on $[0, \infty)$, satisfies $\phi(0) = x_0$, and on every
finite interval $[0, T]$ satisfies $\dot{\phi}(t) = f_{\sigma(t)}(\phi(t))$ at all but finitely
many switching points in $(0, T)$. -/
def IsSwitchedSolution {n N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ → Fin N) (x₀ : EuclideanSpace ℝ (Fin n))
    (φ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  φ 0 = x₀ ∧ ContinuousOn φ (Ici 0) ∧
    ∀ T > 0, ∃ S : Finset ℝ, ∀ t ∈ Ioo 0 T \ (S : Set ℝ), HasDerivAt φ (f (σ t) (φ t)) t

lemma isSwitchedSolution_def {n N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ → Fin N) (x₀ : EuclideanSpace ℝ (Fin n))
    (φ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsSwitchedSolution f σ x₀ φ =
      (φ 0 = x₀ ∧ ContinuousOn φ (Ici 0) ∧
        ∀ T > 0, ∃ S : Finset ℝ,
          ∀ t ∈ Ioo 0 T \ (S : Set ℝ), HasDerivAt φ (f (σ t) (φ t)) t) := by rfl

@[simp, grind =]
lemma isSwitchedSolution_iff {n N : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → Fin N} {x₀ : EuclideanSpace ℝ (Fin n)}
    {φ : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsSwitchedSolution f σ x₀ φ ↔
      φ 0 = x₀ ∧ ContinuousOn φ (Ici 0) ∧
        ∀ T > 0, ∃ S : Finset ℝ,
          ∀ t ∈ Ioo 0 T \ (S : Set ℝ), HasDerivAt φ (f (σ t) (φ t)) t := by rfl

/-- Any global solution of subsystem $i$ ($\dot{x} = f_i(x)$) is a solution of the switched system
under the constant switching signal $\sigma(t) \equiv i$. -/
theorem IsODESolution.isSwitchedSolution_const {n N : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (i : Fin N) {φ : ℝ → EuclideanSpace ℝ (Fin n)} (hφ : IsODESolution (f i) φ) :
    IsSwitchedSolution f (fun _ ↦ i) (φ 0) φ := by
  refine ⟨rfl, (continuous_iff_continuousAt.mpr fun t ↦ (hφ t).continuousAt).continuousOn, ?_⟩
  intro T _
  exact ⟨∅, fun t _ ↦ hφ t⟩

/-- Right time-shift of a switching signal: if $\sigma$ has only finitely many discontinuity
points on every $[0, T]$, then $t \mapsto \sigma(t + s)$ ($s \ge 0$) is also a switching signal. -/
theorem IsSwitchingSignal.comp_add_right {N : ℕ} {σ : ℝ → Fin N}
    (hσ : IsSwitchingSignal σ) {s : ℝ} (hs : 0 ≤ s) :
    IsSwitchingSignal (fun t ↦ σ (t + s)) := by
  rw [isSwitchingSignal_iff] at hσ ⊢
  intro T hT
  have hfin : ({u ∈ Icc 0 (T + s) | ¬ ContinuousWithinAt σ (Ici 0) u}).Finite :=
    hσ (T + s) (by linarith)
  refine hfin.preimage (add_left_injective s).injOn |>.subset ?_
  intro t ht
  refine ⟨⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩, ?_⟩
  intro hcont
  have hshift : ContinuousWithinAt (fun u : ℝ ↦ u + s) (Ici 0) t :=
    (continuous_id.add continuous_const).continuousWithinAt
  have hmaps : MapsTo (fun u : ℝ ↦ u + s) (Ici 0) (Ici 0) :=
    fun u hu ↦ by simp only [mem_Ici] at hu ⊢; linarith
  exact ht.2 (ContinuousWithinAt.comp (g := σ) (f := fun u : ℝ ↦ u + s) hcont hshift hmaps)

/-- Right time-shift of a switched solution: if $\phi$ is a switched solution for $\sigma$
starting at $x_0$, then for any $s \ge 0$, $u \mapsto \phi(u + s)$ is a switched solution for
$u \mapsto \sigma(u + s)$ starting at $\phi(s)$. -/
theorem IsSwitchedSolution.comp_add_right {n N : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → Fin N} {x₀ : EuclideanSpace ℝ (Fin n)} {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hφ : IsSwitchedSolution f σ x₀ φ) {s : ℝ} (hs : 0 ≤ s) :
    IsSwitchedSolution f (fun u ↦ σ (u + s)) (φ s) (fun u ↦ φ (u + s)) := by
  classical
  rw [isSwitchedSolution_iff] at hφ ⊢
  rcases hφ with ⟨_, hcont, hderiv⟩
  refine ⟨by simp, ?_, ?_⟩
  · exact hcont.comp (continuous_id.add continuous_const).continuousOn
      (fun u hu ↦ by simp only [mem_Ici] at hu ⊢; linarith)
  · intro T hT
    rcases hderiv (T + s) (by linarith) with ⟨S, hS⟩
    refine ⟨S.image (fun r ↦ r - s), fun u hu ↦ ?_⟩
    have hus_mem : u + s ∈ Ioo 0 (T + s) \ (S : Set ℝ) := by
      refine ⟨⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩, ?_⟩
      intro hSmem
      exact hu.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨u + s, hSmem, by ring⟩))
    have h1 : HasDerivAt (fun v : ℝ ↦ v + s) 1 u := (hasDerivAt_id' u).add_const s
    have h2 := (hS (u + s) hus_mem).scomp u h1
    rwa [one_smul] at h2

/-- Piecewise monotonicity on $[a, b]$: if $g : \mathbb{R} \to \mathbb{R}$ is continuous on
$[a, b]$ and has nonpositive derivative $g'(s) \le 0$ at all points $s \in (a, b)$ outside a
finite set $S$, then $g(b) \le g(a)$. -/
theorem antitone_Icc_of_hasDerivAt_nonpos_except_finset
    {g g' : ℝ → ℝ} {S : Finset ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg_cont : ContinuousOn g (Icc a b))
    (hg_deriv : ∀ s ∈ Ioo a b \ (S : Set ℝ), HasDerivAt g (g' s) s)
    (hg_nonpos : ∀ s ∈ Ioo a b \ (S : Set ℝ), g' s ≤ 0) :
    g b ≤ g a := by
  classical
  have haux : ∀ k : ℕ, ∀ a b : ℝ, a ≤ b →
      (S.filter fun s ↦ a < s ∧ s < b).card = k →
      ContinuousOn g (Icc a b) →
      (∀ s ∈ Ioo a b \ (S : Set ℝ), HasDerivAt g (g' s) s) →
      (∀ s ∈ Ioo a b \ (S : Set ℝ), g' s ≤ 0) →
      g b ≤ g a := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro a b hab hcard hcont hderiv hnonpos
      by_cases hempty : (S.filter fun s ↦ a < s ∧ s < b) = ∅
      · have hno : ∀ s ∈ interior (Icc a b), s ∉ (S : Set ℝ) := by
          intro s hs hsS
          rw [interior_Icc] at hs
          have hmem : s ∈ S.filter (fun s ↦ a < s ∧ s < b) :=
            Finset.mem_filter.mpr ⟨hsS, hs.1, hs.2⟩
          rw [hempty] at hmem
          exact Finset.notMem_empty s hmem
        have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hcont
          (fun s hs ↦ (hderiv s ⟨by rwa [interior_Icc] at hs, hno s hs⟩).hasDerivWithinAt)
          (fun s hs ↦ hnonpos s ⟨by rwa [interior_Icc] at hs, hno s hs⟩)
        exact hanti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
      · rcases Finset.nonempty_iff_ne_empty.mpr hempty with ⟨c, hc⟩
        rcases Finset.mem_filter.mp hc with ⟨hcS, hac, hcb⟩
        have hlt₁ : (S.filter fun s ↦ a < s ∧ s < c).card < k := by
          rw [← hcard]
          refine Finset.card_lt_card ⟨?_, ?_⟩
          · intro s hs
            rcases Finset.mem_filter.mp hs with ⟨hsS, has, hsc⟩
            exact Finset.mem_filter.mpr ⟨hsS, has, lt_trans hsc hcb⟩
          · intro hsub
            have hc' := hsub hc
            exact lt_irrefl c (Finset.mem_filter.mp hc').2.2
        have hlt₂ : (S.filter fun s ↦ c < s ∧ s < b).card < k := by
          rw [← hcard]
          refine Finset.card_lt_card ⟨?_, ?_⟩
          · intro s hs
            rcases Finset.mem_filter.mp hs with ⟨hsS, hcs, hsb⟩
            exact Finset.mem_filter.mpr ⟨hsS, lt_trans hac hcs, hsb⟩
          · intro hsub
            have hc' := hsub hc
            exact lt_irrefl c (Finset.mem_filter.mp hc').2.1
        have hle₁ : g c ≤ g a := ih _ hlt₁ a c (le_of_lt hac) rfl
          (hcont.mono (Icc_subset_Icc_right (le_of_lt hcb)))
          (fun s hs ↦ hderiv s ⟨⟨hs.1.1, lt_trans hs.1.2 hcb⟩, hs.2⟩)
          (fun s hs ↦ hnonpos s ⟨⟨hs.1.1, lt_trans hs.1.2 hcb⟩, hs.2⟩)
        have hle₂ : g b ≤ g c := ih _ hlt₂ c b (le_of_lt hcb) rfl
          (hcont.mono (Icc_subset_Icc_left (le_of_lt hac)))
          (fun s hs ↦ hderiv s ⟨⟨lt_trans hac hs.1.1, hs.1.2⟩, hs.2⟩)
          (fun s hs ↦ hnonpos s ⟨⟨lt_trans hac hs.1.1, hs.1.2⟩, hs.2⟩)
        exact le_trans hle₂ hle₁
  exact haux _ a b hab rfl hg_cont hg_deriv hg_nonpos

/-- Definition 3, part 1 (`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:99-104`):
A set $M \subseteq \mathbb{R}^n$ is positively invariant for the switched system (1) if for every
switching signal $\sigma$, every solution $\phi_\sigma(\cdot, x_0)$ starting at $x_0 \in M$
satisfies $\phi_\sigma(t, x_0) \in M$ for all $t \ge 0$. -/
def IsSwitchedPositivelyInvariant {n N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (M : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ (σ : ℝ → Fin N), IsSwitchingSignal σ →
    ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (φ : ℝ → EuclideanSpace ℝ (Fin n)),
      IsSwitchedSolution f σ x₀ φ → x₀ ∈ M → ∀ t ≥ 0, φ t ∈ M

lemma isSwitchedPositivelyInvariant_def {n N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (M : Set (EuclideanSpace ℝ (Fin n))) :
    IsSwitchedPositivelyInvariant f M =
      ∀ (σ : ℝ → Fin N), IsSwitchingSignal σ →
        ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (φ : ℝ → EuclideanSpace ℝ (Fin n)),
          IsSwitchedSolution f σ x₀ φ → x₀ ∈ M → ∀ t ≥ 0, φ t ∈ M := by rfl

@[simp, grind =]
lemma isSwitchedPositivelyInvariant_iff {n N : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {M : Set (EuclideanSpace ℝ (Fin n))} :
    IsSwitchedPositivelyInvariant f M ↔
      ∀ (σ : ℝ → Fin N), IsSwitchingSignal σ →
        ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (φ : ℝ → EuclideanSpace ℝ (Fin n)),
          IsSwitchedSolution f σ x₀ φ → x₀ ∈ M → ∀ t ≥ 0, φ t ∈ M := by rfl

/-- Definition 3, part 2 (`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:105-109`):
A positively invariant set $M \subseteq \mathbb{R}^n$ for the switched system (1) is an
*absorbing set* if additionally, for every compact set $C \subseteq \mathbb{R}^n$, there exists a
time $t_C^* \ge 0$ such that for every switching signal $\sigma$ and every solution
$\phi_\sigma(\cdot, x_0)$ starting at $x_0 \in C$, $\phi_\sigma(t, x_0) \in M$ for all
$t \ge t_C^*$. -/
def IsAbsorbingSet {n N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (M : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsSwitchedPositivelyInvariant f M ∧
    ∀ C : Set (EuclideanSpace ℝ (Fin n)), IsCompact C →
      ∃ t_C : ℝ, 0 ≤ t_C ∧
        ∀ (σ : ℝ → Fin N), IsSwitchingSignal σ →
          ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (φ : ℝ → EuclideanSpace ℝ (Fin n)),
            IsSwitchedSolution f σ x₀ φ → x₀ ∈ C → ∀ t ≥ t_C, φ t ∈ M

lemma isAbsorbingSet_def {n N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (M : Set (EuclideanSpace ℝ (Fin n))) :
    IsAbsorbingSet f M =
      (IsSwitchedPositivelyInvariant f M ∧
        ∀ C : Set (EuclideanSpace ℝ (Fin n)), IsCompact C →
          ∃ t_C : ℝ, 0 ≤ t_C ∧
            ∀ (σ : ℝ → Fin N), IsSwitchingSignal σ →
              ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (φ : ℝ → EuclideanSpace ℝ (Fin n)),
                IsSwitchedSolution f σ x₀ φ → x₀ ∈ C → ∀ t ≥ t_C, φ t ∈ M) := by rfl

@[simp, grind =]
lemma isAbsorbingSet_iff {n N : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {M : Set (EuclideanSpace ℝ (Fin n))} :
    IsAbsorbingSet f M ↔
      IsSwitchedPositivelyInvariant f M ∧
        ∀ C : Set (EuclideanSpace ℝ (Fin n)), IsCompact C →
          ∃ t_C : ℝ, 0 ≤ t_C ∧
            ∀ (σ : ℝ → Fin N), IsSwitchingSignal σ →
              ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (φ : ℝ → EuclideanSpace ℝ (Fin n)),
                IsSwitchedSolution f σ x₀ φ → x₀ ∈ C → ∀ t ≥ t_C, φ t ∈ M := by rfl

/-- Ultimate boundedness of a switched system
(`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:147`): a switched dynamical system is
ultimately bounded if it possesses a compact absorbing set $\mathcal{B} \subseteq \mathbb{R}^n$. -/
def IsUltimatelyBounded {n N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ B : Set (EuclideanSpace ℝ (Fin n)), IsCompact B ∧ IsAbsorbingSet f B

lemma isUltimatelyBounded_def {n N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsUltimatelyBounded f =
      ∃ B : Set (EuclideanSpace ℝ (Fin n)), IsCompact B ∧ IsAbsorbingSet f B := by rfl

@[simp, grind =]
lemma isUltimatelyBounded_iff {n N : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsUltimatelyBounded f ↔
      ∃ B : Set (EuclideanSpace ℝ (Fin n)), IsCompact B ∧ IsAbsorbingSet f B := by rfl

/-! ### Section II-B & Appendix: Multivariate SOS Polynomials and Polynomial Vector Fields -/

/-- Evaluation of a multivariate polynomial $p \in \mathbb{R}[x_1, \ldots, x_n]$ at a vector
$x \in \mathbb{R}^n$. -/
noncomputable def polyEval {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  MvPolynomial.eval (fun j ↦ x j) p

lemma polyEval_def {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    polyEval p x = MvPolynomial.eval (fun j ↦ x j) p := by rfl

@[simp, grind =]
lemma polyEval_C {n : ℕ} (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    polyEval (C a) x = a := by
  simp [polyEval_def]

@[simp, grind =]
lemma polyEval_X {n : ℕ} (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    polyEval (X j) x = x j := by
  simp [polyEval_def]

@[simp, grind =]
lemma polyEval_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    polyEval (0 : MvPolynomial (Fin n) ℝ) x = 0 := by
  simp [polyEval_def]

@[simp, grind =]
lemma polyEval_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    polyEval (1 : MvPolynomial (Fin n) ℝ) x = 1 := by
  simp [polyEval_def]

@[simp, grind =]
lemma polyEval_add {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    polyEval (p + q) x = polyEval p x + polyEval q x := by
  simp [polyEval_def]

@[simp, grind =]
lemma polyEval_sub {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    polyEval (p - q) x = polyEval p x - polyEval q x := by
  simp [polyEval_def]

@[simp, grind =]
lemma polyEval_neg {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    polyEval (-p) x = -polyEval p x := by
  simp [polyEval_def]

@[simp, grind =]
lemma polyEval_mul {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    polyEval (p * q) x = polyEval p x * polyEval q x := by
  simp [polyEval_def]

@[simp, grind =]
lemma polyEval_pow {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    polyEval (p ^ k) x = (polyEval p x) ^ k := by
  simp [polyEval_def]

@[simp, grind =]
lemma polyEval_sum {n : ℕ} {ι : Type*} (s : Finset ι) (g : ι → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    polyEval (∑ i ∈ s, g i) x = ∑ i ∈ s, polyEval (g i) x := by
  simp [polyEval_def]

/-- Sufficient condition for nonnegativity (Appendix,
`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:414-418`): every SOS polynomial
$F(x) = \sum_i f_i^2(x)$ (`IsSumSq F`) evaluates to a nonnegative real number at every
$x \in \mathbb{R}^n$. -/
theorem polyEval_nonneg_of_isSumSq {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : IsSumSq F)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ polyEval F x := by
  induction hF with
  | zero => simp
  | sq_add g _ ih =>
    simp only [polyEval_add, polyEval_mul]
    exact add_nonneg (mul_self_nonneg _) ih

/-- A nonnegative constant polynomial $C(a)$ with $a \ge 0$ is SOS (`IsSumSq`). -/
theorem isSumSq_C_of_nonneg {n : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    IsSumSq (C a : MvPolynomial (Fin n) ℝ) := by
  have h : (C a : MvPolynomial (Fin n) ℝ) = C (Real.sqrt a) * C (Real.sqrt a) := by
    rw [← map_mul, Real.mul_self_sqrt ha]
  rw [h]
  exact IsSumSq.mul_self _

/-- Evaluation of a polynomial vector field $f : \mathrm{Fin}\ n \to \mathbb{R}[x_1, \ldots, x_n]$
as a map $\mathbb{R}^n \to \mathbb{R}^n$. -/
noncomputable def polyVecEval {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦ polyEval (f j) x

lemma polyVecEval_def {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    polyVecEval f x = WithLp.toLp 2 fun j ↦ polyEval (f j) x := by rfl

@[simp, grind =]
lemma polyVecEval_apply {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    polyVecEval f x j = polyEval (f j) x := by rfl

/-- Formal polynomial gradient $\nabla V = (\frac{\partial V}{\partial x_1}, \ldots,
\frac{\partial V}{\partial x_n})$ of a multivariate polynomial
$V \in \mathbb{R}[x_1, \ldots, x_n]$. -/
noncomputable def polyGrad {n : ℕ} (V : MvPolynomial (Fin n) ℝ) :
    Fin n → MvPolynomial (Fin n) ℝ :=
  fun j ↦ MvPolynomial.pderiv j V

lemma polyGrad_def {n : ℕ} (V : MvPolynomial (Fin n) ℝ) :
    polyGrad V = fun j ↦ MvPolynomial.pderiv j V := by rfl

@[simp, grind =]
lemma polyGrad_apply {n : ℕ} (V : MvPolynomial (Fin n) ℝ) (j : Fin n) :
    polyGrad V j = MvPolynomial.pderiv j V := by rfl

/-- Formal polynomial directional derivative $f(x) \cdot \nabla V(x) =
\sum_{j=1}^n f_j(x) \frac{\partial V}{\partial x_j}(x)$ of a polynomial $V$ along a polynomial
vector field $f$. -/
noncomputable def polyDirectionalDeriv {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) ℝ) (V : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ j : Fin n, f j * MvPolynomial.pderiv j V

lemma polyDirectionalDeriv_def {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) ℝ) (V : MvPolynomial (Fin n) ℝ) :
    polyDirectionalDeriv f V = ∑ j : Fin n, f j * MvPolynomial.pderiv j V := by rfl

@[simp, grind =]
lemma polyEval_polyDirectionalDeriv {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) ℝ) (V : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    polyEval (polyDirectionalDeriv f V) x =
      ∑ j : Fin n, polyEval (f j) x * polyEval (MvPolynomial.pderiv j V) x := by
  simp [polyDirectionalDeriv]

/-- The squared Euclidean norm polynomial $\|x\|_2^2 = \sum_{j=1}^n x_j^2$
(`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:163`). -/
noncomputable def normSqPoly (n : ℕ) : MvPolynomial (Fin n) ℝ :=
  ∑ j : Fin n, (X j : MvPolynomial (Fin n) ℝ) ^ 2

lemma normSqPoly_def (n : ℕ) :
    normSqPoly n = ∑ j : Fin n, (X j : MvPolynomial (Fin n) ℝ) ^ 2 := by rfl

@[simp, grind =]
lemma polyEval_normSqPoly {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    polyEval (normSqPoly n) x = ‖x‖ ^ 2 := by
  rw [normSqPoly, polyEval_sum, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- The $2\ell$-norm power polynomial $\|x\|_{2\ell}^{2\ell} = x_1^{2\ell} + \ldots + x_n^{2\ell}$
(`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:160`). -/
noncomputable def lpEvenPoly (n ℓ : ℕ) : MvPolynomial (Fin n) ℝ :=
  ∑ j : Fin n, (X j : MvPolynomial (Fin n) ℝ) ^ (2 * ℓ)

lemma lpEvenPoly_def (n ℓ : ℕ) :
    lpEvenPoly n ℓ = ∑ j : Fin n, (X j : MvPolynomial (Fin n) ℝ) ^ (2 * ℓ) := by rfl

/-- Real evaluation $\|x\|_{2\ell}^{2\ell} = \sum_{j=1}^n x_j^{2\ell}$ on
$\mathbb{R}^n$ (`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:160`). -/
def lpEvenNormPow {n : ℕ} (ℓ : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j : Fin n, (x j) ^ (2 * ℓ)

lemma lpEvenNormPow_def {n : ℕ} (ℓ : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    lpEvenNormPow ℓ x = ∑ j : Fin n, (x j) ^ (2 * ℓ) := by rfl

@[simp, grind =]
lemma polyEval_lpEvenPoly {n : ℕ} (ℓ : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    polyEval (lpEvenPoly n ℓ) x = lpEvenNormPow ℓ x := by
  simp [lpEvenPoly, lpEvenNormPow]

lemma lpEvenNormPow_nonneg {n : ℕ} (ℓ : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ lpEvenNormPow ℓ x := by
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg (x j)) ℓ

/-! ### Fréchet Derivative and Gradient Bridge for Multivariate Polynomials -/

private lemma inner_toLp_eq_sum {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫_ℝ = ∑ j : Fin n, u j * v j := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

/-- Every multivariate polynomial $p \in \mathbb{R}[x_1, \ldots, x_n]$ has Fréchet gradient
$\nabla (\mathrm{polyEval}\ p)(x) = \mathrm{polyVecEval}(\nabla p)(x)$ at every
$x \in \mathbb{R}^n$. -/
theorem hasGradientAt_polyEval {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (polyEval p) (polyVecEval (polyGrad p) x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h0 : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (polyVecEval (polyGrad (C a : MvPolynomial (Fin n) ℝ)) x) = 0 := by
      ext v
      simp [InnerProductSpace.toDual_apply_apply, inner_toLp_eq_sum]
    have hC : polyEval (C a : MvPolynomial (Fin n) ℝ) = fun _ ↦ a := by ext y; simp
    rw [h0, hC]
    exact hasFDerivAt_const a x
  | add p q hp hq =>
    have hadd : polyVecEval (polyGrad (p + q)) x =
        polyVecEval (polyGrad p) x + polyVecEval (polyGrad q) x := by
      ext j
      simp
    have hadd_fun : polyEval (p + q) = fun y ↦ polyEval p y + polyEval q y := by ext y; simp
    rw [hadd, map_add, hadd_fun]
    exact hp.add hq
  | mul_X p i hp =>
    have hXi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (EuclideanSpace.proj (𝕜 := ℝ) i) y)
        (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    have hmul := hp.mul hXi
    have hfun : polyEval (p * X i) =
        fun y : EuclideanSpace ℝ (Fin n) ↦ polyEval p y * (EuclideanSpace.proj (𝕜 := ℝ) i) y := by
      ext y
      simp
    rw [hfun]
    refine hmul.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply,
      inner_toLp_eq_sum, polyVecEval_apply, polyGrad_apply, Derivation.leibniz,
      MvPolynomial.pderiv_X, smul_eq_mul, polyEval_add, polyEval_mul, polyEval_X, add_mul]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single i]
      · rw [Pi.single_eq_same, polyEval_one, mul_one]
        rfl
      · intro j _ hji
        have hne : j ≠ i := hji
        simp [Pi.single_eq_of_ne' hne]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    · change x i * ∑ j : Fin n, polyEval (MvPolynomial.pderiv j p) x * v j =
        ∑ j : Fin n, x i * polyEval (MvPolynomial.pderiv j p) x * v j
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring

/-- Every polynomial function $\mathrm{polyEval}\ p : \mathbb{R}^n \to \mathbb{R}$ is
differentiable everywhere on $\mathbb{R}^n$. -/
theorem differentiable_polyEval {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Differentiable ℝ (polyEval p) :=
  fun x ↦ (hasGradientAt_polyEval p x).differentiableAt

/-- Every polynomial function $\mathrm{polyEval}\ p : \mathbb{R}^n \to \mathbb{R}$ is continuous on
$\mathbb{R}^n$. -/
theorem continuous_polyEval {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Continuous (polyEval p) :=
  (differentiable_polyEval p).continuous

/-- The analytic Fréchet gradient $\nabla (\mathrm{polyEval}\ V)(x)$ coincides with the evaluated
formal polynomial gradient $\mathrm{polyVecEval}(\nabla V)(x)$. -/
@[simp, grind =]
theorem gradient_polyEval {n : ℕ} (V : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient (polyEval V) x = polyVecEval (polyGrad V) x :=
  (hasGradientAt_polyEval V x).gradient

/-- Every polynomial function $\mathrm{polyEval}\ V : \mathbb{R}^n \to \mathbb{R}$ is smooth of
arbitrary order $k$. -/
theorem contDiff_polyEval {n : ℕ} {k : WithTop ℕ∞} (V : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ k (polyEval V) := by
  induction V using MvPolynomial.induction_on with
  | C a =>
    have hC : polyEval (C a : MvPolynomial (Fin n) ℝ) = fun _ ↦ a := by ext x; simp
    rw [hC]
    exact contDiff_const
  | add p q hp hq =>
    have hadd : polyEval (p + q) = fun x ↦ polyEval p x + polyEval q x := by ext x; simp
    rw [hadd]
    exact hp.add hq
  | mul_X p i hp =>
    have hmul : polyEval (p * X i) =
        fun x ↦ polyEval p x * (EuclideanSpace.proj (𝕜 := ℝ) i) x := by ext x; simp
    rw [hmul]
    exact hp.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

/-- Every polynomial function $\mathrm{polyEval}\ V : \mathbb{R}^n \to \mathbb{R}$ is of class
$C^1$ (`ContDiff ℝ 1`). -/
theorem contDiff_one_polyEval {n : ℕ} (V : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ 1 (polyEval V) :=
  contDiff_polyEval V

/-- Bridge between the analytic inner product $\nabla V(x) \cdot f(x)$ and the formal polynomial
directional derivative $\mathrm{polyDirectionalDeriv}\ f\ V$:
$\langle \nabla(\mathrm{polyEval}\ V)(x), \mathrm{polyVecEval}\ f(x) \rangle_{\mathbb{R}} =
\mathrm{polyEval}(\mathrm{polyDirectionalDeriv}\ f\ V)(x)$. -/
theorem inner_gradient_polyEval {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) ℝ) (V : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪gradient (polyEval V) x, polyVecEval f x⟫_ℝ =
      polyEval (polyDirectionalDeriv f V) x := by
  rw [gradient_polyEval, inner_toLp_eq_sum, polyEval_polyDirectionalDeriv]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

end Papers.arxiv_2306_09757
