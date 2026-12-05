module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas L. Athey, Daniel J. Tward, Ulrich
   Mueller, Laurent Younes, Joshua T. Vogelstein, Michael I. Miller, "Preserving Derivative
   Information while Transforming Neuronal Curves", arXiv:2303.09649 (v1),
   https://arxiv.org/abs/2303.09649. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Diffeomorphism.Group

import TauCeti.RingTheory.Polynomial.HermiteInterpolation
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Action of Diffeomorphisms on Jet Spaces and Discrete Curve Samplings

This module formalizes the section "Action of Diffeomorphisms on Discrete Samplings"
(`1-action.tex`, Statement 1 `\label{eq:action}`) and its proof in
"Supplement: Mathematical Proofs" (`supplement.tex`, Statement 1 `\label{sup-eq:action}`) of
Athey et al., *Preserving Derivative Information while Transforming Neuronal Curves*
(`arXiv:2303.09649v1`).

## Mathematical overview

1. **Three-dimensional Euclidean carrier and regular curves**:
   Neuronal branches are modeled as regular $C^k$ curves $c : [0, L] \to \mathbb{R}^3$
   (`Vec3 := EuclideanSpace ℝ (Fin 3)`) with nonvanishing velocity $|\dot{c}(t)| > 0$
   (`IsRegularCurve`, `IsGlobalRegularCurve`).
2. **Zeroth-order point action**:
   A transformation $\phi : \mathbb{R}^3 \to \mathbb{R}^3$ acts on a discrete sequence of points
   $\{x_i\}_{i=1}^n$ by $\phi \cdot \{x_i\}_{i=1}^n = \{\phi(x_i)\}_{i=1}^n$
   (`zerothOrderPointAction`).
3. **Jet space $J^k$, curve prolongation $\hat{c}$, and polynomial curve realization**:
   The $k$-th order jet fiber $X^{(k)} = (\mathbb{R}^3)^{k+1}$ (`JetFiber k`) stores a position
   and first $k$ derivatives in $\mathbb{R}^3$, and the jet space is
   $J^k = \mathbb{R} \times X^{(k)}$ (`JetSpace k`) or $[0, L] \times X^{(k)}$
   (`BoundedJetSpace L k`). A $C^k$ curve $c$ prolongs to
   $\hat{c}(t) = (c(t), \partial_t c(t), \dots, \partial_t^k c(t))$ (`jetExtension k c t`).
   Conversely, every jet $x^{(k)} \in X^{(k)}$ at time $t_0$ is realized by the smooth degree-$k$
   Taylor polynomial curve $p_{x^{(k)}, t_0}(t) = \sum_{j=0}^k \frac{(t - t_0)^j}{j!} x^j$
   (`jetTaylorCurve`, `jetExtension_jetTaylorCurve_self`).
4. **Induced action on $X^{(k)}$, $J^k$, and $(J^k)^n$ (Statement 1)**:
   The action $\phi \cdot x^{(k)}$ (`jetFiberAction`) and $\phi \cdot (t, x^{(k)})$
   (`jetSpaceAction`, `boundedJetSpaceAction`) is defined by prolonging $\phi \circ p_{x^{(k)}, 0}$
   at $0$. Using the Faà di Bruno Taylor composition formula (`iteratedFDeriv_comp`), we prove
   that $\widehat{\phi \circ c}(t)$ depends only on $\hat{c}(t)$, establishing the universal
   commutation law $\phi \cdot \hat{c}(t) = \widehat{\phi \circ c}(t)$
   (`jetFiberAction_jetExtension_eq`), the explicit second-order formula
   $\phi \cdot (t, x^0, x^1, x^2) =
     (t, \phi(x^0), D\phi(x^0)x^1, D\phi(x^0)x^2 + D^2\phi(x^0)(x^1, x^1))$
   (`jetSpaceAction_two_eq`), and the identity and composition group action laws on discrete
   time-stamped samplings $T \in (J^k)^n$ (`discreteJetAction_id`, `discreteJetAction_comp`,
   and `MulAction` instances for the $C^k$ diffeomorphism group `Diff3 k`).

## Main declarations

- `Papers.arxiv_2303_09649.Vec3`, `Papers.arxiv_2303_09649.Diff3`
- `Papers.arxiv_2303_09649.IsRegularCurve`, `Papers.arxiv_2303_09649.IsGlobalRegularCurve`,
  `Papers.arxiv_2303_09649.IsRegularCurve.comp_diff3`
- `Papers.arxiv_2303_09649.zerothOrderPointAction`
- `Papers.arxiv_2303_09649.JetFiber`, `Papers.arxiv_2303_09649.JetSpace`,
  `Papers.arxiv_2303_09649.BoundedJetSpace`
- `Papers.arxiv_2303_09649.jetExtension`, `Papers.arxiv_2303_09649.jetExtensionWithin`,
  `Papers.arxiv_2303_09649.jetSpaceExtension`,
  `Papers.arxiv_2303_09649.boundedJetSpaceExtension`
- `Papers.arxiv_2303_09649.jetTaylorCurve`,
  `Papers.arxiv_2303_09649.jetExtension_jetTaylorCurve_self`,
  `Papers.arxiv_2303_09649.exists_contDiff_jetExtension_eq`,
  `Papers.arxiv_2303_09649.exists_contDiff_discreteJet_eq`
- `Papers.arxiv_2303_09649.jetFiberAction`, `Papers.arxiv_2303_09649.jetSpaceAction`,
  `Papers.arxiv_2303_09649.boundedJetSpaceAction`,
  `Papers.arxiv_2303_09649.discreteJetAction`,
  `Papers.arxiv_2303_09649.boundedDiscreteJetAction`
- `Papers.arxiv_2303_09649.iteratedDeriv_comp_eq_of_iteratedDeriv_eq`,
  `Papers.arxiv_2303_09649.iteratedDerivWithin_comp_eq_of_iteratedDerivWithin_eq`,
  `Papers.arxiv_2303_09649.jetFiberAction_jetExtension_eq`,
  `Papers.arxiv_2303_09649.jetFiberAction_jetExtensionWithin_eq`,
  `Papers.arxiv_2303_09649.jetSpaceAction_jetSpaceExtension_eq`,
  `Papers.arxiv_2303_09649.boundedJetSpaceAction_boundedJetSpaceExtension_eq`,
  `Papers.arxiv_2303_09649.boundedJetSpaceAction_boundedJetSpaceExtension_eq_of_isRegularCurve`
- `Papers.arxiv_2303_09649.jetFiberAction_zero`,
  `Papers.arxiv_2303_09649.jetFiberAction_one`,
  `Papers.arxiv_2303_09649.jetFiberAction_two`,
  `Papers.arxiv_2303_09649.jetSpaceAction_two_eq`
- `Papers.arxiv_2303_09649.jetFiberAction_id`,
  `Papers.arxiv_2303_09649.jetFiberAction_comp`,
  `Papers.arxiv_2303_09649.discreteJetAction_id`,
  `Papers.arxiv_2303_09649.discreteJetAction_comp`,
  `Papers.arxiv_2303_09649.boundedDiscreteJetAction_id`,
  `Papers.arxiv_2303_09649.boundedDiscreteJetAction_comp`
- `Papers.arxiv_2303_09649.instMulActionDiff3JetFiber`,
  `Papers.arxiv_2303_09649.instMulActionDiff3JetSpace`,
  `Papers.arxiv_2303_09649.instMulActionDiff3BoundedJetSpace`

## Source correspondence

- `1-action.tex`:
  - Regular $C^k$ 3D curves and zeroth-order point action (lines 1--6):
    `Vec3`, `IsRegularCurve`, `IsGlobalRegularCurve`, `IsRegularCurve.comp_diff3`,
    `zerothOrderPointAction`.
  - Jet fiber $X^{(k)}$, jet space $J^k = [0, L] \times X^{(k)}$, and curve extension $\hat{c}$
    (lines 7--9): `JetFiber`, `JetSpace`, `BoundedJetSpace`, `jetExtension`, `jetExtensionWithin`,
    `jetSpaceExtension`, `boundedJetSpaceExtension`.
  - Diffeomorphism action on $J^k$, commutation $\phi \cdot \hat{c}(t) = \widehat{\phi \circ c}(t)$,
    and explicit $k = 2$ action formula (lines 10--14):
    `jetFiberAction`, `jetSpaceAction`, `jetFiberAction_jetExtension_eq`,
    `jetFiberAction_jetExtensionWithin_eq`, `jetSpaceAction_jetSpaceExtension_eq`,
    `boundedJetSpaceAction_boundedJetSpaceExtension_eq_of_isRegularCurve`,
    `jetFiberAction_zero`, `jetFiberAction_one`, `jetFiberAction_two`, `jetSpaceAction_two_eq`.
  - Statement 1 (`\label{eq:action}`, lines 19--36) and `supplement.tex` Statement 1
    (`\label{sup-eq:action}`, lines 6--47):
    `jetTaylorCurve`, `jetExtension_jetTaylorCurve_self`, `exists_contDiff_discreteJet_eq`,
    `discreteJetAction`, `boundedDiscreteJetAction`, `discreteJetAction_id`,
    `discreteJetAction_comp`, `boundedDiscreteJetAction_id`, `boundedDiscreteJetAction_comp`,
    `instMulActionDiff3JetFiber`, `instMulActionDiff3JetSpace`,
    `instMulActionDiff3BoundedJetSpace`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Set Topology
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2303_09649

/-! ### 1. Euclidean 3-Space, Regular 3D Curves, and Zeroth-Order Point Action -/

/-- Three-dimensional Euclidean space $\mathbb{R}^3$ equipped with the Euclidean $L^2$ norm. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Coordinate characterization of `HasDerivAt` for curves $f : \mathbb{R} \to \mathbb{R}^3$. -/
theorem hasDerivAt_vec3_iff {f : ℝ → Vec3} {f' : Vec3} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i : Fin 3, HasDerivAt (fun s ↦ f s i) (f' i) t := by
  constructor
  · intro hf i
    exact (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (f t) i).comp_hasDerivAt t hf
  · intro hf
    have hpi : HasDerivAt (fun s ↦ WithLp.ofLp (f s)) (WithLp.ofLp f') t :=
      hasDerivAt_pi.mpr hf
    exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 (WithLp.ofLp (f t))).comp_hasDerivAt t hpi

/-- The $i$-th coordinate projection $x \mapsto x_i$ on $\mathbb{R}^3$ is $C^n$. -/
theorem contDiff_vec3_coord {n : ℕ∞ω} (i : Fin 3) :
    ContDiff ℝ n (fun x : Vec3 ↦ x i) :=
  contDiff_piLp_apply (p := 2)

/-- Coordinate characterization of `ContDiff` for curves $f : \mathbb{R} \to \mathbb{R}^3$. -/
theorem contDiff_vec3_iff {n : ℕ∞ω} {f : ℝ → Vec3} :
    ContDiff ℝ n f ↔ ∀ i : Fin 3, ContDiff ℝ n (fun s ↦ f s i) := by
  rw [← (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).comp_contDiff_iff,
    contDiff_pi]
  rfl

/-- Coordinate characterization of `ContDiff` for maps $\phi : \mathbb{R}^3 \to \mathbb{R}^3$. -/
theorem contDiff_vec3_map_iff {n : ℕ∞ω} {φ : Vec3 → Vec3} :
    ContDiff ℝ n φ ↔ ∀ i : Fin 3, ContDiff ℝ n (fun x : Vec3 ↦ φ x i) := by
  rw [← (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).comp_contDiff_iff,
    contDiff_pi]
  rfl

/-- The group of $C^k$ self-diffeomorphisms of $\mathbb{R}^3 = \text{Vec3}$. -/
abbrev Diff3 (k : ℕ∞ω) : Type := TauCeti.Diff 𝓘(ℝ, Vec3) Vec3 k

/-- Every $C^k$ self-diffeomorphism of $\mathbb{R}^3$ is a globally $C^k$ map. -/
theorem contDiff_of_diff3 {k : ℕ∞ω} (φ : Diff3 k) : ContDiff ℝ k (φ : Vec3 → Vec3) :=
  contMDiff_iff_contDiff.mp φ.contMDiff_toFun

/-- Every $C^k$ self-diffeomorphism of $\mathbb{R}^3$ is $C^k$ at every point
$x \in \mathbb{R}^3$. -/
theorem contDiffAt_of_diff3 {k : ℕ∞ω} (φ : Diff3 k) (x : Vec3) :
    ContDiffAt ℝ k (φ : Vec3 → Vec3) x :=
  (contDiff_of_diff3 φ).contDiffAt

/-- A curve $c : \mathbb{R} \to \mathbb{R}^3$ is a regular $C^k$ curve on $[0, L]$ if $0 < L$,
$c$ is $C^k$ on $[0, L]$, and its velocity $\dot{c}(t)$ within $[0, L]$ is nonzero for all
$t \in [0, L]$. -/
def IsRegularCurve (k : ℕ) (L : ℝ) (c : ℝ → Vec3) : Prop :=
  0 < L ∧ ContDiffOn ℝ k c (Set.Icc 0 L) ∧
    ∀ t ∈ Set.Icc 0 L, derivWithin c (Set.Icc 0 L) t ≠ 0

/-- Definitional expansion of `IsRegularCurve`. -/
theorem isRegularCurve_def (k : ℕ) (L : ℝ) (c : ℝ → Vec3) :
    IsRegularCurve k L c =
      (0 < L ∧ ContDiffOn ℝ k c (Set.Icc 0 L) ∧
        ∀ t ∈ Set.Icc 0 L, derivWithin c (Set.Icc 0 L) t ≠ 0) :=
  rfl

@[simp, grind =]
theorem isRegularCurve_iff {k : ℕ} {L : ℝ} {c : ℝ → Vec3} :
    IsRegularCurve k L c ↔
      0 < L ∧ ContDiffOn ℝ k c (Set.Icc 0 L) ∧
        ∀ t ∈ Set.Icc 0 L, derivWithin c (Set.Icc 0 L) t ≠ 0 :=
  Iff.rfl

/-- Every regular curve on $[0, L]$ satisfies $|\dot{c}(t)| > 0$ for all $t \in [0, L]$. -/
theorem IsRegularCurve.norm_derivWithin_pos {k : ℕ} {L : ℝ} {c : ℝ → Vec3}
    (hc : IsRegularCurve k L c) {t : ℝ} (ht : t ∈ Set.Icc 0 L) :
    0 < ‖derivWithin c (Set.Icc 0 L) t‖ :=
  norm_pos_iff.mpr (hc.2.2 t ht)

/-- A globally $C^k$ curve $c : \mathbb{R} \to \mathbb{R}^3$ is regular on $[0, L]$ if $0 < L$,
$c$ is globally $C^k$, and $\dot{c}(t) \ne 0$ for all $t \in [0, L]$. -/
def IsGlobalRegularCurve (k : ℕ) (L : ℝ) (c : ℝ → Vec3) : Prop :=
  0 < L ∧ ContDiff ℝ k c ∧ ∀ t ∈ Set.Icc 0 L, deriv c t ≠ 0

/-- Definitional expansion of `IsGlobalRegularCurve`. -/
theorem isGlobalRegularCurve_def (k : ℕ) (L : ℝ) (c : ℝ → Vec3) :
    IsGlobalRegularCurve k L c =
      (0 < L ∧ ContDiff ℝ k c ∧ ∀ t ∈ Set.Icc 0 L, deriv c t ≠ 0) :=
  rfl

@[simp, grind =]
theorem isGlobalRegularCurve_iff {k : ℕ} {L : ℝ} {c : ℝ → Vec3} :
    IsGlobalRegularCurve k L c ↔
      0 < L ∧ ContDiff ℝ k c ∧ ∀ t ∈ Set.Icc 0 L, deriv c t ≠ 0 :=
  Iff.rfl

/-- Every globally regular $C^k$ curve ($1 \le k$) restricts to a regular $C^k$ curve on
$[0, L]$. -/
theorem IsGlobalRegularCurve.isRegularCurve {k : ℕ} {L : ℝ} {c : ℝ → Vec3}
    (hk : 1 ≤ k) (hc : IsGlobalRegularCurve k L c) :
    IsRegularCurve k L c := by
  refine ⟨hc.1, hc.2.1.contDiffOn, fun t ht ↦ ?_⟩
  have hne : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hdiff : DifferentiableAt ℝ c t :=
    hc.2.1.contDiffAt.differentiableAt hne
  rw [hdiff.derivWithin (uniqueDiffOn_Icc hc.1 t ht)]
  exact hc.2.2 t ht

/-- Every $C^k$ self-diffeomorphism $\phi \in \mathrm{Diff}^k(\mathbb{R}^3)$ ($1 \le k$) maps
a regular $C^k$ curve $c : [0, L] \to \mathbb{R}^3$ to a regular $C^k$ curve $\phi \circ c$. -/
theorem IsRegularCurve.comp_diff3 {k : ℕ} {L : ℝ} {c : ℝ → Vec3}
    (hk : 1 ≤ k) (hc : IsRegularCurve k L c) (φ : Diff3 (k : ℕ)) :
    IsRegularCurve k L (φ ∘ c) := by
  have hne : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hφ : ContDiff ℝ k (φ : Vec3 → Vec3) := contDiff_of_diff3 φ
  have hφinv : ContDiff ℝ k (φ.symm : Vec3 → Vec3) := contMDiff_iff_contDiff.mp φ.contMDiff_invFun
  refine ⟨hc.1, hφ.comp_contDiffOn hc.2.1, fun t ht hzero ↦ hc.2.2 t ht ?_⟩
  have huniq : UniqueDiffWithinAt ℝ (Set.Icc 0 L) t := uniqueDiffOn_Icc hc.1 t ht
  have hdc : HasDerivWithinAt c (derivWithin c (Set.Icc 0 L) t) (Set.Icc 0 L) t :=
    (hc.2.1.differentiableOn hne t ht).hasDerivWithinAt
  have hdφ : HasFDerivAt (φ : Vec3 → Vec3) (fderiv ℝ (φ : Vec3 → Vec3) (c t)) (c t) :=
    (hφ.differentiable hne (c t)).hasFDerivAt
  have hcomp : HasDerivWithinAt (φ ∘ c)
      (fderiv ℝ (φ : Vec3 → Vec3) (c t) (derivWithin c (Set.Icc 0 L) t)) (Set.Icc 0 L) t :=
    hdφ.comp_hasDerivWithinAt t hdc
  have hchain : fderiv ℝ (φ : Vec3 → Vec3) (c t) (derivWithin c (Set.Icc 0 L) t) = 0 := by
    rw [← hcomp.derivWithin huniq]
    exact hzero
  have hdφinv : HasFDerivAt (φ.symm : Vec3 → Vec3)
      (fderiv ℝ (φ.symm : Vec3 → Vec3) (φ (c t))) (φ (c t)) :=
    (hφinv.differentiable hne (φ (c t))).hasFDerivAt
  have hid : HasFDerivAt (fun x : Vec3 ↦ φ.symm (φ x))
      ((fderiv ℝ (φ.symm : Vec3 → Vec3) (φ (c t))).comp (fderiv ℝ (φ : Vec3 → Vec3) (c t)))
      (c t) := hdφinv.comp (c t) hdφ
  have hid_eq : (fun x : Vec3 ↦ φ.symm (φ x)) = id := funext φ.left_inv
  rw [hid_eq] at hid
  have hcomp_id :
      (fderiv ℝ (φ.symm : Vec3 → Vec3) (φ (c t))).comp (fderiv ℝ (φ : Vec3 → Vec3) (c t)) =
        ContinuousLinearMap.id ℝ Vec3 :=
    hid.unique (hasFDerivAt_id (c t))
  have hv := congrArg (fun T : Vec3 →L[ℝ] Vec3 ↦ T (derivWithin c (Set.Icc 0 L) t)) hcomp_id
  simpa [hchain] using hv.symm

/-- Zeroth-order action of a map $\phi : \mathbb{R}^3 \to \mathbb{R}^3$ on a discrete point
sequence $\{x_i\}_{i=1}^n$: $\phi \cdot \{x_i\}_{i=1}^n = \{\phi(x_i)\}_{i=1}^n$. -/
def zerothOrderPointAction {n : ℕ} (φ : Vec3 → Vec3) (x : Fin n → Vec3) : Fin n → Vec3 :=
  fun i ↦ φ (x i)

/-- Definitional expansion of `zerothOrderPointAction`. -/
theorem zerothOrderPointAction_def {n : ℕ} (φ : Vec3 → Vec3) (x : Fin n → Vec3) :
    zerothOrderPointAction φ x = fun i ↦ φ (x i) :=
  rfl

@[simp, grind =]
theorem zerothOrderPointAction_apply {n : ℕ} (φ : Vec3 → Vec3) (x : Fin n → Vec3) (i : Fin n) :
    zerothOrderPointAction φ x i = φ (x i) :=
  rfl

@[simp, grind =]
theorem zerothOrderPointAction_id {n : ℕ} (x : Fin n → Vec3) :
    zerothOrderPointAction (id : Vec3 → Vec3) x = x :=
  rfl

/-- Composition law for the zeroth-order point action:
$(\phi_1 \circ \phi_2) \cdot \{x_i\} = \phi_1 \cdot (\phi_2 \cdot \{x_i\})$. -/
theorem zerothOrderPointAction_comp {n : ℕ} (φ₁ φ₂ : Vec3 → Vec3) (x : Fin n → Vec3) :
    zerothOrderPointAction (φ₁ ∘ φ₂) x =
      zerothOrderPointAction φ₁ (zerothOrderPointAction φ₂ x) :=
  rfl

/-! ### 2. Jet Fiber $X^{(k)}$, Jet Space $J^k$, and Curve Extension $\hat{c}$ -/

/-- The $k$-th order jet fiber $X^{(k)} = (\mathbb{R}^3)^{k+1}$, whose elements
$x^{(k)} = (x^0, x^1, \dots, x^k)$ represent a position and first $k$ derivatives of a curve in
$\mathbb{R}^3$. -/
abbrev JetFiber (k : ℕ) : Type := Fin (k + 1) → Vec3

/-- The $k$-th order jet space $J^k = \mathbb{R} \times X^{(k)}$ consisting of a time parameter
$t \in \mathbb{R}$ and a $k$-jet $x^{(k)} \in X^{(k)}$. -/
abbrev JetSpace (k : ℕ) : Type := ℝ × JetFiber k

/-- The bounded-time $k$-th order jet space $J^k_{[0, L]} = [0, L] \times X^{(k)}$ over the
interval $[0, L]$. -/
abbrev BoundedJetSpace (L : ℝ) (k : ℕ) : Type := Set.Icc (0 : ℝ) L × JetFiber k

/-- The $k$-th order jet extension (prolongation) $\hat{c} : \mathbb{R} \to X^{(k)}$ of a curve
$c : \mathbb{R} \to \mathbb{R}^3$, given by
$\hat{c}(t) = (c(t), \partial_t c(t), \dots, \partial_t^k c(t))$. -/
noncomputable def jetExtension (k : ℕ) (c : ℝ → Vec3) (t : ℝ) : JetFiber k :=
  fun j : Fin (k + 1) ↦ iteratedDeriv (j : ℕ) c t

/-- Definitional expansion of `jetExtension`. -/
theorem jetExtension_def (k : ℕ) (c : ℝ → Vec3) (t : ℝ) :
    jetExtension k c t = fun j : Fin (k + 1) ↦ iteratedDeriv (j : ℕ) c t :=
  rfl

@[simp, grind =]
theorem jetExtension_apply (k : ℕ) (c : ℝ → Vec3) (t : ℝ) (j : Fin (k + 1)) :
    jetExtension k c t j = iteratedDeriv (j : ℕ) c t :=
  rfl

/-- The index-$0$ component of $\hat{c}(t)$ is the base point $c(t)$. -/
theorem jetExtension_zero (k : ℕ) (c : ℝ → Vec3) (t : ℝ) :
    jetExtension k c t 0 = c t := by
  simp [jetExtension]

/-- The index-$1$ component of $\hat{c}(t)$ is the first derivative $\dot{c}(t)$. -/
theorem jetExtension_one {k : ℕ} (hk : 1 ≤ k) (c : ℝ → Vec3) (t : ℝ) :
    jetExtension k c t ⟨1, Nat.lt_succ_of_le hk⟩ = deriv c t := by
  simp [jetExtension, iteratedDeriv_one]

/-- The index-$2$ component of $\hat{c}(t)$ is the second derivative $\ddot{c}(t)$. -/
theorem jetExtension_two {k : ℕ} (hk : 2 ≤ k) (c : ℝ → Vec3) (t : ℝ) :
    jetExtension k c t ⟨2, Nat.lt_succ_of_le hk⟩ = iteratedDeriv 2 c t :=
  rfl

/-- The time-stamped $k$-th order jet space extension $t \mapsto (t, \hat{c}(t)) \in J^k$. -/
noncomputable def jetSpaceExtension (k : ℕ) (c : ℝ → Vec3) (t : ℝ) : JetSpace k :=
  (t, jetExtension k c t)

/-- Definitional expansion of `jetSpaceExtension`. -/
theorem jetSpaceExtension_def (k : ℕ) (c : ℝ → Vec3) (t : ℝ) :
    jetSpaceExtension k c t = (t, jetExtension k c t) :=
  rfl

@[simp, grind =]
theorem jetSpaceExtension_fst (k : ℕ) (c : ℝ → Vec3) (t : ℝ) :
    (jetSpaceExtension k c t).1 = t :=
  rfl

@[simp, grind =]
theorem jetSpaceExtension_snd (k : ℕ) (c : ℝ → Vec3) (t : ℝ) :
    (jetSpaceExtension k c t).2 = jetExtension k c t :=
  rfl

/-- The $k$-th order within-set jet extension $\hat{c}|_s(t) = (c(t), \partial_{t, s} c(t), \dots,
\partial_{t, s}^k c(t))$ computed using `iteratedDerivWithin` on a subset $s \subseteq \mathbb{R}$
(in particular $s = [0, L]$ or a panel $[t_{i-1}, t_i]$). -/
noncomputable def jetExtensionWithin (k : ℕ) (s : Set ℝ) (c : ℝ → Vec3) (t : ℝ) : JetFiber k :=
  fun j : Fin (k + 1) ↦ iteratedDerivWithin (j : ℕ) c s t

/-- Definitional expansion of `jetExtensionWithin`. -/
theorem jetExtensionWithin_def (k : ℕ) (s : Set ℝ) (c : ℝ → Vec3) (t : ℝ) :
    jetExtensionWithin k s c t = fun j : Fin (k + 1) ↦ iteratedDerivWithin (j : ℕ) c s t :=
  rfl

@[simp, grind =]
theorem jetExtensionWithin_apply (k : ℕ) (s : Set ℝ) (c : ℝ → Vec3) (t : ℝ) (j : Fin (k + 1)) :
    jetExtensionWithin k s c t j = iteratedDerivWithin (j : ℕ) c s t :=
  rfl

/-- The index-$0$ component of `jetExtensionWithin k s c t` is the base point $c(t)$. -/
theorem jetExtensionWithin_zero (k : ℕ) (s : Set ℝ) (c : ℝ → Vec3) (t : ℝ) :
    jetExtensionWithin k s c t 0 = c t := by
  simp [jetExtensionWithin]

/-- The index-$1$ component of `jetExtensionWithin k s c t` is `derivWithin c s t`. -/
theorem jetExtensionWithin_one {k : ℕ} (hk : 1 ≤ k) (s : Set ℝ) (c : ℝ → Vec3) (t : ℝ) :
    jetExtensionWithin k s c t ⟨1, Nat.lt_succ_of_le hk⟩ = derivWithin c s t := by
  simp [jetExtensionWithin, iteratedDerivWithin_one]

/-- When $c$ is $C^k$ at $t \in s$ on a `UniqueDiffOn` set $s$, `jetExtensionWithin` agrees with
`jetExtension`. -/
theorem jetExtensionWithin_eq_jetExtension {k : ℕ} {s : Set ℝ} {c : ℝ → Vec3} {t : ℝ}
    (hs : UniqueDiffOn ℝ s) (hc : ContDiffAt ℝ k c t) (ht : t ∈ s) :
    jetExtensionWithin k s c t = jetExtension k c t := by
  funext j
  rw [jetExtensionWithin_apply, jetExtension_apply]
  exact iteratedDerivWithin_eq_iteratedDeriv hs
    (hc.of_le (by exact_mod_cast Nat.le_of_lt_succ j.isLt)) ht

/-- The time-stamped $k$-th order jet space extension on $[0, L]$,
$t \mapsto (t, \hat{c}|_{[0, L]}(t)) \in [0, L] \times X^{(k)}$, using derivatives within
$[0, L]$ so that endpoints $t = 0, L$ are faithful for curves only $C^k$ on $[0, L]$. -/
noncomputable def boundedJetSpaceExtension {L : ℝ} (k : ℕ) (c : ℝ → Vec3)
    (t : Set.Icc (0 : ℝ) L) : BoundedJetSpace L k :=
  (t, jetExtensionWithin k (Set.Icc 0 L) c t)

/-- Definitional expansion of `boundedJetSpaceExtension`. -/
theorem boundedJetSpaceExtension_def {L : ℝ} (k : ℕ) (c : ℝ → Vec3) (t : Set.Icc (0 : ℝ) L) :
    boundedJetSpaceExtension k c t = (t, jetExtensionWithin k (Set.Icc 0 L) c t) :=
  rfl

@[simp, grind =]
theorem boundedJetSpaceExtension_fst {L : ℝ} (k : ℕ) (c : ℝ → Vec3) (t : Set.Icc (0 : ℝ) L) :
    (boundedJetSpaceExtension k c t).1 = t :=
  rfl

@[simp, grind =]
theorem boundedJetSpaceExtension_snd {L : ℝ} (k : ℕ) (c : ℝ → Vec3) (t : Set.Icc (0 : ℝ) L) :
    (boundedJetSpaceExtension k c t).2 = jetExtensionWithin k (Set.Icc 0 L) c t :=
  rfl

/-! ### 3. Canonical Polynomial Curve Realizing Any $k$-Jet -/

/-- The canonical degree-$k$ Taylor polynomial curve
$p_{x^{(k)}, t_0}(t) = \sum_{j=0}^k \frac{(t - t_0)^j}{j!} x^j$ realizing a prescribed jet
$x^{(k)} \in X^{(k)}$ at time $t_0 \in \mathbb{R}$. -/
noncomputable def jetTaylorCurve {k : ℕ} (x : JetFiber k) (t₀ t : ℝ) : Vec3 :=
  ∑ j : Fin (k + 1), ((t - t₀) ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) • x j

/-- Definitional expansion of `jetTaylorCurve`. -/
theorem jetTaylorCurve_def {k : ℕ} (x : JetFiber k) (t₀ t : ℝ) :
    jetTaylorCurve x t₀ t =
      ∑ j : Fin (k + 1), ((t - t₀) ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) • x j :=
  rfl

/-- Translation invariance of `jetTaylorCurve`:
$p_{x^{(k)}, t_0}(t) = p_{x^{(k)}, 0}(t - t_0)$. -/
theorem jetTaylorCurve_eq_sub {k : ℕ} (x : JetFiber k) (t₀ t : ℝ) :
    jetTaylorCurve x t₀ t = jetTaylorCurve x 0 (t - t₀) := by
  simp [jetTaylorCurve]

/-- The canonical polynomial curve `jetTaylorCurve x t₀` is $C^\infty$ on $\mathbb{R}$. -/
@[fun_prop]
theorem contDiff_jetTaylorCurve {k : ℕ} {n : ℕ∞ω} (x : JetFiber k) (t₀ : ℝ) :
    ContDiff ℝ n (jetTaylorCurve x t₀) := by
  unfold jetTaylorCurve
  refine ContDiff.sum fun j _ ↦ ?_
  exact (((contDiff_id.sub contDiff_const).pow (j : ℕ)).div_const
    ((j : ℕ).factorial : ℝ)).smul contDiff_const

private lemma iteratedDeriv_sub_pow_div_factorial (m j : ℕ) (t₀ : ℝ) :
    iteratedDeriv m (fun t : ℝ ↦ (t - t₀) ^ j / (j.factorial : ℝ)) =
      if m ≤ j then
        fun t : ℝ ↦ (t - t₀) ^ (j - m) / ((j - m).factorial : ℝ)
      else
        fun _ : ℝ ↦ 0 := by
  induction m with
  | zero =>
    ext t
    simp
  | succ m ih =>
    ext t
    rw [iteratedDeriv_succ, ih]
    by_cases hmj : m + 1 ≤ j
    · have hm : m ≤ j := Nat.le_of_succ_le hmj
      rw [ite_eq_left hm, ite_eq_left hmj]
      have hsub : j - m = (j - (m + 1)) + 1 := by omega
      have hderiv : HasDerivAt (fun s : ℝ ↦ (s - t₀) ^ (j - m) / ((j - m).factorial : ℝ))
          (((j - m : ℕ) : ℝ) * (t - t₀) ^ (j - m - 1) / ((j - m).factorial : ℝ)) t := by
        simpa using (((hasDerivAt_id t).sub_const t₀).pow (j - m)).div_const
          ((j - m).factorial : ℝ)
      rw [hderiv.deriv]
      have hfact : ((j - m).factorial : ℝ) =
          ((j - m : ℕ) : ℝ) * ((j - (m + 1)).factorial : ℝ) := by
        rw [hsub, Nat.factorial_succ, Nat.cast_mul, ← hsub]
      have hne : ((j - m : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (by omega : j - m ≠ 0)
      have hpow : j - m - 1 = j - (m + 1) := by omega
      rw [hpow, hfact, mul_div_mul_left _ _ hne]
    · rw [ite_eq_right hmj]
      by_cases hm : m ≤ j
      · have heq : j - m = 0 := by omega
        rw [ite_eq_left hm, heq]
        simp
      · rw [ite_eq_right hm, deriv_const]

private lemma iteratedDeriv_sub_pow_div_factorial_self (m j : ℕ) (t₀ : ℝ) :
    iteratedDeriv m (fun t : ℝ ↦ (t - t₀) ^ j / (j.factorial : ℝ)) t₀ =
      if m = j then 1 else 0 := by
  rw [iteratedDeriv_sub_pow_div_factorial]
  by_cases hmj : m ≤ j
  · rw [ite_eq_left hmj]
    by_cases heq : m = j
    · subst heq
      simp
    · have hpos : j - m ≠ 0 := by omega
      rw [ite_eq_right heq, sub_self, zero_pow hpos, zero_div]
  · have hne : m ≠ j := by omega
    rw [ite_eq_right hmj, ite_eq_right hne]

private lemma iteratedDeriv_smul_const (m : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ m f)
    (v : Vec3) (t : ℝ) :
    iteratedDeriv m (fun s ↦ f s • v) t = iteratedDeriv m f t • v := by
  let L : ℝ →L[ℝ] Vec3 := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
  change iteratedDeriv m (L ∘ f) t = L (iteratedDeriv m f t)
  rw [iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_left hf.contDiffAt le_rfl,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    ← iteratedDeriv_eq_iteratedFDeriv]

private lemma iteratedDeriv_finset_sum (m : ℕ) {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → Vec3} (hf : ∀ i ∈ s, ContDiff ℝ m (f i)) (t : ℝ) :
    iteratedDeriv m (fun u ↦ ∑ i ∈ s, f i u) t = ∑ i ∈ s, iteratedDeriv m (f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun _ : ℝ ↦ (0 : Vec3)) = 0 := rfl
    simp [h0, iteratedDeriv_eq_iterate]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hfa : ContDiffAt ℝ m (f a) t := (hf a (Finset.mem_insert_self a s)).contDiffAt
    have hfs : ContDiffAt ℝ m (fun u ↦ ∑ i ∈ s, f i u) t :=
      (ContDiff.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)).contDiffAt
    have hadd := iteratedDeriv_fun_add (x := t) hfa hfs
    rw [hadd, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- At $t = t_0$, the $m$-th derivative ($m \le k$) of `jetTaylorCurve x t₀` equals $x^m$. -/
theorem iteratedDeriv_jetTaylorCurve_self {k : ℕ} (x : JetFiber k) (t₀ : ℝ)
    (j : Fin (k + 1)) :
    iteratedDeriv (j : ℕ) (jetTaylorCurve x t₀) t₀ = x j := by
  change iteratedDeriv (j : ℕ)
    (fun u ↦ ∑ i ∈ (Finset.univ : Finset (Fin (k + 1))),
      ((u - t₀) ^ (i : ℕ) / ((i : ℕ).factorial : ℝ)) • x i) t₀ = x j
  rw [iteratedDeriv_finset_sum (j : ℕ) (Finset.univ : Finset (Fin (k + 1)))
    (f := fun (i : Fin (k + 1)) (u : ℝ) ↦ ((u - t₀) ^ (i : ℕ) / ((i : ℕ).factorial : ℝ)) • x i)
    (fun i _ ↦ ((((contDiff_fun_id.sub contDiff_const).pow (i : ℕ)).div_const
      ((i : ℕ).factorial : ℝ)).smul contDiff_const)) t₀]
  have hterm : ∀ i : Fin (k + 1),
      iteratedDeriv (j : ℕ)
        (fun s : ℝ ↦ ((s - t₀) ^ (i : ℕ) / ((i : ℕ).factorial : ℝ)) • x i) t₀ =
      if i = j then x j else 0 := by
    intro i
    rw [iteratedDeriv_smul_const (j : ℕ)
      (f := fun s : ℝ ↦ (s - t₀) ^ (i : ℕ) / ((i : ℕ).factorial : ℝ))
      (((contDiff_fun_id.sub contDiff_const).pow (i : ℕ)).div_const ((i : ℕ).factorial : ℝ))
      (x i) t₀, iteratedDeriv_sub_pow_div_factorial_self]
    by_cases hij : i = j
    · subst hij
      simp
    · have hne : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hij (Fin.ext h.symm)
      simp [hij, hne]
  simp [hterm]

/-- The $k$-th order jet extension of `jetTaylorCurve x t₀` at $t_0$ recovers $x$ identically:
$\widehat{p_{x^{(k)}, t_0}}(t_0) = x^{(k)}$. -/
@[simp, grind =]
theorem jetExtension_jetTaylorCurve_self {k : ℕ} (x : JetFiber k) (t₀ : ℝ) :
    jetExtension k (jetTaylorCurve x t₀) t₀ = x := by
  ext j i
  rw [jetExtension_apply, iteratedDeriv_jetTaylorCurve_self]

/-- Every $k$-jet $x^{(k)} \in X^{(k)}$ at time $t_0 \in \mathbb{R}$ is the $k$-jet extension
$\hat{c}(t_0)$ of a $C^\infty$ curve $c : \mathbb{R} \to \mathbb{R}^3$. -/
theorem exists_contDiff_jetExtension_eq {k : ℕ} (x : JetFiber k) (t₀ : ℝ) :
    ∃ c : ℝ → Vec3, ContDiff ℝ ⊤ c ∧ jetExtension k c t₀ = x :=
  ⟨jetTaylorCurve x t₀, contDiff_jetTaylorCurve x t₀, jetExtension_jetTaylorCurve_self x t₀⟩

/-- **Simultaneous polynomial realization of a finite discrete jet sampling**
(`supplement.tex`, line 16): for any finite time-stamped sampling
$T = \{(t_i, x_i^{(k)})\}_{i=1}^n \in (J^k)^n$ with pairwise distinct timestamps $t_i$, there
exists a single $C^\infty$ polynomial curve $c : \mathbb{R} \to \mathbb{R}^3$ whose $k$-jet
extension matches $T$ at every knot $t_i$. -/
theorem exists_contDiff_discreteJet_eq {k n : ℕ} (T : Fin n → JetSpace k)
    (ht : Function.Injective (fun i : Fin n ↦ (T i).1)) :
    ∃ c : ℝ → Vec3, ContDiff ℝ ⊤ c ∧ ∀ i : Fin n, jetSpaceExtension k c (T i).1 = T i := by
  have hunit : ∀ (_ : Fin n), ∀ j < k + 1, IsUnit (j.factorial : ℝ) := fun _ j _ ↦
    isUnit_iff_ne_zero.mpr (by exact_mod_cast Nat.factorial_ne_zero j)
  have hsurj := (TauCeti.ordinaryHermiteJet_bijective ht (fun _ ↦ k + 1) hunit).2
  choose q hq using fun coord : Fin 3 ↦ hsurj (fun i j ↦ (T i).2 j coord)
  let P : Fin 3 → Polynomial ℝ := fun coord ↦ (q coord : Polynomial ℝ)
  let c : ℝ → Vec3 := fun t ↦ WithLp.toLp 2 fun coord : Fin 3 ↦ (P coord).eval t
  have hc_smooth : ContDiff ℝ ⊤ c := by
    rw [contDiff_vec3_iff]
    intro coord
    have hpoly : (fun t : ℝ ↦ (P coord).eval t) =
        fun t : ℝ ↦ ∑ r ∈ Finset.range ((P coord).natDegree + 1),
          (P coord).coeff r * t ^ r := by
      ext t
      exact (P coord).eval_eq_sum_range t
    change ContDiff ℝ ⊤ (fun t : ℝ ↦ (P coord).eval t)
    rw [hpoly]
    exact ContDiff.sum fun r _ ↦ contDiff_const.mul (contDiff_id.pow r)
  have hc_coord_deriv : ∀ (j : ℕ) (coord : Fin 3) (t : ℝ),
      (iteratedDeriv j c t) coord = iteratedDeriv j (fun u ↦ (P coord).eval u) t := by
    intro j coord t
    let L : Vec3 →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin 3 ↦ ℝ) coord
    have hL : (fun u ↦ (P coord).eval u) = L ∘ c := by
      ext u
      rfl
    rw [hL, iteratedDeriv_eq_iteratedFDeriv (f := L ∘ c),
      L.iteratedFDeriv_comp_left (hc_smooth.of_le le_top).contDiffAt le_rfl,
      ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ← iteratedDeriv_eq_iteratedFDeriv]
    rfl
  have hiter : ∀ (j : ℕ) (p : Polynomial ℝ) (t : ℝ),
      iteratedDeriv j (fun u ↦ p.eval u) t = (Polynomial.derivative^[j] p).eval t := by
    intro j
    induction j with
    | zero => intro p t; simp
    | succ j ih =>
      intro p t
      rw [iteratedDeriv_succ', Function.iterate_succ_apply]
      have hderiv : deriv (fun u ↦ p.eval u) = fun u ↦ p.derivative.eval u := by
        ext u
        exact (p.hasDerivAt u).deriv
      rw [hderiv, ih]
  refine ⟨c, hc_smooth, fun i ↦ Prod.ext rfl ?_⟩
  ext j coord
  rw [jetSpaceExtension_snd, jetExtension_apply, hc_coord_deriv (j : ℕ) coord (T i).1, hiter]
  have hval := congrFun (congrFun (hq coord) i) j
  simpa [TauCeti.ordinaryHermiteJet_apply, P] using hval

/-! ### 4. Induced Action of Diffeomorphisms on $X^{(k)}$, $J^k$, and $(J^k)^n$ -/

/-- The action $\phi \cdot x^{(k)}$ of a map $\phi : \mathbb{R}^3 \to \mathbb{R}^3$ on a $k$-jet
$x^{(k)} \in X^{(k)}$, defined as the $k$-jet at $t = 0$ of $\phi \circ p_{x^{(k)}, 0}$. -/
noncomputable def jetFiberAction {k : ℕ} (φ : Vec3 → Vec3) (x : JetFiber k) : JetFiber k :=
  jetExtension k (φ ∘ jetTaylorCurve x 0) 0

/-- Definitional expansion of `jetFiberAction`. -/
theorem jetFiberAction_def {k : ℕ} (φ : Vec3 → Vec3) (x : JetFiber k) :
    jetFiberAction φ x = jetExtension k (φ ∘ jetTaylorCurve x 0) 0 :=
  rfl

/-- The action $\phi \cdot (t, x^{(k)}) = (t, \phi \cdot x^{(k)})$ on the jet space
$J^k = \mathbb{R} \times X^{(k)}$. -/
noncomputable def jetSpaceAction {k : ℕ} (φ : Vec3 → Vec3) (p : JetSpace k) : JetSpace k :=
  (p.1, jetFiberAction φ p.2)

/-- Definitional expansion of `jetSpaceAction`. -/
theorem jetSpaceAction_def {k : ℕ} (φ : Vec3 → Vec3) (p : JetSpace k) :
    jetSpaceAction φ p = (p.1, jetFiberAction φ p.2) :=
  rfl

@[simp, grind =]
theorem jetSpaceAction_fst {k : ℕ} (φ : Vec3 → Vec3) (p : JetSpace k) :
    (jetSpaceAction φ p).1 = p.1 :=
  rfl

@[simp, grind =]
theorem jetSpaceAction_snd {k : ℕ} (φ : Vec3 → Vec3) (p : JetSpace k) :
    (jetSpaceAction φ p).2 = jetFiberAction φ p.2 :=
  rfl

/-- The action $\phi \cdot (t, x^{(k)}) = (t, \phi \cdot x^{(k)})$ on the bounded-time jet space
$J^k_{[0, L]} = [0, L] \times X^{(k)}$. -/
noncomputable def boundedJetSpaceAction {L : ℝ} {k : ℕ} (φ : Vec3 → Vec3)
    (p : BoundedJetSpace L k) : BoundedJetSpace L k :=
  (p.1, jetFiberAction φ p.2)

/-- Definitional expansion of `boundedJetSpaceAction`. -/
theorem boundedJetSpaceAction_def {L : ℝ} {k : ℕ} (φ : Vec3 → Vec3) (p : BoundedJetSpace L k) :
    boundedJetSpaceAction φ p = (p.1, jetFiberAction φ p.2) :=
  rfl

@[simp, grind =]
theorem boundedJetSpaceAction_fst {L : ℝ} {k : ℕ} (φ : Vec3 → Vec3) (p : BoundedJetSpace L k) :
    (boundedJetSpaceAction φ p).1 = p.1 :=
  rfl

@[simp, grind =]
theorem boundedJetSpaceAction_snd {L : ℝ} {k : ℕ} (φ : Vec3 → Vec3) (p : BoundedJetSpace L k) :
    (boundedJetSpaceAction φ p).2 = jetFiberAction φ p.2 :=
  rfl

/-- **Statement 1 ($k$-th order discrete mapping on $(J^k)^n$)**:
For a sequence of time-stamped elements $T = \{(t_i, x_i^{(k)})\}_{i=1}^n \in (J^k)^n$, the
action of $\phi$ is $\phi \cdot T = \{(t_i, \phi \cdot x_i^{(k)})\}_{i=1}^n$. -/
noncomputable def discreteJetAction {k n : ℕ} (φ : Vec3 → Vec3)
    (T : Fin n → JetSpace k) : Fin n → JetSpace k :=
  fun i ↦ jetSpaceAction φ (T i)

/-- Definitional expansion of `discreteJetAction`. -/
theorem discreteJetAction_def {k n : ℕ} (φ : Vec3 → Vec3) (T : Fin n → JetSpace k) :
    discreteJetAction φ T = fun i ↦ ((T i).1, jetFiberAction φ (T i).2) :=
  rfl

@[simp, grind =]
theorem discreteJetAction_apply {k n : ℕ} (φ : Vec3 → Vec3) (T : Fin n → JetSpace k)
    (i : Fin n) :
    discreteJetAction φ T i = ((T i).1, jetFiberAction φ (T i).2) :=
  rfl

/-- **Statement 1 on $[0, L] \times X^{(k)}$**:
The $k$-th order discrete mapping action on a sequence $T \in ([0, L] \times X^{(k)})^n$. -/
noncomputable def boundedDiscreteJetAction {L : ℝ} {k n : ℕ} (φ : Vec3 → Vec3)
    (T : Fin n → BoundedJetSpace L k) : Fin n → BoundedJetSpace L k :=
  fun i ↦ boundedJetSpaceAction φ (T i)

/-- Definitional expansion of `boundedDiscreteJetAction`. -/
theorem boundedDiscreteJetAction_def {L : ℝ} {k n : ℕ} (φ : Vec3 → Vec3)
    (T : Fin n → BoundedJetSpace L k) :
    boundedDiscreteJetAction φ T = fun i ↦ boundedJetSpaceAction φ (T i) :=
  rfl

@[simp, grind =]
theorem boundedDiscreteJetAction_apply {L : ℝ} {k n : ℕ} (φ : Vec3 → Vec3)
    (T : Fin n → BoundedJetSpace L k) (i : Fin n) :
    boundedDiscreteJetAction φ T i = ((T i).1, jetFiberAction φ (T i).2) :=
  rfl

/-! ### 5. Jet Locality of Composition and Prolongation Commutation -/

/-- **Jet locality of higher derivatives of a composition**:
If two curves $c_1, c_2 : \mathbb{R} \to \mathbb{R}^3$ are $C^k$ at $t_1, t_2 \in \mathbb{R}$
respectively and have the same $k$-jet ($c_1^{(m)}(t_1) = c_2^{(m)}(t_2)$ for all $m \le k$),
and $\phi : \mathbb{R}^3 \to \mathbb{R}^3$ is $C^k$ at $c_1(t_1)$, then for all $j \le k$,
$(\phi \circ c_1)^{(j)}(t_1) = (\phi \circ c_2)^{(j)}(t_2)$. -/
theorem iteratedDeriv_comp_eq_of_iteratedDeriv_eq {k : ℕ} {c₁ c₂ : ℝ → Vec3}
    {φ : Vec3 → Vec3} {t₁ t₂ : ℝ}
    (hc₁ : ContDiffAt ℝ k c₁ t₁) (hc₂ : ContDiffAt ℝ k c₂ t₂)
    (hφ : ContDiffAt ℝ k φ (c₁ t₁))
    (hjet : ∀ m ≤ k, iteratedDeriv m c₁ t₁ = iteratedDeriv m c₂ t₂)
    {j : ℕ} (hj : j ≤ k) :
    iteratedDeriv j (φ ∘ c₁) t₁ = iteratedDeriv j (φ ∘ c₂) t₂ := by
  have hc₀ : c₁ t₁ = c₂ t₂ := by simpa using hjet 0 (Nat.zero_le k)
  have hφ₂ : ContDiffAt ℝ k φ (c₂ t₂) := hc₀ ▸ hφ
  have hft : ∀ m ≤ k, ftaylorSeries ℝ c₁ t₁ m = ftaylorSeries ℝ c₂ t₂ m := by
    intro m hm
    change iteratedFDeriv ℝ m c₁ t₁ = iteratedFDeriv ℝ m c₂ t₂
    ext v
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
      iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, hjet m hm]
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    iteratedFDeriv_comp hφ hc₁ (by exact_mod_cast hj),
    iteratedFDeriv_comp hφ₂ hc₂ (by exact_mod_cast hj), hc₀]
  suffices h : (ftaylorSeries ℝ φ (c₂ t₂)).taylorComp (ftaylorSeries ℝ c₁ t₁) j =
      (ftaylorSeries ℝ φ (c₂ t₂)).taylorComp (ftaylorSeries ℝ c₂ t₂) j by
    rw [h]
  unfold FormalMultilinearSeries.taylorComp FormalMultilinearSeries.compAlongOrderedFinpartition
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  funext r
  exact hft (p.partSize r) ((p.partSize_le r).trans hj)

/-- **Curve-independence and prolongation commutation law**:
For any curve $c : \mathbb{R} \to \mathbb{R}^3$ that is $C^k$ at $t$ and any map
$\phi : \mathbb{R}^3 \to \mathbb{R}^3$ that is $C^k$ at $c(t)$, the jet action satisfies
$\phi \cdot \hat{c}(t) = \widehat{\phi \circ c}(t)$. -/
theorem jetFiberAction_jetExtension_eq {k : ℕ} {c : ℝ → Vec3} {φ : Vec3 → Vec3} {t : ℝ}
    (hc : ContDiffAt ℝ k c t) (hφ : ContDiffAt ℝ k φ (c t)) :
    jetFiberAction φ (jetExtension k c t) = jetExtension k (φ ∘ c) t := by
  funext j
  rw [jetFiberAction_def, jetExtension_apply, jetExtension_apply]
  have hp : ContDiffAt ℝ k (jetTaylorCurve (jetExtension k c t) 0) 0 :=
    (contDiff_jetTaylorCurve (jetExtension k c t) 0).contDiffAt
  have hp0 : jetTaylorCurve (jetExtension k c t) 0 0 = c t := by
    have h0 := congrFun (jetExtension_jetTaylorCurve_self (jetExtension k c t) 0) 0
    simpa using h0
  refine iteratedDeriv_comp_eq_of_iteratedDeriv_eq hp hc (hp0.symm ▸ hφ) (fun m hm ↦ ?_)
    (Nat.le_of_lt_succ j.isLt)
  have hm_eq :=
    congrFun (jetExtension_jetTaylorCurve_self (jetExtension k c t) 0) ⟨m, Nat.lt_succ_of_le hm⟩
  simpa using hm_eq

/-- Basepoint independence of `jetFiberAction`: prolonging $\phi \circ p_{x^{(k)}, t_0}$ at any
time $t_0 \in \mathbb{R}$ yields $\phi \cdot x^{(k)}$ whenever $\phi$ is $C^k$ at $x^0$. -/
theorem jetExtension_comp_jetTaylorCurve_eq {k : ℕ} {φ : Vec3 → Vec3} (x : JetFiber k)
    (t₀ : ℝ) (hφ : ContDiffAt ℝ k φ (x 0)) :
    jetExtension k (φ ∘ jetTaylorCurve x t₀) t₀ = jetFiberAction φ x := by
  have hp : ContDiffAt ℝ k (jetTaylorCurve x t₀) t₀ :=
    (contDiff_jetTaylorCurve x t₀).contDiffAt
  have hp0 : jetTaylorCurve x t₀ t₀ = x 0 := by
    simpa using iteratedDeriv_jetTaylorCurve_self x t₀ 0
  rw [← jetFiberAction_jetExtension_eq hp (hp0.symm ▸ hφ), jetExtension_jetTaylorCurve_self]

/-- **Time-stamped jet space prolongation commutation law**:
$\phi \cdot (t, \hat{c}(t)) = (t, \widehat{\phi \circ c}(t))$ for all $C^k$ curves $c$ and
$C^k$ transformations $\phi$. -/
theorem jetSpaceAction_jetSpaceExtension_eq {k : ℕ} {c : ℝ → Vec3} {φ : Vec3 → Vec3} {t : ℝ}
    (hc : ContDiffAt ℝ k c t) (hφ : ContDiffAt ℝ k φ (c t)) :
    jetSpaceAction φ (jetSpaceExtension k c t) = jetSpaceExtension k (φ ∘ c) t :=
  Prod.ext rfl (jetFiberAction_jetExtension_eq hc hφ)

/-- **Within-set jet locality of higher derivatives of a composition**:
If $c_1, c_2 : \mathbb{R} \to \mathbb{R}^3$ are $C^k$ within `UniqueDiffOn` sets $s_1, s_2$ at
$t_1 \in s_1$ and $t_2 \in s_2$ respectively with matching within-set $k$-jets, and $\phi$ is $C^k$
at $c_1(t_1)$, then for all $j \le k$,
$\partial_{t, s_1}^j(\phi \circ c_1)(t_1) = \partial_{t, s_2}^j(\phi \circ c_2)(t_2)$. -/
theorem iteratedDerivWithin_comp_eq_of_iteratedDerivWithin_eq {k : ℕ} {s₁ s₂ : Set ℝ}
    {c₁ c₂ : ℝ → Vec3} {φ : Vec3 → Vec3} {t₁ t₂ : ℝ}
    (hs₁ : UniqueDiffOn ℝ s₁) (hs₂ : UniqueDiffOn ℝ s₂)
    (ht₁ : t₁ ∈ s₁) (ht₂ : t₂ ∈ s₂)
    (hc₁ : ContDiffWithinAt ℝ k c₁ s₁ t₁) (hc₂ : ContDiffWithinAt ℝ k c₂ s₂ t₂)
    (hφ : ContDiffAt ℝ k φ (c₁ t₁))
    (hjet : ∀ m ≤ k, iteratedDerivWithin m c₁ s₁ t₁ = iteratedDerivWithin m c₂ s₂ t₂)
    {j : ℕ} (hj : j ≤ k) :
    iteratedDerivWithin j (φ ∘ c₁) s₁ t₁ = iteratedDerivWithin j (φ ∘ c₂) s₂ t₂ := by
  have hc₀ : c₁ t₁ = c₂ t₂ := by simpa using hjet 0 (Nat.zero_le k)
  have hφ₂ : ContDiffAt ℝ k φ (c₂ t₂) := hc₀ ▸ hφ
  have hft : ∀ m ≤ k, ftaylorSeriesWithin ℝ c₁ s₁ t₁ m = ftaylorSeriesWithin ℝ c₂ s₂ t₂ m := by
    intro m hm
    change iteratedFDerivWithin ℝ m c₁ s₁ t₁ = iteratedFDerivWithin ℝ m c₂ s₂ t₂
    ext v
    rw [iteratedFDerivWithin_apply_eq_iteratedDerivWithin_mul_prod,
      iteratedFDerivWithin_apply_eq_iteratedDerivWithin_mul_prod, hjet m hm]
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_comp (t := Set.univ) hφ.contDiffWithinAt hc₁ uniqueDiffOn_univ hs₁ ht₁
      (mapsTo_univ _ _) (by exact_mod_cast hj),
    iteratedFDerivWithin_comp (t := Set.univ) hφ₂.contDiffWithinAt hc₂ uniqueDiffOn_univ hs₂ ht₂
      (mapsTo_univ _ _) (by exact_mod_cast hj), hc₀]
  suffices h : (ftaylorSeriesWithin ℝ φ Set.univ (c₂ t₂)).taylorComp
        (ftaylorSeriesWithin ℝ c₁ s₁ t₁) j =
      (ftaylorSeriesWithin ℝ φ Set.univ (c₂ t₂)).taylorComp
        (ftaylorSeriesWithin ℝ c₂ s₂ t₂) j by
    rw [h]
  unfold FormalMultilinearSeries.taylorComp FormalMultilinearSeries.compAlongOrderedFinpartition
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  funext r
  exact hft (p.partSize r) ((p.partSize_le r).trans hj)

/-- **Within-set prolongation commutation law**:
For any curve $c$ that is $C^k$ within a `UniqueDiffOn` set $s$ at $t \in s$ (such as
$s = [0, L]$ including its endpoints $0$ and $L$) and any map $\phi$ that is $C^k$ at $c(t)$,
$\phi \cdot \hat{c}|_s(t) = \widehat{\phi \circ c}|_s(t)$. -/
theorem jetFiberAction_jetExtensionWithin_eq {k : ℕ} {s : Set ℝ} {c : ℝ → Vec3}
    {φ : Vec3 → Vec3} {t : ℝ} (hs : UniqueDiffOn ℝ s) (ht : t ∈ s)
    (hc : ContDiffWithinAt ℝ k c s t) (hφ : ContDiffAt ℝ k φ (c t)) :
    jetFiberAction φ (jetExtensionWithin k s c t) = jetExtensionWithin k s (φ ∘ c) t := by
  funext j
  rw [jetFiberAction_def, jetExtension_apply, jetExtensionWithin_apply]
  set p := jetTaylorCurve (jetExtensionWithin k s c t) 0
  have hp : ContDiff ℝ k p := contDiff_jetTaylorCurve _ 0
  have hp0 : p 0 = c t := by
    have h0 := congrFun (jetExtension_jetTaylorCurve_self (jetExtensionWithin k s c t) 0) 0
    simpa [p] using h0
  rw [← iteratedDerivWithin_univ]
  refine iteratedDerivWithin_comp_eq_of_iteratedDerivWithin_eq uniqueDiffOn_univ hs
    (Set.mem_univ 0) ht hp.contDiffAt.contDiffWithinAt hc (hp0.symm ▸ hφ) (fun m hm ↦ ?_)
    (Nat.le_of_lt_succ j.isLt)
  rw [iteratedDerivWithin_univ]
  have hm_eq := congrFun (jetExtension_jetTaylorCurve_self (jetExtensionWithin k s c t) 0)
    ⟨m, Nat.lt_succ_of_le hm⟩
  simpa [p] using hm_eq

/-- **Bounded-time jet space prolongation commutation law on $[0, L] \times X^{(k)}$**:
For $0 < L$, any curve $c$ that is $C^k$ on $[0, L]$ (including at endpoints $0, L$), and any map
$\phi$ that is $C^k$ at $c(t)$, $\phi \cdot (t, \hat{c}|_{[0, L]}(t)) =
(t, \widehat{\phi \circ c}|_{[0, L]}(t))$. -/
theorem boundedJetSpaceAction_boundedJetSpaceExtension_eq {L : ℝ} {k : ℕ} {c : ℝ → Vec3}
    {φ : Vec3 → Vec3} (hL : 0 < L) (t : Set.Icc (0 : ℝ) L)
    (hc : ContDiffOn ℝ k c (Set.Icc 0 L)) (hφ : ContDiffAt ℝ k φ (c t)) :
    boundedJetSpaceAction φ (boundedJetSpaceExtension k c t) =
      boundedJetSpaceExtension k (φ ∘ c) t :=
  Prod.ext rfl (jetFiberAction_jetExtensionWithin_eq (uniqueDiffOn_Icc hL) t.2 (hc t t.2) hφ)

/-- **Bounded-time prolongation commutation for regular curves and $C^k$ diffeomorphisms**:
Directly specializes `boundedJetSpaceAction_boundedJetSpaceExtension_eq` to `IsRegularCurve k L c`
and `φ : Diff3 (k : ℕ)`. -/
theorem boundedJetSpaceAction_boundedJetSpaceExtension_eq_of_isRegularCurve {L : ℝ} {k : ℕ}
    {c : ℝ → Vec3} (hc : IsRegularCurve k L c) (φ : Diff3 (k : ℕ)) (t : Set.Icc (0 : ℝ) L) :
    boundedJetSpaceAction φ (boundedJetSpaceExtension k c t) =
      boundedJetSpaceExtension k (φ ∘ c) t :=
  boundedJetSpaceAction_boundedJetSpaceExtension_eq hc.1 t hc.2.1 (contDiffAt_of_diff3 φ (c t))

/-! ### 6. Explicit Formulas for Zeroth, First, and Second Order Jet Actions -/

/-- The zeroth component of $\phi \cdot x^{(k)}$ is the transformed position $\phi(x^0)$. -/
@[simp, grind =]
theorem jetFiberAction_zero {k : ℕ} (φ : Vec3 → Vec3) (x : JetFiber k) :
    jetFiberAction φ x 0 = φ (x 0) := by
  have hp0 : jetTaylorCurve x 0 0 = x 0 := by
    simpa using iteratedDeriv_jetTaylorCurve_self x 0 0
  simp [jetFiberAction, jetExtension, hp0]

/-- The first component ($1 \le k$) of $\phi \cdot x^{(k)}$ is the Jacobian-vector product
$D\phi(x^0) x^1$. -/
theorem jetFiberAction_one {k : ℕ} (hk : 1 ≤ k) {φ : Vec3 → Vec3} {x : JetFiber k}
    (hφ : DifferentiableAt ℝ φ (x 0)) :
    jetFiberAction φ x ⟨1, Nat.lt_succ_of_le hk⟩ =
      fderiv ℝ φ (x 0) (x ⟨1, Nat.lt_succ_of_le hk⟩) := by
  rw [jetFiberAction_def, jetExtension_apply]
  change iteratedDeriv 1 (φ ∘ jetTaylorCurve x 0) 0 = _
  rw [iteratedDeriv_one]
  set p := jetTaylorCurve x 0
  have hp0 : p 0 = x 0 := by simpa [p] using iteratedDeriv_jetTaylorCurve_self x 0 0
  have hp1 : deriv p 0 = x ⟨1, Nat.lt_succ_of_le hk⟩ := by
    simpa [p, iteratedDeriv_one] using
      iteratedDeriv_jetTaylorCurve_self x 0 ⟨1, Nat.lt_succ_of_le hk⟩
  have hp_diff : HasDerivAt p (x ⟨1, Nat.lt_succ_of_le hk⟩) 0 := by
    rw [← hp1]
    exact ((contDiff_jetTaylorCurve x (n := 1) 0).contDiffAt.differentiableAt
      one_ne_zero).hasDerivAt
  have hcomp : HasDerivAt (φ ∘ p) (fderiv ℝ φ (x 0) (x ⟨1, Nat.lt_succ_of_le hk⟩)) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 (hp0.symm ▸ hφ.hasFDerivAt) hp_diff
  exact hcomp.deriv

/-- The second component ($2 \le k$) of $\phi \cdot x^{(k)}$ is given by the second-order chain
rule $D\phi(x^0) x^2 + D^2\phi(x^0)(x^1, x^1)$. -/
theorem jetFiberAction_two {k : ℕ} (hk : 2 ≤ k) {φ : Vec3 → Vec3} {x : JetFiber k}
    (hφ : ContDiffAt ℝ 2 φ (x 0)) :
    jetFiberAction φ x ⟨2, Nat.lt_succ_of_le hk⟩ =
      fderiv ℝ φ (x 0) (x ⟨2, Nat.lt_succ_of_le hk⟩) +
        fderiv ℝ (fderiv ℝ φ) (x 0) (x ⟨1, by omega⟩) (x ⟨1, by omega⟩) := by
  rw [jetFiberAction_def, jetExtension_apply]
  change iteratedDeriv 2 (φ ∘ jetTaylorCurve x 0) 0 = _
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  set p := jetTaylorCurve x 0
  have hp_smooth : ContDiff ℝ ∞ p := contDiff_jetTaylorCurve x 0
  have hp0 : p 0 = x 0 := by simpa [p] using iteratedDeriv_jetTaylorCurve_self x 0 0
  have hp1 : deriv p 0 = x ⟨1, by omega⟩ := by
    simpa [p, iteratedDeriv_one] using iteratedDeriv_jetTaylorCurve_self x 0 ⟨1, by omega⟩
  have hp2 : deriv (deriv p) 0 = x ⟨2, Nat.lt_succ_of_le hk⟩ := by
    have h2 := iteratedDeriv_jetTaylorCurve_self x 0 ⟨2, Nat.lt_succ_of_le hk⟩
    simpa [p, iteratedDeriv_succ, iteratedDeriv_one] using h2
  have hφ_ev : ∀ᶠ y in 𝓝 (p 0), DifferentiableAt ℝ φ y := by
    rw [hp0]
    exact (hφ.eventually (by simp)).mono fun y hy ↦
      hy.differentiableAt (by norm_num)
  have hderiv_ev : deriv (φ ∘ p) =ᶠ[𝓝 0] fun t ↦ fderiv ℝ φ (p t) (deriv p t) := by
    filter_upwards [(hp_smooth.continuous.tendsto 0).eventually hφ_ev] with t ht
    have hpt : HasDerivAt p (deriv p t) t :=
      (hp_smooth.differentiable (by simp) t).hasDerivAt
    exact (HasFDerivAt.comp_hasDerivAt t ht.hasFDerivAt hpt).deriv
  have hφ' : DifferentiableAt ℝ (fderiv ℝ φ) (p 0) := by
    rw [hp0]
    exact (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hp' : HasDerivAt p (x ⟨1, by omega⟩) 0 := by
    rw [← hp1]
    exact (hp_smooth.differentiable (by simp) 0).hasDerivAt
  have hDφ := HasFDerivAt.comp_hasDerivAt 0 hφ'.hasFDerivAt hp'
  have hdp : HasDerivAt (deriv p) (x ⟨2, Nat.lt_succ_of_le hk⟩) 0 := by
    rw [← hp2]
    have hdp_diff : Differentiable ℝ (deriv p) := by
      rw [← iteratedDeriv_one]
      exact hp_smooth.differentiable_iteratedDeriv 1 (by simp)
    exact (hdp_diff 0).hasDerivAt
  have hclm : HasDerivAt (fun t ↦ (fderiv ℝ φ ∘ p) t (deriv p t))
      (fderiv ℝ (fderiv ℝ φ) (x 0) (x ⟨1, by omega⟩) (x ⟨1, by omega⟩) +
        fderiv ℝ φ (x 0) (x ⟨2, Nat.lt_succ_of_le hk⟩)) 0 := by
    simpa [Function.comp_apply, hp0, hp1] using hDφ.clm_apply hdp
  rw [(hclm.congr_of_eventuallyEq hderiv_ev).deriv, add_comm]

/-- Explicit $k = 2$ jet space action formula (`1-action.tex`, unnumbered display equation):
$\phi \cdot (t, x^0, x^1, x^2) =
  (t, \phi(x^0), D\phi(x^0)x^1, D\phi(x^0)x^2 + D^2\phi(x^0)(x^1, x^1))$. -/
theorem jetSpaceAction_two_eq {φ : Vec3 → Vec3} (t : ℝ) (x : JetFiber 2)
    (hφ : ContDiffAt ℝ 2 φ (x 0)) :
    (jetSpaceAction φ (t, x)).1 = t ∧
      (jetSpaceAction φ (t, x)).2 0 = φ (x 0) ∧
      (jetSpaceAction φ (t, x)).2 1 = fderiv ℝ φ (x 0) (x 1) ∧
      (jetSpaceAction φ (t, x)).2 2 =
        fderiv ℝ φ (x 0) (x 2) + fderiv ℝ (fderiv ℝ φ) (x 0) (x 1) (x 1) :=
  ⟨rfl, jetFiberAction_zero φ x,
    jetFiberAction_one (by decide) (hφ.differentiableAt (by norm_num)),
    jetFiberAction_two le_rfl hφ⟩

/-! ### 7. Group Action Laws on $X^{(k)}$, $J^k$, and $(J^k)^n$ (Statement 1 Proof) -/

/-- **Identity axiom on $X^{(k)}$**: $\mathrm{id} \cdot x^{(k)} = x^{(k)}$. -/
@[simp, grind =]
theorem jetFiberAction_id {k : ℕ} (x : JetFiber k) :
    jetFiberAction (id : Vec3 → Vec3) x = x :=
  jetExtension_jetTaylorCurve_self x 0

/-- **Composition axiom on $X^{(k)}$**:
$(\phi_1 \circ \phi_2) \cdot x^{(k)} = \phi_1 \cdot (\phi_2 \cdot x^{(k)})$ whenever $\phi_2$
is $C^k$ at $x^0$ and $\phi_1$ is $C^k$ at $\phi_2(x^0)$. -/
theorem jetFiberAction_comp {k : ℕ} {φ₁ φ₂ : Vec3 → Vec3} {x : JetFiber k}
    (hφ₂ : ContDiffAt ℝ k φ₂ (x 0)) (hφ₁ : ContDiffAt ℝ k φ₁ (φ₂ (x 0))) :
    jetFiberAction (φ₁ ∘ φ₂) x = jetFiberAction φ₁ (jetFiberAction φ₂ x) := by
  set p := jetTaylorCurve x 0
  have hp : ContDiffAt ℝ k p 0 := (contDiff_jetTaylorCurve x 0).contDiffAt
  have hp0 : p 0 = x 0 := by simpa [p] using iteratedDeriv_jetTaylorCurve_self x 0 0
  have hcomp₂ : ContDiffAt ℝ k (φ₂ ∘ p) 0 := (hp0.symm ▸ hφ₂).comp 0 hp
  have hcomp₂_0 : (φ₂ ∘ p) 0 = φ₂ (x 0) := by simp [hp0]
  rw [jetFiberAction_def φ₂ x,
    jetFiberAction_jetExtension_eq hcomp₂ (hcomp₂_0.symm ▸ hφ₁)]
  rfl

/-- **Identity axiom on $J^k$**: $\mathrm{id} \cdot p = p$. -/
@[simp, grind =]
theorem jetSpaceAction_id {k : ℕ} (p : JetSpace k) :
    jetSpaceAction (id : Vec3 → Vec3) p = p :=
  Prod.ext rfl (jetFiberAction_id p.2)

/-- **Composition axiom on $J^k$**:
$(\phi_1 \circ \phi_2) \cdot (t, x^{(k)}) = \phi_1 \cdot (\phi_2 \cdot (t, x^{(k)}))$. -/
theorem jetSpaceAction_comp {k : ℕ} {φ₁ φ₂ : Vec3 → Vec3} {p : JetSpace k}
    (hφ₂ : ContDiffAt ℝ k φ₂ (p.2 0)) (hφ₁ : ContDiffAt ℝ k φ₁ (φ₂ (p.2 0))) :
    jetSpaceAction (φ₁ ∘ φ₂) p = jetSpaceAction φ₁ (jetSpaceAction φ₂ p) :=
  Prod.ext rfl (jetFiberAction_comp hφ₂ hφ₁)

/-- **Identity axiom on $J^k_{[0, L]}$**: $\mathrm{id} \cdot p = p$. -/
@[simp, grind =]
theorem boundedJetSpaceAction_id {L : ℝ} {k : ℕ} (p : BoundedJetSpace L k) :
    boundedJetSpaceAction (id : Vec3 → Vec3) p = p :=
  Prod.ext rfl (jetFiberAction_id p.2)

/-- **Composition axiom on $J^k_{[0, L]}$**:
$(\phi_1 \circ \phi_2) \cdot (t, x^{(k)}) = \phi_1 \cdot (\phi_2 \cdot (t, x^{(k)}))$. -/
theorem boundedJetSpaceAction_comp {L : ℝ} {k : ℕ} {φ₁ φ₂ : Vec3 → Vec3}
    {p : BoundedJetSpace L k}
    (hφ₂ : ContDiffAt ℝ k φ₂ (p.2 0)) (hφ₁ : ContDiffAt ℝ k φ₁ (φ₂ (p.2 0))) :
    boundedJetSpaceAction (φ₁ ∘ φ₂) p =
      boundedJetSpaceAction φ₁ (boundedJetSpaceAction φ₂ p) :=
  Prod.ext rfl (jetFiberAction_comp hφ₂ hφ₁)

/-- **Statement 1 Identity Axiom on $(J^k)^n$ (`supplement.tex`, lines 25--31)**:
The identity diffeomorphism leaves any time-stamped discrete jet sampling $T \in (J^k)^n$
unchanged: $\phi_{\mathrm{Id}} \cdot T = T$. -/
@[simp, grind =]
theorem discreteJetAction_id {k n : ℕ} (T : Fin n → JetSpace k) :
    discreteJetAction (id : Vec3 → Vec3) T = T := by
  funext i
  exact jetSpaceAction_id (T i)

/-- **Statement 1 Composition Axiom on $(J^k)^n$ (`supplement.tex`, lines 33--46)**:
A composition of $C^k$ transformations $\phi_1 \circ \phi_2$ acts successively on any
time-stamped discrete jet sampling $T \in (J^k)^n$:
$(\phi_1 \circ \phi_2) \cdot T = \phi_1 \cdot (\phi_2 \cdot T)$. -/
theorem discreteJetAction_comp {k n : ℕ} {φ₁ φ₂ : Vec3 → Vec3} {T : Fin n → JetSpace k}
    (hφ₂ : ∀ i : Fin n, ContDiffAt ℝ k φ₂ ((T i).2 0))
    (hφ₁ : ∀ i : Fin n, ContDiffAt ℝ k φ₁ (φ₂ ((T i).2 0))) :
    discreteJetAction (φ₁ ∘ φ₂) T = discreteJetAction φ₁ (discreteJetAction φ₂ T) := by
  funext i
  exact jetSpaceAction_comp (hφ₂ i) (hφ₁ i)

/-- **Statement 1 Identity Axiom on $([0, L] \times X^{(k)})^n$**:
$\phi_{\mathrm{Id}} \cdot T = T$. -/
@[simp, grind =]
theorem boundedDiscreteJetAction_id {L : ℝ} {k n : ℕ} (T : Fin n → BoundedJetSpace L k) :
    boundedDiscreteJetAction (id : Vec3 → Vec3) T = T := by
  funext i
  exact boundedJetSpaceAction_id (T i)

/-- **Statement 1 Composition Axiom on $([0, L] \times X^{(k)})^n$**:
$(\phi_1 \circ \phi_2) \cdot T = \phi_1 \cdot (\phi_2 \cdot T)$. -/
theorem boundedDiscreteJetAction_comp {L : ℝ} {k n : ℕ} {φ₁ φ₂ : Vec3 → Vec3}
    {T : Fin n → BoundedJetSpace L k}
    (hφ₂ : ∀ i : Fin n, ContDiffAt ℝ k φ₂ ((T i).2 0))
    (hφ₁ : ∀ i : Fin n, ContDiffAt ℝ k φ₁ (φ₂ ((T i).2 0))) :
    boundedDiscreteJetAction (φ₁ ∘ φ₂) T =
      boundedDiscreteJetAction φ₁ (boundedDiscreteJetAction φ₂ T) := by
  funext i
  exact boundedJetSpaceAction_comp (hφ₂ i) (hφ₁ i)

/-- Group action (`MulAction`) of the $C^k$ self-diffeomorphism group `Diff3 k` on the jet
fiber $X^{(k)}$. -/
noncomputable scoped instance instMulActionDiff3JetFiber (k : ℕ) :
    MulAction (Diff3 k) (JetFiber k) where
  smul φ x := jetFiberAction φ x
  one_smul x := jetFiberAction_id x
  mul_smul φ₁ φ₂ x :=
    jetFiberAction_comp (contDiffAt_of_diff3 φ₂ (x 0)) (contDiffAt_of_diff3 φ₁ (φ₂ (x 0)))

@[scoped simp]
theorem diff3_smul_jetFiber_def {k : ℕ} (φ : Diff3 k) (x : JetFiber k) :
    φ • x = jetFiberAction φ x :=
  rfl

/-- Group action (`MulAction`) of the $C^k$ self-diffeomorphism group `Diff3 k` on the jet
space $J^k = \mathbb{R} \times X^{(k)}$ (inducing by `Pi.mulAction` the Statement 1 action on
$(J^k)^n = \mathrm{Fin}\ n \to \mathrm{JetSpace}\ k$). -/
noncomputable scoped instance instMulActionDiff3JetSpace (k : ℕ) :
    MulAction (Diff3 k) (JetSpace k) where
  smul φ p := jetSpaceAction φ p
  one_smul p := jetSpaceAction_id p
  mul_smul φ₁ φ₂ p :=
    jetSpaceAction_comp (contDiffAt_of_diff3 φ₂ (p.2 0)) (contDiffAt_of_diff3 φ₁ (φ₂ (p.2 0)))

@[scoped simp]
theorem diff3_smul_jetSpace_def {k : ℕ} (φ : Diff3 k) (p : JetSpace k) :
    φ • p = jetSpaceAction φ p :=
  rfl

@[scoped simp]
theorem diff3_smul_discreteJet_eq {k n : ℕ} (φ : Diff3 k) (T : Fin n → JetSpace k) :
    φ • T = discreteJetAction φ T :=
  rfl

/-- Group action (`MulAction`) of the $C^k$ self-diffeomorphism group `Diff3 k` on the
bounded-time jet space $J^k_{[0, L]} = [0, L] \times X^{(k)}$ (inducing by `Pi.mulAction` the
Statement 1 action on $([0, L] \times X^{(k)})^n$). -/
noncomputable scoped instance instMulActionDiff3BoundedJetSpace (L : ℝ) (k : ℕ) :
    MulAction (Diff3 k) (BoundedJetSpace L k) where
  smul φ p := boundedJetSpaceAction φ p
  one_smul p := boundedJetSpaceAction_id p
  mul_smul φ₁ φ₂ p :=
    boundedJetSpaceAction_comp (contDiffAt_of_diff3 φ₂ (p.2 0))
      (contDiffAt_of_diff3 φ₁ (φ₂ (p.2 0)))

@[scoped simp]
theorem diff3_smul_boundedJetSpace_def {L : ℝ} {k : ℕ} (φ : Diff3 k) (p : BoundedJetSpace L k) :
    φ • p = boundedJetSpaceAction φ p :=
  rfl

@[scoped simp]
theorem diff3_smul_boundedDiscreteJet_eq {L : ℝ} {k n : ℕ} (φ : Diff3 k)
    (T : Fin n → BoundedJetSpace L k) :
    φ • T = boundedDiscreteJetAction φ T :=
  rfl

/-! ### 8. Concrete Non-Degenerate 3D Diffeomorphism and Jet Action Witness -/

/-- A concrete nonlinear $C^\infty$ shear transformation on $\mathbb{R}^3$:
$\phi(x_0, x_1, x_2) = (x_0 + x_1^2, x_1, x_2)$. -/
noncomputable def quadraticShearMap (x : Vec3) : Vec3 :=
  WithLp.toLp 2 ![x 0 + (x 1) ^ 2, x 1, x 2]

/-- Definitional expansion of `quadraticShearMap`. -/
theorem quadraticShearMap_def (x : Vec3) :
    quadraticShearMap x = WithLp.toLp 2 ![x 0 + (x 1) ^ 2, x 1, x 2] :=
  rfl

/-- The explicit inverse of `quadraticShearMap`:
$\phi^{-1}(y_0, y_1, y_2) = (y_0 - y_1^2, y_1, y_2)$. -/
noncomputable def quadraticShearInvMap (y : Vec3) : Vec3 :=
  WithLp.toLp 2 ![y 0 - (y 1) ^ 2, y 1, y 2]

/-- Definitional expansion of `quadraticShearInvMap`. -/
theorem quadraticShearInvMap_def (y : Vec3) :
    quadraticShearInvMap y = WithLp.toLp 2 ![y 0 - (y 1) ^ 2, y 1, y 2] :=
  rfl

/-- `quadraticShearMap` is $C^\infty$ on $\mathbb{R}^3$. -/
@[fun_prop]
theorem contDiff_quadraticShearMap {n : ℕ∞ω} : ContDiff ℝ n quadraticShearMap := by
  rw [contDiff_vec3_map_iff]
  intro i
  fin_cases i
  · simpa [quadraticShearMap] using (contDiff_vec3_coord (0 : Fin 3)).add
      ((contDiff_vec3_coord (1 : Fin 3)).pow 2)
  · simpa [quadraticShearMap] using contDiff_vec3_coord (1 : Fin 3)
  · simpa [quadraticShearMap] using contDiff_vec3_coord (2 : Fin 3)

/-- `quadraticShearInvMap` is $C^\infty$ on $\mathbb{R}^3$. -/
@[fun_prop]
theorem contDiff_quadraticShearInvMap {n : ℕ∞ω} : ContDiff ℝ n quadraticShearInvMap := by
  rw [contDiff_vec3_map_iff]
  intro i
  fin_cases i
  · simpa [quadraticShearInvMap] using (contDiff_vec3_coord (0 : Fin 3)).sub
      ((contDiff_vec3_coord (1 : Fin 3)).pow 2)
  · simpa [quadraticShearInvMap] using contDiff_vec3_coord (1 : Fin 3)
  · simpa [quadraticShearInvMap] using contDiff_vec3_coord (2 : Fin 3)

/-- `quadraticShearMap` bundled as an element of the $C^k$ self-diffeomorphism group `Diff3 k`. -/
noncomputable def quadraticShearDiff3 (k : ℕ∞ω) : Diff3 k where
  toFun := quadraticShearMap
  invFun := quadraticShearInvMap
  left_inv x := by
    ext i
    fin_cases i <;> simp [quadraticShearMap, quadraticShearInvMap]
  right_inv y := by
    ext i
    fin_cases i <;> simp [quadraticShearMap, quadraticShearInvMap]
  contMDiff_toFun := contMDiff_iff_contDiff.mpr contDiff_quadraticShearMap
  contMDiff_invFun := contMDiff_iff_contDiff.mpr contDiff_quadraticShearInvMap

@[simp, grind =]
theorem quadraticShearDiff3_apply {k : ℕ∞ω} (x : Vec3) :
    quadraticShearDiff3 k x = quadraticShearMap x :=
  rfl

/-- Intended-domain non-vacuity witness for Section 1: the straight regular 3D curve
$c(t) = (0, t, 0)$ on $[0, 1]$ satisfies `IsGlobalRegularCurve 2 1 c` and `IsRegularCurve 2 1 c`,
and under the nonlinear $C^2$ self-diffeomorphism `quadraticShearDiff3 2` its 2-jet at $t = 0$
transforms from $((0, 0, 0), (0, 1, 0), (0, 0, 0))$ to $((0, 0, 0), (0, 1, 0), (2, 0, 0))$,
exhibiting a nonzero second-order curvature contribution $D^2\phi(x^0)(x^1, x^1) = (2, 0, 0)$
even when $\ddot{c}(0) = 0$. -/
theorem exists_nonlinear_diff3_jetAction_witness :
    let c : ℝ → Vec3 := fun t ↦ WithLp.toLp 2 ![0, t, 0]
    let φ : Diff3 (2 : ℕ) := quadraticShearDiff3 (2 : ℕ)
    IsGlobalRegularCurve 2 1 c ∧
      IsRegularCurve 2 1 c ∧
      (φ • jetSpaceExtension 2 c 0).2 0 = WithLp.toLp 2 ![0, 0, 0] ∧
      (φ • jetSpaceExtension 2 c 0).2 1 = WithLp.toLp 2 ![0, 1, 0] ∧
      (φ • jetSpaceExtension 2 c 0).2 2 = WithLp.toLp 2 ![2, 0, 0] := by
  let c : ℝ → Vec3 := fun t ↦ WithLp.toLp 2 ![0, t, 0]
  let φ : Diff3 (2 : ℕ) := quadraticShearDiff3 (2 : ℕ)
  have hc_smooth : ∀ {n : ℕ∞ω}, ContDiff ℝ n c := by
    intro n
    rw [contDiff_vec3_iff]
    intro i
    fin_cases i
    · exact contDiff_const
    · exact contDiff_fun_id
    · exact contDiff_const
  have hc_deriv : ∀ t : ℝ, deriv c t = WithLp.toLp 2 ![0, 1, 0] := by
    intro t
    have hd : HasDerivAt c (WithLp.toLp 2 ![0, 1, 0]) t := by
      rw [hasDerivAt_vec3_iff]
      intro i
      fin_cases i
      · exact hasDerivAt_const t (0 : ℝ)
      · exact hasDerivAt_id t
      · exact hasDerivAt_const t (0 : ℝ)
    exact hd.deriv
  have hglob : IsGlobalRegularCurve 2 1 c := by
    refine ⟨zero_lt_one, hc_smooth, fun t _ hzero ↦ ?_⟩
    rw [hc_deriv t] at hzero
    have h1 : (WithLp.toLp 2 ![(0 : ℝ), 1, 0] : Vec3) 1 = 0 :=
      congrFun (congrArg WithLp.ofLp hzero) 1
    norm_num at h1
  have hreg : IsRegularCurve 2 1 c := hglob.isRegularCurve (by decide)
  have hcomm : φ • jetSpaceExtension 2 c 0 = jetSpaceExtension 2 (φ ∘ c) 0 :=
    jetSpaceAction_jetSpaceExtension_eq hc_smooth.contDiffAt (contDiffAt_of_diff3 φ (c 0))
  have hφc : (φ ∘ c) = fun t : ℝ ↦ WithLp.toLp 2 ![t ^ 2, t, 0] := by
    ext t i
    fin_cases i <;> simp [φ, c, quadraticShearMap]
  have hφc_d1 : deriv (φ ∘ c) = fun t : ℝ ↦ WithLp.toLp 2 ![2 * t, 1, 0] := by
    ext t : 1
    rw [hφc]
    have hd : HasDerivAt (fun s : ℝ ↦ (WithLp.toLp 2 ![s ^ 2, s, 0] : Vec3))
        (WithLp.toLp 2 ![2 * t, 1, 0]) t := by
      rw [hasDerivAt_vec3_iff]
      intro i
      fin_cases i
      · change HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t
        simpa using hasDerivAt_pow 2 t
      · exact hasDerivAt_id t
      · exact hasDerivAt_const t (0 : ℝ)
    exact hd.deriv
  have hφc_d2 : iteratedDeriv 2 (φ ∘ c) 0 = WithLp.toLp 2 ![2, 0, 0] := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hφc_d1]
    have hd2 : HasDerivAt (fun s : ℝ ↦ (WithLp.toLp 2 ![2 * s, 1, 0] : Vec3))
        (WithLp.toLp 2 ![2, 0, 0]) 0 := by
      rw [hasDerivAt_vec3_iff]
      intro i
      fin_cases i
      · change HasDerivAt (fun s : ℝ ↦ 2 * s) 2 0
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
      · exact hasDerivAt_const (0 : ℝ) (1 : ℝ)
      · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
    exact hd2.deriv
  refine ⟨hglob, hreg, ?_, ?_, ?_⟩
  · rw [hcomm, jetSpaceExtension_snd, jetExtension_zero, hφc]
    ext i
    fin_cases i <;> simp
  · rw [hcomm, jetSpaceExtension_snd,
      show (1 : Fin 3) = ⟨1, Nat.lt_succ_of_le (by decide : 1 ≤ 2)⟩ from rfl,
      jetExtension_one (by decide : 1 ≤ 2), hφc_d1]
    ext i
    fin_cases i <;> simp
  · rw [hcomm, jetSpaceExtension_snd]
    exact hφc_d2

end Papers.arxiv_2303_09649
