module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Coombes, Mustafa Sayli, Rüdiger
   Thul, Rachel Nicks, Mason A Porter, Yi Ming Lai, "Oscillatory Networks: Insights from
   Piecewise-Linear Modeling", arXiv:2308.09655v1, https://arxiv.org/abs/2308.09655v1, DOI:
   https://doi.org/10.1137/22m1534365. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Filippov
public import PaperLib.Analysis.ODE.PlanarStability
public import PaperLib.Dynamics.PiecewiseLinear.Saltation
public import Mathlib.Analysis.Convex.Topology

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Hull
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Planar Piecewise-Linear Oscillator Models, Saltation Calculus, and Floquet Theory

Formalization under standard Lean axioms of Section 2 and Appendices A–C of Stephen Coombes,
Mustafa Şayli, Rüdiger Thul, Rachel Nicks, Mason A. Porter, and Yi Ming Lai, *Oscillatory networks:
Insights from piecewise-linear modeling* (`arXiv:2308.09655`,
`SIAMRevMaintex-arxiv.tex`):

1. **Planar two-zone PWL systems, Filippov convexification, and periodic-orbit patching**:
   `twoZoneIndicator`, `twoZoneR1`, `twoZoneR2`, `twoZoneSwitch`, `twoZoneOrbit`, ODE satisfaction
   on $(0, T_1)$ and $(T_1, T)$, continuity at $t = T_1$, exact three-equation periodic-orbit
   closing conditions, and Filippov convexified set-valued extension `closedConvexHull_pair_eq_Icc`
   (`\label{ConvexInc}`).
2. **All five planar PWL oscillator models (Appendix A)**: McKean (Filippov weight, sliding
   interval, vertical sliding vector $(0, b a)^{\top}$, Zone 2 Hurwitz stability), absolute
   (continuity, Jacobian jump, identity saltation, Figure 1(a) witness), PWL homoclinic
   (continuity at $v = 0$, equilibrium $(1/\delta, \tau/\delta)^{\top}$, Zone 2 saddle roots,
   Figure 1(b) witness), planar integrate-and-fire (reset derivative $\mathrm{diag}(0, 1)$ and
   saltation matrix), and PWL Morris–Lecar (continuity of $\rho, g$, affine pieces on
   $R_1, R_2, R_3$, and four-piece continuous periodic-orbit closing conditions).
3. **Fréchet-derivative derivation of the saltation operator (Appendix B)**: implicit derivative of
   the switching-time shift $\delta t$, chain-rule proof that the post-impact transition map has
   Fréchet derivative `Dynamics.saltationMatrix`, and verification on `Dynamics.affineFlow`.
4. **Planar PWL Floquet exponent theorem (Section 2.1 and Appendix C)**: velocity propagation along
   affine segments, cyclic tangent invariance $\Psi v_0 = v_0$, characteristic polynomial
   $(X - 1)(X - \det \Psi)$, and nonsmooth/smooth planar Floquet exponent formulas.

## Main declarations

- `twoZoneIndicator`, `twoZoneR1`, `twoZoneR2`, `twoZoneSwitch`, `twoZoneOrbit`,
  `hasDerivAt_twoZoneOrbit_first`, `hasDerivAt_twoZoneOrbit_second`,
  `twoZoneOrbit_continuous_at_switch`, `twoZoneOrbit_periodic_closing_iff`,
  `closedConvexHull_pair_eq_Icc`.
- `mckeanA`, `mckeanFilippovWeight_eq`, `mckean_isFilippovSliding_iff`,
  `mckeanFilippovSlidingVec_eq`, `mckean_equilibrium_R2`, `absoluteA1`, `absoluteA2`,
  `absolute_continuous_on_switch`, `absolute_jacobian_ne`, `absolute_saltation_eq_one`,
  `absolute_fig1a_witness`, `homoclinicA`, `homoclinic_continuous_on_zero`,
  `homoclinic_equilibrium_iff`, `homoclinic_saddle_R2`, `homoclinic_fig1b_witness`, `planarIFA`,
  `planarIFReset`, `hasFDerivAt_planarIFReset`, `planarIF_saltationMatrix_eq`, `morrisLecarRho`,
  `morrisLecarG`, `continuous_morrisLecarRho`, `continuous_morrisLecarG`,
  `morrisLecarField_eq_on_R1`, `morrisLecarField_eq_on_R2`, `morrisLecarField_eq_on_R3`,
  `morrisLecarOrbit`, `continuous_morrisLecarOrbit`, `hasDerivAt_morrisLecarOrbit_first`,
  `hasDerivAt_morrisLecarOrbit_second`, `hasDerivAt_morrisLecarOrbit_third`,
  `hasDerivAt_morrisLecarOrbit_fourth`, `morrisLecarOrbit_periodic_closing_iff`.
- `dotProductCLM`, `hasFDerivAt_switchingTime`, `hasFDerivAt_impactTransition_eq_saltationMatrix`,
  `hasFDerivAt_uncurry_affineFlow`, `affineField_affineFlow_eq_exp_mulVec`,
  `pwlMonodromy_mulVec_tangent`, `planar_pwlFloquetExponent_of_tangent`,
  `planar_pwlFloquetExponent_smooth_of_tangent`.

## Source correspondence

- `SIAMRevMaintex-arxiv.tex`:
  - Section 2 (`\label{sec:pwl}`, `\label{FlqTheory}`): `\label{pwl1}`–`\label{per1}`,
    `\label{NonsmoothODEinclusion}`–`\label{Slidingdynamicconstant}`, `\label{pwlMorrisLecar}`,
    `\label{Fig:Pwl2pieces}`, `\label{Fig:TheMorrisLecarperiodic}`,
    `\label{flq2}`–`\label{Fexponentformula}`.
  - Appendix A (`\label{Pwlmodels}`): `\label{tab:pwl2piecesmodels}`,
    `\label{ML}`–`\label{fMcKeannadMorrisLecar2}`, lines 2311–2332.
  - Appendix B (`\label{Saltationproof}`): `\label{Taylorexpofstate}`–`\label{Delatxplusform}`.
  - Appendix C (`\label{PWLPlanarFloquet}`): `\label{AppxFexponentformula}`.

-/

public section

open Filter Matrix Polynomial Set
open scoped Matrix.Norms.Operator Topology

namespace Papers.arxiv_2308_09655

private lemma mulVec_finTwo_zero (A : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    (A *ᵥ x) 0 = A 0 0 * x 0 + A 0 1 * x 1 := by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma mulVec_finTwo_one (A : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    (A *ᵥ x) 1 = A 1 0 * x 0 + A 1 1 * x 1 := by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma vec2_eq_iff {u v : Fin 2 → ℝ} : u = v ↔ u 0 = v 0 ∧ u 1 = v 1 :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> assumption⟩

/-! ### 1. Planar Two-Zone PWL System and Periodic Orbit Construction -/

/-- Planar vertical-threshold indicator function $h(x) = v - a = x_0 - a$. -/
def twoZoneIndicator (a : ℝ) (x : Fin 2 → ℝ) : ℝ := x 0 - a
theorem twoZoneIndicator_def (a : ℝ) (x : Fin 2 → ℝ) : twoZoneIndicator a x = x 0 - a := by rfl
@[simp, grind =]
theorem twoZoneIndicator_apply (a : ℝ) (x : Fin 2 → ℝ) : twoZoneIndicator a x = x 0 - a := by rfl

/-- Positive zone $R_1 = \{x \in \mathbb{R}^2 \mid h(x) > 0\}$. -/
def twoZoneR1 (a : ℝ) : Set (Fin 2 → ℝ) := {x | 0 < twoZoneIndicator a x}
theorem twoZoneR1_def (a : ℝ) : twoZoneR1 a = {x | 0 < twoZoneIndicator a x} := by rfl
@[simp, grind =]
theorem mem_twoZoneR1_iff {a : ℝ} {x : Fin 2 → ℝ} : x ∈ twoZoneR1 a ↔ a < x 0 := by exact sub_pos

/-- Negative zone $R_2 = \{x \in \mathbb{R}^2 \mid h(x) < 0\}$. -/
def twoZoneR2 (a : ℝ) : Set (Fin 2 → ℝ) := {x | twoZoneIndicator a x < 0}
theorem twoZoneR2_def (a : ℝ) : twoZoneR2 a = {x | twoZoneIndicator a x < 0} := by rfl
@[simp, grind =]
theorem mem_twoZoneR2_iff {a : ℝ} {x : Fin 2 → ℝ} : x ∈ twoZoneR2 a ↔ x 0 < a := by exact sub_neg

/-- Switching manifold $\Sigma = \{x \in \mathbb{R}^2 \mid h(x) = 0\}$. -/
def twoZoneSwitch (a : ℝ) : Set (Fin 2 → ℝ) := {x | twoZoneIndicator a x = 0}
theorem twoZoneSwitch_def (a : ℝ) : twoZoneSwitch a = {x | twoZoneIndicator a x = 0} := by rfl
@[simp, grind =]
theorem mem_twoZoneSwitch_iff {a : ℝ} {x : Fin 2 → ℝ} : x ∈ twoZoneSwitch a ↔ x 0 = a := by
  exact sub_eq_zero

/-- Phase-plane partition $\mathbb{R}^2 = R_1 \cup \Sigma \cup R_2$ with pairwise disjoint sets. -/
theorem twoZone_partition (a : ℝ) :
    (Set.univ : Set (Fin 2 → ℝ)) = twoZoneR1 a ∪ twoZoneSwitch a ∪ twoZoneR2 a ∧
    Disjoint (twoZoneR1 a) (twoZoneR2 a) ∧ Disjoint (twoZoneR1 a) (twoZoneSwitch a) ∧
    Disjoint (twoZoneR2 a) (twoZoneSwitch a) := by
  refine ⟨?_, Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm (mem_twoZoneR1_iff.mp h1)
      (mem_twoZoneR2_iff.mp h2),
    Set.disjoint_left.mpr fun _ h1 hs ↦ (mem_twoZoneR1_iff.mp h1).ne' (mem_twoZoneSwitch_iff.mp hs),
    Set.disjoint_left.mpr fun _ h2 hs ↦ (mem_twoZoneR2_iff.mp h2).ne (mem_twoZoneSwitch_iff.mp hs)⟩
  ext x
  simp only [mem_univ, mem_union, mem_twoZoneR1_iff, mem_twoZoneSwitch_iff, mem_twoZoneR2_iff,
    true_iff]
  rcases lt_trichotomy a (x 0) with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h.symm)
  · exact Or.inr h

/-- Two-zone patched affine trajectory starting at $x_0$ at $t = 0$, evolving under $(A_1, b_1)$
for $t \le T_1$ and continuously switching at $t = T_1$ to $(A_2, b_2)$ for $t > T_1$. -/
noncomputable def twoZoneOrbit (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (b₁ b₂ : Fin 2 → ℝ)
    (T₁ : ℝ) (x₀ : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  if t ≤ T₁ then Dynamics.affineFlow A₁ b₁ t x₀
  else Dynamics.affineFlow A₂ b₂ (t - T₁) (Dynamics.affineFlow A₁ b₁ T₁ x₀)
theorem twoZoneOrbit_def (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (b₁ b₂ : Fin 2 → ℝ)
    (T₁ : ℝ) (x₀ : Fin 2 → ℝ) (t : ℝ) :
    twoZoneOrbit A₁ A₂ b₁ b₂ T₁ x₀ t =
      if t ≤ T₁ then Dynamics.affineFlow A₁ b₁ t x₀
      else Dynamics.affineFlow A₂ b₂ (t - T₁) (Dynamics.affineFlow A₁ b₁ T₁ x₀) := by rfl

private lemma twoZoneOrbit_of_le (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (b₁ b₂ : Fin 2 → ℝ)
    {T₁ t : ℝ} (ht : t ≤ T₁) (x₀ : Fin 2 → ℝ) :
    twoZoneOrbit A₁ A₂ b₁ b₂ T₁ x₀ t = Dynamics.affineFlow A₁ b₁ t x₀ := by
  simp [twoZoneOrbit_def, ht]

private lemma twoZoneOrbit_of_gt (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (b₁ b₂ : Fin 2 → ℝ)
    {T₁ t : ℝ} (ht : T₁ < t) (x₀ : Fin 2 → ℝ) :
    twoZoneOrbit A₁ A₂ b₁ b₂ T₁ x₀ t =
      Dynamics.affineFlow A₂ b₂ (t - T₁) (Dynamics.affineFlow A₁ b₁ T₁ x₀) := by
  simp [twoZoneOrbit_def, not_le.mpr ht]

@[simp, grind =]
theorem twoZoneOrbit_at_switch (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (b₁ b₂ : Fin 2 → ℝ)
    (T₁ : ℝ) (x₀ : Fin 2 → ℝ) :
    twoZoneOrbit A₁ A₂ b₁ b₂ T₁ x₀ T₁ = Dynamics.affineFlow A₁ b₁ T₁ x₀ := by
  simp [twoZoneOrbit_def]

/-- On $(0, T_1)$, `twoZoneOrbit` satisfies $\dot{x} = A_1 x + b_1$. -/
theorem hasDerivAt_twoZoneOrbit_first (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (b₁ b₂ : Fin 2 → ℝ)
    {T₁ t : ℝ} (x₀ : Fin 2 → ℝ) (ht : t ∈ Ioo 0 T₁) :
    HasDerivAt (twoZoneOrbit A₁ A₂ b₁ b₂ T₁ x₀)
      (A₁ *ᵥ twoZoneOrbit A₁ A₂ b₁ b₂ T₁ x₀ t + b₁) t := by
  have heq : twoZoneOrbit A₁ A₂ b₁ b₂ T₁ x₀ =ᶠ[𝓝 t] fun s ↦ Dynamics.affineFlow A₁ b₁ s x₀ := by
    filter_upwards [Iio_mem_nhds ht.2] with s hs
    exact twoZoneOrbit_of_le A₁ A₂ b₁ b₂ (le_of_lt hs) x₀
  rw [twoZoneOrbit_of_le A₁ A₂ b₁ b₂ (le_of_lt ht.2)]
  exact (Dynamics.hasDerivAt_affineFlow A₁ b₁ x₀ t).congr_of_eventuallyEq heq

/-- On $(T_1, T)$, `twoZoneOrbit` satisfies $\dot{x} = A_2 x + b_2$. -/
theorem hasDerivAt_twoZoneOrbit_second (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (b₁ b₂ : Fin 2 → ℝ)
    {T₁ T t : ℝ} (x₀ : Fin 2 → ℝ) (ht : t ∈ Ioo T₁ T) :
    HasDerivAt (twoZoneOrbit A₁ A₂ b₁ b₂ T₁ x₀)
      (A₂ *ᵥ twoZoneOrbit A₁ A₂ b₁ b₂ T₁ x₀ t + b₂) t := by
  let x₁ := Dynamics.affineFlow A₁ b₁ T₁ x₀
  have heq : twoZoneOrbit A₁ A₂ b₁ b₂ T₁ x₀ =ᶠ[𝓝 t]
      fun s ↦ Dynamics.affineFlow A₂ b₂ (s - T₁) x₁ := by
    filter_upwards [Ioi_mem_nhds ht.1] with s hs; exact twoZoneOrbit_of_gt A₁ A₂ b₁ b₂ hs x₀
  rw [twoZoneOrbit_of_gt A₁ A₂ b₁ b₂ ht.1]
  exact ((Dynamics.hasDerivAt_affineFlow A₂ b₂ x₁ (t - T₁)).comp_sub_const
    t T₁).congr_of_eventuallyEq heq

/-- Continuity of `twoZoneOrbit` at the switching event time $t = T_1$. -/
theorem twoZoneOrbit_continuous_at_switch (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (b₁ b₂ : Fin 2 → ℝ)
    (T₁ : ℝ) (x₀ : Fin 2 → ℝ) : ContinuousAt (twoZoneOrbit A₁ A₂ b₁ b₂ T₁ x₀) T₁ := by
  let x₁ := Dynamics.affineFlow A₁ b₁ T₁ x₀
  have hc₁ : Continuous fun t ↦ Dynamics.affineFlow A₁ b₁ t x₀ :=
    continuous_iff_continuousAt.mpr fun t ↦
      (Dynamics.hasDerivAt_affineFlow A₁ b₁ x₀ t).differentiableAt.continuousAt
  have hc₂ : Continuous fun t ↦ Dynamics.affineFlow A₂ b₂ (t - T₁) x₁ :=
    continuous_iff_continuousAt.mpr fun t ↦
      ((Dynamics.hasDerivAt_affineFlow A₂ b₂ x₁ (t - T₁)).comp_sub_const
        t T₁).differentiableAt.continuousAt
  have hcont : Continuous (twoZoneOrbit A₁ A₂ b₁ b₂ T₁ x₀) := by
    refine Continuous.if_le hc₁ hc₂ continuous_id continuous_const fun t ht ↦ ?_
    subst ht; simp
  exact hcont.continuousAt

/-- **Exact two-zone periodic-orbit closing conditions**: starting at $x_0 = (a, w_0)^{\top}$ with
$0 < T_1 < T$ and $T_2 = T - T_1$, `twoZoneOrbit` hits $\Sigma$ at $T_1$ and closes ($x(T) = x(0)$)
iff $v^1(T_1) = a$, $v^2(T_2) = a$, and $w^2(T_2) = w_0$. -/
theorem twoZoneOrbit_periodic_closing_iff (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (b₁ b₂ : Fin 2 → ℝ)
    (a w₀ T₁ T : ℝ) (hT₁ : 0 < T₁) (hT : T₁ < T) :
    let x₁ := Dynamics.affineFlow A₁ b₁ T₁ ![a, w₀]
    let x₂ := Dynamics.affineFlow A₂ b₂ (T - T₁) x₁
    (twoZoneOrbit A₁ A₂ b₁ b₂ T₁ ![a, w₀] T₁ ∈ twoZoneSwitch a ∧
      twoZoneOrbit A₁ A₂ b₁ b₂ T₁ ![a, w₀] T = twoZoneOrbit A₁ A₂ b₁ b₂ T₁ ![a, w₀] 0) ↔
      x₁ 0 = a ∧ x₂ 0 = a ∧ x₂ 1 = w₀ := by
  dsimp only
  rw [twoZoneOrbit_at_switch, mem_twoZoneSwitch_iff, twoZoneOrbit_of_gt A₁ A₂ b₁ b₂ hT,
    twoZoneOrbit_of_le A₁ A₂ b₁ b₂ hT₁.le, Dynamics.affineFlow_zero, vec2_eq_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- **Filippov convexified set-valued extension (`\label{ConvexInc}`)**: in any Hausdorff real
topological vector space, the smallest closed convex set containing $\{f_1, f_2\}$ equals
$\{\varsigma f_1 + (1 - \varsigma) f_2 \mid \varsigma \in [0, 1]\}$. -/
theorem closedConvexHull_pair_eq_Icc {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    (f₁ f₂ : E) :
    closedConvexHull ℝ ({f₁, f₂} : Set E) =
      {v : E | ∃ ς ∈ Set.Icc (0 : ℝ) 1, ς • f₁ + (1 - ς) • f₂ = v} := by
  have hfin : ({f₁, f₂} : Set E).Finite := (Set.finite_singleton f₂).insert f₁
  rw [closedConvexHull_eq_closure_convexHull, (hfin.isClosed_convexHull ℝ).closure_eq,
    Set.pair_comm, convexHull_pair, segment_eq_image]
  ext v; simp [add_comm]

/-! ### 2. Five Planar Piecewise-Linear Oscillator Models (Appendix A) -/

/-! #### 2(a). McKean Model (Filippov) -/

/-- Matrix $A_1 = A_2 = \begin{bmatrix} -\gamma & -1 \\ b & 0 \end{bmatrix}$ of the McKean model. -/
def mckeanA (γ b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then -γ else -1) else (if j = 0 then b else 0)
theorem mckeanA_def (γ b : ℝ) : mckeanA γ b = Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then -γ else -1) else (if j = 0 then b else 0) := by rfl

/-- Zone 1 forcing vector $b_1 = (I, 0)^{\top}$ of the McKean model. -/
def mckeanB1 (I : ℝ) : Fin 2 → ℝ := ![I, 0]
theorem mckeanB1_def (I : ℝ) : mckeanB1 I = ![I, 0] := by rfl

/-- Zone 2 forcing vector $b_2 = (0, 0)^{\top}$ of the McKean model. -/
def mckeanB2 : Fin 2 → ℝ := ![0, 0]
theorem mckeanB2_def : mckeanB2 = ![0, 0] := by rfl

/-- Zone 1 affine vector field $f_1(x) = A x + b_1$ of the McKean model. -/
def mckeanField1 (γ b I : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ := mckeanA γ b *ᵥ x + mckeanB1 I
theorem mckeanField1_def (γ b I : ℝ) (x : Fin 2 → ℝ) :
    mckeanField1 γ b I x = mckeanA γ b *ᵥ x + mckeanB1 I := by rfl

/-- Zone 2 linear vector field $f_2(x) = A x + b_2$ of the McKean model. -/
def mckeanField2 (γ b : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ := mckeanA γ b *ᵥ x + mckeanB2
theorem mckeanField2_def (γ b : ℝ) (x : Fin 2 → ℝ) :
    mckeanField2 γ b x = mckeanA γ b *ᵥ x + mckeanB2 := by rfl

private lemma mckeanField1_apply (γ b I : ℝ) (x : Fin 2 → ℝ) :
    mckeanField1 γ b I x 0 = -γ * x 0 - x 1 + I ∧ mckeanField1 γ b I x 1 = b * x 0 := by
  simp only [mckeanField1_def, mckeanA_def, mckeanB1_def, Pi.add_apply, mulVec_finTwo_zero,
    mulVec_finTwo_one, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one]; constructor <;> ring

private lemma mckeanField2_apply (γ b : ℝ) (x : Fin 2 → ℝ) :
    mckeanField2 γ b x 0 = -γ * x 0 - x 1 ∧ mckeanField2 γ b x 1 = b * x 0 := by
  simp only [mckeanField2_def, mckeanA_def, mckeanB2_def, Pi.add_apply, mulVec_finTwo_zero,
    mulVec_finTwo_one, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one]; constructor <;> ring

/-- **McKean Filippov weight formula**: on $v = a$ with $I \neq 0$, the Filippov weight
$\varsigma(w)$ relative to `LinearMap.proj 0` equals $(\gamma a + w) / I$. -/
theorem mckeanFilippovWeight_eq {γ b I a w : ℝ} (hI : I ≠ 0) :
    ODE.filippovWeight (LinearMap.proj (0 : Fin 2))
      (mckeanField1 γ b I ![a, w]) (mckeanField2 γ b ![a, w]) = (γ * a + w) / I := by
  rw [ODE.filippovWeight_def]
  simp only [LinearMap.proj_apply, (mckeanField1_apply γ b I ![a, w]).1,
    (mckeanField2_apply γ b ![a, w]).1, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hnegI : -I ≠ 0 := neg_ne_zero.mpr hI
  rw [show -γ * a - w - (-γ * a - w + I) = -I by ring]; field_simp [hI, hnegI]; ring

/-- **McKean Filippov sliding interval**: for $I > 0$, $(a, w)^{\top}$ lies in the strict Filippov
sliding regime ($\varsigma(w) \in (0, 1)$) if and only if $-\gamma a < w < -\gamma a + I$. -/
theorem mckean_isFilippovSliding_iff {γ b I a w : ℝ} (hI : 0 < I) :
    ODE.IsFilippovSliding (LinearMap.proj (0 : Fin 2))
      (mckeanField1 γ b I ![a, w]) (mckeanField2 γ b ![a, w]) ↔ -γ * a < w ∧ w < -γ * a + I := by
  rw [ODE.isFilippovSliding_iff]
  simp only [LinearMap.proj_apply, (mckeanField1_apply γ b I ![a, w]).1,
    (mckeanField2_apply γ b ![a, w]).1, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨fun hmul ↦ ?_, fun ⟨hlo, hhi⟩ ↦ mul_neg_of_pos_of_neg (by linarith) (by linarith)⟩
  rcases mul_neg_iff.mp hmul with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨by linarith, by linarith⟩
  · linarith

/-- **McKean Filippov sliding vector field**: on $v = a$ with $I \neq 0$, the sliding vector
equals $(0, b a)^{\top}$ (pure vertical motion along $v = a$). -/
theorem mckeanFilippovSlidingVec_eq {γ b I a w : ℝ} (hI : I ≠ 0) :
    ODE.filippovSlidingVec (LinearMap.proj (0 : Fin 2))
      (mckeanField1 γ b I ![a, w]) (mckeanField2 γ b ![a, w]) = ![0, b * a] := by
  have hne : (LinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) (mckeanField1 γ b I ![a, w]) ≠
      (LinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) (mckeanField2 γ b ![a, w]) := by
    simp only [LinearMap.proj_apply, (mckeanField1_apply γ b I ![a, w]).1,
      (mckeanField2_apply γ b ![a, w]).1, Matrix.cons_val_zero, Matrix.cons_val_one]
    intro heq; apply hI; linarith
  rw [vec2_eq_iff]
  refine ⟨by simpa using ODE.map_filippovSlidingVec_eq_zero hne, ?_⟩
  rw [ODE.filippovSlidingVec_def]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, (mckeanField1_apply γ b I ![a, w]).2,
    (mckeanField2_apply γ b ![a, w]).2, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **McKean Zone 2 equilibrium and linear stability**: for $b \neq 0$, $(0, 0)^{\top}$ is the
unique equilibrium of `mckeanField2 γ b`, lies in $R_2$ when $a > 0$, and is Hurwitz-stable when
$\gamma > 0$ and $b > 0$. -/
theorem mckean_equilibrium_R2 {γ b a : ℝ} (hb : b ≠ 0) :
    (∀ x : Fin 2 → ℝ, mckeanField2 γ b x = 0 ↔ x = ![0, 0]) ∧
    (0 < a → (![0, 0] : Fin 2 → ℝ) ∈ twoZoneR2 a) ∧
    (0 < γ → 0 < b →
      ∀ μ : ℂ, ((mckeanA γ b).map Complex.ofReal).charpoly.eval μ = 0 → μ.re < 0) := by
  refine ⟨fun x ↦ ?_, fun ha ↦ by simpa using ha, fun hγ hb_pos ↦ ?_⟩
  · rw [vec2_eq_iff, vec2_eq_iff, (mckeanField2_apply γ b x).1, (mckeanField2_apply γ b x).2]
    simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun ⟨hx0, hx1⟩ ↦ by simp [hx0, hx1]⟩
    have hx0 : x 0 = 0 := (mul_eq_zero.mp h1).resolve_left hb
    rw [hx0] at h0; exact ⟨hx0, by linarith⟩
  · rw [ODE.forall_re_neg_of_charpoly_finTwo_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [mckeanA_def, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    exact ⟨by linarith, by linarith⟩

/-! #### 2(b). Absolute Model (Continuous PWL) -/

/-- Zone 1 matrix $A_1 = \begin{bmatrix} 1 & -1 \\ 1 & -d \end{bmatrix}$ of the absolute model. -/
def absoluteA1 (d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else -1) else (if j = 0 then 1 else -d)
theorem absoluteA1_def (d : ℝ) : absoluteA1 d = Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else -1) else (if j = 0 then 1 else -d) := by rfl

/-- Zone 2 matrix $A_2 = \begin{bmatrix} -1 & -1 \\ 1 & -d \end{bmatrix}$ of the absolute model. -/
def absoluteA2 (d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then -1 else -1) else (if j = 0 then 1 else -d)
theorem absoluteA2_def (d : ℝ) : absoluteA2 d = Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then -1 else -1) else (if j = 0 then 1 else -d) := by rfl

/-- Zone 1 forcing vector $b_1 = (-a, d\overline{w} - \overline{v})^{\top}$. -/
def absoluteB1 (a vbar wbar d : ℝ) : Fin 2 → ℝ := ![-a, d * wbar - vbar]
theorem absoluteB1_def (a vbar wbar d : ℝ) :
    absoluteB1 a vbar wbar d = ![-a, d * wbar - vbar] := by rfl

/-- Zone 2 forcing vector $b_2 = (a, d\overline{w} - \overline{v})^{\top}$. -/
def absoluteB2 (a vbar wbar d : ℝ) : Fin 2 → ℝ := ![a, d * wbar - vbar]
theorem absoluteB2_def (a vbar wbar d : ℝ) :
    absoluteB2 a vbar wbar d = ![a, d * wbar - vbar] := by rfl

/-- Zone 1 affine vector field $f_1(x) = A_1 x + b_1$ of the absolute model. -/
def absoluteField1 (a vbar wbar d : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  absoluteA1 d *ᵥ x + absoluteB1 a vbar wbar d
theorem absoluteField1_def (a vbar wbar d : ℝ) (x : Fin 2 → ℝ) :
    absoluteField1 a vbar wbar d x = absoluteA1 d *ᵥ x + absoluteB1 a vbar wbar d := by rfl

/-- Zone 2 affine vector field $f_2(x) = A_2 x + b_2$ of the absolute model. -/
def absoluteField2 (a vbar wbar d : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  absoluteA2 d *ᵥ x + absoluteB2 a vbar wbar d
theorem absoluteField2_def (a vbar wbar d : ℝ) (x : Fin 2 → ℝ) :
    absoluteField2 a vbar wbar d x = absoluteA2 d *ᵥ x + absoluteB2 a vbar wbar d := by rfl

/-- **Continuity across $v = a$**: $f_1(a, w) = f_2(a, w)$ for every $w \in \mathbb{R}$. -/
theorem absolute_continuous_on_switch (a vbar wbar d w : ℝ) :
    absoluteField1 a vbar wbar d ![a, w] = absoluteField2 a vbar wbar d ![a, w] := by
  rw [vec2_eq_iff]
  simp only [absoluteField1_def, absoluteField2_def, absoluteA1_def, absoluteA2_def,
    absoluteB1_def, absoluteB2_def, Pi.add_apply, mulVec_finTwo_zero, mulVec_finTwo_one,
    Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, and_true]; ring

/-- **Jacobian discontinuity**: $A_1 \neq A_2$ for every $d \in \mathbb{R}$. -/
theorem absolute_jacobian_ne (d : ℝ) : absoluteA1 d ≠ absoluteA2 d := fun h ↦ by
  have h00 := congrArg (fun M ↦ M 0 0) h; norm_num [absoluteA1_def, absoluteA2_def] at h00

/-- **Identity saltation of the absolute model**: with $D\mathcal{J} = I_2$, continuity of the
vector field across $v = a$ makes the saltation matrix identically $I_2$. -/
theorem absolute_saltation_eq_one (a vbar wbar d w : ℝ) (gradH : Fin 2 → ℝ) :
    Dynamics.saltationMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (absoluteField1 a vbar wbar d ![a, w]) (absoluteField2 a vbar wbar d ![a, w]) gradH = 1 :=
  Dynamics.saltationMatrix_one_of_eq (absolute_continuous_on_switch a vbar wbar d w).symm gradH

/-- **Figure 1(a) regime verification** ($a = 0$, $\overline{w} = -0.1$, $\overline{v} = 0.1$,
$d = 0.5$): Zone 1 has unstable-focus equilibrium $(0.3, 0.3)^{\top} \in R_1$, while Zone 2 has
Hurwitz-stable focus linear part ($\mathrm{tr}\,A_2 = -1.5 < 0$, $\det A_2 = 1.5 > 0$). -/
theorem absolute_fig1a_witness :
    let A₁ := absoluteA1 (1 / 2); let A₂ := absoluteA2 (1 / 2)
    (![3 / 10, 3 / 10] : Fin 2 → ℝ) ∈ twoZoneR1 0 ∧
    absoluteField1 0 (1 / 10) (-1 / 10) (1 / 2) ![3 / 10, 3 / 10] = 0 ∧
    A₁.trace = 1 / 2 ∧ 0 < A₁.trace ∧ A₁.det = 1 / 2 ∧ 0 < A₁.det ∧
    A₁.trace ^ 2 - 4 * A₁.det < 0 ∧
    A₂.trace = -3 / 2 ∧ A₂.trace < 0 ∧ A₂.det = 3 / 2 ∧ 0 < A₂.det ∧
    A₂.trace ^ 2 - 4 * A₂.det < 0 ∧
    (∀ μ : ℂ, (A₂.map Complex.ofReal).charpoly.eval μ = 0 → μ.re < 0) := by
  dsimp only
  have htr₁ : (absoluteA1 (1 / 2)).trace = 1 / 2 := by
    norm_num [absoluteA1_def, Matrix.trace_fin_two]
  have hdet₁ : (absoluteA1 (1 / 2)).det = 1 / 2 := by norm_num [absoluteA1_def, Matrix.det_fin_two]
  have htr₂ : (absoluteA2 (1 / 2)).trace = -3 / 2 := by
    norm_num [absoluteA2_def, Matrix.trace_fin_two]
  have hdet₂ : (absoluteA2 (1 / 2)).det = 3 / 2 := by norm_num [absoluteA2_def, Matrix.det_fin_two]
  have heq₁ : absoluteField1 0 (1 / 10) (-1 / 10) (1 / 2) ![3 / 10, 3 / 10] = 0 := by
    rw [vec2_eq_iff]
    simp only [absoluteField1_def, absoluteA1_def, absoluteB1_def, Pi.add_apply, Pi.zero_apply,
      mulVec_finTwo_zero, mulVec_finTwo_one, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  refine ⟨by simp, heq₁, htr₁, by rw [htr₁]; norm_num, hdet₁, by rw [hdet₁]; norm_num,
    by rw [htr₁, hdet₁]; norm_num, htr₂, by rw [htr₂]; norm_num, hdet₂, by rw [hdet₂]; norm_num,
    by rw [htr₂, hdet₂]; norm_num, ?_⟩
  rw [ODE.forall_re_neg_of_charpoly_finTwo_iff, htr₂, hdet₂]; norm_num

/-! #### 2(c). PWL Homoclinic Model (Continuous PWL) -/

/-- Matrix $A_\mu = \begin{bmatrix} \tau_\mu & -1 \\ \delta_\mu & 0 \end{bmatrix}$ of the PWL
homoclinic model. -/
def homoclinicA (τ δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then τ else -1) else (if j = 0 then δ else 0)
theorem homoclinicA_def (τ δ : ℝ) : homoclinicA τ δ = Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then τ else -1) else (if j = 0 then δ else 0) := by rfl

/-- Constant forcing vector $b_1 = b_2 = (0, -1)^{\top}$ of the PWL homoclinic model. -/
def homoclinicB : Fin 2 → ℝ := ![0, -1]
theorem homoclinicB_def : homoclinicB = ![0, -1] := by rfl

/-- Affine vector field $f_\mu(x) = A_\mu x + b$ of zone $\mu$ in the PWL homoclinic model. -/
def homoclinicField (τ δ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ := homoclinicA τ δ *ᵥ x + homoclinicB
theorem homoclinicField_def (τ δ : ℝ) (x : Fin 2 → ℝ) :
    homoclinicField τ δ x = homoclinicA τ δ *ᵥ x + homoclinicB := by rfl

/-- **Continuity across $v = 0$**: the PWL homoclinic vector fields agree at $(0, w)^{\top}$. -/
theorem homoclinic_continuous_on_zero (τ₁ δ₁ τ₂ δ₂ w : ℝ) :
    homoclinicField τ₁ δ₁ ![0, w] = homoclinicField τ₂ δ₂ ![0, w] := by
  rw [vec2_eq_iff]
  simp only [homoclinicField_def, homoclinicA_def, homoclinicB_def, Pi.add_apply,
    mulVec_finTwo_zero, mulVec_finTwo_one, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one]; constructor <;> ring

/-- **Equilibrium formula**: for $\delta \neq 0$, $(1/\delta, \tau/\delta)^{\top}$ is the unique
equilibrium of `homoclinicField τ δ`. -/
theorem homoclinic_equilibrium_iff {τ δ : ℝ} (hδ : δ ≠ 0) (x : Fin 2 → ℝ) :
    homoclinicField τ δ x = 0 ↔ x = ![1 / δ, τ / δ] := by
  rw [vec2_eq_iff, vec2_eq_iff]
  simp only [homoclinicField_def, homoclinicA_def, homoclinicB_def, Pi.add_apply, Pi.zero_apply,
    mulVec_finTwo_zero, mulVec_finTwo_one, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun ⟨hx0, hx1⟩ ↦ ?_⟩
  · have hx0 : x 0 = 1 / δ := by rw [eq_div_iff hδ]; linarith
    exact ⟨hx0, by rw [show x 1 = τ * x 0 by linarith, hx0, mul_one_div]⟩
  · rw [hx0, hx1]; constructor <;> field_simp [hδ] <;> ring

/-- **Saddle classification in $R_2$**: for $\delta_2 < 0$, $(1/\delta_2, \tau_2/\delta_2)^{\top}$
lies in $R_2 = \{v < 0\}$, $\det A_2 = \delta_2 < 0$, and $A_2$ has real characteristic roots of
opposite signs. -/
theorem homoclinic_saddle_R2 {τ₂ δ₂ : ℝ} (hδ₂ : δ₂ < 0) :
    (![1 / δ₂, τ₂ / δ₂] : Fin 2 → ℝ) ∈ twoZoneR2 0 ∧
    (homoclinicA τ₂ δ₂).det = δ₂ ∧ (homoclinicA τ₂ δ₂).det < 0 ∧
    (∃ μ : ℝ, 0 < μ ∧ ODE.IsPlanarCharRoot τ₂ (-1) δ₂ 0 μ) ∧
    (∃ ν : ℝ, ν < 0 ∧ ODE.IsPlanarCharRoot τ₂ (-1) δ₂ 0 ν) := by
  have hdet : (homoclinicA τ₂ δ₂).det = δ₂ := by simp [homoclinicA_def, Matrix.det_fin_two]
  have hpos : ∃ μ : ℝ, 0 < μ ∧ ODE.IsPlanarCharRoot τ₂ (-1) δ₂ 0 μ :=
    ODE.exists_pos_of_isPlanarCharRoot_of_det_neg (by linarith)
  obtain ⟨μneg, hμneg_pos, hμneg_root⟩ :=
    ODE.exists_pos_of_isPlanarCharRoot_of_det_neg (a := -τ₂) (b := 1) (c := -δ₂) (d := 0)
      (by linarith)
  have hneg : ∃ ν : ℝ, ν < 0 ∧ ODE.IsPlanarCharRoot τ₂ (-1) δ₂ 0 ν := by
    refine ⟨-μneg, neg_lt_zero.mpr hμneg_pos, ?_⟩
    rw [ODE.isPlanarCharRoot_iff] at hμneg_root ⊢
    push_cast at hμneg_root ⊢; linear_combination hμneg_root
  exact ⟨by simpa using div_neg_of_pos_of_neg zero_lt_one hδ₂, hdet, by rw [hdet]; exact hδ₂,
    hpos, hneg⟩

/-- **Figure 1(b) regime verification** ($a = 0$, $\delta_1 = 2$, $\delta_2 = -0.3667$,
$\tau_1 = 0.5$, $\tau_2 = -0.6333$): Zone 1 has unstable focus $(0.5, 0.25)^{\top} \in R_1$, and
Zone 2 has a hyperbolic saddle in $R_2$. -/
theorem homoclinic_fig1b_witness :
    let A₁ := homoclinicA (1 / 2) 2; let A₂ := homoclinicA (-6333 / 10000) (-3667 / 10000)
    (![1 / 2, 1 / 4] : Fin 2 → ℝ) ∈ twoZoneR1 0 ∧
    homoclinicField (1 / 2) 2 ![1 / 2, 1 / 4] = 0 ∧
    A₁.trace = 1 / 2 ∧ 0 < A₁.trace ∧ A₁.det = 2 ∧ 0 < A₁.det ∧
    A₁.trace ^ 2 - 4 * A₁.det < 0 ∧
    (![1 / (-3667 / 10000 : ℝ), (-6333 / 10000 : ℝ) / (-3667 / 10000)] : Fin 2 → ℝ) ∈
      twoZoneR2 0 ∧
    A₂.det = -3667 / 10000 ∧ A₂.det < 0 ∧
    (∃ μ : ℝ, 0 < μ ∧ ODE.IsPlanarCharRoot (-6333 / 10000) (-1) (-3667 / 10000) 0 μ) ∧
    (∃ ν : ℝ, ν < 0 ∧ ODE.IsPlanarCharRoot (-6333 / 10000) (-1) (-3667 / 10000) 0 ν) := by
  dsimp only
  have htr₁ : (homoclinicA (1 / 2) 2).trace = 1 / 2 := by
    norm_num [homoclinicA_def, Matrix.trace_fin_two]
  have hdet₁ : (homoclinicA (1 / 2) 2).det = 2 := by norm_num [homoclinicA_def, Matrix.det_fin_two]
  have heq₁ : homoclinicField (1 / 2) 2 ![1 / 2, 1 / 4] = 0 := by
    rw [homoclinic_equilibrium_iff (by norm_num)]; ext i; fin_cases i <;> norm_num
  have hsad := homoclinic_saddle_R2 (τ₂ := -6333 / 10000) (δ₂ := -3667 / 10000) (by norm_num)
  exact ⟨by simp, heq₁, htr₁, by rw [htr₁]; norm_num, hdet₁, by rw [hdet₁]; norm_num,
    by rw [htr₁, hdet₁]; norm_num, hsad.1, hsad.2.1, hsad.2.2.1, hsad.2.2.2.1, hsad.2.2.2.2⟩

/-! #### 2(d). Planar Integrate-and-Fire (IF) Model (Impacting) -/

/-- Zone matrix $A_i = \begin{bmatrix} a_i & -1 \\ a_w/\tau & b_w/\tau \end{bmatrix}$ of the planar
integrate-and-fire neuron model. -/
noncomputable def planarIFA (a_i a_w b_w τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then a_i else -1) else (if j = 0 then a_w / τ else b_w / τ)
theorem planarIFA_def (a_i a_w b_w τ : ℝ) : planarIFA a_i a_w b_w τ = Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then a_i else -1) else (if j = 0 then a_w / τ else b_w / τ) := by rfl

/-- Constant drive vector $b_1 = b_2 = (I, 0)^{\top}$ of the planar IF model. -/
def planarIFB (I : ℝ) : Fin 2 → ℝ := ![I, 0]
theorem planarIFB_def (I : ℝ) : planarIFB I = ![I, 0] := by rfl

/-- Subthreshold affine vector field $f_i(x) = A_i x + b$ of zone $i$ in the planar IF model. -/
noncomputable def planarIFField (a_i a_w b_w τ I : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  planarIFA a_i a_w b_w τ *ᵥ x + planarIFB I
theorem planarIFField_def (a_i a_w b_w τ I : ℝ) (x : Fin 2 → ℝ) :
    planarIFField a_i a_w b_w τ I x = planarIFA a_i a_w b_w τ *ᵥ x + planarIFB I := by rfl

/-- Impacting reset rule $\mathcal{J}(v, w) = (v_{\mathrm{r}}, w + \kappa/\tau)^{\top}$. -/
noncomputable def planarIFReset (v_r κ τ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![v_r, x 1 + κ / τ]
theorem planarIFReset_def (v_r κ τ : ℝ) (x : Fin 2 → ℝ) :
    planarIFReset v_r κ τ x = ![v_r, x 1 + κ / τ] := by rfl

/-- **Fréchet derivative of the planar IF reset map**: at every $x \in \mathbb{R}^2$,
`planarIFReset v_r κ τ` has exact Fréchet derivative $\mathrm{diag}(0, 1)$. -/
theorem hasFDerivAt_planarIFReset (v_r κ τ : ℝ) (x : Fin 2 → ℝ) :
    HasFDerivAt (planarIFReset v_r κ τ)
      (Matrix.diagonal ![(0 : ℝ), 1]).mulVecLin.toContinuousLinearMap x := by
  have heq : planarIFReset v_r κ τ = fun y ↦
      (Matrix.diagonal ![(0 : ℝ), 1]).mulVecLin.toContinuousLinearMap y + ![v_r, κ / τ] := by
    ext y i; fin_cases i <;> simp [planarIFReset_def, Matrix.mulVec_diagonal]
  rw [heq]
  exact (Matrix.diagonal ![(0 : ℝ), 1]).mulVecLin.toContinuousLinearMap.hasFDerivAt.add_const _

/-- **Planar IF saltation matrix**: for reset Jacobian $D\mathcal{J} = \mathrm{diag}(0, 1)$ and
vertical threshold normal $\nabla h = (1, 0)^{\top}$ with $f^-_0 \neq 0$, the saltation matrix is
$\begin{bmatrix} f^+_0 / f^-_0 & 0 \\ (f^+_1 - f^-_1) / f^-_0 & 1 \end{bmatrix}$. -/
theorem planarIF_saltationMatrix_eq {fMinus : Fin 2 → ℝ} (fPlus : Fin 2 → ℝ)
    (hf₀ : fMinus 0 ≠ 0) :
    Dynamics.saltationMatrix (Matrix.diagonal ![0, 1]) fMinus fPlus ![1, 0] =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then fPlus 0 / fMinus 0 else 0)
        else (if j = 0 then (fPlus 1 - fMinus 1) / fMinus 0 else 1) := by
  have hdot : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ fMinus = fMinus 0 := by rw [Matrix.vec2_dotProduct]; simp
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp [Dynamics.saltationMatrix_apply, hdot, Matrix.mulVec_diagonal]; field_simp [hf₀]
  · simp [Dynamics.saltationMatrix_apply, hdot, Matrix.mulVec_diagonal]
  · simp [Dynamics.saltationMatrix_apply, hdot, Matrix.mulVec_diagonal]; ring
  · simp [Dynamics.saltationMatrix_apply, hdot, Matrix.mulVec_diagonal]

/-! #### 2(e). PWL Morris–Lecar Model (Continuous Four-Piece, Three Switching Manifolds) -/

/-- Three-piece continuous PWL $v$-nullcline function $\rho(v)$ of the PWL Morris–Lecar model. -/
noncomputable def morrisLecarRho (a v : ℝ) : ℝ :=
  if v < a / 2 then -v else if v ≤ (1 + a) / 2 then v - a else 1 - v
theorem morrisLecarRho_def (a v : ℝ) : morrisLecarRho a v =
    if v < a / 2 then -v else if v ≤ (1 + a) / 2 then v - a else 1 - v := by rfl

/-- Two-piece continuous PWL recovery rate $g(v, w)$ across $v = b$. -/
noncomputable def morrisLecarG (γ₁ γ₂ b bstar v w : ℝ) : ℝ :=
  if v < b then (v - γ₁ * w + bstar * γ₁ - b) / γ₁ else (v - γ₂ * w + bstar * γ₂ - b) / γ₂
theorem morrisLecarG_def (γ₁ γ₂ b bstar v w : ℝ) : morrisLecarG γ₁ γ₂ b bstar v w =
    if v < b then (v - γ₁ * w + bstar * γ₁ - b) / γ₁
    else (v - γ₂ * w + bstar * γ₂ - b) / γ₂ := by rfl

/-- **Global continuity of $\rho(v)$**: `morrisLecarRho a` is continuous on $\mathbb{R}$. -/
theorem continuous_morrisLecarRho (a : ℝ) : Continuous (morrisLecarRho a) := by
  have heq : morrisLecarRho a = fun v ↦ max (-v) (min (v - a) (1 - v)) := by
    ext v; rw [morrisLecarRho_def]; split_ifs with h1 h2
    · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  rw [heq]
  exact continuous_id.neg.max ((continuous_id.sub continuous_const).min
    (continuous_const.sub continuous_id))

/-- **Global continuity of $g(v, w)$**: for $\gamma_1 \neq 0$ and $\gamma_2 \neq 0$,
$(v, w) \mapsto g(v, w)$ is continuous on $\mathbb{R}^2$. -/
theorem continuous_morrisLecarG {γ₁ γ₂ : ℝ} (b bstar : ℝ) (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) :
    Continuous fun p : ℝ × ℝ ↦ morrisLecarG γ₁ γ₂ b bstar p.1 p.2 := by
  have heq : (fun p : ℝ × ℝ ↦ morrisLecarG γ₁ γ₂ b bstar p.1 p.2) =
      fun p : ℝ × ℝ ↦ if b ≤ p.1 then (p.1 - γ₂ * p.2 + bstar * γ₂ - b) / γ₂
        else (p.1 - γ₁ * p.2 + bstar * γ₁ - b) / γ₁ := by
    ext p; rw [morrisLecarG_def]; by_cases h : p.1 < b
    · simp [h, not_le.mpr h]
    · simp [h, not_lt.mp h]
  rw [heq]
  have hc₁ : Continuous fun p : ℝ × ℝ ↦ (p.1 - γ₁ * p.2 + bstar * γ₁ - b) / γ₁ :=
    (((continuous_fst.sub (continuous_const.mul continuous_snd)).add continuous_const).sub
      continuous_const).div_const γ₁
  have hc₂ : Continuous fun p : ℝ × ℝ ↦ (p.1 - γ₂ * p.2 + bstar * γ₂ - b) / γ₂ :=
    (((continuous_fst.sub (continuous_const.mul continuous_snd)).add continuous_const).sub
      continuous_const).div_const γ₂
  refine Continuous.if_le hc₂ hc₁ continuous_const continuous_fst fun p hp ↦ ?_
  rw [← hp]; field_simp [hγ₁, hγ₂]; ring

/-- Full planar vector field $((\rho(v) - w + I)/C, g(v, w))^{\top}$ of PWL Morris–Lecar. -/
noncomputable def morrisLecarField (C I a γ₁ γ₂ b bstar : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(morrisLecarRho a (x 0) - x 1 + I) / C, morrisLecarG γ₁ γ₂ b bstar (x 0) (x 1)]
theorem morrisLecarField_def (C I a γ₁ γ₂ b bstar : ℝ) (x : Fin 2 → ℝ) :
    morrisLecarField C I a γ₁ γ₂ b bstar x =
      ![(morrisLecarRho a (x 0) - x 1 + I) / C, morrisLecarG γ₁ γ₂ b bstar (x 0) (x 1)] := by rfl

/-- Upper voltage region $R_1 = \{x \in \mathbb{R}^2 \mid v > (1 + a)/2\}$. -/
def morrisLecarR1 (a : ℝ) : Set (Fin 2 → ℝ) := {x | (1 + a) / 2 < x 0}
theorem morrisLecarR1_def (a : ℝ) : morrisLecarR1 a = {x | (1 + a) / 2 < x 0} := by rfl
@[simp, grind =]
theorem mem_morrisLecarR1_iff {a : ℝ} {x : Fin 2 → ℝ} :
    x ∈ morrisLecarR1 a ↔ (1 + a) / 2 < x 0 := by rfl

/-- Upper-middle voltage region $R_2 = \{x \in \mathbb{R}^2 \mid b < v < (1 + a)/2\}$. -/
def morrisLecarR2 (a b : ℝ) : Set (Fin 2 → ℝ) := {x | b < x 0 ∧ x 0 < (1 + a) / 2}
theorem morrisLecarR2_def (a b : ℝ) :
    morrisLecarR2 a b = {x | b < x 0 ∧ x 0 < (1 + a) / 2} := by rfl
@[simp, grind =]
theorem mem_morrisLecarR2_iff {a b : ℝ} {x : Fin 2 → ℝ} :
    x ∈ morrisLecarR2 a b ↔ b < x 0 ∧ x 0 < (1 + a) / 2 := by rfl

/-- Lower-middle voltage region $R_3 = \{x \in \mathbb{R}^2 \mid a/2 < v < b\}$. -/
def morrisLecarR3 (a b : ℝ) : Set (Fin 2 → ℝ) := {x | a / 2 < x 0 ∧ x 0 < b}
theorem morrisLecarR3_def (a b : ℝ) : morrisLecarR3 a b = {x | a / 2 < x 0 ∧ x 0 < b} := by rfl
@[simp, grind =]
theorem mem_morrisLecarR3_iff {a b : ℝ} {x : Fin 2 → ℝ} :
    x ∈ morrisLecarR3 a b ↔ a / 2 < x 0 ∧ x 0 < b := by rfl

/-- First-piece matrix $A_1$ (orbit piece 1 in $R_2$) of PWL Morris–Lecar. -/
noncomputable def morrisLecarA1 (C γ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
  if i = 0 then (if j = 0 then 1 / C else -1 / C) else (if j = 0 then 1 / γ₂ else -1)
theorem morrisLecarA1_def (C γ₂ : ℝ) : morrisLecarA1 C γ₂ = Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 / C else -1 / C) else (if j = 0 then 1 / γ₂ else -1) := by rfl

/-- Second-piece matrix $A_2$ (orbit piece 2 in $R_1$) of PWL Morris–Lecar. -/
noncomputable def morrisLecarA2 (C γ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
  if i = 0 then (if j = 0 then -1 / C else -1 / C) else (if j = 0 then 1 / γ₂ else -1)
theorem morrisLecarA2_def (C γ₂ : ℝ) : morrisLecarA2 C γ₂ = Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then -1 / C else -1 / C) else (if j = 0 then 1 / γ₂ else -1) := by rfl

/-- Third-piece matrix $A_3 = A_1$ (orbit piece 3 in $R_2$) of PWL Morris–Lecar. -/
noncomputable def morrisLecarA3 (C γ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := morrisLecarA1 C γ₂
theorem morrisLecarA3_def (C γ₂ : ℝ) : morrisLecarA3 C γ₂ = morrisLecarA1 C γ₂ := by rfl

/-- Fourth-piece matrix $A_4$ (orbit piece 4 in $R_3$) of PWL Morris–Lecar. -/
noncomputable def morrisLecarA4 (C γ₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
  if i = 0 then (if j = 0 then 1 / C else -1 / C) else (if j = 0 then 1 / γ₁ else -1)
theorem morrisLecarA4_def (C γ₁ : ℝ) : morrisLecarA4 C γ₁ = Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 / C else -1 / C) else (if j = 0 then 1 / γ₁ else -1) := by rfl

/-- First-piece vector $b_1 = ((I - a)/C, b^* - b/\gamma_2)^{\top}$ of PWL Morris–Lecar. -/
noncomputable def morrisLecarB1 (C I a b bstar γ₂ : ℝ) : Fin 2 → ℝ := ![(I - a) / C, bstar - b / γ₂]
theorem morrisLecarB1_def (C I a b bstar γ₂ : ℝ) :
    morrisLecarB1 C I a b bstar γ₂ = ![(I - a) / C, bstar - b / γ₂] := by rfl

/-- Second-piece vector $b_2 = ((1 + I)/C, b^* - b/\gamma_2)^{\top}$ of PWL Morris–Lecar. -/
noncomputable def morrisLecarB2 (C I b bstar γ₂ : ℝ) : Fin 2 → ℝ := ![(1 + I) / C, bstar - b / γ₂]
theorem morrisLecarB2_def (C I b bstar γ₂ : ℝ) :
    morrisLecarB2 C I b bstar γ₂ = ![(1 + I) / C, bstar - b / γ₂] := by rfl

/-- Third-piece vector $b_3 = b_1$ of PWL Morris–Lecar. -/
noncomputable def morrisLecarB3 (C I a b bstar γ₂ : ℝ) : Fin 2 → ℝ := morrisLecarB1 C I a b bstar γ₂
theorem morrisLecarB3_def (C I a b bstar γ₂ : ℝ) :
    morrisLecarB3 C I a b bstar γ₂ = morrisLecarB1 C I a b bstar γ₂ := by rfl

/-- Fourth-piece vector $b_4 = ((I - a)/C, b^* - b/\gamma_1)^{\top}$ of PWL Morris–Lecar. -/
noncomputable def morrisLecarB4 (C I a b bstar γ₁ : ℝ) : Fin 2 → ℝ := ![(I - a) / C, bstar - b / γ₁]
theorem morrisLecarB4_def (C I a b bstar γ₁ : ℝ) :
    morrisLecarB4 C I a b bstar γ₁ = ![(I - a) / C, bstar - b / γ₁] := by rfl

/-- **Morris–Lecar affine reduction on $R_1 = \{v > (1 + a)/2\}$**: when $C \neq 0$,
$b < (1 + a)/2$, and $\gamma_2 \neq 0$, the ODE vector field equals $A_2 x + b_2$. -/
theorem morrisLecarField_eq_on_R1 {C I a γ₁ γ₂ b bstar : ℝ} {x : Fin 2 → ℝ}
    (hC : C ≠ 0) (hb_hi : b < (1 + a) / 2) (hγ₂ : γ₂ ≠ 0) (hx : x ∈ morrisLecarR1 a) :
    morrisLecarField C I a γ₁ γ₂ b bstar x =
      morrisLecarA2 C γ₂ *ᵥ x + morrisLecarB2 C I b bstar γ₂ := by
  rw [mem_morrisLecarR1_iff] at hx
  have h1 : ¬ x 0 < a / 2 := by linarith
  have h2 : ¬ x 0 ≤ (1 + a) / 2 := not_le.mpr hx
  have h3 : ¬ x 0 < b := by linarith
  rw [vec2_eq_iff, morrisLecarField_def]
  simp only [morrisLecarRho_def, morrisLecarG_def, h1, h2, h3, ↓reduceIte, morrisLecarA2_def,
    morrisLecarB2_def, Pi.add_apply, mulVec_finTwo_zero, mulVec_finTwo_one, Matrix.of_apply,
    Fin.isValue, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by field_simp [hC]; ring, by field_simp [hγ₂]; ring⟩

/-- **Morris–Lecar affine reduction on $R_2 = \{b < v < (1 + a)/2\}$**: when $C \neq 0$,
$a/2 < b$, and $\gamma_2 \neq 0$, the ODE vector field equals $A_1 x + b_1 = A_3 x + b_3$. -/
theorem morrisLecarField_eq_on_R2 {C I a γ₁ γ₂ b bstar : ℝ} {x : Fin 2 → ℝ}
    (hC : C ≠ 0) (hb_lo : a / 2 < b) (hγ₂ : γ₂ ≠ 0) (hx : x ∈ morrisLecarR2 a b) :
    morrisLecarField C I a γ₁ γ₂ b bstar x =
      morrisLecarA1 C γ₂ *ᵥ x + morrisLecarB1 C I a b bstar γ₂ ∧
    morrisLecarField C I a γ₁ γ₂ b bstar x =
      morrisLecarA3 C γ₂ *ᵥ x + morrisLecarB3 C I a b bstar γ₂ := by
  rw [mem_morrisLecarR2_iff] at hx
  have h1 : ¬ x 0 < a / 2 := by linarith
  have h2 : x 0 ≤ (1 + a) / 2 := hx.2.le
  have h3 : ¬ x 0 < b := not_lt.mpr hx.1.le
  have hA1 : morrisLecarField C I a γ₁ γ₂ b bstar x =
      morrisLecarA1 C γ₂ *ᵥ x + morrisLecarB1 C I a b bstar γ₂ := by
    rw [vec2_eq_iff, morrisLecarField_def]
    simp only [morrisLecarRho_def, morrisLecarG_def, h1, h2, h3, ↓reduceIte, morrisLecarA1_def,
      morrisLecarB1_def, Pi.add_apply, mulVec_finTwo_zero, mulVec_finTwo_one, Matrix.of_apply,
      Fin.isValue, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by field_simp [hC]; ring, by field_simp [hγ₂]; ring⟩
  exact ⟨hA1, by rw [morrisLecarA3_def, morrisLecarB3_def, hA1]⟩

/-- **Morris–Lecar affine reduction on $R_3 = \{a/2 < v < b\}$**: when $C \neq 0$,
$b < (1 + a)/2$, and $\gamma_1 \neq 0$, the ODE vector field equals $A_4 x + b_4$. -/
theorem morrisLecarField_eq_on_R3 {C I a γ₁ γ₂ b bstar : ℝ} {x : Fin 2 → ℝ}
    (hC : C ≠ 0) (hb_hi : b < (1 + a) / 2) (hγ₁ : γ₁ ≠ 0) (hx : x ∈ morrisLecarR3 a b) :
    morrisLecarField C I a γ₁ γ₂ b bstar x =
      morrisLecarA4 C γ₁ *ᵥ x + morrisLecarB4 C I a b bstar γ₁ := by
  rw [mem_morrisLecarR3_iff] at hx
  have h1 : ¬ x 0 < a / 2 := not_lt.mpr hx.1.le
  have h2 : x 0 ≤ (1 + a) / 2 := by linarith
  have h3 : x 0 < b := hx.2
  rw [vec2_eq_iff, morrisLecarField_def]
  simp only [morrisLecarRho_def, morrisLecarG_def, h1, h2, h3, ↓reduceIte, morrisLecarA4_def,
    morrisLecarB4_def, Pi.add_apply, mulVec_finTwo_zero, mulVec_finTwo_one, Matrix.of_apply,
    Fin.isValue, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by field_simp [hC]; ring, by field_simp [hγ₁]; ring⟩

/-- Four-piece continuous PWL Morris–Lecar trajectory ($R_2 \to R_1 \to R_2 \to R_3$) starting from
$x^1(0) = (b, w_0)^{\top}$ with piece durations $T_1, T_2, T_3$ and continuity matching
$x^{\mu+1}(0) = x^{\mu}(T_\mu)$ (Appendix A, lines 2311–2332). -/
noncomputable def morrisLecarOrbit (C I a γ₁ γ₂ b bstar T₁ T₂ T₃ w₀ t : ℝ) : Fin 2 → ℝ :=
  let A₁ := morrisLecarA1 C γ₂
  let b₁ := morrisLecarB1 C I a b bstar γ₂
  let A₂ := morrisLecarA2 C γ₂
  let b₂ := morrisLecarB2 C I b bstar γ₂
  let A₄ := morrisLecarA4 C γ₁
  let b₄ := morrisLecarB4 C I a b bstar γ₁
  let x₁ := Dynamics.affineFlow A₁ b₁ T₁ ![b, w₀]
  let x₂ := Dynamics.affineFlow A₂ b₂ T₂ x₁
  let x₃ := Dynamics.affineFlow A₁ b₁ T₃ x₂
  if t ≤ T₁ then Dynamics.affineFlow A₁ b₁ t ![b, w₀]
  else if t ≤ T₁ + T₂ then Dynamics.affineFlow A₂ b₂ (t - T₁) x₁
  else if t ≤ T₁ + T₂ + T₃ then Dynamics.affineFlow A₁ b₁ (t - (T₁ + T₂)) x₂
  else Dynamics.affineFlow A₄ b₄ (t - (T₁ + T₂ + T₃)) x₃

private lemma continuous_affineFlow_shift (A : Matrix (Fin 2) (Fin 2) ℝ) (b x₀ : Fin 2 → ℝ)
    (t₀ : ℝ) : Continuous fun t ↦ Dynamics.affineFlow A b (t - t₀) x₀ :=
  continuous_iff_continuousAt.mpr fun t ↦
    ((Dynamics.hasDerivAt_affineFlow A b x₀ (t - t₀)).comp_sub_const t t₀).differentiableAt
      |>.continuousAt

/-- **Global continuity of the 4-piece Morris–Lecar orbit** across all three switching events
$t \in \{T_1, T_1 + T_2, T_1 + T_2 + T_3\}$ when $T_2, T_3 \ge 0$. -/
theorem continuous_morrisLecarOrbit (C I a γ₁ γ₂ b bstar T₁ : ℝ) {T₂ T₃ : ℝ} (hT₂ : 0 ≤ T₂)
    (hT₃ : 0 ≤ T₃) (w₀ : ℝ) :
    Continuous (morrisLecarOrbit C I a γ₁ γ₂ b bstar T₁ T₂ T₃ w₀) := by
  let A₁ := morrisLecarA1 C γ₂; let b₁ := morrisLecarB1 C I a b bstar γ₂
  let A₂ := morrisLecarA2 C γ₂; let b₂ := morrisLecarB2 C I b bstar γ₂
  let A₄ := morrisLecarA4 C γ₁; let b₄ := morrisLecarB4 C I a b bstar γ₁
  let x₁ := Dynamics.affineFlow A₁ b₁ T₁ ![b, w₀]
  let x₂ := Dynamics.affineFlow A₂ b₂ T₂ x₁
  let x₃ := Dynamics.affineFlow A₁ b₁ T₃ x₂
  have hc₁ : Continuous fun t ↦ Dynamics.affineFlow A₁ b₁ t ![b, w₀] := by
    simpa using continuous_affineFlow_shift A₁ b₁ ![b, w₀] 0
  have hc₂ := continuous_affineFlow_shift A₂ b₂ x₁ T₁
  have hc₃ := continuous_affineFlow_shift A₁ b₁ x₂ (T₁ + T₂)
  have hc₄ := continuous_affineFlow_shift A₄ b₄ x₃ (T₁ + T₂ + T₃)
  have hc₃₄ : Continuous fun t ↦ if t ≤ T₁ + T₂ + T₃ then
      Dynamics.affineFlow A₁ b₁ (t - (T₁ + T₂)) x₂ else
      Dynamics.affineFlow A₄ b₄ (t - (T₁ + T₂ + T₃)) x₃ :=
    Continuous.if_le hc₃ hc₄ continuous_id continuous_const fun t ht ↦ by
      subst ht; simp [x₃]
  have hc₂₃₄ : Continuous fun t ↦ if t ≤ T₁ + T₂ then Dynamics.affineFlow A₂ b₂ (t - T₁) x₁
      else if t ≤ T₁ + T₂ + T₃ then Dynamics.affineFlow A₁ b₁ (t - (T₁ + T₂)) x₂ else
      Dynamics.affineFlow A₄ b₄ (t - (T₁ + T₂ + T₃)) x₃ :=
    Continuous.if_le hc₂ hc₃₄ continuous_id continuous_const fun t ht ↦ by
      subst ht; simp [x₂, hT₃]
  exact Continuous.if_le hc₁ hc₂₃₄ continuous_id continuous_const fun t ht ↦ by
    subst ht; simp [hT₂]

/-- On $(0, T_1)$, `morrisLecarOrbit` solves $\dot{x} = A_1 x + b_1$. -/
theorem hasDerivAt_morrisLecarOrbit_first (C I a γ₁ γ₂ b bstar : ℝ) {T₁ T₂ T₃ w₀ t : ℝ}
    (ht : t ∈ Ioo 0 T₁) :
    HasDerivAt (morrisLecarOrbit C I a γ₁ γ₂ b bstar T₁ T₂ T₃ w₀)
      (morrisLecarA1 C γ₂ *ᵥ morrisLecarOrbit C I a γ₁ γ₂ b bstar T₁ T₂ T₃ w₀ t +
        morrisLecarB1 C I a b bstar γ₂) t := by
  have heq : morrisLecarOrbit C I a γ₁ γ₂ b bstar T₁ T₂ T₃ w₀ =ᶠ[𝓝 t]
      fun s ↦ Dynamics.affineFlow (morrisLecarA1 C γ₂) (morrisLecarB1 C I a b bstar γ₂) s
        ![b, w₀] := by
    filter_upwards [Iio_mem_nhds ht.2] with s hs; simp [morrisLecarOrbit, hs.le]
  have hval : morrisLecarOrbit C I a γ₁ γ₂ b bstar T₁ T₂ T₃ w₀ t =
      Dynamics.affineFlow (morrisLecarA1 C γ₂) (morrisLecarB1 C I a b bstar γ₂) t ![b, w₀] := by
    simp [morrisLecarOrbit, ht.2.le]
  rw [hval]
  exact (Dynamics.hasDerivAt_affineFlow _ _ ![b, w₀] t).congr_of_eventuallyEq heq

/-- On $(T_1, T_1 + T_2)$, `morrisLecarOrbit` solves $\dot{x} = A_2 x + b_2$. -/
theorem hasDerivAt_morrisLecarOrbit_second (C I a γ₁ γ₂ b bstar : ℝ) {T₁ T₂ T₃ w₀ t : ℝ}
    (ht : t ∈ Ioo T₁ (T₁ + T₂)) :
    HasDerivAt (morrisLecarOrbit C I a γ₁ γ₂ b bstar T₁ T₂ T₃ w₀)
      (morrisLecarA2 C γ₂ *ᵥ morrisLecarOrbit C I a γ₁ γ₂ b bstar T₁ T₂ T₃ w₀ t +
        morrisLecarB2 C I b bstar γ₂) t := by
  let x₁ := Dynamics.affineFlow (morrisLecarA1 C γ₂) (morrisLecarB1 C I a b bstar γ₂) T₁ ![b, w₀]
  have heq : morrisLecarOrbit C I a γ₁ γ₂ b bstar T₁ T₂ T₃ w₀ =ᶠ[𝓝 t]
      fun s ↦ Dynamics.affineFlow (morrisLecarA2 C γ₂) (morrisLecarB2 C I b bstar γ₂)
        (s - T₁) x₁ := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    simp [morrisLecarOrbit, not_le.mpr hs.1, hs.2.le, x₁]
  have hval : morrisLecarOrbit C I a γ₁ γ₂ b bstar T₁ T₂ T₃ w₀ t =
      Dynamics.affineFlow (morrisLecarA2 C γ₂) (morrisLecarB2 C I b bstar γ₂) (t - T₁) x₁ := by
    simp [morrisLecarOrbit, not_le.mpr ht.1, ht.2.le, x₁]
  rw [hval]
  exact ((Dynamics.hasDerivAt_affineFlow _ _ x₁ (t - T₁)).comp_sub_const t T₁)
    |>.congr_of_eventuallyEq heq

/-- On $(T_1 + T_2, T_1 + T_2 + T_3)$ with $0 \le T_2$, `morrisLecarOrbit` solves
$\dot{x} = A_3 x + b_3$. -/
theorem hasDerivAt_morrisLecarOrbit_third (C I a γ₁ γ₂ b bstar : ℝ) {T₁ T₂ T₃ w₀ t : ℝ}
    (hT₂ : 0 ≤ T₂) (ht : t ∈ Ioo (T₁ + T₂) (T₁ + T₂ + T₃)) :
    HasDerivAt (morrisLecarOrbit C I a γ₁ γ₂ b bstar T₁ T₂ T₃ w₀)
      (morrisLecarA3 C γ₂ *ᵥ morrisLecarOrbit C I a γ₁ γ₂ b bstar T₁ T₂ T₃ w₀ t +
        morrisLecarB3 C I a b bstar γ₂) t := by
  let x₁ := Dynamics.affineFlow (morrisLecarA1 C γ₂) (morrisLecarB1 C I a b bstar γ₂) T₁ ![b, w₀]
  let x₂ := Dynamics.affineFlow (morrisLecarA2 C γ₂) (morrisLecarB2 C I b bstar γ₂) T₂ x₁
  have heq : morrisLecarOrbit C I a γ₁ γ₂ b bstar T₁ T₂ T₃ w₀ =ᶠ[𝓝 t]
      fun s ↦ Dynamics.affineFlow (morrisLecarA3 C γ₂) (morrisLecarB3 C I a b bstar γ₂)
        (s - (T₁ + T₂)) x₂ := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have h1 : ¬ s ≤ T₁ := by linarith [hs.1]
    simp [morrisLecarOrbit, h1, not_le.mpr hs.1, hs.2.le, morrisLecarA3_def, morrisLecarB3_def,
      x₁, x₂]
  have h1 : ¬ t ≤ T₁ := by linarith [ht.1]
  have hval : morrisLecarOrbit C I a γ₁ γ₂ b bstar T₁ T₂ T₃ w₀ t =
      Dynamics.affineFlow (morrisLecarA3 C γ₂) (morrisLecarB3 C I a b bstar γ₂)
        (t - (T₁ + T₂)) x₂ := by
    simp [morrisLecarOrbit, h1, not_le.mpr ht.1, ht.2.le, morrisLecarA3_def, morrisLecarB3_def,
      x₁, x₂]
  rw [hval]
  exact ((Dynamics.hasDerivAt_affineFlow _ _ x₂ (t - (T₁ + T₂))).comp_sub_const t (T₁ + T₂))
    |>.congr_of_eventuallyEq heq

/-- On $(T_1 + T_2 + T_3, T_1 + T_2 + T_3 + T_4)$ with $0 \le T_2, T_3$, `morrisLecarOrbit`
solves $\dot{x} = A_4 x + b_4$. -/
theorem hasDerivAt_morrisLecarOrbit_fourth (C I a γ₁ γ₂ b bstar : ℝ) {T₁ T₂ T₃ T₄ w₀ t : ℝ}
    (hT₂ : 0 ≤ T₂) (hT₃ : 0 ≤ T₃) (ht : t ∈ Ioo (T₁ + T₂ + T₃) (T₁ + T₂ + T₃ + T₄)) :
    HasDerivAt (morrisLecarOrbit C I a γ₁ γ₂ b bstar T₁ T₂ T₃ w₀)
      (morrisLecarA4 C γ₁ *ᵥ morrisLecarOrbit C I a γ₁ γ₂ b bstar T₁ T₂ T₃ w₀ t +
        morrisLecarB4 C I a b bstar γ₁) t := by
  let x₁ := Dynamics.affineFlow (morrisLecarA1 C γ₂) (morrisLecarB1 C I a b bstar γ₂) T₁ ![b, w₀]
  let x₂ := Dynamics.affineFlow (morrisLecarA2 C γ₂) (morrisLecarB2 C I b bstar γ₂) T₂ x₁
  let x₃ := Dynamics.affineFlow (morrisLecarA1 C γ₂) (morrisLecarB1 C I a b bstar γ₂) T₃ x₂
  have heq : morrisLecarOrbit C I a γ₁ γ₂ b bstar T₁ T₂ T₃ w₀ =ᶠ[𝓝 t]
      fun s ↦ Dynamics.affineFlow (morrisLecarA4 C γ₁) (morrisLecarB4 C I a b bstar γ₁)
        (s - (T₁ + T₂ + T₃)) x₃ := by
    filter_upwards [Ioi_mem_nhds ht.1] with s hs
    have hs' : T₁ + T₂ + T₃ < s := Set.mem_Ioi.mp hs
    have h1 : ¬ s ≤ T₁ := by linarith
    have h2 : ¬ s ≤ T₁ + T₂ := by linarith
    simp [morrisLecarOrbit, h1, h2, not_le.mpr hs', x₁, x₂, x₃]
  have h1 : ¬ t ≤ T₁ := by linarith [ht.1]
  have h2 : ¬ t ≤ T₁ + T₂ := by linarith [ht.1]
  have hval : morrisLecarOrbit C I a γ₁ γ₂ b bstar T₁ T₂ T₃ w₀ t =
      Dynamics.affineFlow (morrisLecarA4 C γ₁) (morrisLecarB4 C I a b bstar γ₁)
        (t - (T₁ + T₂ + T₃)) x₃ := by
    simp [morrisLecarOrbit, h1, h2, not_le.mpr ht.1, x₁, x₂, x₃]
  rw [hval]
  exact ((Dynamics.hasDerivAt_affineFlow _ _ x₃ (t - (T₁ + T₂ + T₃))).comp_sub_const
    t (T₁ + T₂ + T₃)).congr_of_eventuallyEq heq

/-- **Exact 4-piece PWL Morris–Lecar periodic-orbit closing conditions (Appendix A, line 2332)**:
starting from $x^1(0) = (b, w_0)^{\top}$ with $T_1, T_2, T_3, T_4 > 0$ and $T = T_1 + T_2 + T_3 +
T_4$, `morrisLecarOrbit` hits $v = (1 + a)/2$ at $T_1$ and $T_1 + T_2$, hits $v = b$ at
$T_1 + T_2 + T_3$, and closes ($\gamma(T) = \gamma(0)$) iff $v^1(T_1) = (1 + a)/2$,
$v^2(T_2) = (1 + a)/2$, $v^3(T_3) = b$, $v^4(T_4) = b$, and $w^1(0) = w^4(T_4)$. -/
theorem morrisLecarOrbit_periodic_closing_iff (C I a γ₁ γ₂ b bstar T₁ T₂ T₃ T₄ w₀ : ℝ)
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hT₃ : 0 < T₃) (hT₄ : 0 < T₄) :
    let x₁ := Dynamics.affineFlow (morrisLecarA1 C γ₂) (morrisLecarB1 C I a b bstar γ₂) T₁ ![b, w₀]
    let x₂ := Dynamics.affineFlow (morrisLecarA2 C γ₂) (morrisLecarB2 C I b bstar γ₂) T₂ x₁
    let x₃ := Dynamics.affineFlow (morrisLecarA3 C γ₂) (morrisLecarB3 C I a b bstar γ₂) T₃ x₂
    let x₄ := Dynamics.affineFlow (morrisLecarA4 C γ₁) (morrisLecarB4 C I a b bstar γ₁) T₄ x₃
    let γ := morrisLecarOrbit C I a γ₁ γ₂ b bstar T₁ T₂ T₃ w₀
    (γ T₁ 0 = (1 + a) / 2 ∧ γ (T₁ + T₂) 0 = (1 + a) / 2 ∧
      γ (T₁ + T₂ + T₃) 0 = b ∧ γ (T₁ + T₂ + T₃ + T₄) = γ 0) ↔
      x₁ 0 = (1 + a) / 2 ∧ x₂ 0 = (1 + a) / 2 ∧ x₃ 0 = b ∧ x₄ 0 = b ∧ w₀ = x₄ 1 := by
  intro x₁ x₂ x₃ x₄ γ
  have hγ0 : γ 0 = ![b, w₀] := by simp [γ, morrisLecarOrbit, hT₁.le]
  have hγ1 : γ T₁ = x₁ := by simp [γ, morrisLecarOrbit, x₁]
  have hγ2 : γ (T₁ + T₂) = x₂ := by
    have h1 : ¬ (T₁ + T₂ ≤ T₁) := by linarith
    simp [γ, morrisLecarOrbit, h1, x₁, x₂]
  have hγ3 : γ (T₁ + T₂ + T₃) = x₃ := by
    have h1 : ¬ (T₁ + T₂ + T₃ ≤ T₁) := by linarith
    have h2 : ¬ (T₁ + T₂ + T₃ ≤ T₁ + T₂) := by linarith
    simp [γ, morrisLecarOrbit, h1, h2, morrisLecarA3_def, morrisLecarB3_def, x₁, x₂, x₃]
  have hγ4 : γ (T₁ + T₂ + T₃ + T₄) = x₄ := by
    have h1 : ¬ (T₁ + T₂ + T₃ + T₄ ≤ T₁) := by linarith
    have h2 : ¬ (T₁ + T₂ + T₃ + T₄ ≤ T₁ + T₂) := by linarith
    have h3 : ¬ (T₁ + T₂ + T₃ + T₄ ≤ T₁ + T₂ + T₃) := by linarith
    simp [γ, morrisLecarOrbit, h1, h2, h3, morrisLecarA3_def, morrisLecarB3_def, x₁, x₂, x₃, x₄]
  rw [hγ1, hγ2, hγ3, hγ4, hγ0, vec2_eq_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm (a := w₀)]

/-! ### 3. Rigorous Fréchet-Derivative Derivation of the Saltation Operator (Appendix B) -/

/-- Continuous linear functional $v \mapsto u \cdot v$ on $\mathbb{R}^m$. -/
noncomputable def dotProductCLM {m : ℕ} (u : Fin m → ℝ) : (Fin m → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ u ⬝ᵥ v, map_add' := dotProduct_add u,
      map_smul' := fun c v ↦ by simp [dotProduct_smul] }
theorem dotProductCLM_def {m : ℕ} (u : Fin m → ℝ) :
    dotProductCLM u = LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ u ⬝ᵥ v, map_add' := dotProduct_add u,
        map_smul' := fun c v ↦ by simp [dotProduct_smul] } := by rfl
@[simp, grind =]
theorem dotProductCLM_apply {m : ℕ} (u v : Fin m → ℝ) : dotProductCLM u v = u ⬝ᵥ v := by rfl

private lemma hasFDerivAt_preImpactHit {m : ℕ} {φMinus : ℝ → (Fin m → ℝ) → (Fin m → ℝ)}
    {δt : (Fin m → ℝ) → ℝ} {Dδt : (Fin m → ℝ) →L[ℝ] ℝ} {x₀ fMinus : Fin m → ℝ}
    (hφMinus : HasFDerivAt (Function.uncurry φMinus)
      ((ContinuousLinearMap.fst ℝ ℝ (Fin m → ℝ)).smulRight fMinus +
        ContinuousLinearMap.snd ℝ ℝ (Fin m → ℝ)) (0, x₀))
    (hδt₀ : δt x₀ = 0) (hδt : HasFDerivAt δt Dδt x₀) :
    HasFDerivAt (fun y ↦ φMinus (δt y) y)
      (((ContinuousLinearMap.fst ℝ ℝ (Fin m → ℝ)).smulRight fMinus +
        ContinuousLinearMap.snd ℝ ℝ (Fin m → ℝ)).comp
          (Dδt.prod (ContinuousLinearMap.id ℝ (Fin m → ℝ)))) x₀ := by
  let g₁ : (Fin m → ℝ) → ℝ × (Fin m → ℝ) := fun y ↦ (δt y, y)
  have hpair : HasFDerivAt g₁ (Dδt.prod (ContinuousLinearMap.id ℝ (Fin m → ℝ))) x₀ :=
    hδt.prodMk (hasFDerivAt_id x₀)
  have hφMinus' : HasFDerivAt (Function.uncurry φMinus)
      ((ContinuousLinearMap.fst ℝ ℝ (Fin m → ℝ)).smulRight fMinus +
        ContinuousLinearMap.snd ℝ ℝ (Fin m → ℝ)) (g₁ x₀) := by dsimp [g₁]; rwa [hδt₀]
  exact hφMinus'.comp x₀ hpair

/-- **Switching-time shift Fréchet derivative**: given $\varphi^-(0, x_0) = x_0$ with joint Fréchet
derivative $(\delta t, \delta x) \mapsto \delta t \, f^- + \delta x$ at $(0, x_0)$, $h$ with Fréchet
derivative $\delta x \mapsto \nabla h \cdot \delta x$ at $x_0$, and differentiable $\delta t$ with
$\delta t(x_0) = 0$ and $h(\varphi^-(\delta t(y), y)) = 0$ near $x_0$, transversality
$\nabla h \cdot f^- \neq 0$ implies $\delta x \mapsto -(\nabla h \cdot \delta x) /
(\nabla h \cdot f^-)$ is the Fréchet derivative of $\delta t$ at $x_0$. -/
theorem hasFDerivAt_switchingTime {m : ℕ} {φMinus : ℝ → (Fin m → ℝ) → (Fin m → ℝ)}
    {h δt : (Fin m → ℝ) → ℝ} {x₀ fMinus gradH : Fin m → ℝ} (hφMinus₀ : φMinus 0 x₀ = x₀)
    (hφMinus : HasFDerivAt (Function.uncurry φMinus)
      ((ContinuousLinearMap.fst ℝ ℝ (Fin m → ℝ)).smulRight fMinus +
        ContinuousLinearMap.snd ℝ ℝ (Fin m → ℝ)) (0, x₀))
    (hh : HasFDerivAt h (dotProductCLM gradH) x₀) (hδt₀ : δt x₀ = 0)
    (hδt_diff : DifferentiableAt ℝ δt x₀) (hsurf : ∀ᶠ y in 𝓝 x₀, h (φMinus (δt y) y) = 0)
    (htrans : gradH ⬝ᵥ fMinus ≠ 0) :
    HasFDerivAt δt ((-(gradH ⬝ᵥ fMinus)⁻¹) • dotProductCLM gradH) x₀ := by
  let Dδt : (Fin m → ℝ) →L[ℝ] ℝ := fderiv ℝ δt x₀
  have hδt : HasFDerivAt δt Dδt x₀ := hδt_diff.hasFDerivAt
  let g₂ : (Fin m → ℝ) → (Fin m → ℝ) := fun y ↦ φMinus (δt y) y
  have hhit : HasFDerivAt g₂ _ x₀ := hasFDerivAt_preImpactHit hφMinus hδt₀ hδt
  have hh' : HasFDerivAt h (dotProductCLM gradH) (g₂ x₀) := by dsimp [g₂]; rwa [hδt₀, hφMinus₀]
  have hlhs : HasFDerivAt (h ∘ g₂) _ x₀ := hh'.comp x₀ hhit
  have hrhs : HasFDerivAt (h ∘ g₂) (0 : (Fin m → ℝ) →L[ℝ] ℝ) x₀ :=
    (hasFDerivAt_const (0 : ℝ) x₀).congr_of_eventuallyEq hsurf
  have hzero := hlhs.unique hrhs
  refine hδt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hv := DFunLike.congr_fun hzero v
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    zero_apply, dotProductCLM_apply, dotProduct_add, dotProduct_smul, smul_eq_mul] at hv ⊢
  have hlin : Dδt v * (gradH ⬝ᵥ fMinus) = -(gradH ⬝ᵥ v) := by linarith
  calc
    Dδt v = Dδt v * (gradH ⬝ᵥ fMinus) / (gradH ⬝ᵥ fMinus) :=
      (mul_div_cancel_right₀ (Dδt v) htrans).symm
    _ = -(gradH ⬝ᵥ v) / (gradH ⬝ᵥ fMinus) := by rw [hlin]
    _ = -(gradH ⬝ᵥ fMinus)⁻¹ * (gradH ⬝ᵥ v) := by ring

/-- **Rigorous Fréchet-derivative derivation of the saltation operator**: under the switching-time
hypotheses with $\mathcal{J}(x_0) = x^+$, $D\mathcal{J}(x_0) = DJ$, and post-impact flow $\varphi^+$
having joint derivative $(\delta t, \delta x) \mapsto \delta t \, f^+ + \delta x$ at $(0, x^+)$,
the map $y \mapsto \varphi^+(-\delta t(y), \mathcal{J}(\varphi^-(\delta t(y), y)))$ has exact
Fréchet derivative `(Dynamics.saltationMatrix DJ fMinus fPlus gradH).mulVecLin` at $x_0$. -/
theorem hasFDerivAt_impactTransition_eq_saltationMatrix {m : ℕ}
    {φMinus φPlus : ℝ → (Fin m → ℝ) → (Fin m → ℝ)}
    {J : (Fin m → ℝ) → (Fin m → ℝ)} {DJ : Matrix (Fin m) (Fin m) ℝ}
    {h δt : (Fin m → ℝ) → ℝ} {x₀ xPlus fMinus fPlus gradH : Fin m → ℝ}
    (hφMinus₀ : φMinus 0 x₀ = x₀)
    (hφMinus : HasFDerivAt (Function.uncurry φMinus)
      ((ContinuousLinearMap.fst ℝ ℝ (Fin m → ℝ)).smulRight fMinus +
        ContinuousLinearMap.snd ℝ ℝ (Fin m → ℝ)) (0, x₀))
    (hh : HasFDerivAt h (dotProductCLM gradH) x₀) (hδt₀ : δt x₀ = 0)
    (hδt_diff : DifferentiableAt ℝ δt x₀) (hsurf : ∀ᶠ y in 𝓝 x₀, h (φMinus (δt y) y) = 0)
    (htrans : gradH ⬝ᵥ fMinus ≠ 0) (hJ₀ : J x₀ = xPlus)
    (hJ : HasFDerivAt J DJ.mulVecLin.toContinuousLinearMap x₀)
    (hφPlus : HasFDerivAt (Function.uncurry φPlus)
      ((ContinuousLinearMap.fst ℝ ℝ (Fin m → ℝ)).smulRight fPlus +
        ContinuousLinearMap.snd ℝ ℝ (Fin m → ℝ)) (0, xPlus)) :
    HasFDerivAt (fun y ↦ φPlus (-δt y) (J (φMinus (δt y) y)))
      (Dynamics.saltationMatrix DJ fMinus fPlus gradH).mulVecLin.toContinuousLinearMap x₀ := by
  have hδt := hasFDerivAt_switchingTime hφMinus₀ hφMinus hh hδt₀ hδt_diff hsurf htrans
  let Dδt : (Fin m → ℝ) →L[ℝ] ℝ := (-(gradH ⬝ᵥ fMinus)⁻¹) • dotProductCLM gradH
  let g₂ : (Fin m → ℝ) → (Fin m → ℝ) := fun y ↦ φMinus (δt y) y
  have hhit : HasFDerivAt g₂ _ x₀ := hasFDerivAt_preImpactHit hφMinus hδt₀ hδt
  have hJ' : HasFDerivAt J DJ.mulVecLin.toContinuousLinearMap (g₂ x₀) := by
    dsimp [g₂]; rwa [hδt₀, hφMinus₀]
  let g₃ : (Fin m → ℝ) → (Fin m → ℝ) := J ∘ g₂
  have hJ_hit : HasFDerivAt g₃ _ x₀ := hJ'.comp x₀ hhit
  let g₄ : (Fin m → ℝ) → ℝ × (Fin m → ℝ) := fun y ↦ (-δt y, g₃ y)
  have hpair_plus : HasFDerivAt g₄ _ x₀ := hδt.neg.prodMk hJ_hit
  have hφPlus' : HasFDerivAt (Function.uncurry φPlus)
      ((ContinuousLinearMap.fst ℝ ℝ (Fin m → ℝ)).smulRight fPlus +
        ContinuousLinearMap.snd ℝ ℝ (Fin m → ℝ)) (g₄ x₀) := by
    dsimp [g₄, g₃, g₂]; rwa [hδt₀, hφMinus₀, neg_zero, hJ₀]
  have htrans_deriv : HasFDerivAt ((Function.uncurry φPlus) ∘ g₄) _ x₀ :=
    hφPlus'.comp x₀ hpair_plus
  refine htrans_deriv.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  ext i
  have hmulVec := congrFun (Dynamics.saltationMatrix_mulVec DJ fMinus fPlus gradH v) i
  simp only [ContinuousLinearMap.comp_apply, add_apply, neg_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec_add,
    Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProductCLM_apply]
  rw [hmulVec]; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_mul_inv]
  ring

section AffineFlowJointDeriv

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- **Joint Fréchet differentiability of `Dynamics.affineFlow` at $(0, x_0)$**: the affine PWL flow
$\varphi(t, x) = \mathrm{e}^{t A} x + K(t; A) b$ satisfies $\varphi(0, x_0) = x_0$ and has joint
derivative $(\delta t, \delta x) \mapsto \delta t \, (A x_0 + b) + \delta x$ at $(0, x_0)$. -/
theorem hasFDerivAt_uncurry_affineFlow {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (b x₀ : Fin m → ℝ) :
    Dynamics.affineFlow A b 0 x₀ = x₀ ∧
    HasFDerivAt (Function.uncurry (Dynamics.affineFlow A b))
      ((ContinuousLinearMap.fst ℝ ℝ (Fin m → ℝ)).smulRight (A *ᵥ x₀ + b) +
        ContinuousLinearMap.snd ℝ ℝ (Fin m → ℝ)) (0, x₀) := by
  refine ⟨Dynamics.affineFlow_zero A b x₀, ?_⟩
  let fstCLM := ContinuousLinearMap.fst ℝ ℝ (Fin m → ℝ)
  let sndCLM := ContinuousLinearMap.snd ℝ ℝ (Fin m → ℝ)
  have hexp : HasFDerivAt (fun p : ℝ × (Fin m → ℝ) ↦ NormedSpace.exp (p.1 • A))
      (fstCLM.smulRight A) (0, x₀) := by
    have hd : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A)) A 0 := by
      simpa using hasDerivAt_exp_smul_const' A (0 : ℝ)
    exact hd.hasFDerivAt.comp (0, x₀) fstCLM.hasFDerivAt
  have hcoord (i : Fin m) : HasFDerivAt
      (fun p : ℝ × (Fin m → ℝ) ↦ (NormedSpace.exp (p.1 • A) *ᵥ p.2) i)
      (((A *ᵥ x₀) i) • fstCLM + (ContinuousLinearMap.proj (R := ℝ) i).comp sndCLM) (0, x₀) := by
    have hsum : HasFDerivAt
        (fun p : ℝ × (Fin m → ℝ) ↦ ∑ j : Fin m, NormedSpace.exp (p.1 • A) i j * p.2 j) _ (0, x₀) :=
      HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ by
        let entryCLM := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
        have he_ij : HasFDerivAt (entryCLM ∘ fun p : ℝ × (Fin m → ℝ) ↦ NormedSpace.exp (p.1 • A))
            (entryCLM.comp (fstCLM.smulRight A)) (0, x₀) := entryCLM.hasFDerivAt.comp (0, x₀) hexp
        exact he_ij.mul ((ContinuousLinearMap.proj (R := ℝ) j).comp sndCLM).hasFDerivAt
    refine hsum.congr_fderiv (ContinuousLinearMap.ext fun ⟨dt, dx⟩ ↦ ?_)
    simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      Function.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_snd',
      LinearMap.coe_toContinuousLinearMap', Matrix.entryLinearMap_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', fstCLM, sndCLM,
      zero_smul, NormedSpace.exp_zero, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct]
    rw [Finset.sum_add_distrib, Finset.sum_mul]
    have hsum_dx : (∑ j : Fin m, (if i = j then (1 : ℝ) else 0) * dx j) = dx i := by simp
    have hsum_A : (∑ j : Fin m, x₀ j * (dt * A i j)) = ∑ j : Fin m, A i j * x₀ j * dt :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_dx, hsum_A, add_comm]
  have hterm1 : HasFDerivAt (fun p : ℝ × (Fin m → ℝ) ↦ NormedSpace.exp (p.1 • A) *ᵥ p.2)
      (fstCLM.smulRight (A *ᵥ x₀) + sndCLM) (0, x₀) := by
    refine (hasFDerivAt_pi.mpr hcoord).congr_fderiv (ContinuousLinearMap.ext fun ⟨dt, dx⟩ ↦ ?_)
    ext i; simp [fstCLM, sndCLM, mul_comm]
  have hK : HasFDerivAt (fun p : ℝ × (Fin m → ℝ) ↦ Dynamics.affineIntegral A p.1 *ᵥ b)
      (fstCLM.smulRight b) (0, x₀) := by
    let L : Matrix (Fin m) (Fin m) ℝ →L[ℝ] (Fin m → ℝ) :=
      ((LinearMap.applyₗ b).comp (Matrix.mulVecBilin ℝ ℝ)).toContinuousLinearMap
    have h1 : HasDerivAt (L ∘ Dynamics.affineIntegral A) (L (NormedSpace.exp ((0 : ℝ) • A))) 0 :=
      L.hasFDerivAt.comp_hasDerivAt 0 (Dynamics.hasDerivAt_affineIntegral A 0)
    have hdK : HasDerivAt (fun t : ℝ ↦ Dynamics.affineIntegral A t *ᵥ b) b 0 :=
      h1.congr_deriv (by simp [L])
    exact hdK.hasFDerivAt.comp (0, x₀) fstCLM.hasFDerivAt
  have huncurry : Function.uncurry (Dynamics.affineFlow A b) = fun p : ℝ × (Fin m → ℝ) ↦
      NormedSpace.exp (p.1 • A) *ᵥ p.2 + Dynamics.affineIntegral A p.1 *ᵥ b := by
    ext p i; exact congrFun (Dynamics.affineFlow_def A b p.1 p.2) i
  rw [huncurry]
  refine (hterm1.add hK).congr_fderiv (ContinuousLinearMap.ext fun ⟨dt, dx⟩ ↦ ?_)
  ext i; simp [fstCLM, sndCLM, add_right_comm]

/-- **Affine-segment velocity propagation**: along $x(t) = \mathrm{affineFlow}(A, b, t, x_0)$,
the affine vector field evolves by $A x(t) + b = \mathrm{e}^{t A} (A x_0 + b)$. -/
theorem affineField_affineFlow_eq_exp_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (b x₀ : n → ℝ) (t : ℝ) :
    A *ᵥ Dynamics.affineFlow A b t x₀ + b = NormedSpace.exp (t • A) *ᵥ (A *ᵥ x₀ + b) := by
  have hcomm : A * NormedSpace.exp (t • A) = NormedSpace.exp (t • A) * A :=
    ((Commute.refl A).smul_right t).exp_right
  have hK : A * Dynamics.affineIntegral A t + 1 = NormedSpace.exp (t • A) := by
    rw [Dynamics.mul_affineIntegral_eq_exp_sub_one, sub_add_cancel]
  calc
    A *ᵥ Dynamics.affineFlow A b t x₀ + b
      = (A * NormedSpace.exp (t • A)) *ᵥ x₀ + ((A * Dynamics.affineIntegral A t + 1) *ᵥ b) := by
          rw [Dynamics.affineFlow_def, Matrix.mulVec_add, Matrix.mulVec_mulVec,
            Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, add_assoc]
    _ = NormedSpace.exp (t • A) *ᵥ (A *ᵥ x₀ + b) := by
          rw [hcomm, hK, Matrix.mulVec_add, ← Matrix.mulVec_mulVec]

end AffineFlowJointDeriv

/-! ### 4. Planar PWL Floquet Exponent Theorem (Section 2.1 & Appendix C) -/

private lemma pwlMonodromy_mulVec_chain {n : Type*} [Fintype n] [DecidableEq n] {M : ℕ}
    (A S : Fin M → Matrix n n ℝ) (T : Fin M → ℝ) (v : Fin (M + 1) → n → ℝ) (vMinus : Fin M → n → ℝ)
    (hvMinus : ∀ i : Fin M, vMinus i = NormedSpace.exp (T i • A i) *ᵥ v i.castSucc)
    (hvPlus : ∀ i : Fin M, v i.succ = S i *ᵥ vMinus i) :
    Dynamics.pwlMonodromy A S T *ᵥ v 0 = v (Fin.last M) := by
  induction M with
  | zero => simp [Dynamics.pwlMonodromy_zero]
  | succ M ih =>
    have hprev := ih (A ∘ Fin.castSucc) (S ∘ Fin.castSucc) (T ∘ Fin.castSucc)
      (v ∘ Fin.castSucc) (vMinus ∘ Fin.castSucc) (fun i ↦ hvMinus i.castSucc)
      (fun i ↦ hvPlus i.castSucc)
    simp only [Function.comp_apply, Fin.castSucc_zero] at hprev
    calc Dynamics.pwlMonodromy A S T *ᵥ v 0
      _ = S (Fin.last M) *ᵥ (NormedSpace.exp (T (Fin.last M) • A (Fin.last M)) *ᵥ
            (Dynamics.pwlMonodromy (A ∘ Fin.castSucc) (S ∘ Fin.castSucc)
              (T ∘ Fin.castSucc) *ᵥ v 0)) := by
          rw [Dynamics.pwlMonodromy_succ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = S (Fin.last M) *ᵥ vMinus (Fin.last M) := by rw [hprev, hvMinus (Fin.last M)]
      _ = v (Fin.last (M + 1)) := by rw [← hvPlus (Fin.last M), Fin.succ_last]

/-- **Periodic tangent-vector invariance (`1` is a Floquet multiplier)**: for any $M$-stage PWL
periodic orbit whose segment velocities $v^-_i = \mathrm{e}^{T_i A_i} v_i$ and saltated velocities
$v_{i+1} = S_i v^-_i$ close cyclically ($v_M = v_0$), $\Psi v_0 = v_0$. -/
theorem pwlMonodromy_mulVec_tangent {n : Type*} [Fintype n] [DecidableEq n] {M : ℕ}
    (A S : Fin M → Matrix n n ℝ) (T : Fin M → ℝ) (v : Fin (M + 1) → n → ℝ) (vMinus : Fin M → n → ℝ)
    (hvMinus : ∀ i : Fin M, vMinus i = NormedSpace.exp (T i • A i) *ᵥ v i.castSucc)
    (hvPlus : ∀ i : Fin M, v i.succ = S i *ᵥ vMinus i) (hclose : v (Fin.last M) = v 0) :
    Dynamics.pwlMonodromy A S T *ᵥ v 0 = v 0 :=
  (pwlMonodromy_mulVec_chain A S T v vMinus hvMinus hvPlus).trans hclose

private lemma charpoly_finTwo_of_mulVec_eq_self {Ψ : Matrix (Fin 2) (Fin 2) ℝ}
    {v : Fin 2 → ℝ} (hv : v ≠ 0) (hΨ : Ψ *ᵥ v = v) :
    Ψ.charpoly = (Polynomial.X - 1) * (Polynomial.X - Polynomial.C Ψ.det) := by
  have h0 : (Ψ 0 0 - 1) * v 0 + Ψ 0 1 * v 1 = 0 := by
    have := congrFun hΨ 0; rw [mulVec_finTwo_zero] at this; linarith
  have h1 : Ψ 1 0 * v 0 + (Ψ 1 1 - 1) * v 1 = 0 := by
    have := congrFun hΨ 1; rw [mulVec_finTwo_one] at this; linarith
  have hvnz : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra hboth; push Not at hboth; exact hv (vec2_eq_iff.mpr hboth)
  have hrel : (Ψ 0 0 - 1) * (Ψ 1 1 - 1) - Ψ 0 1 * Ψ 1 0 = 0 := by
    rcases hvnz with hv0 | hv1
    · exact (mul_eq_zero.mp (show ((Ψ 0 0 - 1) * (Ψ 1 1 - 1) - Ψ 0 1 * Ψ 1 0) * v 0 = 0 by
        linear_combination (Ψ 1 1 - 1) * h0 - Ψ 0 1 * h1)).resolve_right hv0
    · exact (mul_eq_zero.mp (show ((Ψ 0 0 - 1) * (Ψ 1 1 - 1) - Ψ 0 1 * Ψ 1 0) * v 1 = 0 by
        linear_combination (Ψ 0 0 - 1) * h1 - Ψ 1 0 * h0)).resolve_right hv1
  have htr : Ψ.trace = 1 + Ψ.det := by rw [Matrix.trace_fin_two, Matrix.det_fin_two]; linarith
  rw [Matrix.charpoly_fin_two, htr, map_add, map_one]; ring

/-- **Planar PWL nontrivial Floquet exponent theorem**: for a non-stationary ($v_0 \neq 0$) planar
$M$-stage PWL periodic orbit of period $T_{\mathrm{tot}} > 0$ with $\det S_i \neq 0$ and
$|\det \Psi| = \mathrm{e}^{\kappa T_{\mathrm{tot}}}$, $\chi_\Psi(X) = (X - 1)(X - \det \Psi)$ and
$\kappa = T_{\mathrm{tot}}^{-1} \sum_i (T_i \,\mathrm{tr}(A_i) + \ln |\det(S_i)|)$. -/
theorem planar_pwlFloquetExponent_of_tangent {M : ℕ} (A S : Fin M → Matrix (Fin 2) (Fin 2) ℝ)
    (T : Fin M → ℝ) (v : Fin (M + 1) → Fin 2 → ℝ) (vMinus : Fin M → Fin 2 → ℝ) {Ttot κ : ℝ}
    (hT : 0 < Ttot) (hS : ∀ i, (S i).det ≠ 0) (hv₀ : v 0 ≠ 0)
    (hvMinus : ∀ i : Fin M, vMinus i = NormedSpace.exp (T i • A i) *ᵥ v i.castSucc)
    (hvPlus : ∀ i : Fin M, v i.succ = S i *ᵥ vMinus i) (hclose : v (Fin.last M) = v 0)
    (hμ : |(Dynamics.pwlMonodromy A S T).det| = Real.exp (κ * Ttot)) :
    (Dynamics.pwlMonodromy A S T).charpoly =
      (Polynomial.X - 1) * (Polynomial.X - Polynomial.C (Dynamics.pwlMonodromy A S T).det) ∧
    κ = Ttot⁻¹ * ∑ i : Fin M, (T i * (A i).trace + Real.log |(S i).det|) := by
  have hchar := charpoly_finTwo_of_mulVec_eq_self hv₀
    (pwlMonodromy_mulVec_tangent A S T v vMinus hvMinus hvPlus hclose)
  exact ⟨hchar, Dynamics.planar_floquetExponent_eq_of_charpoly A S T hT hS hchar hμ⟩

/-- **Smooth / continuous-crossing planar Floquet exponent reduction**: when $S_i = I_2$ for all
$i$, $\kappa = T_{\mathrm{tot}}^{-1} \sum_i T_i \,\mathrm{tr}(A_i)$. -/
theorem planar_pwlFloquetExponent_smooth_of_tangent {M : ℕ}
    (A S : Fin M → Matrix (Fin 2) (Fin 2) ℝ) (T : Fin M → ℝ) (v : Fin (M + 1) → Fin 2 → ℝ)
    (vMinus : Fin M → Fin 2 → ℝ) {Ttot κ : ℝ} (hT : 0 < Ttot) (hS : ∀ i, S i = 1) (hv₀ : v 0 ≠ 0)
    (hvMinus : ∀ i : Fin M, vMinus i = NormedSpace.exp (T i • A i) *ᵥ v i.castSucc)
    (hvPlus : ∀ i : Fin M, v i.succ = S i *ᵥ vMinus i) (hclose : v (Fin.last M) = v 0)
    (hμ : |(Dynamics.pwlMonodromy A S T).det| = Real.exp (κ * Ttot)) :
    (Dynamics.pwlMonodromy A S T).charpoly =
      (Polynomial.X - 1) * (Polynomial.X - Polynomial.C (Dynamics.pwlMonodromy A S T).det) ∧
    κ = Ttot⁻¹ * ∑ i : Fin M, T i * (A i).trace :=
  ⟨charpoly_finTwo_of_mulVec_eq_self hv₀
    (pwlMonodromy_mulVec_tangent A S T v vMinus hvMinus hvPlus hclose),
   Dynamics.planar_floquetExponent_smooth_eq A S T hT hS hμ⟩

end Papers.arxiv_2308_09655
