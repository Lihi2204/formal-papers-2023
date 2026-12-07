module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sören von der Gracht, Eddie Nijholt, Bob
   Rink, "Higher order interactions lead to "reluctant" synchrony breaking", arXiv:2311.17186,
   https://arxiv.org/abs/2311.17186, DOI: https://doi.org/10.1098/rspa.2023.0945. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17186.TrigRealizations

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Classical Dyadic Reluctant Core and $O(\lambda^4)$ Augmented Realization

Formalizes Example 5.2 of Sören von der Gracht, Eddie Nijholt, and
Bob Rink, *Higher order interactions lead to "reluctant" synchrony breaking* (`arXiv:2311.17186v3`),
under standard Lean axioms:

1. **Three-slot dyadic reluctant core and five-slot extension**: constructs `ex3Core` and
`ex3ExtendedCore`, proves that setting
   $H(x, y, z, u, v; \lambda) = G(x, y, z; \lambda)$ embeds every smooth `ex3Core` parametric
   vector field as an admissible `ex3ExtendedCore` parametric vector field, and proves that the
   partial synchrony subspace $\{x \in \mathbb{R}^3 \mid x_1 = x_2\}$ (`ex3Sync12Rel`) is a robust
   polysynchrony subspace (`IsRobustSynchrony`) for both `ex3ExtendedCore` and `ex3Core`.
2. **General reluctant-core branch asymptotics and $O(\lambda^4)$ auxiliary splitting**: for any
   core curve satisfying $x_0(\lambda) = D_0 \lambda + O(\lambda^2)$,
   $x_1(\lambda), x_2(\lambda) = D_1 \lambda + O(\lambda^2)$, and
   $x_2(\lambda) - x_1(\lambda) = D_{2,1} \lambda^2 + O(\lambda^3)$ with
   $D_0, D_1, D_0 - D_1, D_{2,1} \neq 0$, proves full synchrony-breaking, pairwise orders
   $(1, 1, 2)$, order of asynchrony $\bar{p} = 4$, component orders
   $\min_i s_i = \hat{p} = \tilde{p} = 1$, and exact quartic auxiliary splitting
   $y_0(\lambda) - y_1(\lambda) \sim \lambda^4$ under `trigSliceAuxResponse`.
3. **Exact branch, local asymptotic stability, and $O(\lambda^4)$ splitting for the concrete
   quadratic core**: formalizes
   $G(X_0, X_1, X_2; \lambda) = -\frac{11}{20} X_1 + \frac{1}{4} X_2 + \frac{3}{2}\lambda X_0
   - \frac{1}{10} X_0^2$, proves local asymptotic stability of the synchronous equilibrium branch
   for all $\lambda < 0$, constructs the smooth symmetry-breaking core branch `ex3Branch` via the
   implicit function theorem with $D_0 = 33 / 2$, $D_1 = 15 / 2$, and $D_{2,1} = 162 / 11$, and
   proves that both `ex3Branch` and its augmented lift `ex3AugBranch` are exact, locally
   asymptotically stable equilibria for small $\lambda > 0$ with
   $y_0(\lambda) - y_1(\lambda) \sim \lambda^4$.

## Main declarations

- **Core and extended hypernetworks and robust synchrony**: `Hypernetwork.ex3Source`,
  `Hypernetwork.ex3Core`, `Hypernetwork.ex3HRel`, `Hypernetwork.isTypeConsistent_ex3Core`,
  `Hypernetwork.ex3Net`, `Hypernetwork.isTypeConsistent_ex3Net`,
  `Hypernetwork.ex3ExtendedSource`, `Hypernetwork.ex3ExtendedCore`,
  `Hypernetwork.ex3ExtendedHRel`, `Hypernetwork.isTypeConsistent_ex3ExtendedCore`,
  `Hypernetwork.ex3EmbedResponse`, `Hypernetwork.ex3ExtendedCore_paramScalarField_embed`,
  `Hypernetwork.ex3Sync12Rel`, `Hypernetwork.mem_polysynchronySubspace_ex3Sync12Rel_iff`,
  `Hypernetwork.isRobustSynchrony_ex3ExtendedCore`, `Hypernetwork.isRobustSynchrony_ex3Core`.
- **General reluctant-core branch invariants**: `Hypernetwork.ex3ReluctantCore_invariants`,
  `Hypernetwork.ex3ReluctantCore_puiseux_orders`.
- **Concrete quadratic realization, stability, and $O(\lambda^4)$ splitting**:
  `Hypernetwork.ex3CoreG`, `Hypernetwork.ex3CoreField`, `Hypernetwork.ex3Field`,
  `Hypernetwork.ex3SyncBranch`, `Hypernetwork.isAsympStableEquilibrium_ex3SyncBranch`,
  `Hypernetwork.ex3CoreField_eq_zero_and_ne_iff`, `Hypernetwork.ex3ReluctantW`,
  `Hypernetwork.ex3Branch`, `Hypernetwork.ex3AugBranch`, `Hypernetwork.ex3Branch_steadyState`,
  `Hypernetwork.ex3Branch_invariants`, `Hypernetwork.ex3AugBranch_asymptotics`,
  `Hypernetwork.eventually_isAsympStableEquilibrium_ex3AugBranch`.

## Source correspondence

- Section 5, Example 5.2 (`arXiv:2311.17186v3`, `main.tex`
  lines 864–973 and `examples/ex3.tex`).

## Formalization Notes

None.
-/

public section

open Filter Finset Asymptotics
open scoped ContDiff Topology BigOperators

namespace Papers.arxiv_2311_17186.Hypernetwork

private lemma fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2

private lemma eventually_pos_nhdsGT : ∀ᶠ lam : ℝ in 𝓝[>] (0 : ℝ), 0 < lam :=
  eventually_mem_nhdsWithin

private lemma tendsto_rpow_nhdsGT {r : ℝ} (hr : 0 < r) :
    Tendsto (fun lam : ℝ ↦ lam ^ r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa [Real.zero_rpow hr.ne'] using
    (Real.continuousAt_rpow_const 0 r (Or.inr hr.le)).tendsto.mono_left nhdsWithin_le_nhds

private lemma isLittleO_rpow_lt {p q : ℝ} (hpq : p < q) :
    (fun lam : ℝ ↦ lam ^ q) =o[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam ^ p) :=
  isLittleO_of_tendsto'
    (eventually_pos_nhdsGT.mono fun _ hlam h0 ↦ absurd h0 (Real.rpow_pos_of_pos hlam p).ne')
    ((tendsto_rpow_nhdsGT (sub_pos.mpr hpq)).congr' <|
      eventually_pos_nhdsGT.mono fun _ hlam ↦ Real.rpow_sub hlam q p)

/-! ### 1. Three-Slot Reluctant Core, Five-Slot Extension, and Robust Synchrony -/

section Ex3Structure

/-- Incoming slot-source table on `Fin 3` with 3 typed slots: slot `0` is
self-influence `v ↦ v`, slot `1` maps `0 ↦ 1, 1 ↦ 2, 2 ↦ 2`, and slot `2` maps `v ↦ 0`. -/
def ex3Source : Fin 3 → Fin 3 → Fin 3
  | ⟨0, _⟩ => ![0, 1, 0]
  | ⟨1, _⟩ => ![1, 2, 0]
  | ⟨2, _⟩ => ![2, 2, 0]

@[simp, grind =] theorem ex3Source_zero : ex3Source 0 = ![0, 1, 0] := by rfl
@[simp, grind =] theorem ex3Source_one : ex3Source 1 = ![1, 2, 0] := by rfl
@[simp, grind =] theorem ex3Source_two : ex3Source 2 = ![2, 2, 0] := by rfl

/-- Three-node, three-slot dyadic reluctant core hypernetwork of Example 5.2. -/
abbrev ex3Core : Hypernetwork (Fin 3) (Fin 3 × Fin 3) := slotDyadicNet ex3Source

/-- Slot-color equivalence relation on the dyadic edges of `ex3Core`. -/
abbrev ex3HRel : Setoid (Fin 3 × Fin 3) := slotHRel 3 3

/-- Type consistency of `(ex3Core, ⊤, ex3HRel)`. -/
theorem isTypeConsistent_ex3Core : ex3Core.IsTypeConsistent ⊤ ex3HRel :=
  isTypeConsistent_slotDyadicNet ex3Source

/-- Five-node order-2 augmented hypernetwork of Example 5.2 (`examples/ex3.tex`). -/
abbrev ex3Net : Hypernetwork (AugNode (Fin 3)) (AugEdge 2 (Fin 3 × Fin 3)) :=
  ex3Core.augmented (Nat.le_succ 1)

/-- Type consistency of `(ex3Net, augVRel ⊤, augHRel ex3HRel)`. -/
theorem isTypeConsistent_ex3Net : ex3Net.IsTypeConsistent (augVRel ⊤) (augHRel ex3HRel) :=
  isTypeConsistent_augmented_top isTypeConsistent_ex3Core (Nat.le_succ 1)

/-- Coordinate `0` of `ex3Core.paramScalarField` evaluates `G (![x 0, x 1, x 0], lam)`. -/
theorem ex3Core_paramScalarField_zero (G : (Fin 3 → ℝ) × ℝ → ℝ) (x : Fin 3 → ℝ)
    (lam : ℝ) :
    ex3Core.paramScalarField (slotCoreParamResponse ex3Source G) x lam 0 =
      G (![x 0, x 1, x 0], lam) := by
  rw [slotDyadicNet_paramScalarField_apply]
  exact congrArg G (Prod.ext (funext (fin3_cases rfl rfl rfl)) rfl)

/-- Coordinate `1` of `ex3Core.paramScalarField` evaluates `G (![x 1, x 2, x 0], lam)`. -/
theorem ex3Core_paramScalarField_one (G : (Fin 3 → ℝ) × ℝ → ℝ) (x : Fin 3 → ℝ)
    (lam : ℝ) :
    ex3Core.paramScalarField (slotCoreParamResponse ex3Source G) x lam 1 =
      G (![x 1, x 2, x 0], lam) := by
  rw [slotDyadicNet_paramScalarField_apply]
  exact congrArg G (Prod.ext (funext (fin3_cases rfl rfl rfl)) rfl)

/-- Coordinate `2` of `ex3Core.paramScalarField` evaluates `G (![x 2, x 2, x 0], lam)`. -/
theorem ex3Core_paramScalarField_two (G : (Fin 3 → ℝ) × ℝ → ℝ) (x : Fin 3 → ℝ)
    (lam : ℝ) :
    ex3Core.paramScalarField (slotCoreParamResponse ex3Source G) x lam 2 =
      G (![x 2, x 2, x 0], lam) := by
  rw [slotDyadicNet_paramScalarField_apply]
  exact congrArg G (Prod.ext (funext (fin3_cases rfl rfl rfl)) rfl)

/-- Extended five-slot source table on `Fin 3`, adjoining uniform incoming
arrows from node `1` (slot `3`) and from node `2` (slot `4`). -/
def ex3ExtendedSource : Fin 3 → Fin 5 → Fin 3
  | ⟨0, _⟩ => ![0, 1, 0, 1, 2]
  | ⟨1, _⟩ => ![1, 2, 0, 1, 2]
  | ⟨2, _⟩ => ![2, 2, 0, 1, 2]

@[simp, grind =] theorem ex3ExtendedSource_zero : ex3ExtendedSource 0 = ![0, 1, 0, 1, 2] := by rfl
@[simp, grind =] theorem ex3ExtendedSource_one : ex3ExtendedSource 1 = ![1, 2, 0, 1, 2] := by rfl
@[simp, grind =] theorem ex3ExtendedSource_two : ex3ExtendedSource 2 = ![2, 2, 0, 1, 2] := by rfl

/-- Extended five-slot dyadic core hypernetwork of `\label{system5fund2}`. -/
abbrev ex3ExtendedCore : Hypernetwork (Fin 3) (Fin 3 × Fin 5) := slotDyadicNet ex3ExtendedSource

/-- Slot-color equivalence relation on the dyadic edges of `ex3ExtendedCore`. -/
abbrev ex3ExtendedHRel : Setoid (Fin 3 × Fin 5) := slotHRel 3 5

/-- Type consistency of `(ex3ExtendedCore, ⊤, ex3ExtendedHRel)`. -/
theorem isTypeConsistent_ex3ExtendedCore : ex3ExtendedCore.IsTypeConsistent ⊤ ex3ExtendedHRel :=
  isTypeConsistent_slotDyadicNet ex3ExtendedSource

/-- Projection $H(x, y, z, u, v; \lambda) = G(x, y, z; \lambda)$ realizing every 3-slot core
response `G` as a 5-slot response on `ex3ExtendedCore`. -/
def ex3EmbedResponse (G : (Fin 3 → ℝ) × ℝ → ℝ) (p : (Fin 5 → ℝ) × ℝ) : ℝ :=
  G (fun c : Fin 3 ↦ p.1 ⟨c.1, by omega⟩, p.2)
theorem ex3EmbedResponse_def (G : (Fin 3 → ℝ) × ℝ → ℝ) (p : (Fin 5 → ℝ) × ℝ) :
    ex3EmbedResponse G p = G (fun c : Fin 3 ↦ p.1 ⟨c.1, by omega⟩, p.2) := by rfl
@[simp, grind =] theorem ex3EmbedResponse_apply (G : (Fin 3 → ℝ) × ℝ → ℝ) (u : Fin 5 → ℝ)
    (lam : ℝ) : ex3EmbedResponse G (u, lam) = G (fun c : Fin 3 ↦ u ⟨c.1, by omega⟩, lam) := by rfl

/-- Exact agreement of parametric vector fields when embedding `G` into `ex3ExtendedCore` via
`ex3EmbedResponse G`, together with admissibility on `ex3ExtendedCore`. -/
theorem ex3ExtendedCore_paramScalarField_embed (G : (Fin 3 → ℝ) × ℝ → ℝ) :
    ex3ExtendedCore.paramScalarField
        (slotCoreParamResponse ex3ExtendedSource (ex3EmbedResponse G)) =
      ex3Core.paramScalarField (slotCoreParamResponse ex3Source G) ∧
    (ContDiff ℝ ∞ G →
      ex3ExtendedCore.IsAdmissibleParamScalarField ⊤ ex3ExtendedHRel
        isTypeConsistent_ex3ExtendedCore
        (ex3Core.paramScalarField (slotCoreParamResponse ex3Source G))) := by
  have heq : ex3ExtendedCore.paramScalarField
      (slotCoreParamResponse ex3ExtendedSource (ex3EmbedResponse G)) =
      ex3Core.paramScalarField (slotCoreParamResponse ex3Source G) := by
    ext x lam v
    rw [slotDyadicNet_paramScalarField_apply, slotDyadicNet_paramScalarField_apply,
      ex3EmbedResponse_apply]
    exact congrArg G (Prod.ext (funext fun c ↦ by
      revert v c; refine fin3_cases ?_ ?_ ?_ <;> exact fin3_cases rfl rfl rfl) rfl)
  refine ⟨heq, fun hG ↦ heq ▸ isAdmissibleParamScalarField_slotCoreParamResponse
    ex3ExtendedSource (hG.comp (ContDiff.prodMk (contDiff_pi.mpr fun c ↦
      (contDiff_apply ℝ (fun _ : Fin 5 ↦ ℝ) ⟨c.1, by omega⟩).comp contDiff_fst) contDiff_snd))⟩

/-- Vertex equivalence relation $\{\{0\}, \{1, 2\}\}$ on `Fin 3` defining the synchrony subspace
$\{x \in \mathbb{R}^3 \mid x_1 = x_2\}$. -/
def ex3Sync12Rel : Setoid (Fin 3) where
  r i j := i = 0 ↔ j = 0
  iseqv := ⟨fun _ ↦ Iff.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
theorem ex3Sync12Rel_def (i j : Fin 3) : ex3Sync12Rel i j = (i = 0 ↔ j = 0) := by rfl
@[simp, grind =] theorem ex3Sync12Rel_iff {i j : Fin 3} : ex3Sync12Rel i j ↔ (i = 0 ↔ j = 0) := by
  rfl

/-- Membership in `polysynchronySubspace (Fin 3) ex3Sync12Rel` is equivalent to $x_1 = x_2$. -/
theorem mem_polysynchronySubspace_ex3Sync12Rel_iff {x : Fin 3 → ℝ} :
    x ∈ polysynchronySubspace (Fin 3) ex3Sync12Rel ↔ x 1 = x 2 := by
  rw [mem_polysynchronySubspace_iff]
  refine ⟨fun h ↦ h (ex3Sync12Rel_iff.mpr (by decide)), fun h12 i j hij ↦ ?_⟩
  rw [ex3Sync12Rel_iff] at hij; revert i j hij
  refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;> intro hij
  all_goals first | rfl | exact h12 | exact h12.symm | (exfalso; revert hij; decide)

private lemma slotIncomingEquiv_symm_eq {n m : ℕ} (src : Fin n → Fin m → Fin n) (v : Fin n)
    (e : (slotDyadicNet src).IncomingEdge v) : (slotIncomingEquiv src v).symm e = e.1.2 := by
  have h := congrArg (fun z : (slotDyadicNet src).IncomingEdge v ↦ z.1.2)
    ((slotIncomingEquiv src v).apply_symm_apply e)
  simpa only [slotIncomingEquiv_apply] using h

/-- `{x₁ = x₂}` is a robust synchrony subspace for the 5-slot extended core `ex3ExtendedCore`. -/
theorem isRobustSynchrony_ex3ExtendedCore :
    ex3ExtendedCore.IsRobustSynchrony ⊤ ex3ExtendedHRel isTypeConsistent_ex3ExtendedCore
      ex3Sync12Rel := by
  refine isRobustSynchrony_of_incoming_equiv (fun _ _ _ ↦ trivial) fun v w hvw ↦
    ⟨(slotIncomingEquiv ex3ExtendedSource v).symm.trans (slotIncomingEquiv ex3ExtendedSource w),
      fun e ↦ slotHRel_iff.mpr (by
        simp [slotIncomingEquiv_apply, slotIncomingEquiv_symm_eq]),
      fun e ↦ ?_⟩
  obtain ⟨c, rfl⟩ := (slotIncomingEquiv ex3ExtendedSource v).surjective e
  intro _
  have hsrc : ∀ e i, ex3ExtendedCore.source e i = ex3ExtendedSource e.1 e.2 := fun _ _ ↦ rfl
  simp only [hsrc, Equiv.trans_apply, Equiv.symm_apply_apply, slotIncomingEquiv_apply,
    ex3Sync12Rel_iff] at hvw ⊢
  revert v w hvw c; decide

/-- `{x₁ = x₂}` is a robust synchrony subspace for the 3-slot core `ex3Core`. -/
theorem isRobustSynchrony_ex3Core :
    ex3Core.IsRobustSynchrony ⊤ ex3HRel isTypeConsistent_ex3Core ex3Sync12Rel := by
  refine isRobustSynchrony_of_incoming_equiv (fun _ _ _ ↦ trivial) fun v w hvw ↦
    ⟨(slotIncomingEquiv ex3Source v).symm.trans (slotIncomingEquiv ex3Source w),
      fun e ↦ slotHRel_iff.mpr (by simp [slotIncomingEquiv_apply, slotIncomingEquiv_symm_eq]),
      fun e ↦ ?_⟩
  obtain ⟨c, rfl⟩ := (slotIncomingEquiv ex3Source v).surjective e
  intro _
  have hsrc : ∀ e i, ex3Core.source e i = ex3Source e.1 e.2 := fun _ _ ↦ rfl
  simp only [hsrc, Equiv.trans_apply, Equiv.symm_apply_apply, slotIncomingEquiv_apply,
    ex3Sync12Rel_iff] at hvw ⊢
  revert v w hvw c; decide

end Ex3Structure

/-! ### 2. General Reluctant-Core Branch Asymptotics and $O(\lambda^4)$ Auxiliary Splitting -/

section Ex3GeneralBranch

/-- Along any reluctant-core curve satisfying `\label{branches5cnetwork}` and
`\label{branches5cnetwork-2}` with $D_0, D_1, D_0 - D_1, D_{2,1} \neq 0$, the branch is fully
synchrony-breaking with pairwise orders $(1, 1, 2)$, order of asynchrony $\bar{p} = 4$, and exact
quartic auxiliary splitting $y_0(\lambda) - y_1(\lambda) \sim \lambda^4$ under
`trigSliceAuxResponse`. -/
theorem ex3ReluctantCore_invariants {x : ℝ → Fin 3 → ℝ} {D₀ D₁ D₂₁ : ℝ}
    (hD₀ : D₀ ≠ 0) (hD₁ : D₁ ≠ 0) (hD₀₁ : D₀ ≠ D₁) (hD₂₁ : D₂₁ ≠ 0)
    (hx0 : (fun lam ↦ x lam 0 - D₀ * lam) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (2 : ℝ)))
    (hx1 : (fun lam ↦ x lam 1 - D₁ * lam) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (2 : ℝ)))
    (hx2 : (fun lam ↦ x lam 2 - D₁ * lam) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (2 : ℝ)))
    (hx21 : (fun lam ↦ (x lam 2 - x lam 1) - D₂₁ * lam ^ 2) =O[𝓝[>] (0 : ℝ)]
      (fun lam ↦ lam ^ (3 : ℝ))) :
    IsFullySyncBreaking x ∧
      HasAsymptoticPower (fun lam ↦ x lam 0) 1 ∧
      HasAsymptoticPower (fun lam ↦ x lam 1) 1 ∧
      HasAsymptoticPower (fun lam ↦ x lam 2) 1 ∧
      pairOrder x 1 0 = 1 ∧
      pairOrder x 2 0 = 1 ∧
      pairOrder x 2 1 = 2 ∧
      asynchronyOrder x = 4 ∧
      HasAsymptoticPower
        (fun lam ↦ trigEquilY0 (x lam) lam - trigEquilY1 (x lam) lam) 4 := by
  have ho1_2 := isLittleO_rpow_lt (by norm_num : (1 : ℝ) < 2)
  have ho2_3 := isLittleO_rpow_lt (by norm_num : (2 : ℝ) < 3)
  have hp0 : HasAsymptoticPower (fun lam ↦ x lam 0) 1 :=
    ⟨D₀, hD₀, (hx0.trans_isLittleO ho1_2).congr'
      (eventually_pos_nhdsGT.mono fun _ _ ↦ by simp [Real.rpow_one]) EventuallyEq.rfl⟩
  have hp1 : HasAsymptoticPower (fun lam ↦ x lam 1) 1 :=
    ⟨D₁, hD₁, (hx1.trans_isLittleO ho1_2).congr'
      (eventually_pos_nhdsGT.mono fun _ _ ↦ by simp [Real.rpow_one]) EventuallyEq.rfl⟩
  have hp2 : HasAsymptoticPower (fun lam ↦ x lam 2) 1 :=
    ⟨D₁, hD₁, (hx2.trans_isLittleO ho1_2).congr'
      (eventually_pos_nhdsGT.mono fun _ _ ↦ by simp [Real.rpow_one]) EventuallyEq.rfl⟩
  have hD₁₀ : D₁ - D₀ ≠ 0 := sub_ne_zero.mpr hD₀₁.symm
  have hp10 : HasAsymptoticPower (fun lam ↦ x lam 1 - x lam 0) 1 :=
    ⟨D₁ - D₀, hD₁₀, ((hx1.sub hx0).trans_isLittleO ho1_2).congr'
      (eventually_pos_nhdsGT.mono fun _ _ ↦ by simp only [Real.rpow_one]; ring) EventuallyEq.rfl⟩
  have hp20 : HasAsymptoticPower (fun lam ↦ x lam 2 - x lam 0) 1 :=
    ⟨D₁ - D₀, hD₁₀, ((hx2.sub hx0).trans_isLittleO ho1_2).congr'
      (eventually_pos_nhdsGT.mono fun _ _ ↦ by simp only [Real.rpow_one]; ring) EventuallyEq.rfl⟩
  have hp21 : HasAsymptoticPower (fun lam ↦ x lam 2 - x lam 1) 2 :=
    ⟨D₂₁, hD₂₁, (hx21.trans_isLittleO ho2_3).congr'
      (eventually_pos_nhdsGT.mono fun _ _ ↦ by simp) EventuallyEq.rfl⟩
  have hfsb : IsFullySyncBreaking x := by
    refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;> intro hji
    all_goals first | omega | exact ⟨1, one_pos, hp10⟩ | exact ⟨1, one_pos, hp20⟩ |
      exact ⟨2, two_pos, hp21⟩
  have ho10 := pairOrder_eq_of_hasAsymptoticPower one_pos hp10
  have ho20 := pairOrder_eq_of_hasAsymptoticPower one_pos hp20
  have ho21 := pairOrder_eq_of_hasAsymptoticPower two_pos hp21
  have hasync : asynchronyOrder x = 4 := by
    rw [asynchronyOrder_def, Fin.sum_univ_three, show Finset.Iio (0 : Fin 3) = ∅ by decide,
      show Finset.Iio (1 : Fin 3) = {0} by decide, show Finset.Iio (2 : Fin 3) = {0, 1} by decide,
      Finset.sum_empty, Finset.sum_singleton, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
      ho10, ho20, ho21]
    norm_num
  have hx_O1 : ∀ i : Fin 3, (fun lam ↦ x lam i) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (1 : ℝ)) :=
    fin3_cases hp0.isBigO hp1.isBigO hp2.isBigO
  have hvand : HasAsymptoticPower
      (fun lam ↦ 264 * ((x lam 1 - x lam 0) * (x lam 2 - x lam 0) * (x lam 2 - x lam 1))) 4 := by
    simpa [show (1 : ℝ) + 1 + 2 = 4 by norm_num] using
      ((hp10.mul hp20).mul hp21).const_mul (by norm_num : (264 : ℝ) ≠ 0)
  have hrem_o4 := (trigEquilY_diff_sub_vandermonde_isBigO_reluctant hx_O1 hp21.isBigO)
    |>.trans_isLittleO (isLittleO_rpow_lt (by norm_num : (4 : ℝ) < 3 * 1 + 2))
  exact ⟨hfsb, hp0, hp1, hp2, ho10, ho20, ho21, hasync,
    ((HasAsymptoticPower.congr_add_isLittleO hrem_o4).mpr hvand).congr_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by ring)⟩

/-- Component-order invariants $\min_i s_i = \hat{p} = \tilde{p} = 1$ for any Puiseux branch
satisfying the reluctant-core asymptotics of `ex3ReluctantCore_invariants`. -/
theorem ex3ReluctantCore_puiseux_orders {x : ℝ → Fin 3 → ℝ}
    (hfsb : IsFullySyncBreaking x) (hA : HasPuiseuxAnsatz x)
    (hp0 : HasAsymptoticPower (fun lam ↦ x lam 0) 1)
    (hp1 : HasAsymptoticPower (fun lam ↦ x lam 1) 1)
    (hp2 : HasAsymptoticPower (fun lam ↦ x lam 2) 1) :
    minCompOrder x = 1 ∧ paperHatOrder x = 1 ∧ genericComponentOrder x = 1 := by
  have hc : ∀ i : Fin 3, compOrder x i = ((1 : ℝ) : WithTop ℝ) :=
    fin3_cases (compOrder_eq_coe_of_hasAsymptoticPower one_pos hp0)
      (compOrder_eq_coe_of_hasAsymptoticPower one_pos hp1)
      (compOrder_eq_coe_of_hasAsymptoticPower one_pos hp2)
  obtain ⟨i, hi⟩ := exists_compOrder_eq_minCompOrder (by decide) hfsb hA
  have hmin : minCompOrder x = 1 := (WithTop.coe_inj.mp ((hc i).symm.trans hi)).symm
  have hhat : paperHatOrder x = 1 := by rw [paperHatOrder_def, hmin]; simp
  have hgen : genericComponentOrder x = 1 :=
    (genericComponentOrder_eq_paperHatOrder_of_one_le (by decide) hfsb hA (by linarith)).trans hhat
  exact ⟨hmin, hhat, hgen⟩

end Ex3GeneralBranch

/-! ### 3. Concrete Realization, Implicit Branch, Local Stability, and $O(\lambda^4)$ Splitting -/

section Ex3ConcreteRealization

/-- Concrete quadratic 3-slot core response of Example 5.2 (`main.tex` line 970):
$G(X_0, X_1, X_2; \lambda) = -\frac{11}{20} X_1 + \frac{1}{4} X_2 + \frac{3}{2}\lambda X_0
- \frac{1}{10} X_0^2$. -/
noncomputable def ex3CoreG (p : (Fin 3 → ℝ) × ℝ) : ℝ :=
  -(11 / 20) * p.1 1 + (1 / 4) * p.1 2 + (3 / 2) * p.2 * p.1 0 - (1 / 10) * (p.1 0) ^ 2
theorem ex3CoreG_def (p : (Fin 3 → ℝ) × ℝ) :
    ex3CoreG p = -(11 / 20) * p.1 1 + (1 / 4) * p.1 2 + (3 / 2) * p.2 * p.1 0 -
      (1 / 10) * (p.1 0) ^ 2 := by rfl
@[simp, grind =] theorem ex3CoreG_apply (u : Fin 3 → ℝ) (lam : ℝ) :
    ex3CoreG (u, lam) = -(11 / 20) * u 1 + (1 / 4) * u 2 + (3 / 2) * lam * u 0 -
      (1 / 10) * (u 0) ^ 2 := by rfl

/-- Joint `ContDiff ℝ ∞` smoothness of `ex3CoreG`. -/
theorem contDiff_ex3CoreG : ContDiff ℝ ∞ ex3CoreG := by unfold ex3CoreG; fun_prop

/-- Parametric scalar vector field on `ex3Core` induced by `ex3CoreG`. -/
noncomputable def ex3CoreField (x : Fin 3 → ℝ) (lam : ℝ) : Fin 3 → ℝ :=
  ex3Core.paramScalarField (slotCoreParamResponse ex3Source ex3CoreG) x lam
theorem ex3CoreField_def (x : Fin 3 → ℝ) (lam : ℝ) :
    ex3CoreField x lam =
      ex3Core.paramScalarField (slotCoreParamResponse ex3Source ex3CoreG) x lam := by rfl

@[simp, grind =] theorem ex3CoreField_zero_apply (x : Fin 3 → ℝ) (lam : ℝ) :
    ex3CoreField x lam 0 =
      -(11 / 20) * x 1 + (1 / 4) * x 0 + (3 / 2) * lam * x 0 - (1 / 10) * (x 0) ^ 2 := by
  rw [ex3CoreField_def, ex3Core_paramScalarField_zero, ex3CoreG_apply]; rfl
@[simp, grind =] theorem ex3CoreField_one_apply (x : Fin 3 → ℝ) (lam : ℝ) :
    ex3CoreField x lam 1 =
      -(11 / 20) * x 2 + (1 / 4) * x 0 + (3 / 2) * lam * x 1 - (1 / 10) * (x 1) ^ 2 := by
  rw [ex3CoreField_def, ex3Core_paramScalarField_one, ex3CoreG_apply]; rfl
@[simp, grind =] theorem ex3CoreField_two_apply (x : Fin 3 → ℝ) (lam : ℝ) :
    ex3CoreField x lam 2 =
      -(11 / 20) * x 2 + (1 / 4) * x 0 + (3 / 2) * lam * x 2 - (1 / 10) * (x 2) ^ 2 := by
  rw [ex3CoreField_def, ex3Core_paramScalarField_two, ex3CoreG_apply]; rfl

/-- Admissibility of `ex3CoreField` on `ex3Core`. -/
theorem isAdmissibleParamScalarField_ex3CoreField :
    ex3Core.IsAdmissibleParamScalarField ⊤ ex3HRel isTypeConsistent_ex3Core ex3CoreField :=
  isAdmissibleParamScalarField_slotCoreParamResponse ex3Source contDiff_ex3CoreG

/-- Five-node augmented parametric vector field on `ex3Net` built from `ex3CoreG` and
`trigSliceAuxResponse`. -/
noncomputable def ex3Field : (AugNode (Fin 3) → ℝ) → ℝ → (AugNode (Fin 3) → ℝ) :=
  augParamScalarField ex3Core (Nat.le_succ 1) id (slotCoreParamResponse ex3Source ex3CoreG)
    trigSliceAuxResponse
theorem ex3Field_def : ex3Field = augParamScalarField ex3Core (Nat.le_succ 1) id
    (slotCoreParamResponse ex3Source ex3CoreG) trigSliceAuxResponse := by rfl

/-- Admissibility of `ex3Field` on `ex3Net`. -/
theorem isAdmissibleParamScalarField_ex3Field :
    ex3Net.IsAdmissibleParamScalarField (augVRel ⊤) (augHRel ex3HRel) isTypeConsistent_ex3Net
      ex3Field :=
  isAdmissibleParamScalarField_augParamScalarField isTypeConsistent_ex3Core (Nat.le_succ 1)
    (fun _ _ ↦ trivial)
    (isParamScalarSymmetricResponse_slotCoreParamResponse ex3Source ex3CoreG)
    (isSmoothParamScalarResponse_slotCoreParamResponse ex3Source contDiff_ex3CoreG)
    isHalfPermInvariant_trigSliceAuxResponse contDiff_trigSliceAuxResponse

/-- Exact algebraic reduction of steady states of `ex3CoreField` outside `{x₁ = x₂}`:
$x_1 = 15\lambda - x_2$ and $x_0 = \frac{11}{5} x_2 - 6\lambda x_2 + \frac{2}{5} x_2^2$. -/
theorem ex3CoreField_eq_zero_and_ne_iff {x : Fin 3 → ℝ} {lam : ℝ} :
    ex3CoreField x lam = 0 ∧ x 1 ≠ x 2 ↔
      x 1 = 15 * lam - x 2 ∧
        x 2 ≠ (15 / 2) * lam ∧
        x 0 = (11 / 5) * x 2 - 6 * lam * x 2 + (2 / 5) * (x 2) ^ 2 ∧
        -(11 / 20) * x 1 + (1 / 4) * x 0 + (3 / 2) * lam * x 0 - (1 / 10) * (x 0) ^ 2 = 0 := by
  constructor
  · rintro ⟨heq, hne⟩
    have h0 := congrFun heq 0; have h1 := congrFun heq 1; have h2 := congrFun heq 2
    simp only [Pi.zero_apply, ex3CoreField_zero_apply, ex3CoreField_one_apply,
      ex3CoreField_two_apply] at h0 h1 h2
    have hdiff : (x 1 - x 2) * ((3 / 2) * lam - (1 / 10) * (x 1 + x 2)) = 0 := by
      linear_combination h1 - h2
    have hsum : (3 / 2) * lam - (1 / 10) * (x 1 + x 2) = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
    have hx1 : x 1 = 15 * lam - x 2 := by linarith
    refine ⟨hx1, fun hx2 ↦ hne (by linarith), by linarith, h0⟩
  · rintro ⟨hx1, hx2_ne, hx0, h0⟩
    refine ⟨funext (fin3_cases (by simpa using h0) ?_ ?_), fun h12 ↦ hx2_ne (by linarith)⟩
    · simp only [Pi.zero_apply, ex3CoreField_one_apply, hx1, hx0]; ring
    · simp only [Pi.zero_apply, ex3CoreField_two_apply, hx0]; ring

private lemma hasFDerivAt_ex3CoreField (lam : ℝ) (xStar : Fin 3 → ℝ) :
    let p : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := fun k ↦ ContinuousLinearMap.proj k
    let d : Fin 3 → ℝ := fun k ↦ (3 / 2) * lam - (1 / 5) * xStar k
    HasFDerivAt (fun x ↦ ex3CoreField x lam 0)
        ((1 / 4 + d 0) • p 0 - (11 / 20 : ℝ) • p 1) xStar ∧
      HasFDerivAt (fun x ↦ ex3CoreField x lam 1)
        ((1 / 4 : ℝ) • p 0 + d 1 • p 1 - (11 / 20 : ℝ) • p 2) xStar ∧
      HasFDerivAt (fun x ↦ ex3CoreField x lam 2)
        ((1 / 4 : ℝ) • p 0 + (-11 / 20 + d 2) • p 2) xStar := by
  intro p d
  have hsq : ∀ k : Fin 3, HasFDerivAt (fun x : Fin 3 → ℝ ↦ (1 / 10) * (x k) ^ 2)
      (((1 / 5) * xStar k) • p k) xStar := fun k ↦ by
    have hd1 : HasDerivAt (fun y : ℝ ↦ (1 / 10) * y ^ 2) ((1 / 5) * xStar k) (p k xStar) := by
      simpa [p] using ((hasDerivAt_pow 2 (xStar k)).const_mul (1 / 10 : ℝ)).congr_deriv (by ring)
    exact hd1.comp_hasFDerivAt xStar (p k).hasFDerivAt
  refine ⟨?_, ?_, ?_⟩
  · exact (((((p 1).hasFDerivAt.const_mul (-11 / 20 : ℝ)).add
      ((p 0).hasFDerivAt.const_mul (1 / 4 : ℝ))).add
      ((p 0).hasFDerivAt.const_mul ((3 / 2) * lam))).sub (hsq 0)).congr_fderiv
      (by ext u; simp [p, d]; ring) |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp [p]; ring)
  · exact (((((p 2).hasFDerivAt.const_mul (-11 / 20 : ℝ)).add
      ((p 0).hasFDerivAt.const_mul (1 / 4 : ℝ))).add
      ((p 1).hasFDerivAt.const_mul ((3 / 2) * lam))).sub (hsq 1)).congr_fderiv
      (by ext u; simp [p, d]; ring) |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp [p]; ring)
  · exact (((((p 2).hasFDerivAt.const_mul (-11 / 20 : ℝ)).add
      ((p 0).hasFDerivAt.const_mul (1 / 4 : ℝ))).add
      ((p 2).hasFDerivAt.const_mul ((3 / 2) * lam))).sub (hsq 2)).congr_fderiv
      (by ext u; simp [p, d]; ring) |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp [p]; ring)

/-- Synchronous steady-state branch $x = 0$, $y_0 = y_1 = 14\lambda / 5$ of `ex3Field`. -/
noncomputable def ex3SyncBranch (lam : ℝ) : AugNode (Fin 3) → ℝ :=
  Sum.elim (0 : Fin 3 → ℝ) ![14 * lam / 5, 14 * lam / 5]
theorem ex3SyncBranch_def (lam : ℝ) :
    ex3SyncBranch lam = Sum.elim (0 : Fin 3 → ℝ) ![14 * lam / 5, 14 * lam / 5] := by rfl

/-- For every $\lambda < 0$, the origin is locally asymptotically stable for `ex3CoreField · lam`
and `ex3SyncBranch lam` is an exact, locally asymptotically stable equilibrium of `ex3Field`. -/
theorem isAsympStableEquilibrium_ex3SyncBranch {lam : ℝ} (hlam : lam < 0) :
    ex3Field (ex3SyncBranch lam) lam = 0 ∧
      ODE.IsAsympStableEquilibrium (fun x ↦ ex3CoreField x lam) 0 ∧
      ODE.IsAsympStableEquilibrium (fun z ↦ ex3Field z lam) (ex3SyncBranch lam) := by
  let P_fun : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun u ↦
    ![u 0 + 4 * u 1 + (11 / 5) * u 2, u 0 - (24 / 11) * u 1 + u 2, u 0 + u 2]
  let P_inv : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦
    let u1 := (11 / 24) * (y 2 - y 1)
    let u2 := (5 / 6) * (y 0 - y 2 - 4 * u1)
    ![y 2 - u2, u1, u2]
  let e : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
    { toFun := P_inv
      map_add' := fun x y ↦ funext (fin3_cases (by simp [P_inv]; ring)
        (by simp [P_inv]; ring) (by simp [P_inv]; ring))
      map_smul' := fun r x ↦ funext (fin3_cases (by simp [P_inv]; ring)
        (by simp [P_inv]; ring) (by simp [P_inv]; ring))
      invFun := P_fun
      left_inv := fun y ↦ funext (fin3_cases (by simp [P_fun, P_inv]; ring)
        (by simp [P_fun, P_inv]; ring) (by simp [P_fun, P_inv]))
      right_inv := fun u ↦ funext (fin3_cases (by simp [P_fun, P_inv]; ring)
        (by simp [P_fun, P_inv]; ring) (by simp [P_fun, P_inv]; ring))
      continuous_toFun := by dsimp [P_inv]; fun_prop
      continuous_invFun := by dsimp [P_fun]; fun_prop }
  have hx0 : ex3CoreField 0 lam = 0 := funext (fin3_cases (by simp) (by simp) (by simp))
  have hv_cd : ContDiff ℝ 1 (fun x ↦ ex3CoreField x lam) :=
    (((isSmoothParamScalarResponse_slotCoreParamResponse ex3Source contDiff_ex3CoreG).slice
      lam).contDiff_scalarField).of_le (by decide)
  let wField : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun u ↦ e (ex3CoreField (e.symm u) lam)
  have hw_cd : ContDiff ℝ 1 wField := e.contDiff.comp (hv_cd.comp e.symm.contDiff)
  have hw0 : wField 0 = 0 := by simp [wField, hx0]
  rcases hasFDerivAt_ex3CoreField lam 0 with ⟨hd0, hd1, hd2⟩
  let J : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ fderiv ℝ (fun x ↦ ex3CoreField x lam i) 0
  have hfd_core : HasFDerivAt (fun x ↦ ex3CoreField x lam) J (e.symm (0 : Fin 3 → ℝ)) := by
    rw [map_zero]
    exact hasFDerivAt_pi.mpr (fin3_cases (hd0.fderiv ▸ hd0) (hd1.fderiv ▸ hd1) (hd2.fderiv ▸ hd2))
  have hfd_w : HasFDerivAt wField
      ((e : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)).comp
        (J.comp (e.symm : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)))) 0 :=
    (e : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)).hasFDerivAt.comp 0
      (hfd_core.comp 0 (e.symm : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)).hasFDerivAt)
  let p : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := fun k ↦ ContinuousLinearMap.proj k
  have hL_eq : ((e : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)).comp
      (J.comp (e.symm : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)))) =
      ContinuousLinearMap.pi ![(-3 / 10 + (3 / 2) * lam) • p 0, ((3 / 2) * lam) • p 1,
        p 1 + ((3 / 2) * lam) • p 2] := by
    ext u i
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.pi_apply]
    have hsymm : e.symm u = P_fun u := rfl
    have hv_val : J (e.symm u) =
        ![(1 / 4 + (3 / 2) * lam) * (P_fun u 0) - (11 / 20) * (P_fun u 1),
          (1 / 4) * (P_fun u 0) + ((3 / 2) * lam) * (P_fun u 1) - (11 / 20) * (P_fun u 2),
          (1 / 4) * (P_fun u 0) + (-11 / 20 + (3 / 2) * lam) * (P_fun u 2)] := by
      ext j; revert j; refine fin3_cases ?_ ?_ ?_
      · rw [ContinuousLinearMap.pi_apply, hd0.fderiv, hsymm]; simp
      · rw [ContinuousLinearMap.pi_apply, hd1.fderiv, hsymm]; simp
      · rw [ContinuousLinearMap.pi_apply, hd2.fderiv, hsymm]; simp
    change P_inv (J (e.symm u)) i = _
    rw [hv_val]; revert i
    refine fin3_cases (by simp [P_inv, P_fun, p]; ring)
      (by simp [P_inv, P_fun, p]; ring) (by simp [P_inv, P_fun, p]; ring)
  have hfd_w_i : ∀ i : Fin 3, HasFDerivAt (fun u ↦ wField u i)
      (![(-3 / 10 + (3 / 2) * lam) • p 0, ((3 / 2) * lam) • p 1,
        p 1 + ((3 / 2) * lam) • p 2] i) 0 := hasFDerivAt_pi.mp (hL_eq ▸ hfd_w)
  have hst_w : ODE.IsAsympStableEquilibrium wField 0 :=
    ODE.isAsympStableEquilibrium_of_lowerTriangular_neg hw_cd hw0
      (fin3_cases
        (fin3_cases (fun h ↦ by omega) (fun _ ↦ by rw [(hfd_w_i 0).fderiv]; simp [p])
          (fun _ ↦ by rw [(hfd_w_i 0).fderiv]; simp [p]))
        (fin3_cases (fun h ↦ by omega) (fun h ↦ by omega)
          (fun _ ↦ by rw [(hfd_w_i 1).fderiv]; simp [p]))
        (fin3_cases (fun h ↦ by omega) (fun h ↦ by omega) (fun h ↦ by omega)))
      (fin3_cases (by rw [(hfd_w_i 0).fderiv]; simp [p]; linarith)
        (by rw [(hfd_w_i 1).fderiv]; simp [p]; linarith)
        (by rw [(hfd_w_i 2).fderiv]; simp [p, show (1 : Fin 3) ≠ 2 by decide]; linarith))
  have hst_core : ODE.IsAsympStableEquilibrium (fun x ↦ ex3CoreField x lam) 0 := by
    rw [← ODE.isAsympStableEquilibrium_conj_iff e]; simpa [wField] using hst_w
  have hbr : ex3SyncBranch lam = Sum.elim (0 : Fin 3 → ℝ) (trigEquilY 0 lam) := by
    rw [ex3SyncBranch_def]; congr 1
    exact (funext (fin2_cases (by simp [trigEquilY0_def]) (by simp [trigEquilY1_def]))).symm
  have htr := isAsympStableEquilibrium_augParamScalarField_trigSliceAuxResponse_iff
    (isSmoothParamScalarResponse_slotCoreParamResponse ex3Source contDiff_ex3CoreG) hx0
  rw [hbr, ex3Field_def]
  exact ⟨htr.1, hst_core, htr.2.mpr hst_core⟩

private noncomputable def ex3Q0 (w lam : ℝ) : ℝ :=
  (33 / 2 + (11 / 5) * w) + lam * (-45 / 2 + (2 / 5) * w ^ 2)

private noncomputable def ex3Phi (p : ℝ × ℝ) : ℝ :=
  -(11 / 20) * (15 / 2 - p.1) + (1 / 4) * ex3Q0 p.1 p.2 + (3 / 2) * p.2 * ex3Q0 p.1 p.2 -
    (1 / 10) * p.2 * (ex3Q0 p.1 p.2) ^ 2

private noncomputable def ex3PhiMap (p : ℝ × ℝ) : ℝ × ℝ := (ex3Phi p, p.2)

private lemma contDiffAt_ex3PhiMap : ContDiffAt ℝ ∞ ex3PhiMap (0, 0) := by
  have hc : ContDiff ℝ ∞ ex3PhiMap := by unfold ex3PhiMap ex3Phi ex3Q0; fun_prop
  exact hc.contDiffAt

private noncomputable def ex3PhiLinEquiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun p := ((11 / 10) * p.1 - (81 / 10) * p.2, p.2)
  map_add' p q := Prod.ext (by dsimp; ring) rfl
  map_smul' r p := Prod.ext (by dsimp; ring) rfl
  invFun q := ((10 / 11) * (q.1 + (81 / 10) * q.2), q.2)
  left_inv p := Prod.ext (by dsimp; ring) rfl
  right_inv q := Prod.ext (by dsimp; ring) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma hasFDerivAt_ex3Phi :
    HasFDerivAt ex3Phi
      ((11 / 10 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        (81 / 10 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
  let fw := ContinuousLinearMap.fst ℝ ℝ ℝ
  let fl := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hQ0 : HasFDerivAt (fun p : ℝ × ℝ ↦ ex3Q0 p.1 p.2)
      ((11 / 5 : ℝ) • fw - (45 / 2 : ℝ) • fl) (0, 0) := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ 33 / 2 + (11 / 5) * p.1)
        ((11 / 5 : ℝ) • fw) (0, 0) :=
      ((hasFDerivAt_const (33 / 2 : ℝ) (0, 0)).add
        (fw.hasFDerivAt.const_mul (11 / 5 : ℝ))).congr_fderiv
        (ContinuousLinearMap.ext fun p ↦ by simp [fw])
    have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ -45 / 2 + (2 / 5) * p.1 ^ 2)
        (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0) := by
      have hsq : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0) :=
        (fw.hasFDerivAt.pow 2).congr_fderiv (ContinuousLinearMap.ext fun p ↦ by simp [fw])
      exact ((hasFDerivAt_const (-45 / 2 : ℝ) (0, 0)).add
        (hsq.const_mul (2 / 5 : ℝ))).congr_fderiv (ContinuousLinearMap.ext fun p ↦ by simp)
    exact (h1.add (fl.hasFDerivAt.mul h2)).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ by simp [fw, fl]; ring)
  have hQ0_0 : ex3Q0 0 0 = 33 / 2 := by unfold ex3Q0; ring
  have hterm1 : HasFDerivAt (fun p : ℝ × ℝ ↦ -(11 / 20) * (15 / 2 - p.1))
      ((11 / 20 : ℝ) • fw) (0, 0) :=
    ((((hasFDerivAt_const (15 / 2 : ℝ) (0, 0)).sub fw.hasFDerivAt).const_mul
      (-(11 / 20) : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun p ↦ by simp [fw]))
  have hterm2 := hQ0.const_mul (1 / 4 : ℝ)
  have hterm3 := (fl.hasFDerivAt.const_mul (3 / 2 : ℝ)).mul hQ0
  have hterm4 := (fl.hasFDerivAt.const_mul (1 / 10 : ℝ)).mul (hQ0.pow 2)
  exact ((((hterm1.add hterm2).add hterm3).sub hterm4).congr_fderiv
    (ContinuousLinearMap.ext fun p ↦ by simp [fw, fl, hQ0_0]; ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p ↦ by dsimp [ex3Phi, fl])

private lemma hasFDerivAt_ex3PhiMap :
    HasFDerivAt ex3PhiMap (ex3PhiLinEquiv : ℝ × ℝ →L[ℝ] ℝ × ℝ) (0, 0) :=
  (hasFDerivAt_ex3Phi.prodMk (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun p ↦ Prod.ext (by simp [ex3PhiLinEquiv, sub_eq_add_neg]) rfl)

/-- Smooth implicit scalar profile $w(\lambda)$ solving `ex3Phi (w(λ), λ) = 0` near $\lambda = 0$
with $w(0) = 0$ and $w'(0) = 81 / 11$. -/
noncomputable def ex3ReluctantW (lam : ℝ) : ℝ :=
  (contDiffAt_ex3PhiMap.localInverse hasFDerivAt_ex3PhiMap (by decide) (0, lam)).1

private lemma ex3ReluctantW_props :
    ex3ReluctantW 0 = 0 ∧
      ContDiffAt ℝ ∞ ex3ReluctantW 0 ∧
      HasDerivAt ex3ReluctantW (81 / 11) 0 ∧
      (∀ᶠ lam in 𝓝 (0 : ℝ), ex3Phi (ex3ReluctantW lam, lam) = 0) ∧
      (fun lam ↦ ex3ReluctantW lam - (81 / 11) * lam) =O[𝓝 (0 : ℝ)] (fun lam ↦ lam ^ 2) := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  let φ := contDiffAt_ex3PhiMap.toOpenPartialHomeomorph ex3PhiMap hasFDerivAt_ex3PhiMap hne
  let locInv := contDiffAt_ex3PhiMap.localInverse hasFDerivAt_ex3PhiMap hne
  have h0_img : ex3PhiMap (0, 0) = (0, 0) := by unfold ex3PhiMap ex3Phi ex3Q0; norm_num
  have hw0 : ex3ReluctantW 0 = 0 := by
    have h := congr_arg Prod.fst
      (contDiffAt_ex3PhiMap.localInverse_apply_image hasFDerivAt_ex3PhiMap hne)
    change (locInv (ex3PhiMap (0, 0))).1 = 0 at h; rwa [h0_img] at h
  have hinv_sm : ContDiffAt ℝ ∞ locInv (0, 0) := by
    have h := contDiffAt_ex3PhiMap.to_localInverse hasFDerivAt_ex3PhiMap hne
    change ContDiffAt ℝ ∞ locInv (ex3PhiMap (0, 0)) at h; rwa [h0_img] at h
  have hw_sm : ContDiffAt ℝ ∞ ex3ReluctantW 0 :=
    contDiffAt_fst.comp 0 (hinv_sm.comp 0 (contDiffAt_const.prodMk contDiffAt_id))
  have hev_zero : ∀ᶠ lam in 𝓝 (0 : ℝ), ex3Phi (ex3ReluctantW lam, lam) = 0 := by
    have hmem_tgt : ((0 : ℝ), (0 : ℝ)) ∈ φ.target := by
      have h := contDiffAt_ex3PhiMap.image_mem_toOpenPartialHomeomorph_target
        hasFDerivAt_ex3PhiMap hne
      rwa [h0_img] at h
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
      (φ.open_target.mem_nhds hmem_tgt)] with lam hlam
    have hright : ex3PhiMap (φ.symm (0, lam)) = (0, lam) := φ.right_inv hlam
    have h2 : (φ.symm (0, lam)).2 = lam := congr_arg Prod.snd hright
    have heq_pt : (ex3ReluctantW lam, lam) = φ.symm (0, lam) := Prod.ext rfl h2.symm
    rw [heq_pt]; exact congr_arg Prod.fst hright
  have hw_deriv : HasDerivAt ex3ReluctantW (81 / 11) 0 := by
    have hd_w : DifferentiableAt ℝ ex3ReluctantW 0 :=
      (hw_sm.of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt one_ne_zero
    have hcurve : HasDerivAt (fun t : ℝ ↦ (ex3ReluctantW t, t)) (deriv ex3ReluctantW 0, 1) 0 :=
      hd_w.hasDerivAt.prodMk (hasDerivAt_id (0 : ℝ))
    have hphi_at : HasFDerivAt ex3Phi
        ((11 / 10 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ -
          (81 / 10 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (ex3ReluctantW 0, (0 : ℝ)) := by
      rw [hw0]; exact hasFDerivAt_ex3Phi
    have hcomp := HasFDerivAt.comp_hasDerivAt (l := ex3Phi)
      (f := fun t : ℝ ↦ (ex3ReluctantW t, t)) 0 hphi_at hcurve
    have hzero_d : HasDerivAt (fun t : ℝ ↦ ex3Phi (ex3ReluctantW t, t)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev_zero
    have huniq := hcomp.unique hzero_d
    simp only [sub_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one] at huniq
    exact hd_w.hasDerivAt.congr_deriv (by linarith)
  have hw_O2 : (fun lam ↦ ex3ReluctantW lam - (81 / 11) * lam) =O[𝓝 (0 : ℝ)]
      (fun lam ↦ lam ^ 2) := by
    have hc2 : ContDiffAt ℝ (2 : ℕ) ex3ReluctantW 0 := hw_sm.of_le (by decide)
    obtain ⟨U, hU_mem, hU_cd⟩ := hc2.contDiffOn le_rfl (by simp)
    obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp hU_mem
    let B := Metric.ball (0 : ℝ) r
    have h0_B : (0 : ℝ) ∈ B := Metric.mem_ball_self hr_pos
    have ho_nhdsW : (fun lam ↦ ex3ReluctantW lam - taylorWithinEval ex3ReluctantW 2 B 0 lam)
        =O[𝓝 0] (fun lam ↦ lam ^ 2) := by
      have ho := (taylor_isLittleO (convex_ball 0 r) h0_B (hU_cd.mono hball)).isBigO
      rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds 0 hr_pos)] at ho
      exact ho.congr_right fun x ↦ by ring
    have hd1 : iteratedDerivWithin 1 ex3ReluctantW B 0 = 81 / 11 := by
      rw [iteratedDerivWithin_one, derivWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hr_pos)]
      exact hw_deriv.deriv
    have hc_quad : (fun lam : ℝ ↦ (2⁻¹ : ℝ) * iteratedDerivWithin 2 ex3ReluctantW B 0 * lam ^ 2)
        =O[𝓝 0] (fun lam ↦ lam ^ 2) :=
      (isBigO_refl (fun lam : ℝ ↦ lam ^ 2) (𝓝 0)).const_mul_left _
    refine (ho_nhdsW.add hc_quad).congr' (Filter.Eventually.of_forall fun lam ↦ ?_)
      EventuallyEq.rfl
    dsimp only
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [hw0, hd1]; ring
  exact ⟨hw0, hw_sm, hw_deriv, hev_zero, hw_O2⟩

/-- Smooth symmetry-breaking core steady-state branch of `ex3CoreField` constructed via the
implicit function theorem, breaking `{x₁ = x₂}` at quadratic order $\frac{162}{11}\lambda^2$. -/
noncomputable def ex3Branch (lam : ℝ) : Fin 3 → ℝ :=
  let x2 := lam * (15 / 2 + ex3ReluctantW lam)
  let x1 := lam * (15 / 2 - ex3ReluctantW lam)
  let x0 := (11 / 5) * x2 - 6 * lam * x2 + (2 / 5) * x2 ^ 2
  ![x0, x1, x2]

theorem ex3Branch_def (lam : ℝ) : ex3Branch lam =
    ![(11 / 5) * (lam * (15 / 2 + ex3ReluctantW lam)) -
        6 * lam * (lam * (15 / 2 + ex3ReluctantW lam)) +
        (2 / 5) * (lam * (15 / 2 + ex3ReluctantW lam)) ^ 2,
      lam * (15 / 2 - ex3ReluctantW lam),
      lam * (15 / 2 + ex3ReluctantW lam)] := by rfl

@[simp, grind =] theorem ex3Branch_at_zero : ex3Branch 0 = 0 := by
  ext i; revert i; refine fin3_cases (by simp [ex3Branch_def]) (by simp [ex3Branch_def])
    (by simp [ex3Branch_def])

/-- Augmented steady-state branch on `ex3Net` lifting `ex3Branch` via `trigEquilY`. -/
noncomputable def ex3AugBranch (lam : ℝ) : AugNode (Fin 3) → ℝ :=
  Sum.elim (ex3Branch lam) (trigEquilY (ex3Branch lam) lam)
theorem ex3AugBranch_def (lam : ℝ) :
    ex3AugBranch lam = Sum.elim (ex3Branch lam) (trigEquilY (ex3Branch lam) lam) := by rfl

/-- `ex3Branch` is smooth at $0$, solves `ex3CoreField (ex3Branch lam) lam = 0` near $\lambda = 0$,
and strictly breaks the robust synchrony subspace `{x₁ = x₂}` for small $\lambda > 0$. -/
theorem ex3Branch_steadyState :
    (∀ i : Fin 3, ContDiffAt ℝ ∞ (fun lam ↦ ex3Branch lam i) 0) ∧
      IsSteadyStateBranch ex3CoreField ex3Branch ∧
      (∀ᶠ lam in 𝓝[>] (0 : ℝ), ex3Field (ex3AugBranch lam) lam = 0) ∧
      (∀ᶠ lam in 𝓝[>] (0 : ℝ), ex3Branch lam ∉ polysynchronySubspace (Fin 3) ex3Sync12Rel) := by
  rcases ex3ReluctantW_props with ⟨hw0, hw_sm, hw_deriv, hev_phi, _⟩
  have hx2_sm : ContDiffAt ℝ ∞ (fun lam ↦ lam * (15 / 2 + ex3ReluctantW lam)) 0 :=
    contDiffAt_id.mul (contDiffAt_const.add hw_sm)
  have hsm : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun lam ↦ ex3Branch lam i) 0 :=
    fin3_cases
      (((contDiffAt_const.mul hx2_sm).sub ((contDiffAt_const.mul contDiffAt_id).mul hx2_sm)).add
        (contDiffAt_const.mul (hx2_sm.pow 2)))
      (contDiffAt_id.mul (contDiffAt_const.sub hw_sm)) hx2_sm
  have hcore_eq : ∀ᶠ lam in 𝓝 (0 : ℝ), ex3CoreField (ex3Branch lam) lam = 0 := by
    filter_upwards [hev_phi] with lam hphi
    ext i; revert i; refine fin3_cases ?_ ?_ ?_
    · have hfac : ex3CoreField (ex3Branch lam) lam 0 = lam * ex3Phi (ex3ReluctantW lam, lam) := by
        simp only [ex3CoreField_zero_apply, ex3Branch_def, Matrix.cons_val_zero,
          Matrix.cons_val_one, ex3Phi, ex3Q0]; ring
      rw [Pi.zero_apply, hfac, hphi, mul_zero]
    · simp only [Pi.zero_apply, ex3CoreField_one_apply, ex3Branch_def, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring
    · simp only [Pi.zero_apply, ex3CoreField_two_apply, ex3Branch_def, Matrix.cons_val_zero,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring
  have hss : IsSteadyStateBranch ex3CoreField ex3Branch :=
    isSteadyStateBranch_iff.mpr (hcore_eq.filter_mono nhdsWithin_le_nhds)
  have haug_eq : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ex3Field (ex3AugBranch lam) lam = 0 := by
    filter_upwards [isSteadyStateBranch_iff.mp hss] with lam hlam
    rw [ex3Field_def, ex3AugBranch_def]
    exact (isAsympStableEquilibrium_augParamScalarField_trigSliceAuxResponse_iff
      (isSmoothParamScalarResponse_slotCoreParamResponse ex3Source contDiff_ex3CoreG) hlam).1
  have hw_pos : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 < ex3ReluctantW lam := by
    have hlim : Tendsto (fun t ↦ t⁻¹ * ex3ReluctantW t) (𝓝[>] 0) (𝓝 (81 / 11)) := by
      simpa [hw0, slope_def_field] using hw_deriv.tendsto_slope_zero_right
    filter_upwards [eventually_pos_nhdsGT, hlim.eventually
      (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 81 / 11))] with lam hlam hmul
    have hpos_inv : 0 < lam⁻¹ := inv_pos.mpr hlam
    nlinarith
  have hbreak : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      ex3Branch lam ∉ polysynchronySubspace (Fin 3) ex3Sync12Rel := by
    filter_upwards [eventually_pos_nhdsGT, hw_pos] with lam hlam hw
    rw [mem_polysynchronySubspace_ex3Sync12Rel_iff, ex3Branch_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    intro heq; nlinarith
  exact ⟨hsm, hss, haug_eq, hbreak⟩

private lemma ex3Branch_taylor_bounds :
    (fun lam ↦ ex3Branch lam 0 - (33 / 2) * lam) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (2 : ℝ)) ∧
      (fun lam ↦ ex3Branch lam 1 - (15 / 2) * lam) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (2 : ℝ)) ∧
      (fun lam ↦ ex3Branch lam 2 - (15 / 2) * lam) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (2 : ℝ)) ∧
      (fun lam ↦ (ex3Branch lam 2 - ex3Branch lam 1) - (162 / 11) * lam ^ 2) =O[𝓝[>] (0 : ℝ)]
        (fun lam ↦ lam ^ (3 : ℝ)) := by
  rcases ex3ReluctantW_props with ⟨hw0, hw_sm, _, _, hw_O2⟩
  have hw_cont : ContinuousAt ex3ReluctantW 0 := hw_sm.continuousAt
  have hw_O1 : ex3ReluctantW =O[𝓝 (0 : ℝ)] (fun lam : ℝ ↦ lam) := by
    have hlin : (fun lam : ℝ ↦ (81 / 11) * lam) =O[𝓝 (0 : ℝ)] (fun lam : ℝ ↦ lam) :=
      (isBigO_refl _ _).const_mul_left _
    have h2_1 : (fun lam : ℝ ↦ lam ^ 2) =O[𝓝 (0 : ℝ)] (fun lam : ℝ ↦ lam) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with lam hlam
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hlam
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, one_mul]
      nlinarith [abs_nonneg lam, hlam.le]
    exact ((hw_O2.trans h2_1).add hlin).congr_left fun lam ↦ by ring
  have hw_bdd : ∀ᶠ lam in 𝓝 (0 : ℝ), |ex3ReluctantW lam| ≤ 1 := by
    filter_upwards [hw_cont.eventually (Metric.ball_mem_nhds _ one_pos)] with lam hlam
    rw [hw0, Real.dist_eq, sub_zero] at hlam
    exact hlam.le
  have hQ_sub : (fun lam ↦ ex3Q0 (ex3ReluctantW lam) lam - 33 / 2) =O[𝓝 (0 : ℝ)]
      (fun lam ↦ lam) := by
    have h1 := hw_O1.const_mul_left (11 / 5 : ℝ)
    have h2 : (fun lam ↦ lam * (-45 / 2 + (2 / 5) * (ex3ReluctantW lam) ^ 2)) =O[𝓝 (0 : ℝ)]
         (fun lam ↦ lam) := by
      refine IsBigO.of_bound 25 (hw_bdd.mono fun lam hlam ↦ ?_)
      have hsq : (ex3ReluctantW lam) ^ 2 ≤ 1 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hlam 2
      have hcoef : |-45 / 2 + (2 / 5) * (ex3ReluctantW lam) ^ 2| ≤ 25 := by
        rw [abs_le]; constructor <;> linarith [sq_nonneg (ex3ReluctantW lam)]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      nlinarith [abs_nonneg lam]
    exact (h1.add h2).congr_left fun lam ↦ by unfold ex3Q0; ring
  have hid_O : (fun lam : ℝ ↦ lam) =O[𝓝 (0 : ℝ)] (fun lam ↦ lam) := isBigO_refl _ _
  have hmul2 : (fun lam : ℝ ↦ lam * lam) =ᶠ[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (2 : ℝ)) :=
    eventually_pos_nhdsGT.mono fun lam _ ↦ by dsimp only; rw [Real.rpow_two]; ring
  have hmul3 : (fun lam : ℝ ↦ lam * lam ^ 2) =ᶠ[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (3 : ℝ)) :=
    eventually_pos_nhdsGT.mono fun lam _ ↦ by
      dsimp only; rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  have hx0 : (fun lam ↦ ex3Branch lam 0 - (33 / 2) * lam) =O[𝓝[>] (0 : ℝ)]
      (fun lam ↦ lam ^ (2 : ℝ)) :=
    ((hid_O.mul hQ_sub).mono nhdsWithin_le_nhds).congr'
      (Filter.Eventually.of_forall fun lam ↦ by
        dsimp only; rw [ex3Branch_def]; simp only [Matrix.cons_val_zero, ex3Q0]; ring) hmul2
  have hx1 : (fun lam ↦ ex3Branch lam 1 - (15 / 2) * lam) =O[𝓝[>] (0 : ℝ)]
      (fun lam ↦ lam ^ (2 : ℝ)) :=
    (((hid_O.mul hw_O1).neg_left).mono nhdsWithin_le_nhds).congr'
      (Filter.Eventually.of_forall fun lam ↦ by
        dsimp only; rw [ex3Branch_def]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; ring)
      hmul2
  have hx2 : (fun lam ↦ ex3Branch lam 2 - (15 / 2) * lam) =O[𝓝[>] (0 : ℝ)]
      (fun lam ↦ lam ^ (2 : ℝ)) :=
    ((hid_O.mul hw_O1).mono nhdsWithin_le_nhds).congr'
      (Filter.Eventually.of_forall fun lam ↦ by
        dsimp only; rw [ex3Branch_def]
        simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring) hmul2
  have hx21 : (fun lam ↦ (ex3Branch lam 2 - ex3Branch lam 1) - (162 / 11) * lam ^ 2)
      =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (3 : ℝ)) :=
    (((hid_O.mul hw_O2).const_mul_left 2).mono nhdsWithin_le_nhds).congr'
      (Filter.Eventually.of_forall fun lam ↦ by
        dsimp only; rw [ex3Branch_def]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]
        ring) hmul3
  exact ⟨hx0, hx1, hx2, hx21⟩

/-- Complete branch invariants of `ex3Branch`: full synchrony-breaking, pairwise orders
$(1, 1, 2)$, order of asynchrony $\bar{p} = 4$, Puiseux ansatz, and
$\min_i s_i = \hat{p} = \tilde{p} = 1$. -/
theorem ex3Branch_invariants :
    IsFullySyncBreaking ex3Branch ∧
      pairOrder ex3Branch 1 0 = 1 ∧
      pairOrder ex3Branch 2 0 = 1 ∧
      pairOrder ex3Branch 2 1 = 2 ∧
      asynchronyOrder ex3Branch = 4 ∧
      HasPuiseuxAnsatz ex3Branch ∧
      minCompOrder ex3Branch = 1 ∧
      paperHatOrder ex3Branch = 1 ∧
      genericComponentOrder ex3Branch = 1 := by
  rcases ex3Branch_taylor_bounds with ⟨hx0, hx1, hx2, hx21⟩
  rcases ex3ReluctantCore_invariants (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hx0 hx1 hx2 hx21 with ⟨hfsb, hp0, hp1, hp2, ho10, ho20, ho21, hasync, _⟩
  have hA : HasPuiseuxAnsatz ex3Branch :=
    HasPuiseuxAnsatz.of_contDiffAt_infty (by decide) hfsb ex3Branch_at_zero ex3Branch_steadyState.1
  rcases ex3ReluctantCore_puiseux_orders hfsb hA hp0 hp1 hp2 with ⟨hmin, hhat, hgen⟩
  exact ⟨hfsb, ho10, ho20, ho21, hasync, hA, hmin, hhat, hgen⟩

/-- Auxiliary component growth $y_0(\lambda), y_1(\lambda) \sim \lambda^1$ and exact quartic
reluctant splitting $y_0(\lambda) - y_1(\lambda) \sim \lambda^4$ along `ex3AugBranch`. -/
theorem ex3AugBranch_asymptotics :
    HasAsymptoticPower (fun lam ↦ ex3AugBranch lam (Sum.inr 0)) 1 ∧
      HasAsymptoticPower (fun lam ↦ ex3AugBranch lam (Sum.inr 1)) 1 ∧
      HasAsymptoticPower
        (fun lam ↦ ex3AugBranch lam (Sum.inr 0) - ex3AugBranch lam (Sum.inr 1)) 4 := by
  rcases ex3Branch_taylor_bounds with ⟨hx0, hx1, hx2, hx21⟩
  rcases ex3ReluctantCore_invariants (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hx0 hx1 hx2 hx21 with ⟨_, hp0, hp1, hp2, _, _, _, _, hdiff4⟩
  have hx_O1 : ∀ i : Fin 3, (fun lam ↦ ex3Branch lam i) =O[𝓝[>] (0 : ℝ)]
      (fun lam ↦ lam ^ (1 : ℝ)) := fin3_cases hp0.isBigO hp1.isBigO hp2.isBigO
  have huv_o1 : ∀ i j : Fin 3,
      (fun lam ↦ trigKernel (10 * ex3Branch lam i - 12 * ex3Branch lam j) -
        (10 * ex3Branch lam i - 12 * ex3Branch lam j)) =o[𝓝[>] 0] (fun lam ↦ lam ^ (1 : ℝ)) :=
    fun i j ↦ by
      let v : ℝ → ℝ := fun lam ↦ 10 * ex3Branch lam i - 12 * ex3Branch lam j
      have hv : v =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (1 : ℝ)) :=
        ((hx_O1 i).const_mul_left 10).sub ((hx_O1 j).const_mul_left 12)
      have hq : (fun lam ↦ (v lam) ^ 2 / 2) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (2 : ℝ)) := by
        refine ((hv.mul hv).const_mul_left (1 / 2)).congr'
          (Filter.Eventually.of_forall fun _ ↦ by ring)
          (eventually_pos_nhdsGT.mono fun lam hlam ↦ ?_)
        dsimp only; rw [← Real.rpow_add hlam]; norm_num
      have hcub := (trigKernel_sub_quad_isBigO one_pos hv).trans_isLittleO
        (isLittleO_rpow_lt (by norm_num : (1 : ℝ) < 3 * 1))
      exact (hcub.sub (hq.trans_isLittleO (isLittleO_rpow_lt (by norm_num : (1 : ℝ) < 2))))
        |>.congr_left fun lam ↦ by dsimp [v]; ring
  have hsum_o1 : (fun lam ↦ (ex3Branch lam 0 + ex3Branch lam 1 + ex3Branch lam 2) -
      (63 / 2) * lam ^ (1 : ℝ)) =o[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (1 : ℝ)) :=
    (((hx0.add hx1).add hx2).trans_isLittleO (isLittleO_rpow_lt (by norm_num : (1 : ℝ) < 2)))
      |>.congr' (eventually_pos_nhdsGT.mono fun _ _ ↦ by simp only [Real.rpow_one]; ring)
      EventuallyEq.rfl
  have hy0 : HasAsymptoticPower (fun lam ↦ ex3AugBranch lam (Sum.inr 0)) 1 :=
    ⟨77 / 5, by norm_num, (((((huv_o1 0 1).add (huv_o1 1 2)).add (huv_o1 2 0)).const_mul_left
      (-1 / 5)).add (hsum_o1.const_mul_left (2 / 5))).congr'
      (eventually_pos_nhdsGT.mono fun lam _ ↦ by
        simp only [ex3AugBranch_def, Sum.elim_inr, trigEquilY_zero_apply, trigEquilY0_def,
          Real.rpow_one]; ring) EventuallyEq.rfl⟩
  have hy1 : HasAsymptoticPower (fun lam ↦ ex3AugBranch lam (Sum.inr 1)) 1 :=
    ⟨77 / 5, by norm_num, (((((huv_o1 0 2).add (huv_o1 1 0)).add (huv_o1 2 1)).const_mul_left
      (-1 / 5)).add (hsum_o1.const_mul_left (2 / 5))).congr'
      (eventually_pos_nhdsGT.mono fun lam _ ↦ by
        simp only [ex3AugBranch_def, Sum.elim_inr, trigEquilY_one_apply, trigEquilY1_def,
          Real.rpow_one]; ring) EventuallyEq.rfl⟩
  exact ⟨hy0, hy1, hdiff4.congr_eventuallyEq (Filter.Eventually.of_forall fun lam ↦ by
    simp [ex3AugBranch_def])⟩

private noncomputable def ex3CharPoly (a₀ a₁ a₂ μ : ℝ) : ℝ :=
  (μ - a₀) * (μ - a₁) * (μ - a₂) + (11 / 80) * (μ - a₂) - 121 / 1600

private noncomputable def ex3EigVec (a₀ a₂ μ : ℝ) : Fin 3 → ℝ :=
  ![4 * (μ - a₂), -(80 / 11) * (μ - a₀) * (μ - a₂), 1]

private noncomputable def ex3EigCLE (a₀ a₂ : ℝ) {μ₀ μ₁ μ₂ : ℝ}
    (h01 : μ₀ ≠ μ₁) (h02 : μ₀ ≠ μ₂) (h12 : μ₁ ≠ μ₂) : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  let synth : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun u ↦
    u 0 • ex3EigVec a₀ a₂ μ₀ + u 1 • ex3EigVec a₀ a₂ μ₁ + u 2 • ex3EigVec a₀ a₂ μ₂
  let analyze : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦
    let z0 := y 2
    let z1 := (1 / 4) * y 0 + a₂ * y 2
    let z2 := -(11 / 80) * y 1 + (a₀ + a₂) * z1 - a₀ * a₂ * z0
    ![(z2 - (μ₁ + μ₂) * z1 + μ₁ * μ₂ * z0) / ((μ₀ - μ₁) * (μ₀ - μ₂)),
      (z2 - (μ₀ + μ₂) * z1 + μ₀ * μ₂ * z0) / ((μ₁ - μ₀) * (μ₁ - μ₂)),
      (z2 - (μ₀ + μ₁) * z1 + μ₀ * μ₁ * z0) / ((μ₂ - μ₀) * (μ₂ - μ₁))]
  have d01 : μ₀ - μ₁ ≠ 0 := sub_ne_zero.mpr h01
  have d02 : μ₀ - μ₂ ≠ 0 := sub_ne_zero.mpr h02
  have d12 : μ₁ - μ₂ ≠ 0 := sub_ne_zero.mpr h12
  have d10 : μ₁ - μ₀ ≠ 0 := sub_ne_zero.mpr h01.symm
  have d20 : μ₂ - μ₀ ≠ 0 := sub_ne_zero.mpr h02.symm
  have d21 : μ₂ - μ₁ ≠ 0 := sub_ne_zero.mpr h12.symm
  { toFun := analyze
    map_add' := fun x y ↦ funext (fin3_cases
      (by simp only [analyze, Pi.add_apply, Matrix.cons_val_zero]; ring)
      (by simp only [analyze, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]; ring)
      (by simp only [analyze, Pi.add_apply, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]; ring))
    map_smul' := fun r x ↦ funext (fin3_cases
      (by simp only [analyze, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        Matrix.cons_val_zero]; ring)
      (by simp only [analyze, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero]; ring)
      (by simp only [analyze, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring))
    invFun := synth
    left_inv := fun y ↦ funext (fin3_cases
      (by simp only [synth, analyze, ex3EigVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]; field_simp [d01, d02, d12, d10, d20, d21]; ring)
      (by simp only [synth, analyze, ex3EigVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]; field_simp [d01, d02, d12, d10, d20, d21]; ring)
      (by simp only [synth, analyze, ex3EigVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]; field_simp [d01, d02, d12, d10, d20, d21]; ring))
    right_inv := fun u ↦ funext (fin3_cases
      (by simp only [synth, analyze, ex3EigVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]; field_simp [d01, d02]; ring)
      (by simp only [synth, analyze, ex3EigVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]; field_simp [d10, d12]; ring)
      (by simp only [synth, analyze, ex3EigVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]; field_simp [d20, d21]; ring))
    continuous_toFun := by dsimp [analyze]; fun_prop
    continuous_invFun := by dsimp [synth]; fun_prop }

private lemma isAsympStable_ex3Core_of_roots {lam : ℝ} {xStar : Fin 3 → ℝ}
    (hx0 : ex3CoreField xStar lam = 0)
    {μ₀ μ₁ μ₂ : ℝ} (h01 : μ₀ < μ₁) (h12 : μ₁ < μ₂) (h2_neg : μ₂ < 0)
    (hr0 : ex3CharPoly (1 / 4 + ((3 / 2) * lam - (1 / 5) * xStar 0))
      ((3 / 2) * lam - (1 / 5) * xStar 1) (-11 / 20 + ((3 / 2) * lam - (1 / 5) * xStar 2)) μ₀ = 0)
    (hr1 : ex3CharPoly (1 / 4 + ((3 / 2) * lam - (1 / 5) * xStar 0))
      ((3 / 2) * lam - (1 / 5) * xStar 1) (-11 / 20 + ((3 / 2) * lam - (1 / 5) * xStar 2)) μ₁ = 0)
    (hr2 : ex3CharPoly (1 / 4 + ((3 / 2) * lam - (1 / 5) * xStar 0))
      ((3 / 2) * lam - (1 / 5) * xStar 1) (-11 / 20 + ((3 / 2) * lam - (1 / 5) * xStar 2)) μ₂ =
      0) :
    ODE.IsAsympStableEquilibrium (fun x ↦ ex3CoreField x lam) xStar := by
  let a₀ : ℝ := 1 / 4 + ((3 / 2) * lam - (1 / 5) * xStar 0)
  let a₁ : ℝ := (3 / 2) * lam - (1 / 5) * xStar 1
  let a₂ : ℝ := -11 / 20 + ((3 / 2) * lam - (1 / 5) * xStar 2)
  let e := ex3EigCLE a₀ a₂ h01.ne (h01.trans h12).ne h12.ne
  have hv_cd : ContDiff ℝ 1 (fun x ↦ ex3CoreField x lam) :=
    (((isSmoothParamScalarResponse_slotCoreParamResponse ex3Source contDiff_ex3CoreG).slice
      lam).contDiff_scalarField).of_le (by decide)
  let wField : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun u ↦ e (ex3CoreField (e.symm u + xStar) lam)
  have hw_cd : ContDiff ℝ 1 wField :=
    e.contDiff.comp (hv_cd.comp (e.symm.contDiff.add contDiff_const))
  have hw0 : wField 0 = 0 := by simp [wField, hx0]
  rcases hasFDerivAt_ex3CoreField lam xStar with ⟨hd0, hd1, hd2⟩
  let J : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ fderiv ℝ (fun x ↦ ex3CoreField x lam i) xStar
  have hfd_core : HasFDerivAt (fun x ↦ ex3CoreField x lam) J xStar :=
    hasFDerivAt_pi.mpr (fin3_cases (hd0.fderiv ▸ hd0) (hd1.fderiv ▸ hd1) (hd2.fderiv ▸ hd2))
  have hfd_shift : HasFDerivAt (fun u : Fin 3 → ℝ ↦ e.symm u + xStar)
      (e.symm : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) 0 := by
    simpa using (e.symm : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)).hasFDerivAt.add_const xStar
  have hfd_w : HasFDerivAt wField
      ((e : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)).comp
        (J.comp (e.symm : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)))) 0 := by
    have hcore_pt : HasFDerivAt (fun x ↦ ex3CoreField x lam) J (e.symm (0 : Fin 3 → ℝ) + xStar) :=
      by rw [map_zero, zero_add]; exact hfd_core
    have hmid : HasFDerivAt (fun u : Fin 3 → ℝ ↦ ex3CoreField (e.symm u + xStar) lam)
        (J.comp (e.symm : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))) 0 :=
      HasFDerivAt.comp (g := fun x ↦ ex3CoreField x lam)
        (f := fun u : Fin 3 → ℝ ↦ e.symm u + xStar) 0 hcore_pt hfd_shift
    exact ((e : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)).hasFDerivAt
      (x := ex3CoreField (e.symm 0 + xStar) lam)).comp 0 hmid
  have heig : ∀ {μ : ℝ}, ex3CharPoly a₀ a₁ a₂ μ = 0 →
      J (ex3EigVec a₀ a₂ μ) = μ • ex3EigVec a₀ a₂ μ := fun {μ} hμ ↦ by
    ext i; revert i; refine fin3_cases ?_ ?_ ?_
    · rw [ContinuousLinearMap.pi_apply, hd0.fderiv]; simp [ex3EigVec, a₀]; ring
    · rw [ContinuousLinearMap.pi_apply, hd1.fderiv]
      simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        Pi.smul_apply, ex3EigVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      change (1 / 4) * (4 * (μ - a₂)) + a₁ * (-(80 / 11) * (μ - a₀) * (μ - a₂)) -
        (11 / 20) * 1 = μ * (-(80 / 11) * (μ - a₀) * (μ - a₂))
      have hpoly : ex3CharPoly a₀ a₁ a₂ μ = 0 := hμ
      unfold ex3CharPoly at hpoly
      linear_combination (80 / 11) * hpoly
    · rw [ContinuousLinearMap.pi_apply, hd2.fderiv]; simp [ex3EigVec, a₂]
  let p : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := fun k ↦ ContinuousLinearMap.proj k
  have hL_eq : ((e : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)).comp
      (J.comp (e.symm : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)))) =
      ContinuousLinearMap.pi ![μ₀ • p 0, μ₁ • p 1, μ₂ • p 2] := by
    ext u i
    have hsym : e.symm u = u 0 • ex3EigVec a₀ a₂ μ₀ + u 1 • ex3EigVec a₀ a₂ μ₁ +
        u 2 • ex3EigVec a₀ a₂ μ₂ := rfl
    have hJu : J (e.symm u) = e.symm ![μ₀ * u 0, μ₁ * u 1, μ₂ * u 2] := by
      rw [hsym, map_add, map_add, map_smul, map_smul, map_smul, heig hr0, heig hr1, heig hr2,
        smul_smul, smul_smul, smul_smul, mul_comm (u 0) μ₀, mul_comm (u 1) μ₁, mul_comm (u 2) μ₂]
      rfl
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change e (J (e.symm u)) i = (ContinuousLinearMap.pi ![μ₀ • p 0, μ₁ • p 1, μ₂ • p 2] u) i
    rw [hJu, e.apply_symm_apply, ContinuousLinearMap.pi_apply]
    revert i; exact fin3_cases (by simp [p]) (by simp [p]) (by simp [p])
  have hfd_w_i : ∀ i : Fin 3, HasFDerivAt (fun u ↦ wField u i)
      (![μ₀ • p 0, μ₁ • p 1, μ₂ • p 2] i) 0 := hasFDerivAt_pi.mp (hL_eq ▸ hfd_w)
  have hst_w : ODE.IsAsympStableEquilibrium wField 0 :=
    ODE.isAsympStableEquilibrium_of_lowerTriangular_neg hw_cd hw0
      (fin3_cases
        (fin3_cases (fun h ↦ by omega) (fun _ ↦ by rw [(hfd_w_i 0).fderiv]; simp [p])
          (fun _ ↦ by rw [(hfd_w_i 0).fderiv]; simp [p]))
        (fin3_cases (fun h ↦ by omega) (fun h ↦ by omega)
          (fun _ ↦ by rw [(hfd_w_i 1).fderiv]; simp [p]))
        (fin3_cases (fun h ↦ by omega) (fun h ↦ by omega) (fun h ↦ by omega)))
      (fin3_cases (by rw [(hfd_w_i 0).fderiv]; simp [p]; linarith)
        (by rw [(hfd_w_i 1).fderiv]; simp [p]; linarith)
        (by rw [(hfd_w_i 2).fderiv]; simp [p]; linarith))
  have hst_shift : ODE.IsAsympStableEquilibrium
      (fun y ↦ ex3CoreField (y + xStar) lam) 0 := by
    rw [← ODE.isAsympStableEquilibrium_conj_iff e]; simpa [wField] using hst_w
  rw [ODE.isAsympStableEquilibrium_iff] at hst_shift ⊢
  refine ⟨hx0, fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨δ, hδ, hlyap⟩ := hst_shift.2.1 ε hε
    refine ⟨δ, hδ, fun x₀ hx₀ T hT x hx t ht ↦ ?_⟩
    have hy : ODE.IsForwardODESolIco (fun y ↦ ex3CoreField (y + xStar) lam) Set.univ
        (x₀ - xStar) T (fun s ↦ x s - xStar) :=
      ODE.isForwardODESolIco_iff.mpr ⟨hT, by simp [hx.apply_zero], fun _ _ ↦ Set.mem_univ _,
        fun s hs ↦ by simpa using (hx.hasDerivWithinAt hs).sub_const xStar⟩
    simpa [dist_eq_norm] using hlyap (x₀ - xStar) (by simpa [dist_eq_norm] using hx₀) T hT _ hy t ht
  · obtain ⟨δ₀, hδ₀, hattr⟩ := hst_shift.2.2
    refine ⟨δ₀, hδ₀, fun x₀ hx₀ ↦ ?_⟩
    obtain ⟨⟨y, hy⟩, hconv⟩ := hattr (x₀ - xStar) (by simpa [dist_eq_norm] using hx₀)
    refine ⟨⟨fun s ↦ y s + xStar, ODE.isGlobalForwardODESol_iff.mpr ⟨by simp [hy.apply_zero],
      fun _ _ ↦ Set.mem_univ _, fun s hs ↦ by
        simpa using (hy.hasDerivWithinAt hs).add_const xStar⟩⟩, fun x hx ↦ ?_⟩
    have hy_sol : ODE.IsGlobalForwardODESol (fun z ↦ ex3CoreField (z + xStar) lam) Set.univ
        (x₀ - xStar) (fun s ↦ x s - xStar) :=
      ODE.isGlobalForwardODESol_iff.mpr ⟨by simp [hx.apply_zero], fun _ _ ↦ Set.mem_univ _,
        fun s hs ↦ by simpa using (hx.hasDerivWithinAt hs).sub_const xStar⟩
    simpa using (hconv _ hy_sol).add_const xStar

/-- For sufficiently small $\lambda > 0$, `ex3Branch lam` is locally asymptotically stable for
`ex3CoreField · lam` and `ex3AugBranch lam` is locally asymptotically stable for `ex3Field · lam`.
-/
theorem eventually_isAsympStableEquilibrium_ex3AugBranch :
    ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      ODE.IsAsympStableEquilibrium (fun x ↦ ex3CoreField x lam) (ex3Branch lam) ∧
      ODE.IsAsympStableEquilibrium (fun z ↦ ex3Field z lam) (ex3AugBranch lam) := by
  rcases ex3ReluctantW_props with ⟨hw0, hw_sm, hw_deriv, _, _⟩
  let a₀ : ℝ → ℝ := fun lam ↦ 1 / 4 + ((3 / 2) * lam - (1 / 5) * ex3Branch lam 0)
  let a₁ : ℝ → ℝ := fun lam ↦ (3 / 2) * lam - (1 / 5) * ex3Branch lam 1
  let a₂ : ℝ → ℝ := fun lam ↦ -11 / 20 + ((3 / 2) * lam - (1 / 5) * ex3Branch lam 2)
  have ha₀_cont : ContinuousAt a₀ 0 := by
    refine continuousAt_const.add (((continuousAt_id.const_mul _).sub
      ((ex3Branch_steadyState.1 0).continuousAt.const_mul _)))
  have ha₀_0 : a₀ 0 = 1 / 4 := by simp [a₀, ex3Branch_at_zero]
  have ha₁_eq : ∀ lam, a₁ lam = (1 / 5) * lam * ex3ReluctantW lam := fun lam ↦ by
    simp only [a₁, ex3Branch_def, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  have ha₂_eq : ∀ lam, a₂ lam = -11 / 20 - a₁ lam := fun lam ↦ by
    rw [ha₁_eq]; simp only [a₂, ex3Branch_def, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]; ring
  have ha₁_cont : ContinuousAt a₁ 0 := by
    have heq : a₁ = fun lam ↦ (1 / 5) * lam * ex3ReluctantW lam := funext ha₁_eq
    rw [heq]; exact (continuousAt_id.const_mul _).mul hw_sm.continuousAt
  have ha₁_0 : a₁ 0 = 0 := by rw [ha₁_eq]; ring
  have ha₂_cont : ContinuousAt a₂ 0 := by
    have heq : a₂ = fun lam ↦ -11 / 20 - a₁ lam := funext ha₂_eq
    rw [heq]; exact continuousAt_const.sub ha₁_cont
  have ha₂_0 : a₂ 0 = -11 / 20 := by rw [ha₂_eq, ha₁_0]; ring
  have hp_m1 : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ex3CharPoly (a₀ lam) (a₁ lam) (a₂ lam) (-1) < 0 := by
    have hc : ContinuousAt (fun lam ↦ ex3CharPoly (a₀ lam) (a₁ lam) (a₂ lam) (-1)) 0 := by
      unfold ex3CharPoly
      exact (((continuousAt_const.sub ha₀_cont).mul (continuousAt_const.sub ha₁_cont)).mul
        (continuousAt_const.sub ha₂_cont)).add ((continuousAt_const.sub ha₂_cont).const_mul _)
        |>.sub continuousAt_const
    have hval : ex3CharPoly (a₀ 0) (a₁ 0) (a₂ 0) (-1) = -7 / 10 := by
      rw [ha₀_0, ha₁_0, ha₂_0]; unfold ex3CharPoly; norm_num
    exact (hc.eventually (Iio_mem_nhds (by dsimp only; rw [hval]; norm_num))).filter_mono
      nhdsWithin_le_nhds
  have hp_m320 : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 < ex3CharPoly (a₀ lam) (a₁ lam) (a₂ lam) (-3 / 20) := by
    have hc : ContinuousAt (fun lam ↦ ex3CharPoly (a₀ lam) (a₁ lam) (a₂ lam) (-3 / 20)) 0 := by
      unfold ex3CharPoly
      exact (((continuousAt_const.sub ha₀_cont).mul (continuousAt_const.sub ha₁_cont)).mul
        (continuousAt_const.sub ha₂_cont)).add ((continuousAt_const.sub ha₂_cont).const_mul _)
        |>.sub continuousAt_const
    have hval : ex3CharPoly (a₀ 0) (a₁ 0) (a₂ 0) (-3 / 20) = 27 / 8000 := by
      rw [ha₀_0, ha₁_0, ha₂_0]; unfold ex3CharPoly; norm_num
    exact (hc.eventually (Ioi_mem_nhds (by dsimp only; rw [hval]; norm_num))).filter_mono
      nhdsWithin_le_nhds
  have hw_slope : Tendsto (fun lam ↦ ex3ReluctantW lam / lam) (𝓝[>] (0 : ℝ)) (𝓝 (81 / 11)) := by
    have hlim : Tendsto (fun t ↦ t⁻¹ * ex3ReluctantW t) (𝓝[>] 0) (𝓝 (81 / 11)) := by
      simpa [hw0, slope_def_field] using hw_deriv.tendsto_slope_zero_right
    exact hlim.congr fun t ↦ by ring
  have hp_0 : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 < ex3CharPoly (a₀ lam) (a₁ lam) (a₂ lam) 0 := by
    have hw_pos : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 < ex3ReluctantW lam := by
      filter_upwards [eventually_pos_nhdsGT, hw_slope.eventually
        (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 81 / 11))] with lam hlam hdiv
      exact (div_pos_iff_of_pos_right hlam).mp hdiv
    have hfac_cont : ContinuousAt (fun lam ↦ a₀ lam * (11 / 20 + a₁ lam) + 11 / 80) 0 :=
      (ha₀_cont.mul (continuousAt_const.add ha₁_cont)).add continuousAt_const
    have hfac_pos : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 < a₀ lam * (11 / 20 + a₁ lam) + 11 / 80 :=
      (hfac_cont.eventually (Ioi_mem_nhds (by dsimp only; rw [ha₀_0, ha₁_0]; norm_num))).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [eventually_pos_nhdsGT, hw_pos, hfac_pos] with lam hlam hw hfac
    have hid : ex3CharPoly (a₀ lam) (a₁ lam) (a₂ lam) 0 =
        a₁ lam * (a₀ lam * (11 / 20 + a₁ lam) + 11 / 80) := by
      rw [ha₂_eq]; unfold ex3CharPoly; ring
    have ha₁_pos : 0 < a₁ lam := by rw [ha₁_eq]; positivity
    rw [hid]; exact mul_pos ha₁_pos hfac
  have hp_mlam : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ex3CharPoly (a₀ lam) (a₁ lam) (a₂ lam) (-lam) < 0 := by
    let r₀ : ℝ → ℝ := fun lam ↦ 3 / 2 - (1 / 5) * ex3Q0 (ex3ReluctantW lam) lam
    let r₁ : ℝ → ℝ := fun lam ↦ (1 / 5) * (ex3ReluctantW lam / lam)
    have hr₀_lim : Tendsto r₀ (𝓝[>] (0 : ℝ)) (𝓝 (-9 / 5)) := by
      have hc : ContinuousAt r₀ 0 := by
        refine continuousAt_const.sub (ContinuousAt.const_mul ?_ _)
        unfold ex3Q0
        exact (continuousAt_const.add (hw_sm.continuousAt.const_mul _)).add
          (continuousAt_id.mul (continuousAt_const.add ((hw_sm.continuousAt.pow 2).const_mul _)))
      have h0 : r₀ 0 = -9 / 5 := by simp [r₀, hw0, ex3Q0]; ring
      exact h0 ▸ hc.tendsto.mono_left nhdsWithin_le_nhds
    have hr₁_lim : Tendsto r₁ (𝓝[>] (0 : ℝ)) (𝓝 (81 / 55)) := by
      have h := hw_slope.const_mul (1 / 5 : ℝ)
      rwa [show (1 / 5 : ℝ) * (81 / 11) = 81 / 55 by norm_num] at h
    let psiF : ℝ × ℝ × ℝ → ℝ := fun q ↦
      -(1 / 4) * (1 - q.1 * q.2.2) +
        ((1 + q.2.1) + (1 / 4) * q.2.2 + q.1 * (1 + q.2.1) * q.2.2) *
          (11 / 20 - q.1 * (1 - q.1 * q.2.2)) + (11 / 80) * q.2.2
    let psi2 : ℝ → ℝ := fun lam ↦ psiF (lam, r₀ lam, r₁ lam)
    have hpsi2_lim : Tendsto psi2 (𝓝[>] (0 : ℝ)) (𝓝 (-57 / 200)) := by
      have hF_cont : Continuous psiF := by dsimp [psiF]; fun_prop
      have hid_lim : Tendsto (fun lam : ℝ ↦ lam) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
      have h := (hF_cont.tendsto ((0 : ℝ), (-9 / 5 : ℝ), (81 / 55 : ℝ))).comp
        (hid_lim.prodMk_nhds (hr₀_lim.prodMk_nhds hr₁_lim))
      rwa [show psiF (0, -9 / 5, 81 / 55) = -57 / 200 by dsimp [psiF]; norm_num] at h
    filter_upwards [eventually_pos_nhdsGT, hpsi2_lim.eventually
      (Iio_mem_nhds (by norm_num : (-57 / 200 : ℝ) < 0))] with lam hlam hneg
    have ha₀_r : a₀ lam = 1 / 4 + lam * r₀ lam := by
      simp only [a₀, r₀, ex3Branch_def, Matrix.cons_val_zero, ex3Q0]; ring
    have ha₁_r : a₁ lam = lam ^ 2 * r₁ lam := by
      rw [ha₁_eq]; dsimp [r₁]; field_simp [hlam.ne']
    have hfac : ex3CharPoly (a₀ lam) (a₁ lam) (a₂ lam) (-lam) = lam ^ 2 * psi2 lam := by
      rw [ha₂_eq, ha₀_r, ha₁_r]; unfold ex3CharPoly; dsimp [psi2, psiF]; ring
    rw [hfac]; exact mul_neg_of_pos_of_neg (sq_pos_of_pos hlam) hneg
  filter_upwards [eventually_pos_nhdsGT, isSteadyStateBranch_iff.mp ex3Branch_steadyState.2.1,
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 3 / 20), hp_m1, hp_m320, hp_mlam, hp_0]
    with lam hlam hx0 hlam_lt hm1 hm320 hmlam h0
  let p := ex3CharPoly (a₀ lam) (a₁ lam) (a₂ lam)
  have hp_cont : Continuous p := by unfold p ex3CharPoly; fun_prop
  obtain ⟨μ₀, hμ₀_mem, hμ₀_eq⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ -3 / 20)
    hp_cont.continuousOn ⟨hm1.le, hm320.le⟩
  obtain ⟨μ₁, hμ₁_mem, hμ₁_eq⟩ := intermediate_value_Icc'
    (by linarith [hlam_lt.2] : (-3 / 20 : ℝ) ≤ -lam) hp_cont.continuousOn ⟨hmlam.le, hm320.le⟩
  obtain ⟨μ₂, hμ₂_mem, hμ₂_eq⟩ := intermediate_value_Icc (by linarith : -lam ≤ (0 : ℝ))
    hp_cont.continuousOn ⟨hmlam.le, h0.le⟩
  have hμ₀_lt : μ₀ < -3 / 20 := lt_of_le_of_ne hμ₀_mem.2 fun h ↦ by subst h; linarith
  have hμ₁_gt : -3 / 20 < μ₁ := lt_of_le_of_ne hμ₁_mem.1 fun h ↦ by subst h; linarith
  have hμ₁_lt : μ₁ < -lam := lt_of_le_of_ne hμ₁_mem.2 fun h ↦ by subst h; linarith
  have hμ₂_gt : -lam < μ₂ := lt_of_le_of_ne hμ₂_mem.1 fun h ↦ by subst h; linarith
  have hμ₂_lt : μ₂ < 0 := lt_of_le_of_ne hμ₂_mem.2 fun h ↦ by subst h; linarith
  have hst_core := isAsympStable_ex3Core_of_roots hx0 (hμ₀_lt.trans hμ₁_gt)
    (hμ₁_lt.trans hμ₂_gt) hμ₂_lt hμ₀_eq hμ₁_eq hμ₂_eq
  have htr := isAsympStableEquilibrium_augParamScalarField_trigSliceAuxResponse_iff
    (isSmoothParamScalarResponse_slotCoreParamResponse ex3Source contDiff_ex3CoreG) hx0
  exact ⟨hst_core, by rw [ex3Field_def, ex3AugBranch_def]; exact htr.2.mpr hst_core⟩

end Ex3ConcreteRealization

end Papers.arxiv_2311_17186.Hypernetwork
