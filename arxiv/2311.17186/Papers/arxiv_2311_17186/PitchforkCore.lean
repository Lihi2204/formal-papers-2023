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
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Disconnected Three-Node Pitchfork Core and Augmented Hypernetwork

Formalizes the disconnected three-node pitchfork core, its five-node augmented hypernetwork,
the unique locally asymptotically stable synchronous equilibrium for $\lambda < 0$, the pair of
locally asymptotically stable pitchfork branches $x^\pm(\lambda) = (\pm\sqrt{\lambda},
\mp\sqrt{\lambda}, 0)$ with reluctant splitting $y_0(\lambda) - y_1(\lambda) \sim \lambda^{3/2}$
for $\lambda \in (0, 2)$, and the unconditional cancellation theorem refuting
$y_s(\lambda) \sim \lambda^{\hat{p}}$ along `ex2BranchPos` from Section 5 (Example 5.1) of
Sören von der Gracht, Eddie Nijholt, and Bob Rink, *Higher order interactions lead to "reluctant"
synchrony breaking* (`arXiv:2311.17186v3`), under standard Lean axioms.

## Main declarations

- **Disconnected three-node core and five-node augmented hypernetwork**:
  `Hypernetwork.ex2Source`, `Hypernetwork.ex2Core`, `Hypernetwork.ex2HRel`,
  `Hypernetwork.isTypeConsistent_ex2Core`, `Hypernetwork.ex2Net`,
  `Hypernetwork.isTypeConsistent_ex2Net`.
- **Cubic pitchfork response and $\lambda < 0$ synchronous equilibrium**:
  `Hypernetwork.ex2CoreG`, `Hypernetwork.ex2CoreField`, `Hypernetwork.ex2Field`,
  `Hypernetwork.ex2CoreField_eq_zero_iff_of_neg`,
  `Hypernetwork.isAsympStableEquilibrium_ex2CoreField_zero`,
  `Hypernetwork.ex2SyncBranch`, `Hypernetwork.ex2Field_eq_zero_iff_of_neg`,
  `Hypernetwork.isAsympStableEquilibrium_ex2SyncBranch`.
- **$\lambda > 0$ pitchfork branches, stability, and $O(\lambda^{3/2})$ splitting**:
  `Hypernetwork.ex2BranchPos`, `Hypernetwork.ex2BranchNeg`, `Hypernetwork.ex2AugBranchPos`,
  `Hypernetwork.ex2AugBranchNeg`, `Hypernetwork.ex2BranchPos_invariants`,
  `Hypernetwork.ex2BranchNeg_invariants`,
  `Hypernetwork.ex2AugBranchPos_stability_and_asymptotics`,
  `Hypernetwork.ex2AugBranchNeg_stability_and_asymptotics`.
- **Unconditional counterexample to $y_s(\lambda) \sim \lambda^{\hat{p}}$**:
  `Hypernetwork.not_hasAsymptoticPower_paperHatOrder_ex2BranchPos`.

## Source correspondence

- Section 5 Example 5.1 (`arXiv:2311.17186v3`, `examples/ex2.tex`, `main.tex`
  lines 784–862): `Hypernetwork.ex2Core`, `Hypernetwork.ex2Net`, `Hypernetwork.ex2CoreG`,
  `Hypernetwork.ex2CoreField_eq_zero_iff_of_neg`,
  `Hypernetwork.isAsympStableEquilibrium_ex2CoreField_zero`,
  `Hypernetwork.isAsympStableEquilibrium_ex2SyncBranch`,
  `Hypernetwork.ex2BranchPos_invariants`, `Hypernetwork.ex2BranchNeg_invariants`,
  `Hypernetwork.ex2AugBranchPos_stability_and_asymptotics`,
  `Hypernetwork.ex2AugBranchNeg_stability_and_asymptotics`.

## Formalization Notes

- **Cancellation of the $O(\lambda^{1/2})$ linear core sum in Example 5.1 (`arXiv:2311.17186v3`,
  Theorem 4.2 `\label{mainbifurcation}` vs. Example 5.1 `\label{systembifwithpara2c}`)**:
  Theorem 4.2 asserts that for generic $F$, $y_0(\lambda), y_1(\lambda) \sim \lambda^{\hat{p}}$
  where $\hat{p} = \min(s_1, \dots, s_n, 1)$ (`paperHatOrder`). Along the pitchfork branch
  $x^+(\lambda) = (\sqrt{\lambda}, -\sqrt{\lambda}, 0)$ of Example 5.1, one has
  $\hat{p} = \min(1/2, 1/2, \infty, 1) = 1/2$, whereas $x_0(\lambda) + x_1(\lambda) + x_2(\lambda)
  = 0$ identically. Because half-permutation symmetry forces the linear $X$-part of $F$ on both
  even and odd slices to be a scalar multiple of $x_0 + x_1 + x_2$, the $\lambda^{1/2}$ term in
  $F(y_s, x_{S^s}(\lambda), \lambda) = 0$ vanishes identically for **every** smooth
  half-permutation-invariant $F$, forcing $y_s(\lambda) = O(\lambda^1)$ (`genericComponentOrder =
  1 > 1/2 = paperHatOrder`), proved unconditionally in
  `Hypernetwork.not_hasAsymptoticPower_paperHatOrder_ex2BranchPos`. The reluctant difference
  asymptotics $y_0(\lambda) - y_1(\lambda) \sim \lambda^{\bar{p}} = \lambda^{3/2}$ holds as stated.
-/

public section

open Filter Finset Asymptotics
open scoped ContDiff Topology BigOperators

namespace Papers.arxiv_2311_17186.Hypernetwork

private lemma fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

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

/-! ### 1. Disconnected Three-Node Core and Augmented Five-Node Hypernetwork -/

section Ex2Carrier

/-- Source map of the disconnected three-node dyadic core: slot `0` is the self-loop `v → v`;
slot `1` swaps `0 ↔ 1` and fixes `2`. -/
def ex2Source : Fin 3 → Fin 2 → Fin 3
  | v, ⟨0, _⟩ => v
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => 0
  | ⟨2, _⟩, ⟨1, _⟩ => 2

@[simp, grind =] theorem ex2Source_zero (v : Fin 3) : ex2Source v 0 = v := by rfl
@[simp, grind =] theorem ex2Source_zero_one : ex2Source 0 1 = 1 := by rfl
@[simp, grind =] theorem ex2Source_one_one : ex2Source 1 1 = 0 := by rfl
@[simp, grind =] theorem ex2Source_two_one : ex2Source 2 1 = 2 := by rfl

/-- Disconnected three-node dyadic core hypernetwork on `Fin 3` (`0 ↔ 1`, `2 ↺`). -/
abbrev ex2Core : Hypernetwork (Fin 3) (Fin 3 × Fin 2) := slotDyadicNet ex2Source

theorem ex2Core_def : ex2Core = slotDyadicNet ex2Source := by rfl

/-- Slot-color equivalence relation on the edges of `ex2Core`. -/
abbrev ex2HRel : Setoid (Fin 3 × Fin 2) := slotHRel 3 2

/-- Type consistency of `(ex2Core, ⊤, ex2HRel)`. -/
theorem isTypeConsistent_ex2Core : ex2Core.IsTypeConsistent ⊤ ex2HRel :=
  isTypeConsistent_slotDyadicNet ex2Source

/-- Five-node augmented hypernetwork built over the disconnected core `ex2Core`. -/
abbrev ex2Net : Hypernetwork (AugNode (Fin 3)) (AugEdge 2 (Fin 3 × Fin 2)) :=
  ex2Core.augmented (Nat.le_succ 1)

theorem ex2Net_def : ex2Net = ex2Core.augmented (Nat.le_succ 1) := by rfl

/-- Type consistency of the augmented hypernetwork `ex2Net`. -/
theorem isTypeConsistent_ex2Net :
    ex2Net.IsTypeConsistent (augVRel ⊤) (augHRel ex2HRel) :=
  isTypeConsistent_augmented_top isTypeConsistent_ex2Core (Nat.le_succ 1)

end Ex2Carrier

/-! ### 2. Cubic Pitchfork Response and Unique Stable Synchronous Equilibrium for $\lambda < 0$ -/

section Ex2DynamicsAndSync

/-- Cubic pitchfork core response $G(X_0, X_1; \lambda) = -X_0 - X_1 + \lambda X_0 - X_0^3$. -/
def ex2CoreG (p : (Fin 2 → ℝ) × ℝ) : ℝ :=
  -p.1 0 - p.1 1 + p.2 * p.1 0 - (p.1 0) ^ 3

theorem ex2CoreG_def (p : (Fin 2 → ℝ) × ℝ) :
    ex2CoreG p = -p.1 0 - p.1 1 + p.2 * p.1 0 - (p.1 0) ^ 3 := by rfl

@[simp, grind =]
theorem ex2CoreG_apply (u : Fin 2 → ℝ) (lam : ℝ) :
    ex2CoreG (u, lam) = -u 0 - u 1 + lam * u 0 - (u 0) ^ 3 := by rfl

/-- Joint `ContDiff ℝ ∞` smoothness of `ex2CoreG`. -/
theorem contDiff_ex2CoreG : ContDiff ℝ ∞ ex2CoreG := by
  have hu : ∀ c : Fin 2, ContDiff ℝ ∞ (fun p : (Fin 2 → ℝ) × ℝ ↦ p.1 c) := fun c ↦
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) c).comp contDiff_fst
  exact (((hu 0).neg.sub (hu 1)).add (contDiff_snd.mul (hu 0))).sub ((hu 0).pow 3)

/-- Admissible parametric scalar vector field on `ex2Core` induced by `ex2CoreG`. -/
def ex2CoreField : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) :=
  ex2Core.paramScalarField (slotCoreParamResponse ex2Source ex2CoreG)

theorem ex2CoreField_def :
    ex2CoreField = ex2Core.paramScalarField (slotCoreParamResponse ex2Source ex2CoreG) := by rfl

/-- Admissibility of `ex2CoreField` on `ex2Core`. -/
theorem isAdmissibleParamScalarField_ex2CoreField :
    ex2Core.IsAdmissibleParamScalarField ⊤ ex2HRel isTypeConsistent_ex2Core ex2CoreField :=
  isAdmissibleParamScalarField_slotCoreParamResponse ex2Source contDiff_ex2CoreG

@[simp, grind =]
theorem ex2CoreField_zero_apply (x : Fin 3 → ℝ) (lam : ℝ) :
    ex2CoreField x lam 0 = -x 0 - x 1 + lam * x 0 - (x 0) ^ 3 := by
  rw [ex2CoreField_def, slotDyadicNet_paramScalarField_apply]; simp

@[simp, grind =]
theorem ex2CoreField_one_apply (x : Fin 3 → ℝ) (lam : ℝ) :
    ex2CoreField x lam 1 = -x 1 - x 0 + lam * x 1 - (x 1) ^ 3 := by
  rw [ex2CoreField_def, slotDyadicNet_paramScalarField_apply]; simp

@[simp, grind =]
theorem ex2CoreField_two_apply (x : Fin 3 → ℝ) (lam : ℝ) :
    ex2CoreField x lam 2 = -x 2 - x 2 + lam * x 2 - (x 2) ^ 3 := by
  rw [ex2CoreField_def, slotDyadicNet_paramScalarField_apply]; simp

/-- Admissible parametric scalar vector field on `ex2Net` built from `ex2CoreG` and
`trigSliceAuxResponse`. -/
noncomputable def ex2Field : (AugNode (Fin 3) → ℝ) → ℝ → (AugNode (Fin 3) → ℝ) :=
  augParamScalarField ex2Core (Nat.le_succ 1) id
    (slotCoreParamResponse ex2Source ex2CoreG) trigSliceAuxResponse

theorem ex2Field_def :
    ex2Field = augParamScalarField ex2Core (Nat.le_succ 1) id
      (slotCoreParamResponse ex2Source ex2CoreG) trigSliceAuxResponse := by rfl

/-- Admissibility of `ex2Field` on `ex2Net`. -/
theorem isAdmissibleParamScalarField_ex2Field :
    ex2Net.IsAdmissibleParamScalarField (augVRel ⊤) (augHRel ex2HRel)
      isTypeConsistent_ex2Net ex2Field :=
  isAdmissibleParamScalarField_augParamScalarField isTypeConsistent_ex2Core (Nat.le_succ 1)
    (fun _ _ ↦ trivial) (isParamScalarSymmetricResponse_slotCoreParamResponse ex2Source ex2CoreG)
    (isSmoothParamScalarResponse_slotCoreParamResponse ex2Source contDiff_ex2CoreG)
    isHalfPermInvariant_trigSliceAuxResponse contDiff_trigSliceAuxResponse

/-- For $\lambda < 0$, the origin $x = 0$ is the unique real equilibrium of `ex2CoreField`. -/
theorem ex2CoreField_eq_zero_iff_of_neg {lam : ℝ} (hlam : lam < 0) (x : Fin 3 → ℝ) :
    ex2CoreField x lam = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have h0 : -x 0 - x 1 + lam * x 0 - (x 0) ^ 3 = 0 := by simpa using congrFun hx 0
    have h1 : -x 1 - x 0 + lam * x 1 - (x 1) ^ 3 = 0 := by simpa using congrFun hx 1
    have h2 : -x 2 - x 2 + lam * x 2 - (x 2) ^ 3 = 0 := by simpa using congrFun hx 2
    have hx2 : x 2 = 0 := by
      rcases mul_eq_zero.mp (show x 2 * (-2 + lam - (x 2) ^ 2) = 0 by linarith) with hz | hneg
      · exact hz
      · linarith [sq_nonneg (x 2)]
    have henergy : -(x 0 + x 1) ^ 2 + lam * ((x 0) ^ 2 + (x 1) ^ 2) -
        ((x 0) ^ 4 + (x 1) ^ 4) = 0 := by
      calc -(x 0 + x 1) ^ 2 + lam * ((x 0) ^ 2 + (x 1) ^ 2) - ((x 0) ^ 4 + (x 1) ^ 4)
          = x 0 * (-x 0 - x 1 + lam * x 0 - (x 0) ^ 3) +
              x 1 * (-x 1 - x 0 + lam * x 1 - (x 1) ^ 3) := by ring
        _ = 0 := by rw [h0, h1]; ring
    have hsq0 : (x 0) ^ 2 + (x 1) ^ 2 = 0 := by
      by_contra hne
      have hlt := mul_neg_of_neg_of_pos hlam (lt_of_le_of_ne (by positivity) (Ne.symm hne))
      nlinarith [sq_nonneg (x 0 + x 1), show 0 ≤ (x 0) ^ 4 + (x 1) ^ 4 by positivity]
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    exact funext (fin3_cases hx0 hx1 hx2)
  · subst hx
    exact funext (fin3_cases (by simp) (by simp) (by simp))

private lemma hasFDerivAt_ex2CoreField (lam : ℝ) (xStar : Fin 3 → ℝ) :
    let p : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := fun k ↦ ContinuousLinearMap.proj k
    HasFDerivAt (fun x ↦ ex2CoreField x lam)
      (ContinuousLinearMap.pi ![(-1 + lam - 3 * xStar 0 ^ 2) • p 0 - p 1,
        -p 0 + (-1 + lam - 3 * xStar 1 ^ 2) • p 1,
        (-2 + lam - 3 * xStar 2 ^ 2) • p 2]) xStar := by
  intro p
  have hcub : ∀ k : Fin 3, HasFDerivAt (fun x : Fin 3 → ℝ ↦ (x k) ^ 3)
      ((3 * xStar k ^ 2) • p k) xStar := fun k ↦ by
    have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * xStar k ^ 2) (p k xStar) := by
      simpa [p] using (hasDerivAt_pow 3 (xStar k)).congr_deriv (by ring)
    exact hd1.comp_hasFDerivAt xStar (p k).hasFDerivAt
  rw [hasFDerivAt_pi]; refine fin3_cases ?_ ?_ ?_
  · have hd : HasFDerivAt _ ((-1 + lam - 3 * xStar 0 ^ 2) • p 0 - p 1) xStar :=
      ((((p 0).hasFDerivAt.const_mul (-1 + lam)).sub (p 1).hasFDerivAt).sub
        (hcub 0)).congr_fderiv (by ext u; simp [p]; ring)
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by simp [p]; ring)
  · have hd : HasFDerivAt _ (-p 0 + (-1 + lam - 3 * xStar 1 ^ 2) • p 1) xStar :=
      (((p 0).hasFDerivAt.neg.add ((p 1).hasFDerivAt.const_mul (-1 + lam))).sub
        (hcub 1)).congr_fderiv (by ext u; simp [p]; ring)
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by simp [p]; ring)
  · have hd : HasFDerivAt _ ((-2 + lam - 3 * xStar 2 ^ 2) • p 2) xStar :=
      (((p 2).hasFDerivAt.const_mul (-2 + lam)).sub (hcub 2)).congr_fderiv
        (by ext u; simp [p]; ring)
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by simp [p]; ring)

/-- For $\lambda < 0$, the origin $x = 0$ is locally asymptotically stable for `ex2CoreField`. -/
theorem isAsympStableEquilibrium_ex2CoreField_zero {lam : ℝ} (hlam : lam < 0) :
    ODE.IsAsympStableEquilibrium (fun x ↦ ex2CoreField x lam) 0 := by
  have hv_cd : ContDiff ℝ 1 (fun x ↦ ex2CoreField x lam) :=
    (((isSmoothParamScalarResponse_slotCoreParamResponse ex2Source contDiff_ex2CoreG).slice
      lam).contDiff_scalarField).of_le (by decide)
  have hx0 : ex2CoreField 0 lam = 0 := (ex2CoreField_eq_zero_iff_of_neg hlam 0).mpr rfl
  refine ODE.isAsympStableEquilibrium_of_fderiv_weighted_negDef hv_cd hx0
    (w := fun _ ↦ 1) (fun _ ↦ one_pos) ⟨-lam, neg_pos.mpr hlam, fun u ↦ ?_⟩
  rw [(hasFDerivAt_ex2CoreField lam 0).fderiv, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [ContinuousLinearMap.pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.zero_apply, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero, sub_apply, add_apply,
    neg_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, one_mul]
  nlinarith [sq_nonneg (u 0 + u 1), sq_nonneg (u 2)]

/-- Synchronous steady-state branch $x = 0$, $y_0 = y_1 = 14\lambda / 5$ of `ex2Field`. -/
noncomputable def ex2SyncBranch (lam : ℝ) : AugNode (Fin 3) → ℝ :=
  Sum.elim (0 : Fin 3 → ℝ) ![14 * lam / 5, 14 * lam / 5]

theorem ex2SyncBranch_def (lam : ℝ) :
    ex2SyncBranch lam = Sum.elim (0 : Fin 3 → ℝ) ![14 * lam / 5, 14 * lam / 5] := by rfl

/-- For $\lambda < 0$, `ex2SyncBranch lam` is the unique equilibrium of `ex2Field`. -/
theorem ex2Field_eq_zero_iff_of_neg {lam : ℝ} (hlam : lam < 0) (z : AugNode (Fin 3) → ℝ) :
    ex2Field z lam = 0 ↔ z = ex2SyncBranch lam := by
  have hy_eq : trigEquilY 0 lam = ![14 * lam / 5, 14 * lam / 5] :=
    funext (fin2_cases (by simp [trigEquilY0_def]) (by simp [trigEquilY1_def]))
  let x : Fin 3 → ℝ := fun v ↦ z (Sum.inl v)
  let y : Fin 2 → ℝ := fun s ↦ z (Sum.inr s)
  have hz_eq : z = Sum.elim x y := by ext (v | s) <;> rfl
  rw [hz_eq, ex2SyncBranch_def, ← hy_eq]
  constructor
  · intro hz0
    have hx_core : ex2CoreField x lam = 0 := by
      ext v
      simpa [ex2Field_def, ex2CoreField_def] using congrFun hz0 (Sum.inl v)
    have hx0 : x = 0 := (ex2CoreField_eq_zero_iff_of_neg hlam x).mp hx_core
    rw [hx0] at hz0 ⊢
    have hy0 : y 0 = trigEquilY0 0 lam := by
      have h := congrFun hz0 (Sum.inr 0)
      rw [ex2Field_def, augParamScalarField_inr_zero, Pi.zero_apply] at h
      exact trigSliceAuxResponse_evenSlice_eq_zero_iff.mp h
    have hy1 : y 1 = trigEquilY1 0 lam := by
      have h := congrFun hz0 (Sum.inr 1)
      rw [ex2Field_def, augParamScalarField_inr_one, Pi.zero_apply] at h
      exact evalOdd_trigSliceAuxResponse_oddSlice_eq_zero_iff.mp h
    have hy_all : y = trigEquilY 0 lam :=
      funext (fin2_cases (by simp [hy0]) (by simp [hy1]))
    rw [hy_all]
  · intro hsum
    rw [hsum, ex2Field_def]
    have hx0 : ex2Core.paramScalarField (slotCoreParamResponse ex2Source ex2CoreG) 0 lam = 0 := by
      rw [← ex2CoreField_def]
      exact (ex2CoreField_eq_zero_iff_of_neg hlam 0).mpr rfl
    exact (isAsympStableEquilibrium_augParamScalarField_trigSliceAuxResponse_iff
      (isSmoothParamScalarResponse_slotCoreParamResponse ex2Source contDiff_ex2CoreG) hx0).1

/-- For $\lambda < 0$, `ex2SyncBranch lam` is an exact, locally asymptotically stable equilibrium
of `ex2Field`. -/
theorem isAsympStableEquilibrium_ex2SyncBranch {lam : ℝ} (hlam : lam < 0) :
    ex2Field (ex2SyncBranch lam) lam = 0 ∧
      ODE.IsAsympStableEquilibrium (fun z ↦ ex2Field z lam) (ex2SyncBranch lam) := by
  have hy_eq : trigEquilY 0 lam = ![14 * lam / 5, 14 * lam / 5] :=
    funext (fin2_cases (by simp [trigEquilY0_def]) (by simp [trigEquilY1_def]))
  have hbr : ex2SyncBranch lam = Sum.elim (0 : Fin 3 → ℝ) (trigEquilY 0 lam) := by
    rw [ex2SyncBranch_def, hy_eq]
  have hx0 : ex2Core.paramScalarField (slotCoreParamResponse ex2Source ex2CoreG) 0 lam = 0 := by
    rw [← ex2CoreField_def]
    exact (ex2CoreField_eq_zero_iff_of_neg hlam 0).mpr rfl
  have hst : ODE.IsAsympStableEquilibrium
      (fun x ↦ ex2Core.paramScalarField (slotCoreParamResponse ex2Source ex2CoreG) x lam) 0 := by
    rw [← ex2CoreField_def]
    exact isAsympStableEquilibrium_ex2CoreField_zero hlam
  have htr := isAsympStableEquilibrium_augParamScalarField_trigSliceAuxResponse_iff
    (isSmoothParamScalarResponse_slotCoreParamResponse ex2Source contDiff_ex2CoreG) hx0
  rw [hbr, ex2Field_def]
  exact ⟨htr.1, htr.2.mpr hst⟩

end Ex2DynamicsAndSync

/-! ### 3. Pitchfork Branches, Stability, Invariants, and $O(\lambda^{3/2})$ Splitting -/

section Ex2PitchforkBranches

/-- Positive pitchfork core steady-state branch $(\sqrt{\lambda}, -\sqrt{\lambda}, 0)$. -/
noncomputable def ex2BranchPos (lam : ℝ) : Fin 3 → ℝ :=
  ![Real.sqrt lam, -Real.sqrt lam, 0]

theorem ex2BranchPos_def (lam : ℝ) :
    ex2BranchPos lam = ![Real.sqrt lam, -Real.sqrt lam, 0] := by rfl

/-- Negative pitchfork core steady-state branch $(-\sqrt{\lambda}, \sqrt{\lambda}, 0)$. -/
noncomputable def ex2BranchNeg (lam : ℝ) : Fin 3 → ℝ :=
  ![-Real.sqrt lam, Real.sqrt lam, 0]

theorem ex2BranchNeg_def (lam : ℝ) :
    ex2BranchNeg lam = ![-Real.sqrt lam, Real.sqrt lam, 0] := by rfl

/-- Positive augmented pitchfork steady-state branch on `ex2Net`. -/
noncomputable def ex2AugBranchPos (lam : ℝ) : AugNode (Fin 3) → ℝ :=
  Sum.elim (ex2BranchPos lam) (trigEquilY (ex2BranchPos lam) lam)

theorem ex2AugBranchPos_def (lam : ℝ) :
    ex2AugBranchPos lam = Sum.elim (ex2BranchPos lam) (trigEquilY (ex2BranchPos lam) lam) := by rfl

/-- Negative augmented pitchfork steady-state branch on `ex2Net`. -/
noncomputable def ex2AugBranchNeg (lam : ℝ) : AugNode (Fin 3) → ℝ :=
  Sum.elim (ex2BranchNeg lam) (trigEquilY (ex2BranchNeg lam) lam)

theorem ex2AugBranchNeg_def (lam : ℝ) :
    ex2AugBranchNeg lam = Sum.elim (ex2BranchNeg lam) (trigEquilY (ex2BranchNeg lam) lam) := by rfl

private lemma ex2Core_pitchfork_eq_and_stable {lam r : ℝ} (hlam : lam ∈ Set.Ioo 0 2)
    (hr : r ^ 2 = lam) :
    ex2CoreField ![r, -r, 0] lam = 0 ∧
      ODE.IsAsympStableEquilibrium (fun x ↦ ex2CoreField x lam) ![r, -r, 0] := by
  have heq : ex2CoreField ![r, -r, 0] lam = 0 := funext (fin3_cases
    (by simp only [Pi.zero_apply, ex2CoreField_zero_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]; linear_combination -r * hr)
    (by simp only [Pi.zero_apply, ex2CoreField_one_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]; linear_combination r * hr)
    (by simp))
  refine ⟨heq, ?_⟩
  have hv_cd : ContDiff ℝ 1 (fun x ↦ ex2CoreField x lam) :=
    (((isSmoothParamScalarResponse_slotCoreParamResponse ex2Source contDiff_ex2CoreG).slice
      lam).contDiff_scalarField).of_le (by decide)
  let c : ℝ := min (2 * lam) (2 - lam)
  have hc : 0 < c := lt_min (by linarith [hlam.1]) (by linarith [hlam.2])
  refine ODE.isAsympStableEquilibrium_of_fderiv_weighted_negDef hv_cd heq
    (w := fun _ ↦ 1) (fun _ ↦ one_pos) ⟨c, hc, fun u ↦ ?_⟩
  rw [(hasFDerivAt_ex2CoreField lam ![r, -r, 0]).fderiv, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [ContinuousLinearMap.pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, neg_sq, hr, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero, sub_apply, add_apply,
    neg_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, one_mul]
  nlinarith [min_le_left (2 * lam) (2 - lam), min_le_right (2 * lam) (2 - lam),
    sq_nonneg (u 0 + u 1), sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]

private lemma ex2Branch_invariants_of_sign (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    let x : ℝ → Fin 3 → ℝ := fun lam ↦ ![ε * Real.sqrt lam, -ε * Real.sqrt lam, 0]
    let Υ : Finset ℝ := {1 / 2, 1, 3 / 2}
    IsFullySyncBreaking x ∧
      pairOrder x 1 0 = 1 / 2 ∧
      pairOrder x 2 0 = 1 / 2 ∧
      pairOrder x 2 1 = 1 / 2 ∧
      asynchronyOrder x = 3 / 2 ∧
      IsClosedExponentGrid Υ (3 / 2) ∧
      (∀ i : Fin 3, HasGridExpansion Υ (3 / 2) (fun lam ↦ x lam i)) ∧
      HasPuiseuxAnsatz x ∧
      paperHatOrder x = 1 / 2 ∧
      genericComponentOrder x = 1 := by
  intro x Υ
  have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hsqrt : (fun lam : ℝ ↦ Real.sqrt lam) =ᶠ[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (1 / 2 : ℝ)) :=
    Filter.Eventually.of_forall fun lam ↦ Real.sqrt_eq_rpow lam
  have hp0 : HasAsymptoticPower (fun lam ↦ x lam 0) (1 / 2) :=
    (hasAsymptoticPower_const_mul_rpow hε_ne (1 / 2)).congr_eventuallyEq
      (hsqrt.mono fun lam h ↦ by simp [x, h])
  have hp1 : HasAsymptoticPower (fun lam ↦ x lam 1) (1 / 2) :=
    (hasAsymptoticPower_const_mul_rpow (neg_ne_zero.mpr hε_ne) (1 / 2)).congr_eventuallyEq
      (hsqrt.mono fun lam h ↦ by simp [x, h])
  have hp10 : HasAsymptoticPower (fun lam ↦ x lam 1 - x lam 0) (1 / 2) :=
    (hasAsymptoticPower_const_mul_rpow (mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0) hε_ne)
      (1 / 2)).congr_eventuallyEq (hsqrt.mono fun lam h ↦ by simp [x, h]; ring)
  have hp20 : HasAsymptoticPower (fun lam ↦ x lam 2 - x lam 0) (1 / 2) :=
    (hasAsymptoticPower_const_mul_rpow (neg_ne_zero.mpr hε_ne) (1 / 2)).congr_eventuallyEq
      (hsqrt.mono fun lam h ↦ by simp [x, h])
  have hp21 : HasAsymptoticPower (fun lam ↦ x lam 2 - x lam 1) (1 / 2) :=
    (hasAsymptoticPower_const_mul_rpow hε_ne (1 / 2)).congr_eventuallyEq
      (hsqrt.mono fun lam h ↦ by simp [x, h])
  have hfsb : IsFullySyncBreaking x := by
    refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;> intro hji
    all_goals first | omega | exact ⟨1 / 2, by norm_num, hp10⟩ | exact ⟨1 / 2, by norm_num, hp20⟩ |
      exact ⟨1 / 2, by norm_num, hp21⟩
  have ho10 := pairOrder_eq_of_hasAsymptoticPower (by norm_num) hp10
  have ho20 := pairOrder_eq_of_hasAsymptoticPower (by norm_num) hp20
  have ho21 := pairOrder_eq_of_hasAsymptoticPower (by norm_num) hp21
  have hasync : asynchronyOrder x = 3 / 2 := by
    rw [asynchronyOrder_def, Fin.sum_univ_three]
    have hI0 : Finset.Iio (0 : Fin 3) = ∅ := by decide
    have hI1 : Finset.Iio (1 : Fin 3) = {0} := by decide
    have hI2 : Finset.Iio (2 : Fin 3) = {0, 1} := by decide
    rw [hI0, hI1, hI2, Finset.sum_empty, Finset.sum_singleton,
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), ho10, ho20, ho21]
    norm_num
  have hgrid : IsExponentGrid Υ (3 / 2) := by
    intro p hp; simp only [Υ, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> constructor <;> norm_num
  have hclosed : IsClosedExponentGrid Υ (3 / 2) := by
    refine ⟨hgrid, fun p hp q hq hpq ↦ ?_, fun _ ↦ by simp [Υ]⟩
    simp only [Υ, Finset.mem_insert, Finset.mem_singleton] at hp hq ⊢
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    all_goals first | (exfalso; linarith) | norm_num
  have hhalf_exp : HasGridExpansion Υ (3 / 2) (fun lam ↦ Real.sqrt lam) := by
    refine ⟨hgrid, fun p ↦ if p = 1 / 2 then 1 else 0, 1, one_pos, ?_⟩
    refine (isBigO_zero (fun lam : ℝ ↦ lam ^ (3 / 2 + 1)) (𝓝[>] 0)).congr_left fun lam ↦ ?_
    have hs : ∑ p ∈ Υ, (if p = (1 / 2 : ℝ) then (1 : ℝ) else 0) * lam ^ p =
        lam ^ (1 / 2 : ℝ) := by
      rw [Finset.sum_eq_single (1 / 2 : ℝ)]
      · simp
      · intro b _ hb
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb, zero_mul]
      · intro h; exfalso; exact h (by simp [Υ])
    dsimp only
    rw [hs, Real.sqrt_eq_rpow, sub_self]
  have hexp : ∀ i : Fin 3, HasGridExpansion Υ (3 / 2) (fun lam ↦ x lam i) :=
    fin3_cases (by simpa [x] using hhalf_exp.const_mul ε)
      (by simpa [x] using hhalf_exp.const_mul (-ε))
      (by simpa [x] using HasGridExpansion.zero hgrid)
  have hansatz : HasPuiseuxAnsatz x := ⟨Υ, hasync ▸ hgrid, fun i ↦ hasync ▸ hexp i⟩
  have hmin : minCompOrder x = 1 / 2 := by
    have hc0 := compOrder_eq_coe_of_hasAsymptoticPower (by norm_num) hp0
    have hc1 := compOrder_eq_coe_of_hasAsymptoticPower (by norm_num) hp1
    have hle1 : (1 / 2 : ℝ) ≤ minCompOrder x := by
      obtain ⟨i, hi⟩ := exists_compOrder_eq_minCompOrder (by decide) hfsb hansatz
      rcases i with ⟨_ | _ | _ | k, hk⟩
      · exact (WithTop.coe_inj.mp (hc0.symm.trans hi)).le
      · exact (WithTop.coe_inj.mp (hc1.symm.trans hi)).le
      · exfalso
        have hc2 : compOrder x 2 = ⊤ := by
          classical
          have hno : ¬ ∃ s > (0 : ℝ), HasAsymptoticPower (fun lam ↦ x lam 2) s := by
            rintro ⟨s, _, hs⟩
            exact not_hasAsymptoticPower_of_isBigO_gt
              (by simpa [x] using isBigO_zero (fun lam : ℝ ↦ lam ^ (s + 1)) (𝓝[>] 0))
              (lt_add_one s) hs
          rw [compOrder_def, dite_eq_right_iff.mpr fun h ↦ absurd h hno]
        exact (WithTop.coe_lt_top (minCompOrder x)).ne (hi.symm.trans hc2)
      · omega
    have hle2 : minCompOrder x ≤ 1 / 2 :=
      WithTop.coe_le_coe.mp ((coe_minCompOrder_le_compOrder (by decide) hfsb hansatz 0).trans
        hc0.le)
    linarith
  have hhat : paperHatOrder x = 1 / 2 := by rw [paperHatOrder_def, hmin]; norm_num
  have hgen : genericComponentOrder x = 1 := by
    classical
    have hsum0 : (fun lam : ℝ ↦ ∑ i : Fin 3, x lam i) = fun _ ↦ 0 := by
      ext lam; rw [Fin.sum_univ_three]; simp [x]
    have hno : ¬ ∃ s > (0 : ℝ), HasAsymptoticPower (fun lam ↦ ∑ i : Fin 3, x lam i) s := by
      rw [hsum0]; rintro ⟨s, _, hs⟩
      exact not_hasAsymptoticPower_of_isBigO_gt
        (isBigO_zero (fun lam : ℝ ↦ lam ^ (s + 1)) (𝓝[>] 0)) (lt_add_one s) hs
    rw [genericComponentOrder_def, dite_eq_right_iff.mpr fun h ↦ absurd h hno, hmin]; norm_num
  exact ⟨hfsb, ho10, ho20, ho21, hasync, hclosed, hexp, hansatz, hhat, hgen⟩

/-- Complete synchrony-breaking, Puiseux-grid, and component-order invariants of `ex2BranchPos`:
`pairOrder = 1/2` on all three pairs, `asynchronyOrder = 3/2`, `HasPuiseuxAnsatz` over
`{1/2, 1, 3/2}`, `paperHatOrder = 1/2`, and `genericComponentOrder = 1`. -/
theorem ex2BranchPos_invariants :
    IsFullySyncBreaking ex2BranchPos ∧
      pairOrder ex2BranchPos 1 0 = 1 / 2 ∧
      pairOrder ex2BranchPos 2 0 = 1 / 2 ∧
      pairOrder ex2BranchPos 2 1 = 1 / 2 ∧
      asynchronyOrder ex2BranchPos = 3 / 2 ∧
      (∀ i : Fin 3,
        HasGridExpansion ({1 / 2, 1, 3 / 2} : Finset ℝ) (3 / 2) (fun lam ↦ ex2BranchPos lam i)) ∧
      HasPuiseuxAnsatz ex2BranchPos ∧
      paperHatOrder ex2BranchPos = 1 / 2 ∧
      genericComponentOrder ex2BranchPos = 1 := by
  have heq : ex2BranchPos = fun lam ↦ ![(1 : ℝ) * Real.sqrt lam, -(1 : ℝ) * Real.sqrt lam, 0] :=
    funext fun lam ↦ funext (fin3_cases (by simp [ex2BranchPos_def])
      (by simp [ex2BranchPos_def]) (by simp [ex2BranchPos_def]))
  rcases ex2Branch_invariants_of_sign 1 (Or.inl rfl) with
    ⟨h1, h2, h3, h4, h5, _, h7, h8, h9, h10⟩
  rw [heq]; exact ⟨h1, h2, h3, h4, h5, h7, h8, h9, h10⟩

/-- Complete synchrony-breaking, Puiseux-grid, and component-order invariants of `ex2BranchNeg`. -/
theorem ex2BranchNeg_invariants :
    IsFullySyncBreaking ex2BranchNeg ∧
      pairOrder ex2BranchNeg 1 0 = 1 / 2 ∧
      pairOrder ex2BranchNeg 2 0 = 1 / 2 ∧
      pairOrder ex2BranchNeg 2 1 = 1 / 2 ∧
      asynchronyOrder ex2BranchNeg = 3 / 2 ∧
      (∀ i : Fin 3,
        HasGridExpansion ({1 / 2, 1, 3 / 2} : Finset ℝ) (3 / 2) (fun lam ↦ ex2BranchNeg lam i)) ∧
      HasPuiseuxAnsatz ex2BranchNeg ∧
      paperHatOrder ex2BranchNeg = 1 / 2 ∧
      genericComponentOrder ex2BranchNeg = 1 := by
  have heq :
      ex2BranchNeg = fun lam ↦ ![(-1 : ℝ) * Real.sqrt lam, -(-1 : ℝ) * Real.sqrt lam, 0] :=
    funext fun lam ↦ funext (fin3_cases (by simp [ex2BranchNeg_def])
      (by simp [ex2BranchNeg_def]) (by simp [ex2BranchNeg_def]))
  rcases ex2Branch_invariants_of_sign (-1) (Or.inr rfl) with
    ⟨h1, h2, h3, h4, h5, _, h7, h8, h9, h10⟩
  rw [heq]; exact ⟨h1, h2, h3, h4, h5, h7, h8, h9, h10⟩

private lemma ex2AugBranch_asymptotics_of_sign (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    let x : ℝ → Fin 3 → ℝ := fun lam ↦ ![ε * Real.sqrt lam, -ε * Real.sqrt lam, 0]
    HasAsymptoticPower (fun lam ↦ trigEquilY0 (x lam) lam) 1 ∧
      HasAsymptoticPower (fun lam ↦ trigEquilY1 (x lam) lam) 1 ∧
      HasAsymptoticPower
        (fun lam ↦ trigEquilY0 (x lam) lam - trigEquilY1 (x lam) lam) (3 / 2) := by
  intro x
  have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hx_O : ∀ i : Fin 3, (fun lam ↦ x lam i) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (1 / 2 : ℝ)) :=
    fin3_cases
      (((isBigO_refl (fun lam : ℝ ↦ lam ^ (1 / 2 : ℝ)) (𝓝[>] 0)).const_mul_left ε).congr_left
        fun lam ↦ by simp [x, Real.sqrt_eq_rpow])
      (((isBigO_refl (fun lam : ℝ ↦ lam ^ (1 / 2 : ℝ)) (𝓝[>] 0)).const_mul_left (-ε)).congr_left
        fun lam ↦ by simp [x, Real.sqrt_eq_rpow])
      (by simpa [x] using isBigO_zero (fun lam : ℝ ↦ lam ^ (1 / 2 : ℝ)) (𝓝[>] 0))
  have huv_o1 : ∀ i j : Fin 3,
      (fun lam ↦ trigKernel (10 * x lam i - 12 * x lam j) -
        ((10 * x lam i - 12 * x lam j) - (10 * x lam i - 12 * x lam j) ^ 2 / 2)) =o[𝓝[>] 0]
      (fun lam ↦ lam ^ (1 : ℝ)) := fun i j ↦
    (trigKernel_sub_quad_isBigO (by norm_num : (0 : ℝ) < 1 / 2)
      (((hx_O i).const_mul_left 10).sub ((hx_O j).const_mul_left 12))).trans_isLittleO
      (isLittleO_rpow_lt (by norm_num : (1 : ℝ) < 3 * (1 / 2)))
  have hy0 : HasAsymptoticPower (fun lam ↦ trigEquilY0 (x lam) lam) 1 := by
    refine ⟨378 / 5, by norm_num, ?_⟩
    refine ((((huv_o1 0 1).add (huv_o1 1 2)).add (huv_o1 2 0)).const_mul_left (-1 / 5)).congr'
      (eventually_pos_nhdsGT.mono fun lam hlam ↦ ?_) EventuallyEq.rfl
    have hεlam : ε ^ 2 * Real.sqrt lam ^ 2 = lam := by rw [hε_sq, one_mul, Real.sq_sqrt hlam.le]
    simp only [trigEquilY0_def, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Real.rpow_one]
    linear_combination (-364 / 5) * hεlam
  have hy1 : HasAsymptoticPower (fun lam ↦ trigEquilY1 (x lam) lam) 1 := by
    refine ⟨378 / 5, by norm_num, ?_⟩
    refine ((((huv_o1 0 2).add (huv_o1 1 0)).add (huv_o1 2 1)).const_mul_left (-1 / 5)).congr'
      (eventually_pos_nhdsGT.mono fun lam hlam ↦ ?_) EventuallyEq.rfl
    have hεlam : ε ^ 2 * Real.sqrt lam ^ 2 = lam := by rw [hε_sq, one_mul, Real.sq_sqrt hlam.le]
    simp only [trigEquilY1_def, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Real.rpow_one]
    linear_combination (-364 / 5) * hεlam
  have hdiff : HasAsymptoticPower
      (fun lam ↦ trigEquilY0 (x lam) lam - trigEquilY1 (x lam) lam) (3 / 2) := by
    have hε3_ne : 528 * ε ^ 3 ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    have hvand : HasAsymptoticPower
        (fun lam ↦ 264 * ((x lam 1 - x lam 0) * (x lam 2 - x lam 0) * (x lam 2 - x lam 1)))
        (3 / 2) := by
      refine (hasAsymptoticPower_const_mul_rpow hε3_ne (3 / 2)).congr_eventuallyEq
        (eventually_pos_nhdsGT.mono fun lam hlam ↦ ?_)
      have hr : Real.sqrt lam ^ 3 = lam ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (lam ^ (1 / 2 : ℝ)) 3,
          ← Real.rpow_mul hlam.le]
        norm_num
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      rw [← hr]; ring
    have hrem_o := (trigEquilY_diff_sub_vandermonde_isBigO hx_O).trans_isLittleO
      (isLittleO_rpow_lt (by norm_num : (3 / 2 : ℝ) < 4 * (1 / 2)))
    exact ((HasAsymptoticPower.congr_add_isLittleO hrem_o).mpr hvand).congr_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by ring)
  exact ⟨hy0, hy1, hdiff⟩

/-- Exact equilibrium, core and augmented local asymptotic stability for $\lambda \in (0, 2)$, and
leading-power asymptotics $y_0 \sim \lambda^1$, $y_1 \sim \lambda^1$,
$y_0 - y_1 \sim \lambda^{3/2}$ along `ex2AugBranchPos`. -/
theorem ex2AugBranchPos_stability_and_asymptotics :
    (∀ lam ∈ Set.Ioo (0 : ℝ) 2,
      ex2CoreField (ex2BranchPos lam) lam = 0 ∧
        ODE.IsAsympStableEquilibrium (fun x ↦ ex2CoreField x lam) (ex2BranchPos lam) ∧
        ex2Field (ex2AugBranchPos lam) lam = 0 ∧
        ODE.IsAsympStableEquilibrium (fun z ↦ ex2Field z lam) (ex2AugBranchPos lam)) ∧
      HasAsymptoticPower (fun lam ↦ ex2AugBranchPos lam (Sum.inr 0)) 1 ∧
      HasAsymptoticPower (fun lam ↦ ex2AugBranchPos lam (Sum.inr 1)) 1 ∧
      HasAsymptoticPower
        (fun lam ↦ ex2AugBranchPos lam (Sum.inr 0) - ex2AugBranchPos lam (Sum.inr 1)) (3 / 2) := by
  refine ⟨fun lam hlam ↦ ?_, ?_⟩
  · rw [ex2AugBranchPos_def, ex2BranchPos_def]
    rcases ex2Core_pitchfork_eq_and_stable hlam (Real.sq_sqrt hlam.1.le) with ⟨heq, hst⟩
    have htr := isAsympStableEquilibrium_augParamScalarField_trigSliceAuxResponse_iff
      (isSmoothParamScalarResponse_slotCoreParamResponse ex2Source contDiff_ex2CoreG) heq
    rw [ex2Field_def]
    exact ⟨heq, hst, htr.1, htr.2.mpr hst⟩
  · have heq : ex2BranchPos = fun lam ↦ ![(1 : ℝ) * Real.sqrt lam, -(1 : ℝ) * Real.sqrt lam, 0] :=
      funext fun lam ↦ funext (fin3_cases (by simp [ex2BranchPos_def])
        (by simp [ex2BranchPos_def]) (by simp [ex2BranchPos_def]))
    rcases ex2AugBranch_asymptotics_of_sign 1 (Or.inl rfl) with ⟨hy0, hy1, hdiff⟩
    simp only [ex2AugBranchPos_def, Sum.elim_inr, trigEquilY_zero_apply, trigEquilY_one_apply, heq]
    exact ⟨hy0, hy1, hdiff⟩

/-- Exact equilibrium, core and augmented local asymptotic stability for $\lambda \in (0, 2)$, and
leading-power asymptotics $y_0 \sim \lambda^1$, $y_1 \sim \lambda^1$,
$y_0 - y_1 \sim \lambda^{3/2}$ along `ex2AugBranchNeg`. -/
theorem ex2AugBranchNeg_stability_and_asymptotics :
    (∀ lam ∈ Set.Ioo (0 : ℝ) 2,
      ex2CoreField (ex2BranchNeg lam) lam = 0 ∧
        ODE.IsAsympStableEquilibrium (fun x ↦ ex2CoreField x lam) (ex2BranchNeg lam) ∧
        ex2Field (ex2AugBranchNeg lam) lam = 0 ∧
        ODE.IsAsympStableEquilibrium (fun z ↦ ex2Field z lam) (ex2AugBranchNeg lam)) ∧
      HasAsymptoticPower (fun lam ↦ ex2AugBranchNeg lam (Sum.inr 0)) 1 ∧
      HasAsymptoticPower (fun lam ↦ ex2AugBranchNeg lam (Sum.inr 1)) 1 ∧
      HasAsymptoticPower
        (fun lam ↦ ex2AugBranchNeg lam (Sum.inr 0) - ex2AugBranchNeg lam (Sum.inr 1)) (3 / 2) := by
  refine ⟨fun lam hlam ↦ ?_, ?_⟩
  · have hneg_sq : (-Real.sqrt lam) ^ 2 = lam := by rw [neg_sq]; exact Real.sq_sqrt hlam.1.le
    rcases ex2Core_pitchfork_eq_and_stable hlam hneg_sq with ⟨heq, hst⟩
    have hbr : ![(-Real.sqrt lam), -(-Real.sqrt lam), 0] = ex2BranchNeg lam :=
      funext (fin3_cases (by simp [ex2BranchNeg_def]) (by simp [ex2BranchNeg_def])
        (by simp [ex2BranchNeg_def]))
    rw [hbr] at heq hst
    have htr := isAsympStableEquilibrium_augParamScalarField_trigSliceAuxResponse_iff
      (isSmoothParamScalarResponse_slotCoreParamResponse ex2Source contDiff_ex2CoreG) heq
    rw [ex2AugBranchNeg_def, ex2Field_def]
    exact ⟨heq, hst, htr.1, htr.2.mpr hst⟩
  · have heq :
        ex2BranchNeg = fun lam ↦ ![(-1 : ℝ) * Real.sqrt lam, -(-1 : ℝ) * Real.sqrt lam, 0] :=
      funext fun lam ↦ funext (fin3_cases (by simp [ex2BranchNeg_def])
        (by simp [ex2BranchNeg_def]) (by simp [ex2BranchNeg_def]))
    rcases ex2AugBranch_asymptotics_of_sign (-1) (Or.inr rfl) with ⟨hy0, hy1, hdiff⟩
    simp only [ex2AugBranchNeg_def, Sum.elim_inr, trigEquilY_zero_apply, trigEquilY_one_apply, heq]
    exact ⟨hy0, hy1, hdiff⟩

end Ex2PitchforkBranches

/-! ### 4. Unconditional Cancellation of the $O(\lambda^{1/2})$ Term Along `ex2BranchPos` -/

section Ex2Cancellation

private lemma fderiv_halfPerm_zero_of_slot_sum_zero
    {F : ℝ × (EvenPerm 3 → Fin 2 → ℝ) × ℝ → ℝ}
    (hF_smooth : ContDiff ℝ ∞ F)
    (hF_sym : ∀ (y : ℝ) (lam : ℝ), IsHalfPermInvariant (fun X ↦ F (y, X, lam)))
    {W : EvenPerm 3 → Fin 2 → ℝ} (hW : ∀ r : Fin 2, ∑ σ : EvenPerm 3, W σ r = 0) :
    fderiv ℝ F (0, 0, 0) (0, W, 0) = 0 := by
  let emb : (EvenPerm 3 → Fin 2 → ℝ) →L[ℝ] ℝ × (EvenPerm 3 → Fin 2 → ℝ) × ℝ :=
    (0 : (EvenPerm 3 → Fin 2 → ℝ) →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ _).prod 0)
  let g : (EvenPerm 3 → Fin 2 → ℝ) → ℝ := F ∘ emb
  have hF_diff : DifferentiableAt ℝ F (0, 0, 0) :=
    (hF_smooth.contDiffAt.of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt one_ne_zero
  have hg_fd : HasFDerivAt g ((fderiv ℝ F (0, 0, 0)).comp emb) 0 :=
    ((show emb 0 = (0, 0, 0) from rfl) ▸ hF_diff.hasFDerivAt).comp 0 emb.hasFDerivAt
  let L : (EvenPerm 3 → Fin 2 → ℝ) →L[ℝ] ℝ := fderiv ℝ g 0
  have hL_eq : fderiv ℝ F (0, 0, 0) (0, W, 0) = L W := by
    change fderiv ℝ F (0, 0, 0) (emb W) = fderiv ℝ g 0 W
    rw [hg_fd.fderiv]; rfl
  let σ₀ : EvenPerm 3 := firstExEvenPerm 0
  have hL_perm : ∀ (σ : EvenPerm 3) (r : Fin 2),
      L (Pi.single σ (Pi.single r 1)) = L (Pi.single σ₀ (Pi.single r 1)) := fun σ r ↦ by
    let π : Equiv.Perm (EvenPerm 3) := Equiv.swap σ σ₀
    let eπ : (EvenPerm 3 → Fin 2 → ℝ) →L[ℝ] (EvenPerm 3 → Fin 2 → ℝ) :=
      ContinuousLinearMap.pi fun τ ↦ ContinuousLinearMap.proj (π τ)
    have hcomp : g ∘ eπ = g := funext fun X ↦ isHalfPermInvariant_iff.mp (hF_sym 0 0) π X
    have hfd_comp : HasFDerivAt (g ∘ eπ) (L.comp eπ) 0 :=
      ((map_zero eπ).symm ▸ hg_fd.fderiv ▸ hg_fd).comp 0 eπ.hasFDerivAt
    have hLeq : L.comp eπ = L := by rw [← hfd_comp.fderiv, hcomp]
    have hsingle : eπ (Pi.single σ₀ (Pi.single r 1)) = Pi.single σ (Pi.single r 1) := by
      ext τ j; simp only [eπ, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, π]
      by_cases hτ : τ = σ
      · subst hτ; simp
      · have hne : Equiv.swap σ σ₀ τ ≠ σ₀ := fun h ↦
          hτ ((Equiv.swap_apply_eq_iff.mp h).trans (Equiv.swap_apply_right σ σ₀))
        simp [hτ, hne]
    simpa [ContinuousLinearMap.comp_apply, hsingle] using
      congrArg (fun M : (EvenPerm 3 → Fin 2 → ℝ) →L[ℝ] ℝ ↦
        M (Pi.single σ₀ (Pi.single r 1))) hLeq
  have hW_decomp : W = ∑ σ : EvenPerm 3, ∑ r : Fin 2,
      W σ r • (Pi.single σ (Pi.single r (1 : ℝ)) : EvenPerm 3 → Fin 2 → ℝ) := by
    ext τ j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single τ]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro r _ hr
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hr.symm, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro σ _ hσ
      exact Finset.sum_eq_zero fun r _ ↦ by
        rw [Pi.single_eq_of_ne hσ.symm, Pi.zero_apply, mul_zero]
    · intro hτ; exact absurd (Finset.mem_univ τ) hτ
  rw [hL_eq, hW_decomp, map_sum]
  simp only [map_sum, map_smul, smul_eq_mul, hL_perm]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [← Finset.sum_mul, hW r, zero_mul]

private lemma isBigO_one_of_zero_slot_sum
    {F : ℝ × (EvenPerm 3 → Fin 2 → ℝ) × ℝ → ℝ}
    (hF_smooth : ContDiff ℝ ∞ F)
    (hF_sym : ∀ (y : ℝ) (lam : ℝ), IsHalfPermInvariant (fun X ↦ F (y, X, lam)))
    (hF0 : F (0, 0, 0) = 0)
    (ha : deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0)
    {W : EvenPerm 3 → Fin 2 → ℝ} (hW : ∀ r : Fin 2, ∑ σ : EvenPerm 3, W σ r = 0)
    {y : ℝ → ℝ} (hy_lim : Tendsto y (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hy_eq : ∀ᶠ lam in 𝓝[>] (0 : ℝ), F (y lam, Real.sqrt lam • W, lam) = 0) :
    y =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (1 : ℝ)) := by
  let a : ℝ := deriv (fun Y ↦ F (Y, 0, 0)) 0
  let Φ : ℝ × ℝ → ℝ := fun p ↦ F (p.1, p.2 • W, p.2 ^ 2)
  have hΦ_sm : ContDiff ℝ ∞ Φ :=
    hF_smooth.comp (contDiff_fst.prodMk
      ((contDiff_snd.smul contDiff_const).prodMk (contDiff_snd.pow 2)))
  have hΦ0 : Φ (0, 0) = 0 := by simp [Φ, hF0]
  have hF_diff : DifferentiableAt ℝ F (0, 0, 0) :=
    (hF_smooth.contDiffAt.of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt one_ne_zero
  have hd_Φ : DifferentiableAt ℝ Φ (0, 0) :=
    (hΦ_sm.contDiffAt.of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt one_ne_zero
  have hΦ_y : fderiv ℝ Φ (0, 0) (1, 0) = a := by
    let c1 : ℝ → ℝ × ℝ := fun t ↦ (t, 0)
    have hc1 : HasDerivAt c1 (1, 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have h1 := (show HasFDerivAt Φ (fderiv ℝ Φ (0, 0)) (c1 0) from hd_Φ.hasFDerivAt).comp_hasDerivAt
      0 hc1
    have h2 : HasDerivAt (fun Y : ℝ ↦ F (Y, 0, 0)) a 0 :=
      ((hF_smooth.comp (contDiff_id.prodMk contDiff_const)).differentiable
        (by decide)).differentiableAt.hasDerivAt
    exact h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp [Φ, c1]))
  have hΦ_t : fderiv ℝ Φ (0, 0) (0, 1) = 0 := by
    let c2 : ℝ → ℝ × ℝ := fun t ↦ (0, t)
    have hc2 : HasDerivAt c2 (0, 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))
    have h1 := (show HasFDerivAt Φ (fderiv ℝ Φ (0, 0)) (c2 0) from hd_Φ.hasFDerivAt).comp_hasDerivAt
      0 hc2
    let cF : ℝ → ℝ × (EvenPerm 3 → Fin 2 → ℝ) × ℝ := fun t ↦ (0, t • W, t ^ 2)
    have hcF : HasDerivAt cF (0, W, 0) 0 := by
      have hw : HasDerivAt (fun t : ℝ ↦ t • W) W 0 := by
        simpa [one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const W
      have hp2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
      exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hw.prodMk hp2)
    have hbase : cF 0 = (0, 0, 0) := by simp [cF]
    have hf_at : HasFDerivAt F (fderiv ℝ F (0, 0, 0)) (cF 0) := by
      rw [hbase]; exact hF_diff.hasFDerivAt
    have h2 := hf_at.comp_hasDerivAt 0 hcF
    exact (h1.unique h2).trans (fderiv_halfPerm_zero_of_slot_sum_zero hF_smooth hF_sym hW)
  let F_map : ℝ × ℝ → ℝ × ℝ := fun p ↦ (Φ p, p.2)
  have hF_map_sm : ContDiffAt ℝ ∞ F_map (0, 0) := hΦ_sm.contDiffAt.prodMk contDiffAt_snd
  let E_tot : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun p ↦ (fderiv ℝ Φ (0, 0) p, p.2)
      map_add' := fun p q ↦ by simp
      map_smul' := fun r p ↦ by simp
      invFun := fun q ↦ (q.1 / a, q.2)
      left_inv := fun ⟨u, t⟩ ↦ by
        have hdecomp : (u, t) = u • ((1 : ℝ), (0 : ℝ)) + t • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        have hval : fderiv ℝ Φ (0, 0) (u, t) = a * u := by
          rw [hdecomp, map_add, map_smul, map_smul, hΦ_y, hΦ_t]; simp [mul_comm]
        exact Prod.ext (by dsimp; rw [hval]; exact mul_div_cancel_left₀ u ha) rfl
      right_inv := fun ⟨w, t⟩ ↦ by
        have hdecomp : (w / a, t) = (w / a) • ((1 : ℝ), (0 : ℝ)) + t • ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp
        have hval : fderiv ℝ Φ (0, 0) (w / a, t) = w := by
          rw [hdecomp, map_add, map_smul, map_smul, hΦ_y, hΦ_t]
          simp only [smul_eq_mul, mul_zero, add_zero]; exact div_mul_cancel₀ w ha
        exact Prod.ext hval rfl
      continuous_toFun := (fderiv ℝ Φ (0, 0)).continuous.prodMk continuous_snd
      continuous_invFun := (continuous_fst.div_const a).prodMk continuous_snd }
  have hF_fd : HasFDerivAt F_map (E_tot : ℝ × ℝ →L[ℝ] ℝ × ℝ) (0, 0) :=
    hd_Φ.hasFDerivAt.prodMk (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hne_top : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  let φ := hF_map_sm.toOpenPartialHomeomorph F_map hF_fd hne_top
  let locInv := hF_map_sm.localInverse hF_fd hne_top
  let Y_loc : ℝ → ℝ := fun t ↦ (locInv (0, t)).1
  have h0_img : F_map (0, 0) = (0, 0) := by simp [F_map, hΦ0]
  have hY0 : Y_loc 0 = 0 := by
    have h := congr_arg Prod.fst (hF_map_sm.localInverse_apply_image hF_fd hne_top)
    change (locInv (F_map (0, 0))).1 = 0 at h; rwa [h0_img] at h
  have hinv_sm : ContDiffAt ℝ ∞ locInv (0, 0) := by
    have h := hF_map_sm.to_localInverse hF_fd hne_top
    change ContDiffAt ℝ ∞ locInv (F_map (0, 0)) at h; rwa [h0_img] at h
  have hY_sm : ContDiffAt ℝ ∞ Y_loc 0 :=
    contDiffAt_fst.comp 0 (hinv_sm.comp 0 (contDiffAt_const.prodMk contDiffAt_id))
  have hev_zero : ∀ᶠ t in 𝓝 0, Φ (Y_loc t, t) = 0 := by
    have hmem_tgt : ((0 : ℝ), (0 : ℝ)) ∈ φ.target := by
      have h := hF_map_sm.image_mem_toOpenPartialHomeomorph_target hF_fd hne_top
      rwa [h0_img] at h
    have hpre : ContinuousAt (fun t : ℝ ↦ ((0 : ℝ), t)) 0 :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hpre.eventually (φ.open_target.mem_nhds hmem_tgt)] with t ht
    have hright : F_map (φ.symm (0, t)) = (0, t) := φ.right_inv ht
    have h2 : (φ.symm (0, t)).2 = t := congr_arg Prod.snd hright
    have h1 : Φ (φ.symm (0, t)) = 0 := congr_arg Prod.fst hright
    have heq_pt : (Y_loc t, t) = φ.symm (0, t) := Prod.ext rfl h2.symm
    rwa [heq_pt]
  have hY_deriv : HasDerivAt Y_loc 0 0 := by
    let g_curve : ℝ → ℝ × ℝ := fun t ↦ (Y_loc t, t)
    have hd_Y : DifferentiableAt ℝ Y_loc 0 :=
      (hY_sm.of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt one_ne_zero
    have hcurve : HasDerivAt g_curve (deriv Y_loc 0, 1) 0 :=
      hd_Y.hasDerivAt.prodMk (hasDerivAt_id (0 : ℝ))
    have hΦ_at : HasFDerivAt Φ (fderiv ℝ Φ (0, 0)) (g_curve 0) := by
      have hg0 : g_curve 0 = (0, 0) := by simp [g_curve, hY0]
      rw [hg0]; exact hd_Φ.hasFDerivAt
    have hcomp := hΦ_at.comp_hasDerivAt 0 hcurve
    have hzero_d : HasDerivAt (fun t : ℝ ↦ Φ (Y_loc t, t)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev_zero
    have huniq := hcomp.unique hzero_d
    have hd_split : (deriv Y_loc 0, (1 : ℝ)) =
        (deriv Y_loc 0) • ((1 : ℝ), (0 : ℝ)) + (1 : ℝ) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hd_split, map_add, map_smul, map_smul, hΦ_y, hΦ_t] at huniq
    simp only [smul_eq_mul, mul_zero, add_zero] at huniq
    have ha_ne : a ≠ 0 := ha
    have hd0 : deriv Y_loc 0 = 0 := by
      rcases mul_eq_zero.mp huniq with hd0 | ha0
      · exact hd0
      · exact absurd ha0 ha_ne
    exact hd_Y.hasDerivAt.congr_deriv hd0
  have hY_O2 : Y_loc =O[𝓝 0] (fun t : ℝ ↦ t ^ 2) := by
    have hc2 : ContDiffAt ℝ (2 : ℕ) Y_loc 0 := hY_sm.of_le (by decide)
    obtain ⟨U, hU_mem, hU_cd⟩ := hc2.contDiffOn le_rfl (by simp)
    obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp hU_mem
    let B := Metric.ball (0 : ℝ) r
    have h0_B : (0 : ℝ) ∈ B := Metric.mem_ball_self hr_pos
    have ho_nhdsW := (taylor_isLittleO (convex_ball 0 r) h0_B (hU_cd.mono hball)).isBigO
    rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds 0 hr_pos)] at ho_nhdsW
    have hd1 : iteratedDerivWithin 1 Y_loc B 0 = 0 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv Metric.isOpen_ball.uniqueDiffOn
        (hc2.of_le (by norm_num)) h0_B, iteratedDeriv_one, hY_deriv.deriv]
    let c2 : ℝ := ((2 : ℕ).factorial : ℝ)⁻¹ * iteratedDerivWithin 2 Y_loc B 0
    have hsum : (fun t : ℝ ↦ (Y_loc t - taylorWithinEval Y_loc 2 B 0 t) + c2 * t ^ 2) =O[𝓝 0]
        (fun t : ℝ ↦ t ^ 2) :=
      (ho_nhdsW.congr' EventuallyEq.rfl (Filter.Eventually.of_forall fun t ↦ by ring)).add
        ((isBigO_refl (fun t : ℝ ↦ t ^ 2) (𝓝 0)).const_mul_left c2)
    refine hsum.congr' (Filter.Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
    simp only [taylor_within_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, iteratedDerivWithin_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
      sub_zero, pow_one, Nat.factorial_one, smul_eq_mul, hY0, hd1, c2]
    ring
  have hsqrt_lim : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have hy_eq_Yloc : y =ᶠ[𝓝[>] (0 : ℝ)] (fun lam ↦ Y_loc (Real.sqrt lam)) := by
    have hsrc : ((0 : ℝ), (0 : ℝ)) ∈ φ.source :=
      hF_map_sm.mem_toOpenPartialHomeomorph_source hF_fd hne_top
    have htgt : ((0 : ℝ), (0 : ℝ)) ∈ φ.target := by
      have h := hF_map_sm.image_mem_toOpenPartialHomeomorph_target hF_fd hne_top
      rwa [h0_img] at h
    have hp_src : ∀ᶠ lam in 𝓝[>] (0 : ℝ), (y lam, Real.sqrt lam) ∈ φ.source :=
      (hy_lim.prodMk_nhds hsqrt_lim).eventually (φ.open_source.mem_nhds hsrc)
    have hq_tgt : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ((0 : ℝ), Real.sqrt lam) ∈ φ.target :=
      (tendsto_const_nhds.prodMk_nhds hsqrt_lim).eventually (φ.open_target.mem_nhds htgt)
    filter_upwards [eventually_pos_nhdsGT, hy_eq, hp_src, hq_tgt] with lam hlam hFeq hps hqt
    have hΦ_eq : Φ (y lam, Real.sqrt lam) = 0 := by simpa [Φ, Real.sq_sqrt hlam.le] using hFeq
    have himg1 : φ (y lam, Real.sqrt lam) = (0, Real.sqrt lam) := by
      change F_map (y lam, Real.sqrt lam) = (0, Real.sqrt lam); simp [F_map, hΦ_eq]
    have himg2 : φ (φ.symm (0, Real.sqrt lam)) = (0, Real.sqrt lam) := φ.right_inv hqt
    exact congrArg Prod.fst (φ.injOn hps (φ.map_target hqt) (himg1.trans himg2.symm))
  exact ((hY_O2.comp_tendsto hsqrt_lim).congr' hy_eq_Yloc.symm
    (eventually_pos_nhdsGT.mono fun lam hlam ↦ by
      simp only [Function.comp_apply, Real.sq_sqrt hlam.le, Real.rpow_one]))

/-- **Unconditional counterexample to $y_s(\lambda) \sim \lambda^{\hat{p}}$ along `ex2BranchPos`**:
for **every** `ContDiff ℝ ∞` half-permutation-invariant auxiliary response
`F : ℝ × (EvenPerm 3 → Fin 2 → ℝ) × ℝ → ℝ` with `F (0, 0, 0) = 0` and
`deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0`, any steady-state continuation `y : ℝ → ℝ` tending to `0` as
`λ → 0⁺` along either auxiliary node (`evenSlice` or `oddSlice`) of `ex2BranchPos` satisfies
`y =O[𝓝[>] 0] (fun lam ↦ lam ^ (1 : ℝ))` and therefore
`¬ HasAsymptoticPower y (paperHatOrder ex2BranchPos)`. -/
theorem not_hasAsymptoticPower_paperHatOrder_ex2BranchPos
    {F : ℝ × (EvenPerm 3 → Fin 2 → ℝ) × ℝ → ℝ}
    (hF_smooth : ContDiff ℝ ∞ F)
    (hF_sym : ∀ (y : ℝ) (lam : ℝ), IsHalfPermInvariant (fun X ↦ F (y, X, lam)))
    (hF0 : F (0, 0, 0) = 0)
    (ha : deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0)
    {y : ℝ → ℝ} (hy_lim : Tendsto y (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hy_eq : (∀ᶠ lam in 𝓝[>] (0 : ℝ), F (y lam, evenSlice (ex2BranchPos lam), lam) = 0) ∨
      (∀ᶠ lam in 𝓝[>] (0 : ℝ),
        evalOdd (Nat.le_succ 1) (fun X ↦ F (y lam, X, lam)) (oddSlice (ex2BranchPos lam)) = 0)) :
    y =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (1 : ℝ)) ∧
      ¬ HasAsymptoticPower y (paperHatOrder ex2BranchPos) := by
  let v₀ : Fin 3 → ℝ := ![1, -1, 0]
  have hv₀_sum : ∑ i : Fin 3, v₀ i = 0 := by rw [Fin.sum_univ_three]; simp [v₀]
  have hlin_pt : ∀ (lam : ℝ) (k : Fin 3), ex2BranchPos lam k = Real.sqrt lam * v₀ k := fun lam ↦
    fin3_cases (by simp [ex2BranchPos_def, v₀]) (by simp [ex2BranchPos_def, v₀])
      (by simp [ex2BranchPos_def, v₀])
  have hO1 : y =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (1 : ℝ)) := by
    rcases hy_eq with hev | hodd
    · have hW0 : ∀ r : Fin 2, ∑ σ : EvenPerm 3, evenSlice v₀ σ r = 0 := fun r ↦ by
        simpa [hv₀_sum] using sum_evenSlice_apply (by decide : 2 ≤ 2) r v₀ id
      refine isBigO_one_of_zero_slot_sum hF_smooth hF_sym hF0 ha hW0 hy_lim
        (hev.mono fun lam h ↦ ?_)
      have hsl : evenSlice (ex2BranchPos lam) = Real.sqrt lam • evenSlice v₀ := by
        ext σ j; simp [hlin_pt]
      rwa [← hsl]
    · let W₁ : EvenPerm 3 → Fin 2 → ℝ := oddSlice v₀ ∘ oddPermEquiv (Nat.le_succ 1)
      have hW1 : ∀ r : Fin 2, ∑ σ : EvenPerm 3, W₁ σ r = 0 := fun r ↦ by
        dsimp only [W₁, Function.comp_apply]
        rw [Equiv.sum_comp (oddPermEquiv (Nat.le_succ 1)) fun τ ↦ oddSlice v₀ τ r]
        simpa [hv₀_sum] using sum_oddSlice_apply (by decide : 2 ≤ 2) r v₀ id
      refine isBigO_one_of_zero_slot_sum hF_smooth hF_sym hF0 ha hW1 hy_lim
        (hodd.mono fun lam h ↦ ?_)
      rw [evalOdd_def] at h
      have hsl : (oddSlice (ex2BranchPos lam) ∘ oddPermEquiv (Nat.le_succ 1)) =
          Real.sqrt lam • W₁ := by
        ext σ j; simp [W₁, hlin_pt]
      rwa [← hsl]
  have hhat : paperHatOrder ex2BranchPos = 1 / 2 := ex2BranchPos_invariants.2.2.2.2.2.2.2.1
  exact ⟨hO1, hhat ▸ not_hasAsymptoticPower_of_isBigO_gt hO1 (by norm_num : (1 / 2 : ℝ) < 1)⟩

end Ex2Cancellation

end Papers.arxiv_2311_17186.Hypernetwork
