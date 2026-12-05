module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Fang, Xiaolei Li, Lihua Xie,
   "Angle-Displacement Rigidity Theory with Application to Distributed Network Localization",
   arXiv:2312.11888 (v1), https://arxiv.org/abs/2312.11888, DOI:
   https://doi.org/10.1109/TAC.2020.3012630. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2312_11888.Localizability
public import Papers.arxiv_2312_11888.NonCoplanarLocalizability
public import Papers.arxiv_2312_11888.RigidityManifold

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Distributed Network Localization Protocol and Convergence Analysis

This module formalizes Section V.A of `bare_jrnl.tex`
(`arXiv:2312.11888v1`) under standard Lean axioms:

- **Distributed protocol ODE (`\eqref{dis}`)**: `IsProtocolSol`, closed-form matrix-exponential
  trajectory `protocolTrajectory`, solution verification (`isProtocolSol_protocolTrajectory`), and
  global ODE uniqueness (`eq_protocolTrajectory_of_isProtocolSol`, `existsUnique_isProtocolSol`).
- **Vertex-incidence decomposition and Eq. (28) discrepancy**: `mTerm`, `mBarTerm`, the true
  5-slot vertex-incidence protocol `protocolVertexSum`, the exact identity
  `neg_infoFF_mulVec_sub_infoFA_eq_protocolVertexSum`, and a star-graph counterexample
  (`eq28_counterexample`) to the 2-slot formula `eq28Protocol` in eq. `(28)`.
- **Lyapunov, spectral, and Gronwall exponential decay**: `minEigenvalue`,
  `minEigenvalue_mul_dotProduct_le`, `hasDerivAt_lyapunov_of_ode`, and
  `lyapunov_exp_decay_of_posDef`.
- **Theorem 8 (`\label{ts3}`) counterexample and sharp repairs**: `theorem8_counterexample_k5` on
  $K_5$ with 3 non-collinear anchors, `globallyExpConvergent_of_posDef_infoFF`,
  `theorem8_noncoplanar_repair` (non-coplanar anchors with anchor-only infinitesimal rigidity),
  `theorem8_anchor_rigidity_repair` (3 non-collinear anchors with anchor-only infinitesimal
  rigidity), and the 6-node non-coplanar network witness `k6Noncoplanar_theorem8_witness`.
- **Theorem 9**: `isGloballyLocalizableByProtocol_iff_isLocalizable` and
  `isGloballyExpConvergent_iff_isLocalizable`.

## Source correspondence

Formalized from `bare_jrnl.tex` (`arXiv:2312.11888v1`):
- Section V.A: Eqs. (31)–(35), Theorem 8, and Theorem 9.

## Formalization notes

1. Display Eq. (32) (lines 975–977) writes `\dot{\hat{p}}_i` as a 2-slot sum over
   `(i,j,k,h,l) \in \mathcal{X}_{\mathcal{G}}` and `(j,i,k,h,l) \in \mathcal{X}_{\mathcal{G}}`,
   omitting the remaining three neighbor slots `(j,k,i,h,l)`, `(j,k,h,i,l)`, and
   `(j,k,h,l,i) \in \mathcal{X}_{\mathcal{G}}`. Because `dispTupleFinset` orders neighbors
   `j < k < h < l`, a vertex `i` never appears in slot 2 when its neighbor ordering places it
   in slots 3–5; `eq28_counterexample` constructs a 5-node star graph where `eq28Protocol`
   vanishes at vertex `4` while `-(D_{ff} \hat{p}_f + D_{fa} p_a)` does not, and
   `neg_infoFF_mulVec_sub_infoFA_eq_protocolVertexSum` proves the corrected 5-slot sum.
2. Theorem 8 (lines 997–1000) assumes `n_a \ge 3` non-collinear anchors and
   `IsInfinitesimallyAngleDispRigid`, citing Theorem 6 (which requires `\ge 4`
   non-coplanar anchors) in its proof. On $K_5$ with 3 non-collinear anchors `{0,1,2}`,
   Assumption 2, 3 non-collinear anchors, and `IsInfinitesimallyAngleDispRigid` hold while
   `D_{ff}` is singular (`theorem8_counterexample_k5`). Sharp repairs hold under
   `IsInfinitesimallyAnchorAngleDispRigid` (non-vacuous in 3-D for `n_a \ge 5` under single-row
   Eq. (9), witnessed by `k6Noncoplanar_theorem8_witness`) or whenever `D_{ff}` is `PosDef`
   (`globallyExpConvergent_of_posDef_infoFF`).
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2312_11888

/-! ### Section V.A: Distributed Localization Protocol ODE and Closed-Form Trajectory -/

section ProtocolODE

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (w : V × V × V → ℝ × ℝ) (μ : V × V × V × V × V → Fin 4 → ℝ)

/-- Solution predicate for the distributed localization protocol ODE `\eqref{dis}`:
$\dot{\hat{p}}_f(t) = -D_{ff} \hat{p}_f(t) - D_{fa} p_a$ for all $t \in \mathbb{R}$. -/
def IsProtocolSol (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) (x : ℝ → FreeIdx V isAnchor → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt x
      (-infoFF G w μ isAnchor p *ᵥ x t - infoFA G w μ isAnchor p *ᵥ anchorVec isAnchor p) t

/-- Definitional unfolding of `IsProtocolSol`. -/
theorem isProtocolSol_def (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) (x : ℝ → FreeIdx V isAnchor → ℝ) :
    IsProtocolSol G w μ isAnchor p x ↔
      ∀ t : ℝ,
        HasDerivAt x
          (-infoFF G w μ isAnchor p *ᵥ x t - infoFA G w μ isAnchor p *ᵥ anchorVec isAnchor p)
          t :=
  Iff.rfl

/-- Characterization of `IsProtocolSol`. -/
@[simp, grind =]
theorem isProtocolSol_iff (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) (x : ℝ → FreeIdx V isAnchor → ℝ) :
    IsProtocolSol G w μ isAnchor p x ↔
      ∀ t : ℝ,
        HasDerivAt x
          (-infoFF G w μ isAnchor p *ᵥ x t - infoFA G w μ isAnchor p *ᵥ anchorVec isAnchor p)
          t :=
  Iff.rfl

/-- Explicit closed-form trajectory $x(t) = p_f + \exp(-t D_{ff}) (x_0 - p_f)$ of the
distributed localization protocol `\eqref{dis}`. -/
noncomputable def protocolTrajectory (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) (x₀ : FreeIdx V isAnchor → ℝ) (t : ℝ) :
    FreeIdx V isAnchor → ℝ :=
  freeVec isAnchor p +
    NormedSpace.exp ((-t) • infoFF G w μ isAnchor p) *ᵥ (x₀ - freeVec isAnchor p)

/-- Definitional unfolding of `protocolTrajectory`. -/
theorem protocolTrajectory_def (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) (x₀ : FreeIdx V isAnchor → ℝ) (t : ℝ) :
    protocolTrajectory G w μ isAnchor p x₀ t =
      freeVec isAnchor p +
        NormedSpace.exp ((-t) • infoFF G w μ isAnchor p) *ᵥ (x₀ - freeVec isAnchor p) :=
  rfl

/-- Initial condition: `protocolTrajectory ... x₀ 0 = x₀`. -/
@[simp]
theorem protocolTrajectory_zero (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) (x₀ : FreeIdx V isAnchor → ℝ) :
    protocolTrajectory G w μ isAnchor p x₀ 0 = x₀ := by
  rw [protocolTrajectory_def, neg_zero, zero_smul ℝ, NormedSpace.exp_zero, Matrix.one_mulVec]
  abel

private noncomputable def mulVecBilinCLM (ι : Type*) [Fintype ι] :
    let := Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι) (α := ℝ)
    let := Matrix.linftyOpNormedSpace (R := ℝ) (m := ι) (n := ι) (α := ℝ)
    Matrix ι ι ℝ →L[ℝ] (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  open scoped Matrix.Norms.Operator in
  LinearMap.mkContinuous₂
    { toFun := Matrix.mulVecLin
      map_add' := fun A B => LinearMap.ext fun v => Matrix.add_mulVec A B v
      map_smul' := fun c A => LinearMap.ext fun v => Matrix.smul_mulVec c A v }
    1 (fun A v => by simpa [one_mul] using Matrix.linfty_opNorm_mulVec A v)

/-- Time derivative of `protocolTrajectory`: $\frac{d}{dt} x(t) = -D_{ff} (x(t) - p_f)$. -/
theorem protocolTrajectory_hasDerivAt (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) (x₀ : FreeIdx V isAnchor → ℝ) (t : ℝ) :
    HasDerivAt (protocolTrajectory G w μ isAnchor p x₀)
      (-infoFF G w μ isAnchor p *ᵥ
        (protocolTrajectory G w μ isAnchor p x₀ t - freeVec isAnchor p)) t := by
  open scoped Matrix.Norms.Operator in
  let Dff := infoFF G w μ isAnchor p
  let v₀ := x₀ - freeVec isAnchor p
  let B := mulVecBilinCLM (FreeIdx V isAnchor)
  have hexp :=
    (hasDerivAt_exp_smul_const' Dff (-t)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_neg t)
  have hmul : HasDerivAt (fun u : ℝ => NormedSpace.exp ((-u) • Dff) *ᵥ v₀)
      (-(Dff * NormedSpace.exp ((-t) • Dff)) *ᵥ v₀) t := by
    have h1 := (B.hasFDerivAt.comp_hasDerivAt t hexp).clm_apply (hasDerivAt_const t v₀)
    refine h1.congr_deriv ?_
    change ((-1 : ℝ) • (Dff * NormedSpace.exp ((-t) • Dff))) *ᵥ v₀ +
      NormedSpace.exp ((-t) • Dff) *ᵥ 0 = _
    rw [neg_one_smul, Matrix.mulVec_zero, add_zero]
  refine (hmul.const_add (freeVec isAnchor p)).congr_deriv ?_
  have hval : protocolTrajectory G w μ isAnchor p x₀ t - freeVec isAnchor p =
      NormedSpace.exp ((-t) • Dff) *ᵥ v₀ := by
    rw [protocolTrajectory_def]
    abel
  rw [hval, Matrix.neg_mulVec, Matrix.neg_mulVec, Matrix.mulVec_mulVec]

/-- When `anchorAngleDispFun G w μ isAnchor p = 0`, `protocolTrajectory` solves
`IsProtocolSol`. -/
theorem isProtocolSol_protocolTrajectory (isAnchor : V → Prop) [DecidablePred isAnchor]
    {p : V → EuclideanSpace ℝ (Fin 3)} (hp : anchorAngleDispFun G w μ isAnchor p = 0)
    (x₀ : FreeIdx V isAnchor → ℝ) :
    IsProtocolSol G w μ isAnchor p (protocolTrajectory G w μ isAnchor p x₀) := by
  intro t
  have hp0 := infoFF_mulVec_add_infoFA_mulVec_eq_zero G w μ isAnchor hp
  have hp0' : infoFF G w μ isAnchor p *ᵥ freeVec isAnchor p =
      -(infoFA G w μ isAnchor p *ᵥ anchorVec isAnchor p) := eq_neg_of_add_eq_zero_left hp0
  refine (protocolTrajectory_hasDerivAt G w μ isAnchor p x₀ t).congr_deriv ?_
  rw [Matrix.neg_mulVec, Matrix.neg_mulVec, Matrix.mulVec_sub, hp0']
  abel

/-- Global uniqueness for `\eqref{dis}`: under `anchorAngleDispFun = 0`, any solution `x` to
`IsProtocolSol` coincides with `protocolTrajectory ... (x 0) t` for all $t \in \mathbb{R}$. -/
theorem eq_protocolTrajectory_of_isProtocolSol (isAnchor : V → Prop) [DecidablePred isAnchor]
    {p : V → EuclideanSpace ℝ (Fin 3)} (hp : anchorAngleDispFun G w μ isAnchor p = 0)
    {x : ℝ → FreeIdx V isAnchor → ℝ} (hx : IsProtocolSol G w μ isAnchor p x) (t : ℝ) :
    x t = protocolTrajectory G w μ isAnchor p (x 0) t := by
  open scoped Matrix.Norms.Operator in
  let Dff := infoFF G w μ isAnchor p
  let y : ℝ → FreeIdx V isAnchor → ℝ := fun u => x u - freeVec isAnchor p
  have hp0 := infoFF_mulVec_add_infoFA_mulVec_eq_zero G w μ isAnchor hp
  have hp0' : Dff *ᵥ freeVec isAnchor p = -(infoFA G w μ isAnchor p *ᵥ anchorVec isAnchor p) :=
    eq_neg_of_add_eq_zero_left hp0
  have hy_deriv : ∀ u : ℝ, HasDerivAt y (-Dff *ᵥ y u) u := fun u => by
    refine ((hx u).sub_const (freeVec isAnchor p)).congr_deriv ?_
    rw [Matrix.neg_mulVec, Matrix.neg_mulVec, Matrix.mulVec_sub, hp0']
    abel
  let B := mulVecBilinCLM (FreeIdx V isAnchor)
  let z : ℝ → FreeIdx V isAnchor → ℝ := fun u => NormedSpace.exp (u • Dff) *ᵥ y u
  have hz_deriv : ∀ u : ℝ, HasDerivAt z 0 u := fun u => by
    have hF := B.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_exp_smul_const Dff u)
    refine (hF.clm_apply (hy_deriv u)).congr_deriv ?_
    change (NormedSpace.exp (u • Dff) * Dff) *ᵥ y u + NormedSpace.exp (u • Dff) *ᵥ (-Dff *ᵥ y u) =
      0
    rw [Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec, add_neg_cancel]
  have hz_const : z t = z 0 :=
    is_const_of_deriv_eq_zero (fun u => (hz_deriv u).differentiableAt)
      (fun u => (hz_deriv u).deriv) t 0
  have hcancel : NormedSpace.exp ((-t) • Dff) * NormedSpace.exp (t • Dff) = 1 := by
    have hcom : Commute ((-t) • Dff) (t • Dff) := ((Commute.refl Dff).smul_left (-t)).smul_right t
    rw [← Matrix.exp_add_of_commute _ _ hcom, ← add_smul, neg_add_cancel, zero_smul,
      NormedSpace.exp_zero]
  have hy_eq : y t = NormedSpace.exp ((-t) • Dff) *ᵥ y 0 := by
    calc
      y t = (1 : Matrix (FreeIdx V isAnchor) (FreeIdx V isAnchor) ℝ) *ᵥ y t := by
        rw [Matrix.one_mulVec]
      _ = (NormedSpace.exp ((-t) • Dff) * NormedSpace.exp (t • Dff)) *ᵥ y t := by rw [hcancel]
      _ = NormedSpace.exp ((-t) • Dff) *ᵥ z t := by rw [Matrix.mulVec_mulVec]
      _ = NormedSpace.exp ((-t) • Dff) *ᵥ y 0 := by
        rw [hz_const]
        simp [z, zero_smul ℝ, NormedSpace.exp_zero]
  rw [protocolTrajectory_def, ← hy_eq]
  change x t = freeVec isAnchor p + (x t - freeVec isAnchor p)
  abel

/-- Existence and uniqueness of the initial-value solution to `\eqref{dis}` under
`anchorAngleDispFun = 0`. -/
theorem existsUnique_isProtocolSol (isAnchor : V → Prop) [DecidablePred isAnchor]
    {p : V → EuclideanSpace ℝ (Fin 3)} (hp : anchorAngleDispFun G w μ isAnchor p = 0)
    (x₀ : FreeIdx V isAnchor → ℝ) :
    ∃! x : ℝ → FreeIdx V isAnchor → ℝ, IsProtocolSol G w μ isAnchor p x ∧ x 0 = x₀ := by
  refine ⟨protocolTrajectory G w μ isAnchor p x₀,
    ⟨isProtocolSol_protocolTrajectory G w μ isAnchor hp x₀,
      protocolTrajectory_zero G w μ isAnchor p x₀⟩, ?_⟩
  rintro x ⟨hx, hx0⟩
  ext t idx
  rw [eq_protocolTrajectory_of_isProtocolSol G w μ isAnchor hp hx t, hx0]

end ProtocolODE

/-! ### Vertex-Incidence Local Decomposition and Eq. (28) Counterexample -/

section VertexIncidenceProtocol

variable {V : Type*}

/-- Slot-1 local term $M(i,j,k,h,l)$ from eq. `(29)` of `bare_jrnl.tex`. -/
def mTerm (μt : Fin 4 → ℝ) (q : V → EuclideanSpace ℝ (Fin 3)) (i j k h l : V) :
    EuclideanSpace ℝ (Fin 3) :=
  (μt 0 + μt 1 + μt 2 + μt 3) •
    (μt 0 • (q j - q i) + μt 1 • (q k - q i) + μt 2 • (q h - q i) + μt 3 • (q l - q i))

/-- Definitional unfolding of `mTerm`. -/
theorem mTerm_def (μt : Fin 4 → ℝ) (q : V → EuclideanSpace ℝ (Fin 3)) (i j k h l : V) :
    mTerm μt q i j k h l =
      (μt 0 + μt 1 + μt 2 + μt 3) •
        (μt 0 • (q j - q i) + μt 1 • (q k - q i) + μt 2 • (q h - q i) + μt 3 • (q l - q i)) :=
  rfl

/-- `mTerm` equals `(μt 0 + μt 1 + μt 2 + μt 3) • dispVecEval μt q (i, j, k, h, l)`. -/
theorem mTerm_eq_smul_dispVecEval (μt : Fin 4 → ℝ) (q : V → EuclideanSpace ℝ (Fin 3))
    (i j k h l : V) :
    mTerm μt q i j k h l = (μt 0 + μt 1 + μt 2 + μt 3) • dispVecEval μt q (i, j, k, h, l) :=
  rfl

/-- Neighbor-slot local term $\bar{M}(j, i, k, h, l)$ from eq. `(30)` of `bare_jrnl.tex`,
parametrized by the target weight `μ_ji` and sibling weights `(μ_jk, μ_jh, μ_jl)`. -/
def mBarTerm (μ_ji μ_jk μ_jh μ_jl : ℝ) (q : V → EuclideanSpace ℝ (Fin 3))
    (j i k h l : V) : EuclideanSpace ℝ (Fin 3) :=
  (μ_ji ^ 2) • (q j - q i) + (μ_ji * μ_jk) • (q j - q k) +
    (μ_ji * μ_jh) • (q j - q h) + (μ_ji * μ_jl) • (q j - q l)

/-- Definitional unfolding of `mBarTerm`. -/
theorem mBarTerm_def (μ_ji μ_jk μ_jh μ_jl : ℝ) (q : V → EuclideanSpace ℝ (Fin 3))
    (j i k h l : V) :
    mBarTerm μ_ji μ_jk μ_jh μ_jl q j i k h l =
      (μ_ji ^ 2) • (q j - q i) + (μ_ji * μ_jk) • (q j - q k) +
        (μ_ji * μ_jh) • (q j - q h) + (μ_ji * μ_jl) • (q j - q l) :=
  rfl

private lemma mBarTerm_slot2_eq (μt : Fin 4 → ℝ) (q : V → EuclideanSpace ℝ (Fin 3))
    (j i k h l : V) :
    mBarTerm (μt 0) (μt 1) (μt 2) (μt 3) q j i k h l =
      -(μt 0) • dispVecEval μt q (j, i, k, h, l) := by
  ext a
  simp only [mBarTerm_def, dispVecEval_def, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul]
  ring

private lemma mBarTerm_slot3_eq (μt : Fin 4 → ℝ) (q : V → EuclideanSpace ℝ (Fin 3))
    (j k i h l : V) :
    mBarTerm (μt 1) (μt 0) (μt 2) (μt 3) q j i k h l =
      -(μt 1) • dispVecEval μt q (j, k, i, h, l) := by
  ext a
  simp only [mBarTerm_def, dispVecEval_def, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul]
  ring

private lemma mBarTerm_slot4_eq (μt : Fin 4 → ℝ) (q : V → EuclideanSpace ℝ (Fin 3))
    (j k h i l : V) :
    mBarTerm (μt 2) (μt 0) (μt 1) (μt 3) q j i k h l =
      -(μt 2) • dispVecEval μt q (j, k, h, i, l) := by
  ext a
  simp only [mBarTerm_def, dispVecEval_def, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul]
  ring

private lemma mBarTerm_slot5_eq (μt : Fin 4 → ℝ) (q : V → EuclideanSpace ℝ (Fin 3))
    (j k h l i : V) :
    mBarTerm (μt 3) (μt 0) (μt 1) (μt 2) q j i k h l =
      -(μt 3) • dispVecEval μt q (j, k, h, l, i) := by
  ext a
  simp only [mBarTerm_def, dispVecEval_def, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul]
  ring

section GraphProtocolSums

variable [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (μ : V × V × V × V × V → Fin 4 → ℝ)

/-- Two-slot local protocol from eq. `(28)` of `bare_jrnl.tex` (lines 975–977), summing only over
slots 1 and 2 of `dispTupleFinset G`. -/
noncomputable def eq28Protocol (q : V → EuclideanSpace ℝ (Fin 3)) (i : V) :
    EuclideanSpace ℝ (Fin 3) :=
  (∑ t ∈ (dispTupleFinset G).filter (fun t => t.1 = i),
      mTerm (μ t) q t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) +
  (∑ t ∈ (dispTupleFinset G).filter (fun t => t.2.1 = i),
      mBarTerm (μ t 0) (μ t 1) (μ t 2) (μ t 3) q t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)

/-- Definitional unfolding of `eq28Protocol`. -/
theorem eq28Protocol_def (q : V → EuclideanSpace ℝ (Fin 3)) (i : V) :
    eq28Protocol G μ q i =
      (∑ t ∈ (dispTupleFinset G).filter (fun t => t.1 = i),
          mTerm (μ t) q t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) +
      (∑ t ∈ (dispTupleFinset G).filter (fun t => t.2.1 = i),
          mBarTerm (μ t 0) (μ t 1) (μ t 2) (μ t 3) q t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) :=
  rfl

/-- Exact 5-slot vertex-incidence local protocol summing over all five slots of
`dispTupleFinset G` where vertex `i` appears. -/
noncomputable def protocolVertexSum (q : V → EuclideanSpace ℝ (Fin 3)) (i : V) :
    EuclideanSpace ℝ (Fin 3) :=
  (∑ t ∈ (dispTupleFinset G).filter (fun t => t.1 = i),
      mTerm (μ t) q t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) +
  (∑ t ∈ (dispTupleFinset G).filter (fun t => t.2.1 = i),
      mBarTerm (μ t 0) (μ t 1) (μ t 2) (μ t 3) q t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) +
  (∑ t ∈ (dispTupleFinset G).filter (fun t => t.2.2.1 = i),
      mBarTerm (μ t 1) (μ t 0) (μ t 2) (μ t 3) q t.1 t.2.2.1 t.2.1 t.2.2.2.1 t.2.2.2.2) +
  (∑ t ∈ (dispTupleFinset G).filter (fun t => t.2.2.2.1 = i),
      mBarTerm (μ t 2) (μ t 0) (μ t 1) (μ t 3) q t.1 t.2.2.2.1 t.2.1 t.2.2.1 t.2.2.2.2) +
  (∑ t ∈ (dispTupleFinset G).filter (fun t => t.2.2.2.2 = i),
      mBarTerm (μ t 3) (μ t 0) (μ t 1) (μ t 2) q t.1 t.2.2.2.2 t.2.1 t.2.2.1 t.2.2.2.1)

/-- Definitional unfolding of `protocolVertexSum`. -/
theorem protocolVertexSum_def (q : V → EuclideanSpace ℝ (Fin 3)) (i : V) :
    protocolVertexSum G μ q i =
      (∑ t ∈ (dispTupleFinset G).filter (fun t => t.1 = i),
          mTerm (μ t) q t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) +
      (∑ t ∈ (dispTupleFinset G).filter (fun t => t.2.1 = i),
          mBarTerm (μ t 0) (μ t 1) (μ t 2) (μ t 3) q t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) +
      (∑ t ∈ (dispTupleFinset G).filter (fun t => t.2.2.1 = i),
          mBarTerm (μ t 1) (μ t 0) (μ t 2) (μ t 3) q t.1 t.2.2.1 t.2.1 t.2.2.2.1 t.2.2.2.2) +
      (∑ t ∈ (dispTupleFinset G).filter (fun t => t.2.2.2.1 = i),
          mBarTerm (μ t 2) (μ t 0) (μ t 1) (μ t 3) q t.1 t.2.2.2.1 t.2.1 t.2.2.1 t.2.2.2.2) +
      (∑ t ∈ (dispTupleFinset G).filter (fun t => t.2.2.2.2 = i),
          mBarTerm (μ t 3) (μ t 0) (μ t 1) (μ t 2) q t.1 t.2.2.2.2 t.2.1 t.2.2.1 t.2.2.2.1) :=
  rfl

/-- Exact vertex-incidence decomposition of `-D_{ff} \hat{p}_f - D_{fa} p_a`: at every free node
`i` and coordinate `a`, the RHS of `\eqref{dis}` equals `(protocolVertexSum G μ q i) a`, where `q`
combines `anchorPart isAnchor p` and `pHat_f`. -/
theorem neg_infoFF_mulVec_sub_infoFA_eq_protocolVertexSum
    (w : V × V × V → ℝ × ℝ) (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) (pHat_f : FreeIdx V isAnchor → ℝ)
    {i : V} (hi : ¬ isAnchor i) (a : Fin 3) :
    (-infoFF G w μ isAnchor p *ᵥ pHat_f - infoFA G w μ isAnchor p *ᵥ anchorVec isAnchor p)
        (⟨i, hi⟩, a) =
      (protocolVertexSum G μ
        (combineParts isAnchor (anchorPart isAnchor p) (configToVec.symm pHat_f)) i).ofLp a := by
  let q := combineParts isAnchor (anchorPart isAnchor p) (configToVec.symm pHat_f)
  have hfree : freeVec isAnchor q = pHat_f := by
    ext ⟨⟨v, hv⟩, b⟩
    simp [q, hv]
  have hanch : anchorVec isAnchor q = anchorVec isAnchor p := by
    ext ⟨⟨v, hv⟩, b⟩
    simp [q, hv]
  have hrow := infoMatrix_mulVec_free G w μ isAnchor p q (⟨i, hi⟩, a)
  rw [hfree, hanch] at hrow
  have hneg :
      (-infoFF G w μ isAnchor p *ᵥ pHat_f - infoFA G w μ isAnchor p *ᵥ anchorVec isAnchor p)
          (⟨i, hi⟩, a) =
        -(infoMatrix G w μ isAnchor p *ᵥ configToVec q) (i, a) := by
    simp only [Matrix.neg_mulVec, Pi.sub_apply, Pi.neg_apply, hrow]
    ring
  rw [hneg]
  have hR_mul : ∀ t : ↥(dispTupleFinset G), ∀ b : Fin 3,
      (anchorRigidityMatrix G w μ isAnchor p *ᵥ configToVec q) (Sum.inr (t, b)) =
        (dispVecEval (μ t.1) q t.1).ofLp b := fun t b => by
    rw [anchorRigidityMatrix_def, rigidityMatrixOn_mulVec_eq, rigidityMapOn_def,
      angleDispDerivCLM_apply_inr]
  have hD_exp : (infoMatrix G w μ isAnchor p *ᵥ configToVec q) (i, a) =
      ∑ t : ↥(dispTupleFinset G),
        dispMatrix G μ (t, a) (i, a) * (dispVecEval (μ t.1) q t.1).ofLp a := by
    rw [infoMatrix_def, ← Matrix.mulVec_mulVec]
    change ∑ r, (anchorRigidityMatrix G w μ isAnchor p)ᵀ (i, a) r *
        (anchorRigidityMatrix G w μ isAnchor p *ᵥ configToVec q) r = _
    rw [Fintype.sum_sum_type]
    simp only [Matrix.transpose_apply]
    have hzero : ∑ t : ↥(anchorAngleTripleFinset G isAnchor),
        anchorRigidityMatrix G w μ isAnchor p (Sum.inl t) (i, a) *
          (anchorRigidityMatrix G w μ isAnchor p *ᵥ configToVec q) (Sum.inl t) = 0 :=
      Finset.sum_eq_zero fun t _ => by
        rw [anchorRigidityMatrix_inl_eq_zero_of_not_isAnchor G w μ isAnchor p t hi a, zero_mul]
    rw [hzero, zero_add, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single a]
    · rw [anchorRigidityMatrix_inr_eq_dispMatrix, hR_mul]
    · intro b _ hba
      rw [anchorRigidityMatrix_inr_eq_dispMatrix]
      simp [dispMatrix_def, hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  let g : V × V × V × V × V → ℝ := fun t =>
    ((if i = t.1 then -(μ t 0 + μ t 1 + μ t 2 + μ t 3) else 0) +
      (if i = t.2.1 then μ t 0 else 0) + (if i = t.2.2.1 then μ t 1 else 0) +
      (if i = t.2.2.2.1 then μ t 2 else 0) + (if i = t.2.2.2.2 then μ t 3 else 0)) *
      (dispVecEval (μ t) q t).ofLp a
  have hdisp_rw : ∀ t : ↥(dispTupleFinset G),
      dispMatrix G μ (t, a) (i, a) * (dispVecEval (μ t.1) q t.1).ofLp a = g t.1 := fun t => by
    simp [g, dispMatrix_def]
  rw [hD_exp]
  simp_rw [hdisp_rw]
  rw [Finset.sum_coe_sort (dispTupleFinset G) g, ← Finset.sum_neg_distrib]
  have hterm : ∀ t : V × V × V × V × V, -g t =
      (if t.1 = i then (mTerm (μ t) q t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2).ofLp a else 0) +
      (if t.2.1 = i then
        (mBarTerm (μ t 0) (μ t 1) (μ t 2) (μ t 3) q t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2).ofLp
          a else 0) +
      (if t.2.2.1 = i then
        (mBarTerm (μ t 1) (μ t 0) (μ t 2) (μ t 3) q t.1 t.2.2.1 t.2.1 t.2.2.2.1 t.2.2.2.2).ofLp
          a else 0) +
      (if t.2.2.2.1 = i then
        (mBarTerm (μ t 2) (μ t 0) (μ t 1) (μ t 3) q t.1 t.2.2.2.1 t.2.1 t.2.2.1 t.2.2.2.2).ofLp
          a else 0) +
      (if t.2.2.2.2 = i then
        (mBarTerm (μ t 3) (μ t 0) (μ t 1) (μ t 2) q t.1 t.2.2.2.2 t.2.1 t.2.2.1 t.2.2.2.1).ofLp
          a else 0) := by
    rintro ⟨v0, v1, v2, v3, v4⟩
    rw [mTerm_eq_smul_dispVecEval, mBarTerm_slot2_eq, mBarTerm_slot3_eq, mBarTerm_slot4_eq,
      mBarTerm_slot5_eq]
    simp only [g, PiLp.smul_apply, smul_eq_mul]
    set d : ℝ := (dispVecEval (μ (v0, v1, v2, v3, v4)) q (v0, v1, v2, v3, v4)).ofLp a
    have hite : ∀ (v : V) (c : ℝ),
        -((if i = v then c else 0) * d) = if v = i then -(c * d) else 0 := fun v c => by
      by_cases h : v = i
      · subst h
        simp
      · have h' : i ≠ v := Ne.symm h
        simp [h, h']
    simp only [add_mul, neg_add, hite, neg_mul, neg_neg]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_filter, protocolVertexSum_def,
    PiLp.add_apply]
  have hf_apply : ∀ (s : Finset (V × V × V × V × V))
      (f : V × V × V × V × V → EuclideanSpace ℝ (Fin 3)),
      (∑ t ∈ s, f t).ofLp a = ∑ t ∈ s, (f t).ofLp a := fun s f => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons x s hx ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]
  rw [hf_apply, hf_apply, hf_apply, hf_apply, hf_apply]

/-- Configuration version of `neg_infoFF_mulVec_sub_infoFA_eq_protocolVertexSum` when `pHat`
agrees with `p` on all anchor nodes. -/
theorem neg_infoFF_mulVec_sub_infoFA_eq_protocolVertexSum_of_eqOn_anchors
    (w : V × V × V → ℝ × ℝ) (isAnchor : V → Prop) [DecidablePred isAnchor]
    {p pHat : V → EuclideanSpace ℝ (Fin 3)} (hanchor : ∀ v, isAnchor v → pHat v = p v)
    {i : V} (hi : ¬ isAnchor i) (a : Fin 3) :
    (-infoFF G w μ isAnchor p *ᵥ freeVec isAnchor pHat -
        infoFA G w μ isAnchor p *ᵥ anchorVec isAnchor p) (⟨i, hi⟩, a) =
      (protocolVertexSum G μ pHat i).ofLp a := by
  have hcomb :
      combineParts isAnchor (anchorPart isAnchor p)
          (configToVec.symm (freeVec isAnchor pHat)) = pHat := by
    ext v b
    by_cases hv : isAnchor v <;> simp [hv, hanchor]
  simpa [hcomb] using
    neg_infoFF_mulVec_sub_infoFA_eq_protocolVertexSum G μ w isAnchor p (freeVec isAnchor pHat) hi a

end GraphProtocolSums

/-- Five-vertex star graph centered at `0` on `Fin 5`. -/
def star5Graph : SimpleGraph (Fin 5) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact h rfl⟩

instance : DecidableRel star5Graph.Adj := fun u v =>
  inferInstanceAs (Decidable ((u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)))

/-- Compiling counterexample to eq. `(28)` (`bare_jrnl.tex`, lines 975–977): on the 5-node star
graph centered at anchor `0` with free leaves `1, 2, 3, 4` and exact displacement constraint
`e_{01} + e_{02} + e_{03} - e_{04} = 0` at `k5BasePoints`, `eq28Protocol` vanishes at free leaf
`4` while `-D_{ff} \hat{p}_f - D_{fa} p_a` does not. -/
theorem eq28_counterexample :
    let G := star5Graph
    let isAnchor : Fin 5 → Prop := fun v => v = 0
    let p := k5BasePoints
    let w := k5AngleWeights
    let μ : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 → Fin 4 → ℝ := fun _ => ![1, 1, 1, -1]
    let pHat : Fin 5 → EuclideanSpace ℝ (Fin 3) := fun v => if v = 4 then 0 else p v
    anchorAngleDispFun G w μ isAnchor p = 0 ∧
      (∀ t ∈ dispTupleFinset G, IsDispConstraint p t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 (μ t)) ∧
      (∀ v, isAnchor v → pHat v = p v) ∧
      eq28Protocol G μ pHat 4 = 0 ∧
      (-infoFF G w μ isAnchor p *ᵥ freeVec isAnchor pHat -
          infoFA G w μ isAnchor p *ᵥ anchorVec isAnchor p)
        (⟨4, by decide⟩, 0) ≠ (eq28Protocol G μ pHat 4).ofLp 0 := by
  intro G isAnchor p w μ pHat
  have hdisp_set : dispTupleFinset G = {(0, 1, 2, 3, 4)} := by
    ext ⟨v0, v1, v2, v3, v4⟩
    simp only [mem_dispTupleFinset, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨h01, h02, _, _, h12, h23, h34⟩
      have h0 : v0 = 0 := by
        by_contra hne
        rcases h01 with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hne rfl
        · rcases h02 with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hne rfl
          · exact lt_irrefl 0 h12
      subst h0
      have hv1 : v1 ≠ 0 := by rcases h01 with ⟨_, h⟩ | ⟨h, _⟩ <;> simp_all
      have hv : v1 = 1 ∧ v2 = 2 ∧ v3 = 3 ∧ v4 = 4 := by
        refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;> omega
      exact ⟨rfl, hv⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
      decide
  have hank_set : anchorAngleTripleFinset G isAnchor = ∅ := by
    ext ⟨i, j, k⟩
    simp only [mem_anchorAngleTripleFinset, mem_angleTripleFinset, Finset.notMem_empty,
      iff_false, not_and, isAnchor]
    rintro ⟨hadj, -⟩ hi hj _
    exact hadj.ne (hi.trans hj.symm)
  have hrel01234 :
      μ (0, 1, 2, 3, 4) 0 • (p 1 - p 0) + μ (0, 1, 2, 3, 4) 1 • (p 2 - p 0) +
        μ (0, 1, 2, 3, 4) 2 • (p 3 - p 0) + μ (0, 1, 2, 3, 4) 3 • (p 4 - p 0) = 0 := by
    ext a
    fin_cases a <;> simp [μ, p, k5BasePoints_def, PiLp.add_apply, PiLp.sub_apply]
  have hμne : μ (0, 1, 2, 3, 4) ≠ 0 := fun h0 => by simpa [μ] using congrFun h0 0
  have hdisp_0 : dispFun G μ p = 0 := by
    rw [dispFun_def, dispFunOn_eq_zero_iff, hdisp_set]
    intro t ht
    rw [Finset.mem_singleton] at ht
    subst ht
    exact hrel01234
  have hanc_0 : anchorAngleDispFun G w μ isAnchor p = 0 := by
    rw [anchorAngleDispFun_def, angleDispFunOn_eq_zero_iff, angleFunOn_eq_zero_iff, hank_set]
    exact ⟨fun _ h => absurd h (Finset.notMem_empty _), hdisp_0⟩
  have hdisp_c : ∀ t ∈ dispTupleFinset G,
      IsDispConstraint p t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 (μ t) := by
    rw [hdisp_set]
    intro t ht
    rw [Finset.mem_singleton] at ht
    subst ht
    exact (isDispConstraint_iff p 0 1 2 3 4 (μ (0, 1, 2, 3, 4))).mpr ⟨hrel01234, hμne⟩
  have hpHat_a : ∀ v, isAnchor v → pHat v = p v := fun v hv => by
    have : v = 0 := hv
    simp [pHat, this]
  have heq28 : eq28Protocol G μ pHat 4 = 0 := by
    rw [eq28Protocol_def, hdisp_set]
    have hf1 : Finset.filter (fun t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 => t.1 = 4)
        {(0, 1, 2, 3, 4)} = ∅ := by decide
    have hf2 : Finset.filter (fun t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 => t.2.1 = 4)
        {(0, 1, 2, 3, 4)} = ∅ := by decide
    simp [hf1, hf2]
  have h4 : ¬ isAnchor 4 := by decide
  have htrue :
      (-infoFF G w μ isAnchor p *ᵥ freeVec isAnchor pHat -
          infoFA G w μ isAnchor p *ᵥ anchorVec isAnchor p)
        (⟨4, h4⟩, 0) = 1 := by
    calc
      (-infoFF G w μ isAnchor p *ᵥ freeVec isAnchor pHat -
          infoFA G w μ isAnchor p *ᵥ anchorVec isAnchor p)
        (⟨4, h4⟩, 0) = (protocolVertexSum G μ pHat 4).ofLp 0 :=
          neg_infoFF_mulVec_sub_infoFA_eq_protocolVertexSum_of_eqOn_anchors
            G μ w isAnchor hpHat_a h4 0
      _ = 1 := by
          rw [protocolVertexSum_def, hdisp_set]
          have hf1 : Finset.filter (fun t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 => t.1 = 4)
              {(0, 1, 2, 3, 4)} = ∅ := by decide
          have hf2 : Finset.filter (fun t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 => t.2.1 = 4)
              {(0, 1, 2, 3, 4)} = ∅ := by decide
          have hf3 : Finset.filter (fun t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 => t.2.2.1 = 4)
              {(0, 1, 2, 3, 4)} = ∅ := by decide
          have hf4 : Finset.filter
              (fun t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 => t.2.2.2.1 = 4)
              {(0, 1, 2, 3, 4)} = ∅ := by decide
          have hf5 : Finset.filter
              (fun t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 => t.2.2.2.2 = 4)
              {(0, 1, 2, 3, 4)} = {(0, 1, 2, 3, 4)} := by decide
          simp [hf1, hf2, hf3, hf4, hf5, mBarTerm_def, μ, pHat, p, k5BasePoints_def]
  refine ⟨hanc_0, hdisp_c, hpHat_a, heq28, ?_⟩
  rw [show (⟨4, by decide⟩ : { v : Fin 5 // ¬ isAnchor v }) = ⟨4, h4⟩ from rfl, htrue, heq28]
  norm_num

end VertexIncidenceProtocol

/-! ### Spectral Lower Bound, Lyapunov Derivative, and Gronwall Exponential Convergence -/

section LyapunovGronwall

/-- Smallest eigenvalue $\lambda_{\min}(M)$ of a symmetric positive definite matrix on a finite
nonempty index type. -/
noncomputable def minEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) (hM : M.PosDef) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hM.isHermitian.eigenvalues

/-- Definitional unfolding of `minEigenvalue`. -/
theorem minEigenvalue_def {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) (hM : M.PosDef) :
    minEigenvalue M hM = Finset.univ.inf' Finset.univ_nonempty hM.isHermitian.eigenvalues :=
  rfl

/-- Every eigenvalue of `M` is at least `minEigenvalue M hM`. -/
theorem minEigenvalue_le_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (i : ι) :
    minEigenvalue M hM ≤ hM.isHermitian.eigenvalues i :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- The smallest eigenvalue of a positive definite matrix is strictly positive. -/
theorem minEigenvalue_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) : 0 < minEigenvalue M hM := by
  rw [minEigenvalue_def, Finset.lt_inf'_iff]
  intro i _
  exact hM.eigenvalues_pos i

/-- Spectral lower bound: $\lambda_{\min}(M) \, (y \cdot y) \le y \cdot (M y)$ for any real
symmetric positive definite matrix $M$. -/
theorem minEigenvalue_mul_dotProduct_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (y : ι → ℝ) :
    minEigenvalue M hM * (y ⬝ᵥ y) ≤ y ⬝ᵥ M *ᵥ y := by
  let hH := hM.isHermitian
  let b := hH.eigenvectorBasis
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 y
  have hx_norm : y ⬝ᵥ y = ∑ i, (b.repr x i) ^ 2 := by
    calc
      y ⬝ᵥ y = ∑ i, y i ^ 2 := by simp [dotProduct, sq]
      _ = ‖x‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq x).symm
      _ = ‖b.repr x‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
      _ = ∑ i, (b.repr x i) ^ 2 := EuclideanSpace.real_norm_sq_eq (b.repr x)
  have hrepr : ∀ i, b.repr (WithLp.toLp 2 (M *ᵥ y)) i = hH.eigenvalues i * b.repr x i := fun i => by
    rw [b.repr_apply_apply, b.repr_apply_apply]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, x]
    rw [dotProduct_comm, ← hH.isSymm.dotProduct_mulVec_comm, hH.mulVec_eigenvectorBasis,
      dotProduct_smul, smul_eq_mul]
  have hquad : y ⬝ᵥ M *ᵥ y = ∑ i, hH.eigenvalues i * (b.repr x i) ^ 2 := by
    calc
      y ⬝ᵥ M *ᵥ y = ⟪x, WithLp.toLp 2 (M *ᵥ y)⟫_ℝ := by
        rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
      _ = ⟪b.repr x, b.repr (WithLp.toLp 2 (M *ᵥ y))⟫_ℝ := (b.repr.inner_map_map _ _).symm
      _ = ∑ i, hH.eigenvalues i * (b.repr x i) ^ 2 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        simp only [dotProduct, hrepr]
        exact Finset.sum_congr rfl fun i _ => by ring
  rw [hx_norm, hquad, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (minEigenvalue_le_eigenvalues hM i) (sq_nonneg _)

/-- Lyapunov derivative identity (eq. `(31)`, lines 1006–1010 of `bare_jrnl.tex`): for any
trajectory solving $\dot{x} = -M x - b$ with $M x^* + b = 0$, the quadratic Lyapunov function
$V(t) = \frac{1}{2} \|x(t) - x^*\|^2$ satisfies $\dot{V}(t) = -(x(t) - x^*)^T M (x(t) - x^*)$. -/
theorem hasDerivAt_lyapunov_of_ode {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    {b x_star : ι → ℝ} (hstar : M *ᵥ x_star + b = 0) {x : ℝ → ι → ℝ}
    (hx : ∀ t, HasDerivAt x (-M *ᵥ x t - b) t) (t : ℝ) :
    HasDerivAt (fun s => (1 / 2 : ℝ) * ((x s - x_star) ⬝ᵥ (x s - x_star)))
      (-((x t - x_star) ⬝ᵥ M *ᵥ (x t - x_star))) t := by
  have hb : b = -(M *ᵥ x_star) := eq_neg_of_add_eq_zero_right hstar
  have hode : -M *ᵥ x t - b = -(M *ᵥ (x t - x_star)) := by
    rw [Matrix.neg_mulVec, hb, Matrix.mulVec_sub]
    abel
  have hcoord : ∀ i : ι,
      HasDerivAt (fun s => (x s i - x_star i) * (x s i - x_star i))
        (2 * (x t i - x_star i) * (-M *ᵥ (x t - x_star)) i) t := fun i => by
    have hxi :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).hasFDerivAt.comp_hasDerivAt
        t (hx t)
    have hi := hxi.sub_const (x_star i)
    refine (hi.mul hi).congr_deriv ?_
    simp only [Function.comp_apply, ContinuousLinearMap.proj_apply]
    rw [hode]
    simp only [Matrix.neg_mulVec]
    ring
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset ι)) fun i _ => hcoord i
  refine (hsum.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  simp only [dotProduct, Matrix.neg_mulVec, Pi.neg_apply, Pi.sub_apply, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Lyapunov + Spectral + Gronwall exponential convergence theorem: for any finite nonempty index
type `ι`, symmetric positive definite matrix `M`, equilibrium `M *ᵥ x_star + b = 0`, and
trajectory `x` satisfying `HasDerivAt x (-M *ᵥ x t - b) t`, `V(t)` and `‖x(t) - x^*‖_2` decay
exponentially at rate `λ = minEigenvalue M hM > 0`, and `x(t) → x^*` as `t → ∞`. -/
theorem lyapunov_exp_decay_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) {b x_star : ι → ℝ} (hstar : M *ᵥ x_star + b = 0)
    {x : ℝ → ι → ℝ} (hx : ∀ t, HasDerivAt x (-M *ᵥ x t - b) t) :
    let V : ℝ → ℝ := fun t => (1 / 2 : ℝ) * ((x t - x_star) ⬝ᵥ (x t - x_star))
    let lam : ℝ := minEigenvalue M hM
    0 < lam ∧
      (∀ t : ℝ, HasDerivAt V (-((x t - x_star) ⬝ᵥ M *ᵥ (x t - x_star))) t) ∧
      (∀ t : ℝ, 0 ≤ t → V t ≤ Real.exp (-2 * lam * t) * V 0) ∧
      (∀ t : ℝ, 0 ≤ t →
        ‖WithLp.toLp 2 (x t - x_star)‖ ≤
          Real.exp (-lam * t) * ‖WithLp.toLp 2 (x 0 - x_star)‖) ∧
      Filter.Tendsto x Filter.atTop (nhds x_star) := by
  intro V lam
  have hlam : 0 < lam := minEigenvalue_pos hM
  have hV : ∀ t : ℝ, HasDerivAt V (-((x t - x_star) ⬝ᵥ M *ᵥ (x t - x_star))) t :=
    fun t => hasDerivAt_lyapunov_of_ode hstar hx t
  have hV_cont : Continuous V := continuous_iff_continuousAt.mpr fun t => (hV t).continuousAt
  have hgronwall : ∀ t : ℝ, 0 ≤ t → V t ≤ Real.exp (-2 * lam * t) * V 0 := by
    intro t ht
    have hbound : ∀ s ∈ Set.Ico 0 t,
        -((x s - x_star) ⬝ᵥ M *ᵥ (x s - x_star)) ≤ (-2 * lam) * V s + 0 := fun s _ => by
      have hspec := minEigenvalue_mul_dotProduct_le hM (x s - x_star)
      change lam * ((x s - x_star) ⬝ᵥ (x s - x_star)) ≤
        (x s - x_star) ⬝ᵥ M *ᵥ (x s - x_star) at hspec
      dsimp [V]
      linarith
    have hle := le_gronwallBound_of_liminf_deriv_right_le (a := 0) (b := t)
      (f := V) (f' := fun s => -((x s - x_star) ⬝ᵥ M *ᵥ (x s - x_star)))
      (δ := V 0) (K := -2 * lam) (ε := 0)
      hV_cont.continuousOn (fun s _ _r hr => (hV s).hasDerivWithinAt.liminf_right_slope_le hr)
      le_rfl hbound t ⟨ht, le_rfl⟩
    rwa [sub_zero, gronwallBound_ε0, mul_comm (V 0)] at hle
  have hnorm : ∀ t : ℝ, 0 ≤ t →
      ‖WithLp.toLp 2 (x t - x_star)‖ ≤
        Real.exp (-lam * t) * ‖WithLp.toLp 2 (x 0 - x_star)‖ := by
    intro t ht
    have hsq_eq : ∀ u : ℝ, ‖WithLp.toLp 2 (x u - x_star)‖ ^ 2 = 2 * V u := fun u => by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [V, dotProduct, sq]
      ring
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [hsq_eq t, mul_pow, hsq_eq 0, sq, ← Real.exp_add]
    have h2 : (-lam * t + -lam * t) = -2 * lam * t := by ring
    rw [h2]
    nlinarith [hgronwall t ht]
  have htend : Filter.Tendsto x Filter.atTop (nhds x_star) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim_exp : Filter.Tendsto (fun t : ℝ => Real.exp (-lam * t)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam))
    have hlim_rhs : Filter.Tendsto
        (fun t : ℝ => Real.exp (-lam * t) * ‖WithLp.toLp 2 (x 0 - x_star)‖)
        Filter.atTop (nhds 0) := by
      simpa using hlim_exp.mul_const ‖WithLp.toLp 2 (x 0 - x_star)‖
    refine squeeze_zero' (Filter.Eventually.of_forall fun t => norm_nonneg _)
      (Filter.eventually_atTop.mpr ⟨0, fun t ht => ?_⟩) hlim_rhs
    have hpi : ‖x t - x_star‖ ≤ ‖WithLp.toLp 2 (x t - x_star)‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      exact PiLp.norm_apply_le (WithLp.toLp 2 (x t - x_star)) i
    exact hpi.trans (hnorm t ht)
  exact ⟨hlam, hV, hgronwall, hnorm, htend⟩

end LyapunovGronwall

/-! ### Theorem 8 (`\label{ts3}`): $K_5$ Counterexample and Sharp Repairs -/

section TheoremEight

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (w : V × V × V → ℝ × ℝ) (μ : V × V × V × V × V → Fin 4 → ℝ)

/-- Global exponential convergence of the distributed protocol `\eqref{dis}`: there exists a uniform
rate $\lambda > 0$ such that every solution $x$ starting at $x(0) = x_0$ decays exponentially to
$p_f$ in $L^2$ norm and converges to $p_f$ as $t \to \infty$. -/
def IsGloballyExpConvergent (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ lam : ℝ, 0 < lam ∧
    ∀ (x₀ : FreeIdx V isAnchor → ℝ) (x : ℝ → FreeIdx V isAnchor → ℝ),
      IsProtocolSol G w μ isAnchor p x → x 0 = x₀ →
        (∀ t : ℝ, 0 ≤ t →
          ‖WithLp.toLp 2 (x t - freeVec isAnchor p)‖ ≤
            Real.exp (-lam * t) * ‖WithLp.toLp 2 (x₀ - freeVec isAnchor p)‖) ∧
        Filter.Tendsto x Filter.atTop (nhds (freeVec isAnchor p))

/-- Characterization of `IsGloballyExpConvergent`. -/
@[simp, grind =]
theorem isGloballyExpConvergent_iff (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    IsGloballyExpConvergent G w μ isAnchor p ↔
      ∃ lam : ℝ, 0 < lam ∧
        ∀ (x₀ : FreeIdx V isAnchor → ℝ) (x : ℝ → FreeIdx V isAnchor → ℝ),
          IsProtocolSol G w μ isAnchor p x → x 0 = x₀ →
            (∀ t : ℝ, 0 ≤ t →
              ‖WithLp.toLp 2 (x t - freeVec isAnchor p)‖ ≤
                Real.exp (-lam * t) * ‖WithLp.toLp 2 (x₀ - freeVec isAnchor p)‖) ∧
            Filter.Tendsto x Filter.atTop (nhds (freeVec isAnchor p)) :=
  Iff.rfl

/-- Global localization by the distributed protocol `\eqref{dis}`: for every initial estimate `x₀`
and every solution `x` with `x 0 = x₀`, `x t → p_f` as `t → ∞`. -/
def IsGloballyLocalizableByProtocol (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ (x₀ : FreeIdx V isAnchor → ℝ) (x : ℝ → FreeIdx V isAnchor → ℝ),
    IsProtocolSol G w μ isAnchor p x → x 0 = x₀ →
      Filter.Tendsto x Filter.atTop (nhds (freeVec isAnchor p))

/-- Characterization of `IsGloballyLocalizableByProtocol`. -/
@[simp, grind =]
theorem isGloballyLocalizableByProtocol_iff (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    IsGloballyLocalizableByProtocol G w μ isAnchor p ↔
      ∀ (x₀ : FreeIdx V isAnchor → ℝ) (x : ℝ → FreeIdx V isAnchor → ℝ),
        IsProtocolSol G w μ isAnchor p x → x 0 = x₀ →
          Filter.Tendsto x Filter.atTop (nhds (freeVec isAnchor p)) :=
  Iff.rfl

/-- Any network with `anchorAngleDispFun = 0` and positive definite `D_{ff}` (including both
non-coplanar and coplanar localizable networks) enjoys global exponential convergence under
`\eqref{dis}`. -/
theorem globallyExpConvergent_of_posDef_infoFF (isAnchor : V → Prop) [DecidablePred isAnchor]
    {p : V → EuclideanSpace ℝ (Fin 3)} (hp : anchorAngleDispFun G w μ isAnchor p = 0)
    (hpos : (infoFF G w μ isAnchor p).PosDef) :
    IsGloballyExpConvergent G w μ isAnchor p := by
  by_cases hne : Nonempty (FreeIdx V isAnchor)
  · refine ⟨minEigenvalue (infoFF G w μ isAnchor p) hpos, minEigenvalue_pos hpos, ?_⟩
    intro x₀ x hx hx0
    have hstar := infoFF_mulVec_add_infoFA_mulVec_eq_zero G w μ isAnchor hp
    obtain ⟨_, _, _, hnorm, htend⟩ := lyapunov_exp_decay_of_posDef hpos hstar hx
    exact ⟨fun t ht => by simpa [hx0] using hnorm t ht, htend⟩
  · refine ⟨1, one_pos, fun x₀ x _ _ => ?_⟩
    have hemp : IsEmpty (FreeIdx V isAnchor) := not_nonempty_iff.mp hne
    have hsub : ∀ t : ℝ, x t = freeVec isAnchor p := fun t => funext (IsEmpty.elim hemp)
    have hx_eq : x = fun _ => freeVec isAnchor p := funext hsub
    refine ⟨fun t _ => ?_, ?_⟩
    · have hx0_sub : x₀ - freeVec isAnchor p = 0 := funext (IsEmpty.elim hemp)
      rw [hsub t, sub_self, hx0_sub]
      change ‖(0 : EuclideanSpace ℝ (FreeIdx V isAnchor))‖ ≤
        Real.exp (-1 * t) * ‖(0 : EuclideanSpace ℝ (FreeIdx V isAnchor))‖
      rw [norm_zero, mul_zero]
    · rw [hx_eq]
      exact tendsto_const_nhds

/-- If `angleDispFun G w μ p = 0`, then restricting to anchor triangles gives
`anchorAngleDispFun G w μ isAnchor p = 0`. -/
theorem anchorAngleDispFun_eq_zero_of_angleDispFun_eq_zero (isAnchor : V → Prop)
    [DecidablePred isAnchor] {p : V → EuclideanSpace ℝ (Fin 3)}
    (hp : angleDispFun G w μ p = 0) :
    anchorAngleDispFun G w μ isAnchor p = 0 := by
  rw [angleDispFun_eq_zero_iff, angleFun_def, dispFun_def, angleFunOn_eq_zero_iff] at hp
  rw [anchorAngleDispFun_def, angleDispFunOn_eq_zero_iff, angleFunOn_eq_zero_iff]
  exact ⟨fun t ht => hp.1 t (anchorAngleTripleFinset_subset G isAnchor ht), hp.2⟩

/-- Counterexample to the unamended Theorem 8 (`\label{ts3}`, lines 997–1000 of `bare_jrnl.tex`):
on $K_5$ with `k5BasePoints` and 3 non-collinear anchors `{0,1,2}` (`isAnchor v := v.val < 3`),
Assumption 2 (`IsThreeDimLocNetworkAssump`), 3 non-collinear anchors,
`IsInfinitesimallyAngleDispRigid`, and `anchorAngleDispFun = 0` all hold, yet there exists a
nonzero `v ∈ ker D_{ff}` yielding a nonzero constant solution to `\eqref{dis}` that fails to
converge to `p_f`, so the network is neither localizable nor globally convergent. -/
theorem theorem8_counterexample_k5 :
    let G : SimpleGraph (Fin 5) := ⊤
    let isAnchor : Fin 5 → Prop := fun v => v.val < 3
    let p := k5BasePoints
    let w := k5AngleWeights
    let μ := k5DispWeights
    IsThreeDimLocNetworkAssump G isAnchor p ∧
      (Finset.univ.filter isAnchor).card = 3 ∧
      ¬ Collinear ℝ (p '' { v | isAnchor v }) ∧
      IsInfinitesimallyAngleDispRigid G w μ p ∧
      anchorAngleDispFun G w μ isAnchor p = 0 ∧
      (∃ v : FreeIdx (Fin 5) isAnchor → ℝ, v ≠ 0 ∧
        infoFF G w μ isAnchor p *ᵥ v = 0 ∧
        IsProtocolSol G w μ isAnchor p (fun _ => freeVec isAnchor p + v)) ∧
      ¬ IsLocalizable G μ isAnchor p ∧
      ¬ IsGloballyExpConvergent G w μ isAnchor p ∧
      ¬ IsGloballyLocalizableByProtocol G w μ isAnchor p := by
  intro G isAnchor p w μ
  have hassump : IsThreeDimLocNetworkAssump G isAnchor p := by
    refine ⟨?_, by decide, by decide⟩
    intro u v huv
    fin_cases u <;> fin_cases v
    all_goals try rfl
    all_goals
      exfalso
      have hx := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x.ofLp 0) huv
      have hy := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x.ofLp 1) huv
      have hz := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x.ofLp 2) huv
      simp [p, k5BasePoints_def] at hx hy hz
  have hcard : (Finset.univ.filter isAnchor).card = 3 := by decide
  have himg : p '' { v | isAnchor v } = {p 0, p 1, p 2} := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩
      fin_cases v <;> simp [isAnchor] at hv ⊢
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨2, by decide, rfl⟩
  have hnc : ¬ Collinear ℝ (p '' { v | isAnchor v }) := by
    rw [himg]
    exact k5BasePoints_noncollinear
  have hrig : IsInfinitesimallyAngleDispRigid G w μ p :=
    k5BasePoints_isInfinitesimallyAngleDispRigid
  have hp0 : angleDispFun G w μ p = 0 := k5BasePoints_angleDispFun_eq_zero
  have hanc0 : anchorAngleDispFun G w μ isAnchor p = 0 :=
    anchorAngleDispFun_eq_zero_of_angleDispFun_eq_zero G w μ isAnchor hp0
  have hdisp0 : dispFun G μ p = 0 := ((angleDispFun_eq_zero_iff G w μ p).mp hp0).2
  let δp : Fin 5 → EuclideanSpace ℝ (Fin 3) := fun v => WithLp.toLp 2 ![0, 0, (p v).ofLp 2]
  have hδp_a : ∀ v, isAnchor v → δp v = 0 := fun v hv => by
    fin_cases v <;> simp [isAnchor] at hv
    all_goals ext a; fin_cases a <;> simp [δp, p, k5BasePoints_def]
  have hδp_disp : dispFun G μ δp = 0 := by
    rw [dispFun_def, dispFunOn_eq_zero_iff]
    intro t ht
    have hpt : dispVecEval (μ t) p t = 0 :=
      (dispFunOn_eq_zero_iff (dispTupleFinset G) μ p).mp hdisp0 t ht
    ext a
    fin_cases a
    · simp [dispVecEval_def, δp]
    · simp [dispVecEval_def, δp]
    · simpa [dispVecEval_def, δp] using
        congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z.ofLp 2) hpt
  let q : Fin 5 → EuclideanSpace ℝ (Fin 3) := p + δp
  have hq_sol : IsProblem1Sol G μ isAnchor p q := by
    rw [isProblem1Sol_iff]
    refine ⟨?_, fun v hv => by simp [q, hδp_a v hv]⟩
    ext ⟨t, a⟩
    have h1 := congrArg (· (t, a)) hdisp0
    have h2 := congrArg (· (t, a)) hδp_disp
    simp only [q, dispFun_def, dispFunOn_apply, dispVecEval_def, PiLp.zero_apply, Pi.add_apply,
      PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h1 h2 ⊢
    linarith
  have hq_ne : q ≠ p := fun hqp => by
    have h3 := congrArg (fun f => (f 3).ofLp 2) hqp
    dsimp [q, δp, p] at h3
    simp [k5BasePoints_def] at h3
  have hnot_loc : ¬ IsLocalizable G μ isAnchor p := fun hloc => by
    rw [isLocalizable_iff_eq_of_sol G μ hdisp0] at hloc
    exact hq_ne (hloc q hq_sol)
  let v : FreeIdx (Fin 5) isAnchor → ℝ := freeVec isAnchor δp
  have hv_ne : v ≠ 0 := fun hv0 => by
    have h3 := congrFun hv0 (⟨3, by decide⟩, 2)
    dsimp [v, δp, p] at h3
    simp [k5BasePoints_def] at h3
  have hv_ker : infoFF G w μ isAnchor p *ᵥ v = 0 := by
    have hsub := (isProblem1Sol_iff_infoFF_mulVec_eq_zero G w μ isAnchor hdisp0).mp hq_sol
    have hfv : freeVec isAnchor q - freeVec isAnchor p = v := by
      ext ⟨w, b⟩
      simp [q, v]
    rw [hfv] at hsub
    exact hsub.2
  let x : ℝ → FreeIdx (Fin 5) isAnchor → ℝ := fun _ => freeVec isAnchor p + v
  have hx_sol : IsProtocolSol G w μ isAnchor p x := fun t => by
    refine (hasDerivAt_const t (freeVec isAnchor p + v)).congr_deriv ?_
    have hstar := infoFF_mulVec_add_infoFA_mulVec_eq_zero G w μ isAnchor hanc0
    rw [Matrix.neg_mulVec, Matrix.mulVec_add, hv_ker, add_zero, eq_neg_of_add_eq_zero_left hstar]
    abel
  have hnot_tend : ¬ Filter.Tendsto x Filter.atTop (nhds (freeVec isAnchor p)) := fun htend =>
    hv_ne (add_eq_left.mp (tendsto_nhds_unique
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => freeVec isAnchor p + v) Filter.atTop
        (nhds (freeVec isAnchor p + v))) htend))
  have hnot_proto : ¬ IsGloballyLocalizableByProtocol G w μ isAnchor p := fun hp =>
    hnot_tend (hp (freeVec isAnchor p + v) x hx_sol rfl)
  have hnot_exp : ¬ IsGloballyExpConvergent G w μ isAnchor p := by
    rintro ⟨lam, _, h⟩
    exact hnot_tend (h (freeVec isAnchor p + v) x hx_sol rfl).2
  exact ⟨hassump, hcard, hnc, hrig, hanc0, ⟨v, hv_ne, hv_ker, hx_sol⟩,
    hnot_loc, hnot_exp, hnot_proto⟩

/-- Self-contained proof that any trivial infinitesimal motion vanishing on three non-collinear
anchor nodes is identically zero. -/
theorem eq_zero_of_mem_trivialMotionSubspace_of_not_collinear_anchors
    {V : Type*} (isAnchor : V → Prop) {p : V → EuclideanSpace ℝ (Fin 3)}
    {a0 a1 a2 : V} (ha0 : isAnchor a0) (ha1 : isAnchor a1) (ha2 : isAnchor a2)
    (hnc : ¬ Collinear ℝ ({p a0, p a1, p a2} : Set (EuclideanSpace ℝ (Fin 3))))
    {δp : V → EuclideanSpace ℝ (Fin 3)} (hδp : δp ∈ trivialMotionSubspace p)
    (hanch : ∀ v, isAnchor v → δp v = 0) : δp = 0 := by
  obtain ⟨s, A, t, hA, hform⟩ := (mem_trivialMotionSubspace_iff p δp).mp hδp
  have hdiff : ∀ v, isAnchor v → s • (p v - p a0) + A.toEuclideanLin (p v - p a0) = 0 :=
    fun v hv => by
      have h1 := hform v
      have h2 := hform a0
      rw [hanch v hv] at h1
      rw [hanch a0 ha0] at h2
      have hsub : (s • p v + A.toEuclideanLin (p v) + t) -
          (s • p a0 + A.toEuclideanLin (p a0) + t) = 0 := by rw [← h1, ← h2, sub_self]
      rw [smul_sub, map_sub, ← hsub]
      abel
  have hs0 : s = 0 := by
    have h0 := congrArg (fun x => ⟪x, p a1 - p a0⟫_ℝ) (hdiff a1 ha1)
    have hsk := inner_skewAdjoint_left_add_right hA (p a1 - p a0) (p a1 - p a0)
    have hsk' : ⟪p a1 - p a0, A.toEuclideanLin (p a1 - p a0)⟫_ℝ =
        ⟪A.toEuclideanLin (p a1 - p a0), p a1 - p a0⟫_ℝ := real_inner_comm _ _
    have hsk0 : ⟪A.toEuclideanLin (p a1 - p a0), p a1 - p a0⟫_ℝ = 0 := by linarith
    rw [inner_zero_left, inner_add_left, real_inner_smul_left, hsk0, add_zero,
      real_inner_self_eq_norm_sq] at h0
    exact (mul_eq_zero.mp h0).resolve_right
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (ne₁₂_of_not_collinear hnc).symm)))
  have hd1 : A.toEuclideanLin (p a1 - p a0) = 0 := by simpa [hs0] using hdiff a1 ha1
  have hd2 : A.toEuclideanLin (p a2 - p a0) = 0 := by simpa [hs0] using hdiff a2 ha2
  have hlin : LinearIndependent ℝ ![p a1 - p a0, p a2 - p a0] := by
    have haff := (affineIndependent_iff_linearIndependent_vsub ℝ ![p a0, p a1, p a2] 0).mp
      (affineIndependent_iff_not_collinear_set.mpr hnc)
    convert haff.comp (fun m : Fin 2 => (⟨m.succ, Fin.succ_ne_zero m⟩ : {x : Fin 3 // x ≠ 0}))
      (fun _ _ h => Fin.succ_inj.mp (congrArg Subtype.val h)) using 1
    ext m
    fin_cases m <;> rfl
  have hA0 : A = 0 := skewAdjoint_eq_zero_of_apply_two_noncollinear hA hlin hd1 hd2
  have ht0 : t = 0 := by
    have hv := hform a0
    rw [hanch a0 ha0, hs0, zero_smul, hA0, map_zero, LinearMap.zero_apply, zero_add, zero_add] at hv
    exact hv.symm
  ext v a
  simp [hform v, hs0, hA0, ht0]

private theorem theorem8_repair_of_trivialMotion_vanish (isAnchor : V → Prop)
    [DecidablePred isAnchor] {p : V → EuclideanSpace ℝ (Fin 3)}
    (hrig : IsInfinitesimallyAnchorAngleDispRigid G w μ isAnchor p)
    (hvanish : ∀ δp ∈ trivialMotionSubspace p, (∀ v, isAnchor v → δp v = 0) → δp = 0) :
    IsLocalizable G μ isAnchor p ∧
      (infoFF G w μ isAnchor p).PosDef ∧
      IsGloballyExpConvergent G w μ isAnchor p := by
  have hanc0 := anchorAngleDispFun_eq_zero_of_isInfinitesimallyAnchorAngleDispRigid G hrig
  have hdisp0 : dispFun G μ p = 0 :=
    ((angleDispFunOn_eq_zero_iff (anchorAngleTripleFinset G isAnchor) (dispTupleFinset G) w μ p).mp
      hanc0).2
  have hloc : IsLocalizable G μ isAnchor p := by
    rw [isLocalizable_iff_forall_anchor_ne_zero_rigidityMap G w μ isAnchor hdisp0]
    intro δp hker hne
    by_contra hanch
    push Not at hanch
    rw [hrig.1] at hker
    exact hne (hvanish δp hker hanch)
  have hunit := (isLocalizable_iff_isUnit_infoFF G w μ isAnchor hdisp0).mp hloc
  have hpos := infoFF_posDef_of_isUnit G w μ isAnchor p hunit
  exact ⟨hloc, hpos, globallyExpConvergent_of_posDef_infoFF G w μ isAnchor hanc0 hpos⟩

/-- Sharp non-coplanar repair of Theorem 8 (`\label{ts3}`): if the anchor nodes are non-coplanar
and the network is infinitesimally anchor-angle-displacement rigid, then the network is
localizable, $D_{ff}$ is symmetric positive definite, and `\eqref{dis}` converges globally and
exponentially fast. -/
theorem theorem8_noncoplanar_repair (isAnchor : V → Prop) [DecidablePred isAnchor]
    {p : V → EuclideanSpace ℝ (Fin 3)} (hnc : ¬ IsCoplanarSet (p '' { v | isAnchor v }))
    (hrig : IsInfinitesimallyAnchorAngleDispRigid G w μ isAnchor p) :
    IsLocalizable G μ isAnchor p ∧
      (infoFF G w μ isAnchor p).PosDef ∧
      IsGloballyExpConvergent G w μ isAnchor p := by
  have hanc0 := anchorAngleDispFun_eq_zero_of_isInfinitesimallyAnchorAngleDispRigid G hrig
  obtain ⟨hloc, _, hpos⟩ := isLocalizable_of_noncoplanar_four_anchors G w μ isAnchor hnc hrig
  exact ⟨hloc, hpos, globallyExpConvergent_of_posDef_infoFF G w μ isAnchor hanc0 hpos⟩

/-- Sharp anchor-rigidity repair of Theorem 8 (`\label{ts3}`): if there are three non-collinear
anchor nodes and the network is infinitesimally anchor-angle-displacement rigid (covering both
coplanar and non-coplanar networks), then it is localizable, $D_{ff}$ is positive definite, and
`\eqref{dis}` converges globally and exponentially fast. -/
theorem theorem8_anchor_rigidity_repair (isAnchor : V → Prop) [DecidablePred isAnchor]
    {p : V → EuclideanSpace ℝ (Fin 3)}
    {a0 a1 a2 : V} (ha0 : isAnchor a0) (ha1 : isAnchor a1) (ha2 : isAnchor a2)
    (hnc : ¬ Collinear ℝ ({p a0, p a1, p a2} : Set (EuclideanSpace ℝ (Fin 3))))
    (hrig : IsInfinitesimallyAnchorAngleDispRigid G w μ isAnchor p) :
    IsLocalizable G μ isAnchor p ∧
      (infoFF G w μ isAnchor p).PosDef ∧
      IsGloballyExpConvergent G w μ isAnchor p :=
  theorem8_repair_of_trivialMotion_vanish G w μ isAnchor hrig fun _ =>
    eq_zero_of_mem_trivialMotionSubspace_of_not_collinear_anchors isAnchor ha0 ha1 ha2 hnc

/-- Intended-domain non-vacuity witness for `theorem8_noncoplanar_repair`: a 6-node 3-D complete
network with 5 non-coplanar anchors (`0..4`, placed at `k5BasePoints`) and 1 free node (`5` at
`(2, 3, 5)`) jointly satisfies `IsThreeDimLocNetworkAssump`, `¬ IsCoplanarSet`, and
`IsInfinitesimallyAnchorAngleDispRigid`, hence `IsLocalizable`, `PosDef D_ff`, and
`IsGloballyExpConvergent`. -/
theorem k6Noncoplanar_theorem8_witness :
    let G : SimpleGraph (Fin 6) := ⊤
    let isAnchor : Fin 6 → Prop := fun v => v.val < 5
    let p : Fin 6 → EuclideanSpace ℝ (Fin 3) :=
      fun v => if hv : v.val < 5 then k5BasePoints ⟨v.val, hv⟩ else WithLp.toLp 2 ![2, 3, 5]
    let w : Fin 6 × Fin 6 × Fin 6 → ℝ × ℝ := fun t =>
      if h : t.1.val < 5 ∧ t.2.1.val < 5 ∧ t.2.2.val < 5 then
        k5AngleWeights (⟨t.1.val, h.1⟩, ⟨t.2.1.val, h.2.1⟩, ⟨t.2.2.val, h.2.2⟩)
      else canonicalAnglePairWeights p t.1 t.2.1 t.2.2
    let μ : Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 → Fin 4 → ℝ := fun t =>
      if h : t.1.val < 5 ∧ t.2.1.val < 5 ∧ t.2.2.1.val < 5 ∧ t.2.2.2.1.val < 5 ∧
          t.2.2.2.2.val < 5 then
        k5DispWeights (⟨t.1.val, h.1⟩, ⟨t.2.1.val, h.2.1⟩, ⟨t.2.2.1.val, h.2.2.1⟩,
          ⟨t.2.2.2.1.val, h.2.2.2.1⟩, ⟨t.2.2.2.2.val, h.2.2.2.2⟩)
      else canonicalDispWeights p t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2
    IsThreeDimLocNetworkAssump G isAnchor p ∧
      ¬ IsCoplanarSet (p '' { v | isAnchor v }) ∧
      IsInfinitesimallyAnchorAngleDispRigid G w μ isAnchor p ∧
      IsLocalizable G μ isAnchor p ∧
      (infoFF G w μ isAnchor p).PosDef ∧
      IsGloballyExpConvergent G w μ isAnchor p := by
  intro G isAnchor p w μ
  have hp_cast : ∀ v : Fin 5, p v.castSucc = k5BasePoints v := fun v => by
    simp [p, v.isLt]
  have hp_lt : ∀ (v : Fin 6) (hv : v.val < 5), p v = k5BasePoints ⟨v.val, hv⟩ := fun v hv =>
    dite_eq_left hv
  have hp0 : p 0 = WithLp.toLp 2 ![0, 0, 0] := hp_cast 0
  have hp1 : p 1 = WithLp.toLp 2 ![1, 0, 0] := hp_cast 1
  have hp2 : p 2 = WithLp.toLp 2 ![0, 1, 0] := hp_cast 2
  have hp3 : p 3 = WithLp.toLp 2 ![0, 0, 1] := hp_cast 3
  have hp4 : p 4 = WithLp.toLp 2 ![1, 1, 1] := hp_cast 4
  have hp5 : p 5 = WithLp.toLp 2 ![2, 3, 5] := by simp [p]
  have hassump : IsThreeDimLocNetworkAssump G isAnchor p := by
    refine ⟨?_, by decide, by decide⟩
    intro u v huv
    fin_cases u <;> fin_cases v
    all_goals try rfl
    all_goals
      exfalso
      have hx := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x.ofLp 0) huv
      have hy := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x.ofLp 1) huv
      have hz := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x.ofLp 2) huv
      simp [hp0, hp1, hp2, hp3, hp4, hp5] at hx hy hz
  have hnc : ¬ IsCoplanarSet (p '' { v | isAnchor v }) := by
    rintro ⟨b, hb0, c, hsub⟩
    have hmem : ∀ k : Fin 5, p k.castSucc ∈ affinePlane b c := fun k =>
      hsub ⟨k.castSucc, k.isLt, rfl⟩
    have hc : c = 0 := by
      simpa [mem_affinePlane, hp0, PiLp.inner_apply, Fin.sum_univ_three] using (hmem 0).symm
    have hb0_coord : b.ofLp 0 = 0 := by
      simpa [mem_affinePlane, hp1, hc, PiLp.inner_apply, Fin.sum_univ_three] using hmem 1
    have hb1_coord : b.ofLp 1 = 0 := by
      simpa [mem_affinePlane, hp2, hc, PiLp.inner_apply, Fin.sum_univ_three] using hmem 2
    have hb2_coord : b.ofLp 2 = 0 := by
      simpa [mem_affinePlane, hp3, hc, PiLp.inner_apply, Fin.sum_univ_three] using hmem 3
    exact hb0 (by ext a; fin_cases a <;> assumption)
  have hp_k5 := k5BasePoints_angleDispFun_eq_zero
  rw [angleDispFun_eq_zero_iff, angleFun_def, dispFun_def, angleFunOn_eq_zero_iff,
    dispFunOn_eq_zero_iff] at hp_k5
  have hanc_eq : anchorAngleDispFun G w μ isAnchor p = 0 := by
    rw [anchorAngleDispFun_def, angleDispFunOn_eq_zero_iff, angleFunOn_eq_zero_iff,
      dispFunOn_eq_zero_iff]
    have hne5 : ∀ {u v : Fin 6} {hu : u.val < 5} {hv : v.val < 5},
        G.Adj u v → (⟨u.val, hu⟩ : Fin 5) ≠ ⟨v.val, hv⟩ :=
      fun h => Fin.ne_of_val_ne (Fin.val_ne_of_ne (n := 6) (@SimpleGraph.Adj.ne (Fin 6) G _ _ h))
    constructor
    · rintro ⟨i, j, k⟩ ht
      rw [mem_anchorAngleTripleFinset, mem_angleTripleFinset] at ht
      have hw' : w (i, j, k) = k5AngleWeights (⟨i.val, ht.2.1⟩, ⟨j.val, ht.2.2.1⟩,
          ⟨k.val, ht.2.2.2⟩) :=
        dite_eq_left ⟨ht.2.1, ht.2.2.1, ht.2.2.2⟩
      have hm5 : (⟨i.val, ht.2.1⟩, ⟨j.val, ht.2.2.1⟩, ⟨k.val, ht.2.2.2⟩) ∈
          angleTripleFinset (⊤ : SimpleGraph (Fin 5)) := by
        rw [mem_angleTripleFinset]
        exact ⟨hne5 ht.1.1, hne5 ht.1.2.1, hne5 ht.1.2.2.1, ht.1.2.2.2.1, ht.1.2.2.2.2⟩
      simpa [anglePairEval_def, hw', hp_lt i ht.2.1, hp_lt j ht.2.2.1, hp_lt k ht.2.2.2] using
        hp_k5.1 _ hm5
    · rintro ⟨i, j, k, h, l⟩ ht
      by_cases hall : i.val < 5 ∧ j.val < 5 ∧ k.val < 5 ∧ h.val < 5 ∧ l.val < 5
      · rw [mem_dispTupleFinset] at ht
        have hμ' : μ (i, j, k, h, l) = k5DispWeights (⟨i.val, hall.1⟩, ⟨j.val, hall.2.1⟩,
            ⟨k.val, hall.2.2.1⟩, ⟨h.val, hall.2.2.2.1⟩, ⟨l.val, hall.2.2.2.2⟩) :=
          dite_eq_left hall
        have hm5 : (⟨i.val, hall.1⟩, ⟨j.val, hall.2.1⟩, ⟨k.val, hall.2.2.1⟩,
            ⟨h.val, hall.2.2.2.1⟩, ⟨l.val, hall.2.2.2.2⟩) ∈
            dispTupleFinset (⊤ : SimpleGraph (Fin 5)) := by
          rw [mem_dispTupleFinset]
          exact ⟨hne5 ht.1, hne5 ht.2.1, hne5 ht.2.2.1, hne5 ht.2.2.2.1,
            ht.2.2.2.2.1, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2⟩
        simpa [dispVecEval_def, hμ', hp_lt i hall.1, hp_lt j hall.2.1, hp_lt k hall.2.2.1,
          hp_lt h hall.2.2.2.1, hp_lt l hall.2.2.2.2] using hp_k5.2 _ hm5
      · have hμ' : μ (i, j, k, h, l) = canonicalDispWeights p i j k h l :=
          dite_eq_right hall
        rw [hμ']
        exact (isDispConstraint_canonicalDispWeights p i j k h l).1
  have hrig : IsInfinitesimallyAnchorAngleDispRigid G w μ isAnchor p := by
    have hnc012 : ¬ Collinear ℝ ({p 0, p 1, p 2} : Set (EuclideanSpace ℝ (Fin 3))) := by
      have hset : ({p 0, p 1, p 2} : Set (EuclideanSpace ℝ (Fin 3))) =
          {k5BasePoints 0, k5BasePoints 1, k5BasePoints 2} := by
        change {p (0 : Fin 5).castSucc, p (1 : Fin 5).castSucc, p (2 : Fin 5).castSucc} = _
        rw [hp_cast 0, hp_cast 1, hp_cast 2]
      rw [hset]
      exact k5BasePoints_noncollinear
    rw [anchorAngleDispFun_def] at hanc_eq
    rw [isInfinitesimallyAnchorAngleDispRigid_iff]
    have hle := trivialMotionSubspace_le_ker_rigidityMapOn
      (anchorAngleTripleFinset G isAnchor) (dispTupleFinset G) w μ hanc_eq
    have htriv7 := finrank_trivialMotionSubspace_eq_seven_of_not_collinear hnc012
    suffices hge : LinearMap.ker (anchorRigidityMap G w μ isAnchor p) ≤
        trivialMotionSubspace p by
      have hker := le_antisymm hge hle
      exact ⟨hker, by rw [hker, htriv7]⟩
    intro dq hdq
    let dq5 : Fin 5 → EuclideanSpace ℝ (Fin 3) := fun v => dq v.castSucc
    have hdq5_ker : dq5 ∈ LinearMap.ker (rigidityMap (⊤ : SimpleGraph (Fin 5))
        k5AngleWeights k5DispWeights k5BasePoints) := by
      rw [LinearMap.mem_ker]
      ext row
      have hadj_cast : ∀ {u v : Fin 5}, (⊤ : SimpleGraph (Fin 5)).Adj u v →
          G.Adj u.castSucc v.castSucc := fun h =>
        Function.Injective.ne (Fin.castSucc_injective 5) (@SimpleGraph.Adj.ne (Fin 5) ⊤ _ _ h)
      rcases row with ⟨⟨i, j, k⟩, ht⟩ | ⟨⟨⟨i, j, k, h, l⟩, ht⟩, b⟩
      · have hm : (i.castSucc, j.castSucc, k.castSucc) ∈ anchorAngleTripleFinset G isAnchor := by
          rw [mem_anchorAngleTripleFinset, mem_angleTripleFinset]
          rw [mem_angleTripleFinset] at ht
          exact ⟨⟨hadj_cast ht.1, hadj_cast ht.2.1, hadj_cast ht.2.2.1,
            Fin.castSucc_lt_castSucc_iff.mpr ht.2.2.2.1,
            Fin.castSucc_lt_castSucc_iff.mpr ht.2.2.2.2⟩, i.isLt, j.isLt, k.isLt⟩
        have hrow := congrArg (· (Sum.inl ⟨(i.castSucc, j.castSucc, k.castSucc), hm⟩))
          (LinearMap.mem_ker.mp hdq)
        have hw_eq : w (i.castSucc, j.castSucc, k.castSucc) = k5AngleWeights (i, j, k) :=
          dite_eq_left ⟨i.isLt, j.isLt, k.isLt⟩
        simpa [rigidityMap_def, anchorRigidityMap_def, rigidityMapOn_def, anglePairDeriv_def,
          hw_eq, hp_cast, dq5] using hrow
      · have hm : (i.castSucc, j.castSucc, k.castSucc, h.castSucc, l.castSucc) ∈
            dispTupleFinset G := by
          rw [mem_dispTupleFinset] at ht ⊢
          exact ⟨hadj_cast ht.1, hadj_cast ht.2.1, hadj_cast ht.2.2.1, hadj_cast ht.2.2.2.1,
            Fin.castSucc_lt_castSucc_iff.mpr ht.2.2.2.2.1,
            Fin.castSucc_lt_castSucc_iff.mpr ht.2.2.2.2.2.1,
            Fin.castSucc_lt_castSucc_iff.mpr ht.2.2.2.2.2.2⟩
        have hrow := congrArg
          (· (Sum.inr (⟨(i.castSucc, j.castSucc, k.castSucc, h.castSucc, l.castSucc), hm⟩, b)))
          (LinearMap.mem_ker.mp hdq)
        have hμ_eq : μ (i.castSucc, j.castSucc, k.castSucc, h.castSucc, l.castSucc) =
            k5DispWeights (i, j, k, h, l) :=
          dite_eq_left ⟨i.isLt, j.isLt, k.isLt, h.isLt, l.isLt⟩
        simpa [rigidityMap_def, anchorRigidityMap_def, rigidityMapOn_def, dispVecEval_def,
          hμ_eq, dq5] using hrow
    rw [k5BasePoints_isInfinitesimallyAngleDispRigid.1] at hdq5_ker
    obtain ⟨s, A, t, hA, h5⟩ := (mem_trivialMotionSubspace_iff k5BasePoints dq5).mp hdq5_ker
    let triv : Fin 6 → EuclideanSpace ℝ (Fin 3) := fun v =>
      s • p v + A.toEuclideanLin (p v) + t
    have htriv_mem : triv ∈ trivialMotionSubspace p :=
      (mem_trivialMotionSubspace_iff p triv).mpr ⟨s, A, t, hA, fun _ => rfl⟩
    let dq' := dq - triv
    have hdq'_ker : dq' ∈ LinearMap.ker (anchorRigidityMap G w μ isAnchor p) :=
      sub_mem hdq (hle htriv_mem)
    have h04 : ∀ v : Fin 5, dq' v.castSucc = 0 := fun v => by
      have hv := h5 v
      change dq v.castSucc - (s • p v.castSucc + A.toEuclideanLin (p v.castSucc) + t) = 0
      rw [hp_cast v, ← hv, sub_self]
    have hm5 : (5, 0, 1, 2, 3) ∈ dispTupleFinset G := by
      rw [mem_dispTupleFinset]
      decide
    have hd5 : dispVecEval (μ (5, 0, 1, 2, 3)) dq' (5, 0, 1, 2, 3) = 0 := by
      ext b
      simpa [anchorRigidityMap_def, rigidityMapOn_def] using
        congrArg (· (Sum.inr (⟨(5, 0, 1, 2, 3), hm5⟩, b))) (LinearMap.mem_ker.mp hdq'_ker)
    have hμ5 : μ (5, 0, 1, 2, 3) = canonicalDispWeights p 5 0 1 2 3 := by simp [μ]
    have hμc : IsDispConstraint p 5 0 1 2 3 (μ (5, 0, 1, 2, 3)) := by
      rw [hμ5]
      exact isDispConstraint_canonicalDispWeights p 5 0 1 2 3
    have hsum_ne : μ (5, 0, 1, 2, 3) 0 + μ (5, 0, 1, 2, 3) 1 +
        μ (5, 0, 1, 2, 3) 2 + μ (5, 0, 1, 2, 3) 3 ≠ 0 := by
      intro hsum0
      have hlin0 : μ (5, 0, 1, 2, 3) 0 • p 0 + μ (5, 0, 1, 2, 3) 1 • p 1 +
          μ (5, 0, 1, 2, 3) 2 • p 2 + μ (5, 0, 1, 2, 3) 3 • p 3 = 0 := by
        have h0' := hμc.1
        have hrew : μ (5, 0, 1, 2, 3) 0 • p 0 + μ (5, 0, 1, 2, 3) 1 • p 1 +
            μ (5, 0, 1, 2, 3) 2 • p 2 + μ (5, 0, 1, 2, 3) 3 • p 3 =
            (μ (5, 0, 1, 2, 3) 0 • (p 0 - p 5) + μ (5, 0, 1, 2, 3) 1 • (p 1 - p 5) +
              μ (5, 0, 1, 2, 3) 2 • (p 2 - p 5) + μ (5, 0, 1, 2, 3) 3 • (p 3 - p 5)) +
            (μ (5, 0, 1, 2, 3) 0 + μ (5, 0, 1, 2, 3) 1 + μ (5, 0, 1, 2, 3) 2 +
              μ (5, 0, 1, 2, 3) 3) • p 5 := by
          simp only [smul_sub, add_smul]
          abel
        rw [hrew, h0', hsum0, zero_smul, add_zero]
      have hx : μ (5, 0, 1, 2, 3) 1 = 0 := by
        simpa [hp0, hp1, hp2, hp3, k5BasePoints_def] using
          congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z.ofLp 0) hlin0
      have hy : μ (5, 0, 1, 2, 3) 2 = 0 := by
        simpa [hp0, hp1, hp2, hp3, k5BasePoints_def] using
          congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z.ofLp 1) hlin0
      have hz : μ (5, 0, 1, 2, 3) 3 = 0 := by
        simpa [hp0, hp1, hp2, hp3, k5BasePoints_def] using
          congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z.ofLp 2) hlin0
      have h00 : μ (5, 0, 1, 2, 3) 0 = 0 := by linarith
      exact hμc.2 (by ext idx; fin_cases idx <;> assumption)
    have h5zero : dq' 5 = 0 := by
      have h0d : dq' 0 = 0 := h04 0
      have h1d : dq' 1 = 0 := h04 1
      have h2d : dq' 2 = 0 := h04 2
      have h3d : dq' 3 = 0 := h04 3
      have hv := hd5
      simp only [dispVecEval_def, h0d, h1d, h2d, h3d, zero_sub] at hv
      have heq : (-(μ (5, 0, 1, 2, 3) 0 + μ (5, 0, 1, 2, 3) 1 +
          μ (5, 0, 1, 2, 3) 2 + μ (5, 0, 1, 2, 3) 3)) • dq' 5 = 0 := by
        rw [← hv]; module
      exact (smul_eq_zero.mp heq).resolve_left (neg_ne_zero.mpr hsum_ne)
    have hdq'0 : dq' = 0 := by
      ext v b
      fin_cases v
      · exact congrArg (·.ofLp b) (h04 0)
      · exact congrArg (·.ofLp b) (h04 1)
      · exact congrArg (·.ofLp b) (h04 2)
      · exact congrArg (·.ofLp b) (h04 3)
      · exact congrArg (·.ofLp b) (h04 4)
      · exact congrArg (·.ofLp b) h5zero
    rw [sub_eq_zero.mp hdq'0]
    exact htriv_mem
  obtain ⟨hloc, hpos, hexp⟩ := theorem8_noncoplanar_repair G w μ isAnchor hnc hrig
  exact ⟨hassump, hnc, hrig, hloc, hpos, hexp⟩

end TheoremEight

/-! ### Theorem 9: Global Protocol Localization iff Network Localizability -/

section TheoremNine

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (w : V × V × V → ℝ × ℝ) (μ : V × V × V × V × V → Fin 4 → ℝ)

/-- Theorem 9 (`bare_jrnl.tex`, lines 1021–1029): under `anchorAngleDispFun = 0`, the distributed
localization protocol `\eqref{dis}` globally localizes the network
(`IsGloballyLocalizableByProtocol`) if and only if the network is localizable (`IsLocalizable`). -/
theorem isGloballyLocalizableByProtocol_iff_isLocalizable
    (isAnchor : V → Prop) [DecidablePred isAnchor]
    {p : V → EuclideanSpace ℝ (Fin 3)} (hp : anchorAngleDispFun G w μ isAnchor p = 0) :
    IsGloballyLocalizableByProtocol G w μ isAnchor p ↔ IsLocalizable G μ isAnchor p := by
  have hdisp0 : dispFun G μ p = 0 :=
    ((angleDispFunOn_eq_zero_iff (anchorAngleTripleFinset G isAnchor) (dispTupleFinset G) w μ p).mp
      hp).2
  constructor
  · intro hproto
    rw [isLocalizable_iff_isUnit_infoFF G w μ isAnchor hdisp0, ← Matrix.mulVec_injective_iff_isUnit]
    intro v₁ v₂ h12
    have hv_ker : infoFF G w μ isAnchor p *ᵥ (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, h12, sub_self]
    let x : ℝ → FreeIdx V isAnchor → ℝ := fun _ => freeVec isAnchor p + (v₁ - v₂)
    have hx_sol : IsProtocolSol G w μ isAnchor p x := fun t => by
      refine (hasDerivAt_const t (freeVec isAnchor p + (v₁ - v₂))).congr_deriv ?_
      have hstar := infoFF_mulVec_add_infoFA_mulVec_eq_zero G w μ isAnchor hp
      rw [Matrix.neg_mulVec, Matrix.mulVec_add, hv_ker, add_zero, eq_neg_of_add_eq_zero_left hstar]
      abel
    have htend := hproto (freeVec isAnchor p + (v₁ - v₂)) x hx_sol rfl
    exact sub_eq_zero.mp (add_eq_left.mp (tendsto_nhds_unique
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => freeVec isAnchor p + (v₁ - v₂))
        Filter.atTop (nhds (freeVec isAnchor p + (v₁ - v₂)))) htend))
  · intro hloc x₀ x hx hx0
    have hpos := infoFF_posDef_of_isUnit G w μ isAnchor p
      ((isLocalizable_iff_isUnit_infoFF G w μ isAnchor hdisp0).mp hloc)
    exact ((globallyExpConvergent_of_posDef_infoFF G w μ isAnchor hp hpos).choose_spec.2
      x₀ x hx hx0).2

/-- Exponential-convergence version of Theorem 9: under `anchorAngleDispFun = 0`, global
exponential convergence under `\eqref{dis}` is equivalent to localizability. -/
theorem isGloballyExpConvergent_iff_isLocalizable
    (isAnchor : V → Prop) [DecidablePred isAnchor]
    {p : V → EuclideanSpace ℝ (Fin 3)} (hp : anchorAngleDispFun G w μ isAnchor p = 0) :
    IsGloballyExpConvergent G w μ isAnchor p ↔ IsLocalizable G μ isAnchor p := by
  refine ⟨fun ⟨_, _, hconv⟩ => (isGloballyLocalizableByProtocol_iff_isLocalizable G w μ isAnchor
      hp).mp fun x₀ x hx hx0 => (hconv x₀ x hx hx0).2, fun hloc => ?_⟩
  have hdisp0 : dispFun G μ p = 0 :=
    ((angleDispFunOn_eq_zero_iff (anchorAngleTripleFinset G isAnchor) (dispTupleFinset G) w μ
      p).mp hp).2
  exact globallyExpConvergent_of_posDef_infoFF G w μ isAnchor hp
    (infoFF_posDef_of_isUnit G w μ isAnchor p
      ((isLocalizable_iff_isUnit_infoFF G w μ isAnchor hdisp0).mp hloc))

/-- Equivalence between `IsGloballyLocalizableByProtocol` and `IsGloballyExpConvergent` under
`anchorAngleDispFun = 0`. -/
theorem isGloballyLocalizableByProtocol_iff_isGloballyExpConvergent
    (isAnchor : V → Prop) [DecidablePred isAnchor]
    {p : V → EuclideanSpace ℝ (Fin 3)} (hp : anchorAngleDispFun G w μ isAnchor p = 0) :
    IsGloballyLocalizableByProtocol G w μ isAnchor p ↔
      IsGloballyExpConvergent G w μ isAnchor p :=
  (isGloballyLocalizableByProtocol_iff_isLocalizable G w μ isAnchor hp).trans
    (isGloballyExpConvergent_iff_isLocalizable G w μ isAnchor hp).symm

end TheoremNine

end Papers.arxiv_2312_11888
