module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Goloveshkin, A. G. Kudryavtsev, N. N.
   Myagkov, "Solutions of the (3 + 1) dimensional Charney-Obukhov equation for the ocean, Part
   I: case of ``separation'' of variables", arXiv:2305.11893 (v1),
   https://arxiv.org/abs/2305.11893v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11893.Defs
public import Papers.arxiv_2305_11893.QGPVTransport
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# General Three-Dimensional Traveling-Wave Helmholtz Reduction

General three-dimensional traveling-wave reduction of the (3 + 1)-dimensional nonlinear
Charney–Obukhov equation to the linear 3D Helmholtz equation `Δ ψ + μ ψ = 0` and the forced vertical
ODE `U''(z) + μ (U(z) + V) + β = 0`, together with finite linear superposition of Helmholtz modes,
from V. A. Goloveshkin, A. G. Kudryavtsev, and N. N. Myagkov, *Solutions of the (3 + 1) dimensional
Charney-Obukhov equation for the ocean, Part I: case of ``separation'' of variables*
(`arXiv:2305.11893v1`, `main.tex` line 53), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2305_11893.travelingWaveStreamFun`,
  `Papers.arxiv_2305_11893.travelingWaveStreamFun_eq_separated`,
  `Papers.arxiv_2305_11893.travelingWaveDomain3D`,
  `Papers.arxiv_2305_11893.isOpen_travelingWaveDomain3D`: 3D traveling-wave streamfunction
  `ψ(x - V t, y, z) + U(z) y`, embedding of separated streamfunctions, and open preimage domain.
- `Papers.arxiv_2305_11893.IsSpatialHelmholtzOn`, `Papers.arxiv_2305_11893.IsSpatialHelmholtz`,
  `Papers.arxiv_2305_11893.IsSpatialHelmholtzOn.smul`,
  `Papers.arxiv_2305_11893.IsSpatialHelmholtzOn.add`,
  `Papers.arxiv_2305_11893.IsSpatialHelmholtzOn.sum`: classical $C^3$ 3D spatial Helmholtz
  predicate `Δ ψ + μ ψ = 0` and finite-superposition closure.
- `Papers.arxiv_2305_11893.charneyObukhovOp_travelingWaveStreamFun`,
  `Papers.arxiv_2305_11893.isCharneyObukhovSolOn_travelingWaveStreamFun`,
  `Papers.arxiv_2305_11893.isCharneyObukhovSolOn_univ_travelingWaveStreamFun`,
  `Papers.arxiv_2305_11893.isCharneyObukhovSolOn_travelingWaveStreamFun_sum`: 3D Helmholtz
  reduction and finite-mode linear superposition.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_11893

open Filter InnerProductSpace Laplacian Set TauCeti.PDE Topology
open scoped ContDiff

/-! ### 1. Traveling-Wave Streamfunctions, Domains, and 3D Spatial Helmholtz Predicate -/

section SpatialHelmholtz

/-- General three-dimensional traveling-wave streamfunction
`p(t, x, y, z) = ψ(x - V t, y, z) + U(z) y`. -/
@[expose] def travelingWaveStreamFun (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) (U : ℝ → ℝ) (V : ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ψ (WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1, q.2 2]) + U (q.2 2) * q.2 1

/-- Definitional unfolding of `travelingWaveStreamFun`. -/
theorem travelingWaveStreamFun_def (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) (U : ℝ → ℝ) (V : ℝ) :
    travelingWaveStreamFun ψ U V = fun q ↦
      ψ (WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1, q.2 2]) + U (q.2 2) * q.2 1 := rfl

/-- Evaluation formula for `travelingWaveStreamFun`. -/
@[simp, grind =]
theorem travelingWaveStreamFun_apply (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) (U : ℝ → ℝ) (V : ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin 3)) :
    travelingWaveStreamFun ψ U V q =
      ψ (WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1, q.2 2]) + U (q.2 2) * q.2 1 := rfl

/-- Every separated-variables streamfunction `f(z) F(x - V t, y) + U(z) y` is a
three-dimensional traveling-wave streamfunction with spatial profile
`w ↦ f(w₂) F(w₀, w₁)`. -/
theorem travelingWaveStreamFun_eq_separated (f U : ℝ → ℝ) (V : ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → ℝ) :
    separatedStreamFun f U V F =
      travelingWaveStreamFun (fun w ↦ f (w 2) * F (slabHoriz w)) U V := by
  funext q
  simp only [separatedStreamFun_apply, travelingWaveStreamFun_apply]
  congr 2

/-- Three-dimensional spacetime preimage domain `{(t, (x, y, z)) | (x - V t, y, z) ∈ Ω}`. -/
@[expose] def travelingWaveDomain3D (V : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    Set (ℝ × EuclideanSpace ℝ (Fin 3)) :=
  {q | WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1, q.2 2] ∈ Ω}

/-- Membership characterization for `travelingWaveDomain3D`. -/
@[simp, grind =]
theorem mem_travelingWaveDomain3D {V : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {q : ℝ × EuclideanSpace ℝ (Fin 3)} :
    q ∈ travelingWaveDomain3D V Ω ↔ WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1, q.2 2] ∈ Ω :=
  Iff.rfl

/-- The three-dimensional traveling-wave domain of `Set.univ` is `Set.univ`. -/
@[simp, grind =]
theorem travelingWaveDomain3D_univ (V : ℝ) :
    travelingWaveDomain3D V Set.univ = Set.univ := by
  ext; simp

private def twMap3DL (V : ℝ) :
    (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)) -
    ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3)))
      (V • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))

private lemma twMap3DL_apply (V : ℝ) (q : ℝ × EuclideanSpace ℝ (Fin 3)) :
    twMap3DL V q = WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1, q.2 2] := by
  ext i; fin_cases i <;> simp [twMap3DL, sub_eq_add_neg, add_comm, mul_comm]

/-- The three-dimensional traveling-wave domain `travelingWaveDomain3D V Ω` is open whenever `Ω`
is open. -/
theorem isOpen_travelingWaveDomain3D (V : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsOpen Ω) : IsOpen (travelingWaveDomain3D V Ω) := by
  have hpre : travelingWaveDomain3D V Ω = (twMap3DL V) ⁻¹' Ω := by
    ext q; simp [mem_travelingWaveDomain3D, twMap3DL_apply]
  rw [hpre]
  exact hΩ.preimage (twMap3DL V).continuous

/-- Classical $C^3$ three-dimensional spatial Helmholtz equation `Δ ψ + μ ψ = 0` on open
`Ω ⊆ ℝ³`. -/
@[expose] def IsSpatialHelmholtzOn (μ : ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ContDiffOn ℝ 3 ψ Ω ∧ ∀ w ∈ (Ω : Set (EuclideanSpace ℝ (Fin 3))), Δ ψ w + μ * ψ w = 0

/-- Characterization of `IsSpatialHelmholtzOn`. -/
@[simp, grind =]
theorem isSpatialHelmholtzOn_iff {μ : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {ψ : EuclideanSpace ℝ (Fin 3) → ℝ} :
    IsSpatialHelmholtzOn μ Ω ψ ↔
      ContDiffOn ℝ 3 ψ Ω ∧ ∀ w ∈ (Ω : Set (EuclideanSpace ℝ (Fin 3))), Δ ψ w + μ * ψ w = 0 :=
  Iff.rfl

/-- Global three-dimensional spatial Helmholtz equation `Δ ψ + μ ψ = 0` on all of `ℝ³`. -/
@[expose] def IsSpatialHelmholtz (μ : ℝ) (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  IsSpatialHelmholtzOn μ ⊤ ψ

/-- Characterization of `IsSpatialHelmholtz`. -/
@[simp, grind =]
theorem isSpatialHelmholtz_iff {μ : ℝ} {ψ : EuclideanSpace ℝ (Fin 3) → ℝ} :
    IsSpatialHelmholtz μ ψ ↔ IsSpatialHelmholtzOn μ ⊤ ψ :=
  Iff.rfl

private lemma isSpatialHelmholtzOn_zero (μ : ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) :
    IsSpatialHelmholtzOn μ Ω (0 : EuclideanSpace ℝ (Fin 3) → ℝ) := by
  refine ⟨contDiffOn_const, fun w _ ↦ ?_⟩
  have h0 : Δ (0 : EuclideanSpace ℝ (Fin 3) → ℝ) w = 0 := by
    simpa using laplacian_smul (0 : ℝ)
      (contDiffAt_const : ContDiffAt ℝ 2 (0 : EuclideanSpace ℝ (Fin 3) → ℝ) w)
  simp [h0]

/-- Scalar multiples preserve `IsSpatialHelmholtzOn`. -/
theorem IsSpatialHelmholtzOn.smul {μ : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {ψ : EuclideanSpace ℝ (Fin 3) → ℝ} (hψ : IsSpatialHelmholtzOn μ Ω ψ) (a : ℝ) :
    IsSpatialHelmholtzOn μ Ω (a • ψ) := by
  refine ⟨contDiffOn_const.smul hψ.1, fun w hw ↦ ?_⟩
  have hcw : ContDiffAt ℝ 2 ψ w :=
    (hψ.1.contDiffAt (Ω.isOpen.mem_nhds hw)).of_le (by norm_num)
  rw [laplacian_smul a hcw, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  linear_combination a * hψ.2 w hw

/-- Sums preserve `IsSpatialHelmholtzOn` at fixed parameter `μ`. -/
theorem IsSpatialHelmholtzOn.add {μ : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hψ₁ : IsSpatialHelmholtzOn μ Ω ψ₁) (hψ₂ : IsSpatialHelmholtzOn μ Ω ψ₂) :
    IsSpatialHelmholtzOn μ Ω (ψ₁ + ψ₂) := by
  refine ⟨hψ₁.1.add hψ₂.1, fun w hw ↦ ?_⟩
  have h1 : ContDiffAt ℝ 2 ψ₁ w := (hψ₁.1.contDiffAt (Ω.isOpen.mem_nhds hw)).of_le (by norm_num)
  have h2 : ContDiffAt ℝ 2 ψ₂ w := (hψ₂.1.contDiffAt (Ω.isOpen.mem_nhds hw)).of_le (by norm_num)
  rw [h1.laplacian_add h2, Pi.add_apply]
  linear_combination hψ₁.2 w hw + hψ₂.2 w hw

/-- Finite superpositions preserve `IsSpatialHelmholtzOn` at fixed parameter `μ`. -/
theorem IsSpatialHelmholtzOn.sum {ι : Type*} {μ : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {s : Finset ι} {ψ : ι → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hψ : ∀ i ∈ s, IsSpatialHelmholtzOn μ Ω (ψ i)) :
    IsSpatialHelmholtzOn μ Ω (∑ i ∈ s, ψ i) :=
  Finset.sum_induction ψ (fun φ ↦ IsSpatialHelmholtzOn μ Ω φ)
    (fun _ _ ha hb ↦ ha.add hb) (isSpatialHelmholtzOn_zero μ Ω) hψ

end SpatialHelmholtz

/-! ### 2. General 3D Traveling-Wave Helmholtz Reduction and Superposition -/

section HelmholtzReduction

private lemma hasFDerivAt_proj (j : Fin 3) (r : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x j)
      (EuclideanSpace.proj (𝕜 := ℝ) j) r :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt

private lemma hasFDerivAt_proj_comp {g : ℝ → ℝ} {j : Fin 3} {r : EuclideanSpace ℝ (Fin 3)}
    (hg : DifferentiableAt ℝ g (r j)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ g (x j))
      (deriv g (r j) • EuclideanSpace.proj (𝕜 := ℝ) j) r := by
  simpa only [Function.comp_def, PiLp.proj_apply, smul_eq_mul] using
    hg.hasDerivAt.comp_hasFDerivAt r (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt

private lemma contDiffAt_travelingWaveStreamFun {m : WithTop ℕ∞}
    {ψ : EuclideanSpace ℝ (Fin 3) → ℝ} {U : ℝ → ℝ} {V : ℝ}
    {q : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hψ : ContDiffAt ℝ m ψ (WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1, q.2 2]))
    (hU : ContDiffAt ℝ m U (q.2 2)) :
    ContDiffAt ℝ m (travelingWaveStreamFun ψ U V) q := by
  have hψ' : ContDiffAt ℝ m ψ (twMap3DL V q) := by simpa only [twMap3DL_apply] using hψ
  have hψ_comp : ContDiffAt ℝ m (fun r : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      ψ (WithLp.toLp 2 ![r.2 0 - V * r.1, r.2 1, r.2 2])) q :=
    (hψ'.comp q (twMap3DL V).contDiff.contDiffAt).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by simp [twMap3DL_apply])
  have hz : ContDiffAt ℝ m (fun r : ℝ × EuclideanSpace ℝ (Fin 3) ↦ r.2 2) q :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd).contDiffAt
  have hy : ContDiffAt ℝ m (fun r : ℝ × EuclideanSpace ℝ (Fin 3) ↦ r.2 1) q :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp contDiff_snd).contDiffAt
  exact hψ_comp.add ((hU.comp q hz).mul hy)

private lemma twSlice3D_eq_add (V s : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 ![r 0 - V * s, r 1, r 2] =
      r + (-V * s) • EuclideanSpace.single (0 : Fin 3) 1 := by
  ext i; fin_cases i <;> simp [sub_eq_add_neg, add_comm]

private lemma hasFDerivAt_twSlice3D {φ : EuclideanSpace ℝ (Fin 3) → ℝ} {V s : ℝ}
    {q : EuclideanSpace ℝ (Fin 3)}
    (hφ : DifferentiableAt ℝ φ (WithLp.toLp 2 ![q 0 - V * s, q 1, q 2])) :
    HasFDerivAt (fun r : EuclideanSpace ℝ (Fin 3) ↦
        φ (WithLp.toLp 2 ![r 0 - V * s, r 1, r 2]))
      (fderiv ℝ φ (WithLp.toLp 2 ![q 0 - V * s, q 1, q 2])) q := by
  have haff : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin 3) ↦
      r + (-V * s) • EuclideanSpace.single (0 : Fin 3) 1)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) q :=
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.add_const _
  have hφ' : HasFDerivAt φ (fderiv ℝ φ (WithLp.toLp 2 ![q 0 - V * s, q 1, q 2]))
      (q + (-V * s) • EuclideanSpace.single (0 : Fin 3) 1) :=
    twSlice3D_eq_add V s q ▸ hφ.hasFDerivAt
  simpa only [Function.comp_def, ContinuousLinearMap.comp_id, ← twSlice3D_eq_add] using
    hφ'.comp q haff

private lemma hasDerivAt_twTime3D {φ : EuclideanSpace ℝ (Fin 3) → ℝ} {V t : ℝ}
    {w : EuclideanSpace ℝ (Fin 3)}
    (hφ : DifferentiableAt ℝ φ (WithLp.toLp 2 ![w 0 - V * t, w 1, w 2])) :
    HasDerivAt (fun s : ℝ ↦ φ (WithLp.toLp 2 ![w 0 - V * s, w 1, w 2]))
      (-V * TauCeti.coordinateDeriv [0] φ (WithLp.toLp 2 ![w 0 - V * t, w 1, w 2])) t := by
  let curve : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s ↦ w + (-V * s) • EuclideanSpace.single (0 : Fin 3) 1
  have hcurve_eq : ∀ s, curve s = WithLp.toLp 2 ![w 0 - V * s, w 1, w 2] :=
    fun s ↦ (twSlice3D_eq_add V s w).symm
  have hcurve_d : HasDerivAt curve (-V • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) t := by
    have hsm : HasDerivAt (fun s : ℝ ↦ (-V * s) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
        ((-V) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-V)).smul_const
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    simpa only [curve] using hsm.const_add w
  have hφ' : HasFDerivAt φ (fderiv ℝ φ (WithLp.toLp 2 ![w 0 - V * t, w 1, w 2])) (curve t) :=
    (hcurve_eq t).symm ▸ hφ.hasFDerivAt
  have hcomp := (hφ'.comp_hasDerivAt t hcurve_d).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ congrArg φ (hcurve_eq s).symm)
  simpa only [Function.comp_def, map_smul, smul_eq_mul, TauCeti.coordinateDeriv_cons,
    TauCeti.coordinateDeriv_nil] using hcomp

private lemma hasFDerivAt_zonalSpaceSlice {U : ℝ → ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hU : DifferentiableAt ℝ U (r 2)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ U (x 2) * x 1)
      (U (r 2) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) +
        r 1 • (deriv U (r 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) r :=
  (hasFDerivAt_proj_comp hU).fun_mul (hasFDerivAt_proj 1 r)

private lemma coordinateDeriv_one_zonalSpaceSlice {U : ℝ → ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hU : DifferentiableAt ℝ U (r 2)) (i : Fin 3) :
    TauCeti.coordinateDeriv [i] (fun x : EuclideanSpace ℝ (Fin 3) ↦ U (x 2) * x 1) r =
      if i = 1 then U (r 2) else if i = 2 then deriv U (r 2) * r 1 else 0 := by
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
    (hasFDerivAt_zonalSpaceSlice hU).fderiv]
  fin_cases i <;> simp [mul_comm]

private lemma laplacian_zonalSpaceSlice_eq {U : ℝ → ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hU : ContDiffAt ℝ 2 U (q 2)) :
    Δ (fun r : EuclideanSpace ℝ (Fin 3) ↦ U (r 2) * r 1) q =
      deriv (deriv U) (q 2) * q 1 := by
  have hU_ev : ∀ᶠ r in 𝓝 q, DifferentiableAt ℝ U (r 2) := by
    filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.eventually
      (hU.eventually (by norm_num : (2 : ℕ∞ω) ≠ ∞))] with r hr
    exact hr.differentiableAt (by norm_num)
  have hU_d1 : DifferentiableAt ℝ U (q 2) := hU.differentiableAt (by norm_num)
  have hU_d2 : DifferentiableAt ℝ (deriv U) (q 2) :=
    (hU.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hg_cont : ContDiffAt ℝ 2 (fun r : EuclideanSpace ℝ (Fin 3) ↦ U (r 2) * r 1) q :=
    (hU.comp q (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt).mul
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt
  have hev0 : TauCeti.coordinateDeriv [0]
      (fun r : EuclideanSpace ℝ (Fin 3) ↦ U (r 2) * r 1) =ᶠ[𝓝 q] 0 :=
    hU_ev.mono fun r hr ↦ by simpa using coordinateDeriv_one_zonalSpaceSlice hr 0
  have hev1 : TauCeti.coordinateDeriv [1]
      (fun r : EuclideanSpace ℝ (Fin 3) ↦ U (r 2) * r 1) =ᶠ[𝓝 q] fun r ↦ U (r 2) :=
    hU_ev.mono fun r hr ↦ by simpa using coordinateDeriv_one_zonalSpaceSlice hr 1
  have hev2 : TauCeti.coordinateDeriv [2]
      (fun r : EuclideanSpace ℝ (Fin 3) ↦ U (r 2) * r 1) =ᶠ[𝓝 q] fun r ↦ deriv U (r 2) * r 1 :=
    hU_ev.mono fun r hr ↦ by simpa using coordinateDeriv_one_zonalSpaceSlice hr 2
  have hd2 := (hasFDerivAt_proj_comp hU_d2).fun_mul (hasFDerivAt_proj 1 q)
  rw [laplacian_eq_sum_coordinateDeriv hg_cont, Fin.sum_univ_three,
    TauCeti.coordinateDeriv_cons, hev0.fderiv_eq,
    TauCeti.coordinateDeriv_cons, hev1.fderiv_eq, (hasFDerivAt_proj_comp hU_d1).fderiv,
    TauCeti.coordinateDeriv_cons, hev2.fderiv_eq, hd2.fderiv]
  simp [mul_comm]

private lemma laplacian_travelingWaveStreamFun_eq {μ : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {ψ : EuclideanSpace ℝ (Fin 3) → ℝ} (hψ : IsSpatialHelmholtzOn μ Ω ψ)
    {U : ℝ → ℝ} {V s : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hU : ContDiffAt ℝ 2 U (q 2))
    (hq : (s, q) ∈ travelingWaveDomain3D V (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :
    Δ (fun r ↦ travelingWaveStreamFun ψ U V (s, r)) q =
      -μ * ψ (WithLp.toLp 2 ![q 0 - V * s, q 1, q 2]) + deriv (deriv U) (q 2) * q 1 := by
  have hψ_om : ContDiffAt ℝ 2 ψ (WithLp.toLp 2 ![q 0 - V * s, q 1, q 2]) :=
    (hψ.1.contDiffAt (Ω.isOpen.mem_nhds hq)).of_le (by norm_num)
  have hψ_slice : ContDiffAt ℝ 2 (fun r : EuclideanSpace ℝ (Fin 3) ↦
      ψ (WithLp.toLp 2 ![r 0 - V * s, r 1, r 2])) q := by
    have h1 := (by simpa only [twMap3DL_apply] using hψ_om : ContDiffAt ℝ 2 ψ (twMap3DL V (s, q)))
    exact (h1.comp q ((twMap3DL V).contDiff.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
      ).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by simp [twMap3DL_apply])
  have hzonal : ContDiffAt ℝ 2 (fun r : EuclideanSpace ℝ (Fin 3) ↦ U (r 2) * r 1) q :=
    (hU.comp q (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt).mul
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt
  have heq : (fun r ↦ travelingWaveStreamFun ψ U V (s, r)) =
      (fun r : EuclideanSpace ℝ (Fin 3) ↦ ψ (WithLp.toLp 2 ![r 0 - V * s, r 1, r 2])) +
        (fun r : EuclideanSpace ℝ (Fin 3) ↦ U (r 2) * r 1) := rfl
  have hlap_shift : Δ (fun r : EuclideanSpace ℝ (Fin 3) ↦
      ψ (WithLp.toLp 2 ![r 0 - V * s, r 1, r 2])) q =
      Δ ψ (WithLp.toLp 2 ![q 0 - V * s, q 1, q 2]) := by
    have hs : (fun r : EuclideanSpace ℝ (Fin 3) ↦
        ψ (WithLp.toLp 2 ![r 0 - V * s, r 1, r 2])) =
        fun r ↦ ψ (r + (-V * s) • EuclideanSpace.single (0 : Fin 3) 1) :=
      funext fun r ↦ congrArg ψ (twSlice3D_eq_add V s r)
    rw [hs, TauCeti.laplacian_comp_add_right]
    exact congrArg (Δ ψ) (twSlice3D_eq_add V s q).symm
  rw [heq, hψ_slice.laplacian_add hzonal, hlap_shift, laplacian_zonalSpaceSlice_eq hU]
  linarith [hψ.2 (WithLp.toLp 2 ![q 0 - V * s, q 1, q 2]) hq]

private lemma fderiv_tw_add_zonal {φ : EuclideanSpace ℝ (Fin 3) → ℝ} {g : ℝ → ℝ}
    {V t c : ℝ} {w : EuclideanSpace ℝ (Fin 3)}
    (hφ : DifferentiableAt ℝ φ (WithLp.toLp 2 ![w 0 - V * t, w 1, w 2]))
    (hg : DifferentiableAt ℝ g (w 2)) {j : Fin 3} (hj : j ≠ 2) :
    fderiv ℝ (fun r : EuclideanSpace ℝ (Fin 3) ↦
      c * φ (WithLp.toLp 2 ![r 0 - V * t, r 1, r 2]) + g (r 2) * r 1) w
      (EuclideanSpace.single j 1) =
      c * TauCeti.coordinateDeriv [j] φ (WithLp.toLp 2 ![w 0 - V * t, w 1, w 2]) +
        if j = 1 then g (w 2) else 0 := by
  have hd := ((hasFDerivAt_twSlice3D hφ).const_mul c).fun_add
    ((hasFDerivAt_proj_comp hg).fun_mul (hasFDerivAt_proj 1 w))
  rw [hd.fderiv]
  fin_cases j <;> simp_all [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]

/-- Exact evaluation of `charneyObukhovOp` on a three-dimensional traveling-wave streamfunction
`p(t, x, y, z) = ψ(x - V t, y, z) + U(z) y` when `ψ` solves the 3D Helmholtz equation
`Δ ψ + μ ψ = 0` on `Ω`. -/
theorem charneyObukhovOp_travelingWaveStreamFun {β V μ : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {ψ : EuclideanSpace ℝ (Fin 3) → ℝ} (hψ : IsSpatialHelmholtzOn μ Ω ψ)
    {U : ℝ → ℝ} {t : ℝ} {w : EuclideanSpace ℝ (Fin 3)}
    (hU : ContDiffAt ℝ 3 U (w 2))
    (hw : (t, w) ∈ travelingWaveDomain3D V (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :
    charneyObukhovOp β (travelingWaveStreamFun ψ U V) t w =
      TauCeti.coordinateDeriv [0] ψ (WithLp.toLp 2 ![w 0 - V * t, w 1, w 2]) *
        (deriv (deriv U) (w 2) + μ * (U (w 2) + V) + β) := by
  have hψ_om3 : ContDiffAt ℝ 3 ψ (WithLp.toLp 2 ![w 0 - V * t, w 1, w 2]) :=
    hψ.1.contDiffAt (Ω.isOpen.mem_nhds hw)
  have hp3 : ContDiffAt ℝ 3 (travelingWaveStreamFun ψ U V) (t, w) :=
    contDiffAt_travelingWaveStreamFun hψ_om3 hU
  have hψ_d1 : DifferentiableAt ℝ ψ (WithLp.toLp 2 ![w 0 - V * t, w 1, w 2]) :=
    hψ_om3.differentiableAt (by norm_num)
  have hU_d1 : DifferentiableAt ℝ U (w 2) := hU.differentiableAt (by norm_num)
  have hU_dd1 : DifferentiableAt ℝ (deriv (deriv U)) (w 2) :=
    ((hU.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  have htw_open : IsOpen (travelingWaveDomain3D V (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :=
    isOpen_travelingWaveDomain3D V Ω.isOpen
  have h_time_lap : deriv (fun s ↦ Δ (fun q ↦ travelingWaveStreamFun ψ U V (s, q)) w) t =
      μ * V * TauCeti.coordinateDeriv [0] ψ (WithLp.toLp 2 ![w 0 - V * t, w 1, w 2]) := by
    have hev : (fun s ↦ Δ (fun q ↦ travelingWaveStreamFun ψ U V (s, q)) w) =ᶠ[𝓝 t]
        fun s ↦ -μ * ψ (WithLp.toLp 2 ![w 0 - V * s, w 1, w 2]) +
          deriv (deriv U) (w 2) * w 1 :=
      ((continuous_id.prodMk continuous_const).continuousAt.eventually
        (htw_open.mem_nhds hw)).mono fun s hs ↦
        laplacian_travelingWaveStreamFun_eq hψ (hU.of_le (by norm_num)) hs
    have hd := ((hasDerivAt_twTime3D hψ_d1).const_mul (-μ)).add_const
      (deriv (deriv U) (w 2) * w 1)
    rw [hev.deriv_eq, hd.deriv]; ring
  have hev_space_lap : (fun q ↦ Δ (fun r ↦ travelingWaveStreamFun ψ U V (t, r)) q) =ᶠ[𝓝 w]
      fun q ↦ -μ * ψ (WithLp.toLp 2 ![q 0 - V * t, q 1, q 2]) +
        deriv (deriv U) (q 2) * q 1 := by
    have hev_U : ∀ᶠ q in 𝓝 w, ContDiffAt ℝ 2 U (q 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.eventually
        ((hU.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).eventually (by norm_num : (2 : ℕ∞ω) ≠ ∞))
    have hev_dom : ∀ᶠ q in 𝓝 w,
        (t, q) ∈ travelingWaveDomain3D V (Ω : Set (EuclideanSpace ℝ (Fin 3))) :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually (htw_open.mem_nhds hw)
    exact (hev_U.and hev_dom).mono fun q ⟨hqU, hqd⟩ ↦
      laplacian_travelingWaveStreamFun_eq hψ hqU hqd
  have h_space_lap : ∀ {j : Fin 3}, j ≠ 2 →
      TauCeti.coordinateDeriv [j]
        (fun q ↦ Δ (fun r ↦ travelingWaveStreamFun ψ U V (t, r)) q) w =
        -μ * TauCeti.coordinateDeriv [j] ψ (WithLp.toLp 2 ![w 0 - V * t, w 1, w 2]) +
          if j = 1 then deriv (deriv U) (w 2) else 0 := fun hj ↦ by
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, hev_space_lap.fderiv_eq,
      fderiv_tw_add_zonal hψ_d1 hU_dd1 hj]
  have hp_eq : (fun q ↦ travelingWaveStreamFun ψ U V (t, q)) =
      fun r : EuclideanSpace ℝ (Fin 3) ↦
        1 * ψ (WithLp.toLp 2 ![r 0 - V * t, r 1, r 2]) + U (r 2) * r 1 := by ext r; simp
  have h_p : ∀ {j : Fin 3}, j ≠ 2 →
      TauCeti.coordinateDeriv [j] (fun q ↦ travelingWaveStreamFun ψ U V (t, q)) w =
        TauCeti.coordinateDeriv [j] ψ (WithLp.toLp 2 ![w 0 - V * t, w 1, w 2]) +
          if j = 1 then U (w 2) else 0 := fun hj ↦ by
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, hp_eq,
      fderiv_tw_add_zonal hψ_d1 hU_d1 hj, one_mul]
  rw [charneyObukhovOp_eq_qgpv_transport hp3, h_time_lap, h_space_lap (by decide),
    h_space_lap (by decide), h_p (by decide), h_p (by decide)]
  simp
  ring

/-- A three-dimensional traveling-wave streamfunction `ψ(x - V t, y, z) + U(z) y` solves the
(3 + 1)-dimensional Charney–Obukhov equation on `travelingWaveDomain3D V Ω` whenever `ψ` solves
`Δ ψ + μ ψ = 0` on `Ω` and `U` satisfies the linear ODE `U''(z) + μ (U(z) + V) + β = 0`. -/
theorem isCharneyObukhovSolOn_travelingWaveStreamFun {β V μ : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {ψ : EuclideanSpace ℝ (Fin 3) → ℝ} (hψ : IsSpatialHelmholtzOn μ Ω ψ)
    {U : ℝ → ℝ} (hU : ContDiff ℝ 3 U)
    (hode : ∀ z : ℝ, deriv (deriv U) z + μ * (U z + V) + β = 0) :
    IsCharneyObukhovSolOn β (travelingWaveDomain3D V Ω) (travelingWaveStreamFun ψ U V) := by
  refine ⟨fun q hq ↦ contDiffAt_travelingWaveStreamFun
      (hψ.1.contDiffAt (Ω.isOpen.mem_nhds hq)) hU.contDiffAt, fun q hq ↦ ?_⟩
  rw [charneyObukhovOp_travelingWaveStreamFun hψ hU.contDiffAt hq, hode (q.2 2), mul_zero]

/-- Global specialization (`Ω = ⊤`) of `isCharneyObukhovSolOn_travelingWaveStreamFun`. -/
theorem isCharneyObukhovSolOn_univ_travelingWaveStreamFun {β V μ : ℝ}
    {ψ : EuclideanSpace ℝ (Fin 3) → ℝ} (hψ : IsSpatialHelmholtz μ ψ)
    {U : ℝ → ℝ} (hU : ContDiff ℝ 3 U)
    (hode : ∀ z : ℝ, deriv (deriv U) z + μ * (U z + V) + β = 0) :
    IsCharneyObukhovSolOn β Set.univ (travelingWaveStreamFun ψ U V) := by
  simpa using isCharneyObukhovSolOn_travelingWaveStreamFun hψ hU hode

/-- Finite-sum superposition of three-dimensional traveling-wave Helmholtz modes at fixed
eigenvalue `μ`, zonal background flow `U`, and wave speed `V`. -/
theorem isCharneyObukhovSolOn_travelingWaveStreamFun_sum {ι : Type*} {β V μ : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {s : Finset ι} {a : ι → ℝ} {ψ : ι → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hψ : ∀ i ∈ s, IsSpatialHelmholtzOn μ Ω (ψ i))
    {U : ℝ → ℝ} (hU : ContDiff ℝ 3 U)
    (hode : ∀ z : ℝ, deriv (deriv U) z + μ * (U z + V) + β = 0) :
    IsCharneyObukhovSolOn β (travelingWaveDomain3D V Ω)
      (travelingWaveStreamFun (∑ i ∈ s, a i • ψ i) U V) :=
  isCharneyObukhovSolOn_travelingWaveStreamFun
    (IsSpatialHelmholtzOn.sum fun i hi ↦ (hψ i hi).smul (a i)) hU hode

end HelmholtzReduction

end Papers.arxiv_2305_11893
