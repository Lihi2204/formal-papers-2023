module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Bonetto and Hildeberto Jardón-Kojakhmetov, "A topological perspective on singular canards
for critical sets with transverse intersections", arXiv:2304.10822 (v2),
https://arxiv.org/abs/2304.10822v2. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2304_10822.LocalChartStratification
public import Papers.arxiv_2304_10822.DegenerateTranscritical
public import Papers.arxiv_2304_10822.DegeneratePitchfork
public import Mathlib.Analysis.ODE.Basic

import PaperLib.Analysis.ODE.PeanoDissipative
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Singular Canards, Oblique Fast-Fiber Projection, and Sharp Conditions

Formalization of the oblique fast-foliation projection, stratified
vector fields and singular canards,
canard existence on relaxed stratifications, sharp repaired
forms of `\label{lm:condition}` and `\label{prop:mult}` incorporating fast-foliation
transversality, counterexamples to the unguarded claims, and bridges to
`DegenerateTranscritical` and `DegeneratePitchfork`.

## Source correspondence

- `sections/appendix.tex`:
  `fastFiberProj` and failure at fast tangency (`not_exists_obliqueProj_of_tangent`).
- `sections/stratification.tex`: `IsStratifiedVectorField`,
  `IsSingularCanard`, `reducedBranchVF`, `reducedStratifiedVF`, `prop_singular_canards`,
  `prop_mult_sharp`, `lm_condition_sharp`, counterexamples, and Section examples bridges.

## Formalization Notes

- In `\label{lm:condition}` and `\label{prop:mult}` (`sections/stratification.tex`,
  `arXiv:2304.10822v2`), tangency `X₁(p_s) ∧ T_{p_s} V(F_i) = 0` with `X₁(p_s) ≠ 0` and pairwise
  transversality does not alone imply continuity of `ρ ∘ X₁` at `p_s` or a singular canard when
  fast-foliation transversality fails (`erratum_fig_connection2_blowup`,
  `erratum_lm_condition_fold_vanishing`, `pitchfork_exists_singularCanard_parabola`).
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_2304_10822

/-! ### 1. Oblique fast-foliation projection -/

/-- Oblique projection of `u ∈ ℝ²` onto `T_q V(F_i)` along the fast-foliation direction `w`. -/
noncomputable def fastFiberProj (F_i : MvPolynomial (Fin 2) ℝ) (w q u : ℝ × ℝ) : ℝ × ℝ :=
  u - ((evalPlaneDeriv F_i q u / evalPlaneDeriv F_i q w) • w)

/-- Defining formula for `fastFiberProj`. -/
theorem fastFiberProj_def :
    fastFiberProj = fun (F_i : MvPolynomial (Fin 2) ℝ) (w q u : ℝ × ℝ) ↦
      u - ((evalPlaneDeriv F_i q u / evalPlaneDeriv F_i q w) • w) := by rfl

/-- Pointwise evaluation formula for `fastFiberProj`. -/
@[simp]
theorem fastFiberProj_apply (F_i : MvPolynomial (Fin 2) ℝ) (w q u : ℝ × ℝ) :
    fastFiberProj F_i w q u = u - ((evalPlaneDeriv F_i q u / evalPlaneDeriv F_i q w) • w) := by
  rfl

private lemma polyGrad_ne_zero_of_evalPlaneDeriv_ne_zero {F_i : MvPolynomial (Fin 2) ℝ}
    {q w : ℝ × ℝ} (hw : evalPlaneDeriv F_i q w ≠ 0) : polyGrad F_i q ≠ 0 :=
  fun h0 ↦ hw (by simp [evalPlaneDeriv_apply, h0])

private lemma prod_sq_add_sq_ne_zero {u : ℝ × ℝ} (hu : u ≠ 0) : u.1 ^ 2 + u.2 ^ 2 ≠ 0 := fun h0 ↦
  let h12 := (add_eq_zero_iff_of_nonneg (sq_nonneg u.1) (sq_nonneg u.2)).mp h0
  hu (Prod.ext (sq_eq_zero_iff.mp h12.1) (sq_eq_zero_iff.mp h12.2))

/-- Scaling the fast direction `w` by a nonzero scalar leaves `fastFiberProj` invariant. -/
theorem fastFiberProj_smul {F_i : MvPolynomial (Fin 2) ℝ} {c : ℝ} (hc : c ≠ 0) (w q u : ℝ × ℝ) :
    fastFiberProj F_i (c • w) q u = fastFiberProj F_i w q u := by
  simp only [fastFiberProj_apply, map_smul, smul_eq_mul, smul_smul]; congr 2; field_simp [hc]

/-- When `w` is transverse to `V(F_i)` at `q`, `fastFiberProj F_i w q u` lies in
`polyTangentLine F_i q`. -/
theorem fastFiberProj_mem_polyTangentLine {F_i : MvPolynomial (Fin 2) ℝ} {w q : ℝ × ℝ}
    (hw : evalPlaneDeriv F_i q w ≠ 0) (u : ℝ × ℝ) :
    fastFiberProj F_i w q u ∈ polyTangentLine F_i q := by
  rw [polyTangentLine_eq_ker_evalPlaneDeriv (polyGrad_ne_zero_of_evalPlaneDeriv_ne_zero hw),
    LinearMap.mem_ker, ContinuousLinearMap.coe_coe, fastFiberProj_apply, map_sub, map_smul,
    smul_eq_mul, div_mul_cancel₀ _ hw, sub_self]

/-- The residual `u - fastFiberProj F_i w q u` lies in the fast-direction line `span ℝ {w}`. -/
theorem sub_fastFiberProj_mem_span (F_i : MvPolynomial (Fin 2) ℝ) (w q u : ℝ × ℝ) :
    u - fastFiberProj F_i w q u ∈ Submodule.span ℝ {w} := by
  rw [fastFiberProj_apply, sub_sub_cancel]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton w))

private lemma hasFDerivAt_evalPlane_mul_zero {F_i G : MvPolynomial (Fin 2) ℝ} {q : ℝ × ℝ}
    (hq : evalPlane q F_i = 0) :
    HasFDerivAt (fun p ↦ evalPlane p (F_i * G)) (evalPlane q G • evalPlaneDeriv F_i q) q := by
  have h := (hasFDerivAt_evalPlane F_i q).fun_mul (hasFDerivAt_evalPlane G q)
  rw [show (fun p ↦ evalPlane p (F_i * G)) = fun p ↦ evalPlane p F_i * evalPlane p G from
    funext fun p ↦ evalPlane_mul p F_i G]
  exact h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [hq, mul_comm])

/-- If `X₀ = (F_i * A₁, F_i * B₁)`, then at every smooth point `q ∈ V(F_i)` the Jacobian range
`range (fderiv ℝ X₀.eval q)` coincides with `span ℝ {(A₁(q), B₁(q))}`. -/
theorem range_fderiv_eq_span_of_common_factor (X₀ : PlanarPolyVF)
    (F_i A₁ B₁ : MvPolynomial (Fin 2) ℝ) (hA : X₀.A = F_i * A₁) (hB : X₀.B = F_i * B₁)
    {q : ℝ × ℝ} (hq : evalPlane q F_i = 0) (hgrad : polyGrad F_i q ≠ 0) :
    LinearMap.range (fderiv ℝ X₀.eval q).toLinearMap =
      Submodule.span ℝ {(evalPlane q A₁, evalPlane q B₁)} := by
  have hfdA : HasFDerivAt (fun p ↦ evalPlane p X₀.A) (evalPlane q A₁ • evalPlaneDeriv F_i q) q := by
    simpa only [← hA] using hasFDerivAt_evalPlane_mul_zero (G := A₁) hq
  have hfdB : HasFDerivAt (fun p ↦ evalPlane p X₀.B) (evalPlane q B₁ • evalPlaneDeriv F_i q) q := by
    simpa only [← hB] using hasFDerivAt_evalPlane_mul_zero (G := B₁) hq
  have hfd : HasFDerivAt X₀.eval ((evalPlane q A₁ • evalPlaneDeriv F_i q).prod
      (evalPlane q B₁ • evalPlaneDeriv F_i q)) q := by
    simpa only [show X₀.eval = fun p ↦ (evalPlane p X₀.A, evalPlane p X₀.B) from
      funext (PlanarPolyVF.eval_def X₀)] using hfdA.prodMk hfdB
  rw [hfd.fderiv]; ext z
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply,
    smul_apply, smul_eq_mul, Submodule.mem_span_singleton]
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨evalPlaneDeriv F_i q v, hv ▸ Prod.ext (by simp [mul_comm])
    (by simp [mul_comm])⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  have hnorm := prod_sq_add_sq_ne_zero hgrad
  refine ⟨(c * (polyGrad F_i q).1 / ((polyGrad F_i q).1 ^ 2 + (polyGrad F_i q).2 ^ 2),
      c * (polyGrad F_i q).2 / ((polyGrad F_i q).1 ^ 2 + (polyGrad F_i q).2 ^ 2)), hc ▸ ?_⟩
  apply Prod.ext <;> simp only [evalPlaneDeriv_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    field_simp [hnorm]

/-- For `X₀ = (F_i * A₁, F_i * B₁)` at a smooth point `q ∈ V(F_i)`, the projection residual
`u - fastFiberProj F_i (A₁(q), B₁(q)) q u` lies in `range (fderiv ℝ X₀.eval q)`. -/
theorem sub_fastFiberProj_mem_fderiv_range (X₀ : PlanarPolyVF)
    (F_i A₁ B₁ : MvPolynomial (Fin 2) ℝ) (hA : X₀.A = F_i * A₁) (hB : X₀.B = F_i * B₁)
    {q : ℝ × ℝ} (hq : evalPlane q F_i = 0) (hgrad : polyGrad F_i q ≠ 0) (u : ℝ × ℝ) :
    u - fastFiberProj F_i (evalPlane q A₁, evalPlane q B₁) q u ∈
      LinearMap.range (fderiv ℝ X₀.eval q).toLinearMap := by
  rw [range_fderiv_eq_span_of_common_factor X₀ F_i A₁ B₁ hA hB hq hgrad]
  exact sub_fastFiberProj_mem_span F_i _ q u

/-- Uniqueness of the oblique fast-fiber projection onto `polyTangentLine F_i q` whenever
`evalPlaneDeriv F_i q w ≠ 0`. -/
theorem fastFiberProj_unique {F_i : MvPolynomial (Fin 2) ℝ} {w q u v : ℝ × ℝ}
    (hw : evalPlaneDeriv F_i q w ≠ 0) (hv : v ∈ polyTangentLine F_i q)
    (hsub : u - v ∈ Submodule.span ℝ {w}) : v = fastFiberProj F_i w q u := by
  rw [polyTangentLine_eq_ker_evalPlaneDeriv (polyGrad_ne_zero_of_evalPlaneDeriv_ne_zero hw),
    LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hsub
  have hc_eq : c = evalPlaneDeriv F_i q u / evalPlaneDeriv F_i q w := (eq_div_iff hw).mpr (by
    simpa [map_smul, smul_eq_mul, map_sub, hv, sub_zero] using congrArg (evalPlaneDeriv F_i q) hc)
  rw [fastFiberProj_apply, ← hc_eq]; exact (show u - c • w = v by rw [hc]; abel).symm

/-- `fastFiberProj` acts as the identity on vectors already tangent to `V(F_i)` at `q`. -/
theorem fastFiberProj_eq_self {F_i : MvPolynomial (Fin 2) ℝ} {w q u : ℝ × ℝ}
    (hw : evalPlaneDeriv F_i q w ≠ 0) (hu : u ∈ polyTangentLine F_i q) :
    fastFiberProj F_i w q u = u :=
  (fastFiberProj_unique hw hu (by rw [sub_self]; exact Submodule.zero_mem _)).symm

private lemma contDiff_evalPlaneDeriv_apply (F_i : MvPolynomial (Fin 2) ℝ) {n : ℕ∞ω}
    {U : Set (ℝ × ℝ)} {f : (ℝ × ℝ) → ℝ × ℝ} (hf : ContDiffOn ℝ n f U) :
    ContDiffOn ℝ n (fun q ↦ evalPlaneDeriv F_i q (f q)) U := by
  rw [show (fun q ↦ evalPlaneDeriv F_i q (f q)) = fun q ↦ evalPlane q (MvPolynomial.pderiv 0 F_i) *
      (f q).1 + evalPlane q (MvPolynomial.pderiv 1 F_i) * (f q).2 from
    funext fun q ↦ by simp [evalPlaneDeriv_apply, polyGrad_def]]
  exact ((contDiff_evalPlane _ n).contDiffOn.mul (contDiffOn_fst.comp hf (mapsTo_univ _ _))).add
    ((contDiff_evalPlane _ n).contDiffOn.mul (contDiffOn_snd.comp hf (mapsTo_univ _ _)))

/-- Regularity (`C^n` for any `n : ℕ∞ω`, including `n = ⊤`) of `fastFiberProj` on any set `U`
where `w` and `X₁` are `C^n` and `w` is nowhere tangent to `V(F_i)`. -/
theorem fastFiberProj_contDiffOn (F_i : MvPolynomial (Fin 2) ℝ) {n : ℕ∞ω}
    {w X₁ : (ℝ × ℝ) → ℝ × ℝ} {U : Set (ℝ × ℝ)}
    (hw : ContDiffOn ℝ n w U) (hX₁ : ContDiffOn ℝ n X₁ U)
    (htrans : ∀ q ∈ U, evalPlaneDeriv F_i q (w q) ≠ 0) :
    ContDiffOn ℝ n (fun q ↦ fastFiberProj F_i (w q) q (X₁ q)) U := by
  rw [show (fun q ↦ fastFiberProj F_i (w q) q (X₁ q)) = fun q ↦ X₁ q -
      (evalPlaneDeriv F_i q (X₁ q) / evalPlaneDeriv F_i q (w q)) • w q from
    funext fun q ↦ fastFiberProj_apply F_i (w q) q (X₁ q)]
  exact hX₁.sub (((contDiff_evalPlaneDeriv_apply F_i hX₁).div
    (contDiff_evalPlaneDeriv_apply F_i hw) htrans).smul hw)

/-- Failure of oblique projection at fast tangency: when `w` is
tangent to `V(F_i)` at `q` while `u` is transverse, no oblique projection of `u` onto
`polyTangentLine F_i q` along `w` exists. -/
theorem not_exists_obliqueProj_of_tangent {F_i : MvPolynomial (Fin 2) ℝ} {w q u : ℝ × ℝ}
    (hw : evalPlaneDeriv F_i q w = 0) (hu : evalPlaneDeriv F_i q u ≠ 0) :
    ¬ ∃ v ∈ polyTangentLine F_i q, u - v ∈ Submodule.span ℝ {w} := by
  rintro ⟨v, hv, hsub⟩
  rw [polyTangentLine_eq_ker_evalPlaneDeriv (polyGrad_ne_zero_of_evalPlaneDeriv_ne_zero hu),
    LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hsub
  have hev := congrArg (evalPlaneDeriv F_i q) hc
  rw [map_smul, smul_eq_mul, hw, mul_zero, map_sub, hv, sub_zero] at hev
  exact hu hev.symm

/-! ### 2. Stratified vector fields, singular canards, and `prop_singular_canards` -/

/-- A stratified vector field assigns to each stratum `S a` a
`C^∞` tangent vector field `v a` on `S a`. -/
def IsStratifiedVectorField {α : Type*} (S : α → Set (ℝ × ℝ)) (dim : α → ℕ)
    (v : α → (ℝ × ℝ) → ℝ × ℝ) : Prop :=
  ∀ a, Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ) ⊤ (dim a) (S a) ∧
    (∀ q ∈ S a, v a q ∈ tangentSubspace2 (S a) q) ∧ ContDiffOn ℝ ⊤ (v a) (S a)

/-- Defining characterization of `IsStratifiedVectorField`. -/
theorem isStratifiedVectorField_def {α : Type*} (S : α → Set (ℝ × ℝ)) (dim : α → ℕ)
    (v : α → (ℝ × ℝ) → ℝ × ℝ) :
    IsStratifiedVectorField S dim v =
      ∀ a, Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ) ⊤ (dim a) (S a) ∧
        (∀ q ∈ S a, v a q ∈ tangentSubspace2 (S a) q) ∧ ContDiffOn ℝ ⊤ (v a) (S a) := by rfl

/-- Unfolding `IsStratifiedVectorField`. -/
@[simp]
theorem isStratifiedVectorField_iff {α : Type*} (S : α → Set (ℝ × ℝ)) (dim : α → ℕ)
    (v : α → (ℝ × ℝ) → ℝ × ℝ) :
    IsStratifiedVectorField S dim v ↔
      ∀ a, Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ) ⊤ (dim a) (S a) ∧
        (∀ q ∈ S a, v a q ∈ tangentSubspace2 (S a) q) ∧ ContDiffOn ℝ ⊤ (v a) (S a) := by rfl

/-- A singular canard along `S ⊆ ℝ²` through `p_s` for `v` is an
integral curve of `v` remaining in `S` on `(-δ, δ)` with `γ 0 = p_s` and `v p_s ≠ 0`. -/
def IsSingularCanard (S : Set (ℝ × ℝ)) (p_s : ℝ × ℝ) (v : (ℝ × ℝ) → ℝ × ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ γ : ℝ → ℝ × ℝ, γ 0 = p_s ∧ Set.MapsTo γ (Set.Ioo (-δ) δ) S ∧
    IsIntegralCurveOn γ (fun _ ↦ v) (Set.Ioo (-δ) δ) ∧ v p_s ≠ 0

/-- Defining characterization of `IsSingularCanard`. -/
theorem isSingularCanard_def (S : Set (ℝ × ℝ)) (p_s : ℝ × ℝ) (v : (ℝ × ℝ) → ℝ × ℝ) :
    IsSingularCanard S p_s v =
      (∃ δ : ℝ, 0 < δ ∧ ∃ γ : ℝ → ℝ × ℝ, γ 0 = p_s ∧ Set.MapsTo γ (Set.Ioo (-δ) δ) S ∧
        IsIntegralCurveOn γ (fun _ ↦ v) (Set.Ioo (-δ) δ) ∧ v p_s ≠ 0) := by rfl

/-- Unfolding `IsSingularCanard`. -/
@[simp]
theorem isSingularCanard_iff (S : Set (ℝ × ℝ)) (p_s : ℝ × ℝ) (v : (ℝ × ℝ) → ℝ × ℝ) :
    IsSingularCanard S p_s v ↔
      ∃ δ : ℝ, 0 < δ ∧ ∃ γ : ℝ → ℝ × ℝ, γ 0 = p_s ∧ Set.MapsTo γ (Set.Ioo (-δ) δ) S ∧
        IsIntegralCurveOn γ (fun _ ↦ v) (Set.Ioo (-δ) δ) ∧ v p_s ≠ 0 := by rfl

/-- Monotonicity of `IsSingularCanard` in the ambient invariant set `S`. -/
theorem IsSingularCanard.mono {S₁ S₂ : Set (ℝ × ℝ)} {p_s : ℝ × ℝ} {v : (ℝ × ℝ) → ℝ × ℝ}
    (hS : S₁ ⊆ S₂) (h : IsSingularCanard S₁ p_s v) : IsSingularCanard S₂ p_s v := by
  rcases h with ⟨δ, hδ, γ, h0, hmaps, hic, hne⟩
  exact ⟨δ, hδ, γ, h0, hmaps.mono_right hS, hic, hne⟩

/-- Congruence of `IsSingularCanard` for vector fields agreeing on `S`. -/
theorem IsSingularCanard.congr_set {S : Set (ℝ × ℝ)} {p_s : ℝ × ℝ} {v₁ v₂ : (ℝ × ℝ) → ℝ × ℝ}
    (hp : p_s ∈ S) (heq : Set.EqOn v₁ v₂ S) (h : IsSingularCanard S p_s v₁) :
    IsSingularCanard S p_s v₂ := by
  rcases h with ⟨δ, hδ, γ, h0, hmaps, hic, hne⟩
  refine ⟨δ, hδ, γ, h0, hmaps, fun t ht ↦ ?_, by rwa [← heq hp]⟩
  simpa only [← heq (hmaps ht)] using hic t ht

/-- A singular canard has `HasDerivAt γ (v p_s) 0` and nonzero speed `deriv γ 0 = v p_s ≠ 0`. -/
theorem IsSingularCanard.exists_deriv_zero_ne_zero {S : Set (ℝ × ℝ)} {p_s : ℝ × ℝ}
    {v : (ℝ × ℝ) → ℝ × ℝ} (h : IsSingularCanard S p_s v) :
    ∃ γ : ℝ → ℝ × ℝ, γ 0 = p_s ∧ HasDerivAt γ (v p_s) 0 ∧ deriv γ 0 = v p_s ∧ deriv γ 0 ≠ 0 := by
  rcases h with ⟨δ, hδ, γ, h0, _, hic, hne⟩
  have hmem0 : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hd : HasDerivAt γ (v p_s) 0 := by
    simpa only [h0] using (hic 0 hmem0).hasDerivAt (isOpen_Ioo.mem_nhds hmem0)
  exact ⟨γ, h0, hd, hd.deriv, hd.deriv.symm ▸ hne⟩

/-- Reduced vector field on a single curve branch `V(F_i)`: returns `X₁ p_s` at `p_s` and
`fastFiberProj F_i (w q) q (X₁ q)` elsewhere. -/
noncomputable def reducedBranchVF (F_i : MvPolynomial (Fin 2) ℝ)
    (w X₁ : (ℝ × ℝ) → ℝ × ℝ) (p_s q : ℝ × ℝ) : ℝ × ℝ :=
  if q = p_s then X₁ p_s else fastFiberProj F_i (w q) q (X₁ q)

/-- Defining formula for `reducedBranchVF`. -/
theorem reducedBranchVF_def :
    reducedBranchVF = fun (F_i : MvPolynomial (Fin 2) ℝ) (w X₁ : (ℝ × ℝ) → ℝ × ℝ)
        (p_s q : ℝ × ℝ) ↦ if q = p_s then X₁ p_s else fastFiberProj F_i (w q) q (X₁ q) := by
  rfl

/-- Pointwise evaluation formula for `reducedBranchVF`. -/
@[simp]
theorem reducedBranchVF_apply (F_i : MvPolynomial (Fin 2) ℝ)
    (w X₁ : (ℝ × ℝ) → ℝ × ℝ) (p_s q : ℝ × ℝ) :
    reducedBranchVF F_i w X₁ p_s q = if q = p_s then X₁ p_s else
      X₁ q - ((evalPlaneDeriv F_i q (X₁ q) / evalPlaneDeriv F_i q (w q)) • w q) := by rfl

/-- Value of `reducedBranchVF` at the intersection point `p_s`. -/
theorem reducedBranchVF_self (F_i : MvPolynomial (Fin 2) ℝ) (w X₁ : (ℝ × ℝ) → ℝ × ℝ)
    (p_s : ℝ × ℝ) : reducedBranchVF F_i w X₁ p_s p_s = X₁ p_s := by simp

/-- Value of `reducedBranchVF` away from `p_s`. -/
theorem reducedBranchVF_ne (F_i : MvPolynomial (Fin 2) ℝ) (w X₁ : (ℝ × ℝ) → ℝ × ℝ)
    {p_s q : ℝ × ℝ} (hq : q ≠ p_s) :
    reducedBranchVF F_i w X₁ p_s q = fastFiberProj F_i (w q) q (X₁ q) := by simp [hq]

/-- The reduced piecewise vector field `ρ ∘ X₁` on the relaxed stratification. -/
noncomputable def reducedStratifiedVF {N : ℕ} (F : Fin N → MvPolynomial (Fin 2) ℝ)
    (p_s : ℝ × ℝ) (i₀ : Fin N) (w : Fin N → (ℝ × ℝ) → ℝ × ℝ) (X₁ : (ℝ × ℝ) → ℝ × ℝ) :
    RelaxedIndex N i₀ → (ℝ × ℝ) → ℝ × ℝ
  | Sum.inl p => fun q ↦ fastFiberProj (F p.1.1) (w p.1.1 q) q (X₁ q)
  | Sum.inr () => reducedBranchVF (F i₀) (w i₀) X₁ p_s

/-- Defining formula for `reducedStratifiedVF`. -/
theorem reducedStratifiedVF_def {N : ℕ} (F : Fin N → MvPolynomial (Fin 2) ℝ)
    (p_s : ℝ × ℝ) (i₀ : Fin N) (w : Fin N → (ℝ × ℝ) → ℝ × ℝ) (X₁ : (ℝ × ℝ) → ℝ × ℝ) :
    reducedStratifiedVF F p_s i₀ w X₁ =
      Sum.elim (fun p q ↦ fastFiberProj (F p.1.1) (w p.1.1 q) q (X₁ q))
        (fun _ ↦ reducedBranchVF (F i₀) (w i₀) X₁ p_s) := by
  funext a q; rcases a with p | ⟨⟩ <;> rfl

/-- Evaluation of `reducedStratifiedVF` on an off-canard half-branch stratum `Sum.inl p`. -/
theorem reducedStratifiedVF_inl {N : ℕ} (F : Fin N → MvPolynomial (Fin 2) ℝ)
    (p_s : ℝ × ℝ) (i₀ : Fin N) (w : Fin N → (ℝ × ℝ) → ℝ × ℝ) (X₁ : (ℝ × ℝ) → ℝ × ℝ)
    (p : {p : Fin N × Bool // p.1 ≠ i₀}) :
    reducedStratifiedVF F p_s i₀ w X₁ (Sum.inl p) =
      fun q ↦ fastFiberProj (F p.1.1) (w p.1.1 q) q (X₁ q) := by rfl

/-- Pointwise evaluation of `reducedStratifiedVF` on an off-canard stratum `Sum.inl p`. -/
@[simp]
theorem reducedStratifiedVF_inl_apply {N : ℕ} (F : Fin N → MvPolynomial (Fin 2) ℝ)
    (p_s : ℝ × ℝ) (i₀ : Fin N) (w : Fin N → (ℝ × ℝ) → ℝ × ℝ) (X₁ : (ℝ × ℝ) → ℝ × ℝ)
    (p : {p : Fin N × Bool // p.1 ≠ i₀}) (q : ℝ × ℝ) :
    reducedStratifiedVF F p_s i₀ w X₁ (Sum.inl p) q = X₁ q -
      ((evalPlaneDeriv (F p.1.1) q (X₁ q) / evalPlaneDeriv (F p.1.1) q (w p.1.1 q)) •
        w p.1.1 q) := by rfl

/-- Evaluation of `reducedStratifiedVF` on the merged canard stratum `Sum.inr ()`. -/
@[simp]
theorem reducedStratifiedVF_inr {N : ℕ} (F : Fin N → MvPolynomial (Fin 2) ℝ)
    (p_s : ℝ × ℝ) (i₀ : Fin N) (w : Fin N → (ℝ × ℝ) → ℝ × ℝ) (X₁ : (ℝ × ℝ) → ℝ × ℝ) :
    reducedStratifiedVF F p_s i₀ w X₁ (Sum.inr ()) =
      reducedBranchVF (F i₀) (w i₀) X₁ p_s := by rfl

private lemma deriv_param_mem_polyTangentLine {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ}
    {p_s : ℝ × ℝ} (C : LocalTransverseChart F p_s) (i₀ : Fin N)
    {t : ℝ} (ht : t ∈ Set.Ioo (-C.radius i₀) (C.radius i₀)) :
    deriv (C.param i₀) t ∈ polyTangentLine (F i₀) (C.param i₀ t) := by
  rw [polyTangentLine_eq_ker_evalPlaneDeriv
    (C.polyGrad_ne_zero_of_mem_curveSet (C.param_mapsTo i₀ ht)), LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe]
  have hI : Set.Ioo (-C.radius i₀) (C.radius i₀) ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  have hdiff : DifferentiableAt ℝ (C.param i₀) t :=
    ((C.param_contDiff i₀ t ht).differentiableWithinAt (by simp)).differentiableAt hI
  exact ((hasFDerivAt_evalPlane (F i₀) (C.param i₀ t)).comp_hasDerivAt t hdiff.hasDerivAt).unique
    ((hasDerivAt_const t 0).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hI fun s hs ↦ (C.param_mapsTo i₀ hs).1))

private lemma tangent_smul_deriv_eq {f : MvPolynomial (Fin 2) ℝ} {q d v : ℝ × ℝ}
    (hgrad : polyGrad f q ≠ 0) (hd : d ≠ 0) (hd_tan : d ∈ polyTangentLine f q)
    (hv_tan : v ∈ polyTangentLine f q) :
    ((v.1 * d.1 + v.2 * d.2) / (d.1 ^ 2 + d.2 ^ 2)) • d = v := by
  have hτ : polyTangentVec f q ≠ 0 := (polyTangentVec_ne_zero_iff f q).mpr hgrad
  rw [polyTangentLine_def, Submodule.mem_span_singleton] at hd_tan hv_tan
  obtain ⟨a, rfl⟩ := hd_tan; obtain ⟨b, rfl⟩ := hv_tan
  have ha : a ≠ 0 := fun ha0 ↦ hd (by simp [ha0])
  have hsq := prod_sq_add_sq_ne_zero hτ
  apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp [ha, hsq]

/-- Localized core of `\label{prop:singular_canards}`: if `v` is continuous and tangent to
`V(F i₀)` along `V ∩ C.curveSet i₀` for an open neighborhood `V` of `p_s`, and `v p_s ≠ 0`, then
`v` admits a singular canard in `V ∩ C.curveSet i₀`. -/
theorem prop_singular_canards_local {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ} {p_s : ℝ × ℝ}
    (C : LocalTransverseChart F p_s) (i₀ : Fin N) {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hpV : p_s ∈ V) {v : (ℝ × ℝ) → ℝ × ℝ} (hv_ne : v p_s ≠ 0)
    (hv_tan : ∀ q ∈ V ∩ C.curveSet i₀, v q ∈ polyTangentLine (F i₀) q)
    (hv_cont : ContinuousOn v (V ∩ C.curveSet i₀)) :
    IsSingularCanard (V ∩ C.curveSet i₀) p_s v := by
  let r := C.radius i₀; have hr : 0 < r := C.radius_pos i₀
  let I : Set ℝ := Set.Ioo (-r) r; have h0I : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr hr, hr⟩
  have hφ_cont : ContinuousOn (C.param i₀) I := (C.param_contDiff i₀).continuousOn
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp
    (((hφ_cont 0 h0I).continuousAt (isOpen_Ioo.mem_nhds h0I)).preimage_mem_nhds
      (by rw [C.param_zero i₀]; exact hV.mem_nhds hpV))
  let r' := min r r₁; let I' : Set ℝ := Set.Ioo (-r') r'; have hr' : 0 < r' := lt_min hr hr₁_pos
  have hI'_sub_I : I' ⊆ I := Set.Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hI'_sub_V : ∀ t ∈ I', C.param i₀ t ∈ V := fun t ht ↦ hr₁_sub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) ht.1,
      lt_of_lt_of_le ht.2 (min_le_right _ _)⟩)
  have hd_cont : ContinuousOn (deriv (C.param i₀)) I' :=
    ((C.param_contDiff i₀).continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).mono hI'_sub_I
  have hu_cont : ContinuousOn (fun t ↦ v (C.param i₀ t)) I' := hv_cont.comp
    (hφ_cont.mono hI'_sub_I) fun t ht ↦ ⟨hI'_sub_V t ht, C.param_mapsTo i₀ (hI'_sub_I ht)⟩
  let g : ℝ → ℝ := fun t ↦ ((v (C.param i₀ t)).1 * (deriv (C.param i₀) t).1 +
    (v (C.param i₀ t)).2 * (deriv (C.param i₀) t).2) /
    ((deriv (C.param i₀) t).1 ^ 2 + (deriv (C.param i₀) t).2 ^ 2)
  have hg_cont : ContinuousOn g I' :=
    (((continuous_fst.comp_continuousOn hu_cont).mul (continuous_fst.comp_continuousOn hd_cont)).add
      ((continuous_snd.comp_continuousOn hu_cont).mul
        (continuous_snd.comp_continuousOn hd_cont))).div
      (((continuous_fst.comp_continuousOn hd_cont).pow 2).add
        ((continuous_snd.comp_continuousOn hd_cont).pow 2)) fun t ht h0 ↦
      prod_sq_add_sq_ne_zero (C.param_deriv_ne_zero i₀ t (hI'_sub_I ht)) h0
  obtain ⟨α, hα_cont, hα_zero, hα_ic⟩ := ODE.exists_isIntegralCurveAt_of_continuousAt
    (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hr', hr'⟩) hg_cont 0
  have hI'_nhds : I' ∈ 𝓝 (α 0) := by
    rw [hα_zero]; exact isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hr', hr'⟩
  have hpre : ∀ᶠ t in 𝓝 (0 : ℝ), α t ∈ I' :=
    (hα_cont.continuousAt (x := 0)).preimage_mem_nhds hI'_nhds
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff_ball.mp (hpre.and hα_ic)
  refine ⟨δ, hδ_pos, C.param i₀ ∘ α, by simp [hα_zero, C.param_zero i₀], fun t ht ↦ ?_,
    fun t ht ↦ ?_, hv_ne⟩
  · have hmem : t ∈ Metric.ball (0 : ℝ) δ := by
      simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using ht
    exact ⟨hI'_sub_V (α t) (hδ_ball t hmem).1, C.param_mapsTo i₀ (hI'_sub_I (hδ_ball t hmem).1)⟩
  · have hmem : t ∈ Metric.ball (0 : ℝ) δ := by
      simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using ht
    obtain ⟨hαt_I', hαt_deriv⟩ := hδ_ball t hmem
    have hαt_I := hI'_sub_I hαt_I'
    have hφ_diff : DifferentiableAt ℝ (C.param i₀) (α t) :=
      ((C.param_contDiff i₀ (α t) hαt_I).differentiableWithinAt (by simp)).differentiableAt
        (isOpen_Ioo.mem_nhds hαt_I)
    have hcomp := hφ_diff.hasDerivAt.scomp t hαt_deriv
    have hmem_V : C.param i₀ (α t) ∈ V ∩ C.curveSet i₀ :=
      ⟨hI'_sub_V (α t) hαt_I', C.param_mapsTo i₀ hαt_I⟩
    rw [tangent_smul_deriv_eq (C.polyGrad_ne_zero_of_mem_curveSet hmem_V.2)
      (C.param_deriv_ne_zero i₀ (α t) hαt_I) (deriv_param_mem_polyTangentLine C i₀ hαt_I)
      (hv_tan (C.param i₀ (α t)) hmem_V)] at hcomp
    exact hcomp.hasDerivWithinAt

/-- Global-branch version of `\label{prop:singular_canards}`: if `v` is continuous and tangent to
`V(F i₀)` along `C.curveSet i₀` with `v p_s ≠ 0`, then `IsSingularCanard (C.curveSet i₀) p_s v`. -/
theorem prop_singular_canards_of_tangent_continuousOn {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ}
    {p_s : ℝ × ℝ} (C : LocalTransverseChart F p_s) (i₀ : Fin N) {v : (ℝ × ℝ) → ℝ × ℝ}
    (hv_ne : v p_s ≠ 0) (hv_tan : ∀ q ∈ C.curveSet i₀, v q ∈ polyTangentLine (F i₀) q)
    (hv_cont : ContinuousOn v (C.curveSet i₀)) : IsSingularCanard (C.curveSet i₀) p_s v :=
  (prop_singular_canards_local C i₀ isOpen_univ (Set.mem_univ p_s) hv_ne
    (fun q hq ↦ hv_tan q hq.2) (by simpa using hv_cont)).mono Set.inter_subset_right

/-- **Proposition `\label{prop:singular_canards}`**: if `v` is a stratified vector field on
`C.relaxedStrata i₀` with `v (Sum.inr ()) p_s ≠ 0`, then `v (Sum.inr ())` admits a singular
canard along `C.curveSet i₀`. -/
theorem prop_singular_canards {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ} {p_s : ℝ × ℝ}
    (C : LocalTransverseChart F p_s) (i₀ : Fin N) (v : RelaxedIndex N i₀ → (ℝ × ℝ) → ℝ × ℝ)
    (hv_strat : IsStratifiedVectorField (C.relaxedStrata i₀) relaxedDim v)
    (hv_ne : v (Sum.inr ()) p_s ≠ 0) : IsSingularCanard (C.curveSet i₀) p_s (v (Sum.inr ())) := by
  obtain ⟨_, hv_tan, hv_cd⟩ := hv_strat (Sum.inr ())
  refine prop_singular_canards_of_tangent_continuousOn C i₀ hv_ne (fun q hq ↦ ?_) hv_cd.continuousOn
  rw [← submanifoldTangentSubspace_zeroLocus_inter_open (C.isOpen_branchOpen i₀)
    (fun _ hp ↦ C.polyGrad_ne_zero_of_mem_curveSet hp) hq]
  exact hv_tan q hq

/-- Corollary of `prop_singular_canards` for `reducedStratifiedVF`. -/
theorem prop_singular_canards_reducedStratifiedVF {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ}
    {p_s : ℝ × ℝ} (C : LocalTransverseChart F p_s) (i₀ : Fin N)
    (w : Fin N → (ℝ × ℝ) → ℝ × ℝ) (X₁ : (ℝ × ℝ) → ℝ × ℝ)
    (hv_strat : IsStratifiedVectorField (C.relaxedStrata i₀) relaxedDim
      (reducedStratifiedVF F p_s i₀ w X₁)) (hX₁_ne : X₁ p_s ≠ 0) :
    IsSingularCanard (C.curveSet i₀) p_s (reducedBranchVF (F i₀) (w i₀) X₁ p_s) := by
  simpa [reducedStratifiedVF_inr] using prop_singular_canards C i₀
    (reducedStratifiedVF F p_s i₀ w X₁) hv_strat (by simpa [reducedStratifiedVF_inr] using hX₁_ne)

/-! ### 3. Sharp `prop_mult_sharp`, `lm_condition_sharp`, and counterexamples -/

private lemma exists_open_nhd_contDiffOn_nat {n : ℕ} {f : (ℝ × ℝ) → ℝ × ℝ} {p_s : ℝ × ℝ}
    (hf : ContDiffAt ℝ ⊤ f p_s) : ∃ U : Set (ℝ × ℝ), IsOpen U ∧ p_s ∈ U ∧ ContDiffOn ℝ n f U := by
  obtain ⟨u, hu_nhds, hu_cd⟩ :=
    (hf.of_le (mod_cast le_top : (n : ℕ∞ω) ≤ ⊤)).contDiffOn le_rfl (by simp)
  obtain ⟨U, hUu, hU_open, hpU⟩ := mem_nhds_iff.mp hu_nhds
  exact ⟨U, hU_open, hpU, hu_cd.mono hUu⟩

private lemma prop_mult_sharp_core {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ} {p_s : ℝ × ℝ}
    (C : LocalTransverseChart F p_s) (i₀ : Fin N) (X₀ : PlanarPolyVF)
    (A₁ B₁ : MvPolynomial (Fin 2) ℝ) (hA : X₀.A = F i₀ * A₁) (hB : X₀.B = F i₀ * B₁)
    (w X₁ : (ℝ × ℝ) → ℝ × ℝ) {U₀ : Set (ℝ × ℝ)} (hU₀ : IsOpen U₀) (hpU₀ : p_s ∈ U₀)
    (hw_cont : ContinuousOn w U₀) (hX₁_cont : ContinuousOn X₁ U₀)
    (hw_trans : evalPlaneDeriv (F i₀) p_s (w p_s) ≠ 0) (hX₁_ne : X₁ p_s ≠ 0)
    (hX₁_tan : wedge2 (X₁ p_s) (polyTangentVec (F i₀) p_s) = 0)
    (halign : ∀ q ∈ ((U₀ ∩ C.curveSet i₀) \ {p_s}),
      ∃ c : ℝ, c ≠ 0 ∧ (evalPlane q A₁, evalPlane q B₁) = c • w q) :
    ∃ V : Set (ℝ × ℝ), V ⊆ U₀ ∩ C.branchOpen i₀ ∧ IsOpen V ∧ p_s ∈ V ∧
      (∀ q ∈ V, evalPlaneDeriv (F i₀) q (w q) ≠ 0) ∧
      (let v := reducedBranchVF (F i₀) (fun q ↦ (evalPlane q A₁, evalPlane q B₁)) X₁ p_s
      Set.EqOn v (fun q ↦ fastFiberProj (F i₀) (w q) q (X₁ q)) (V ∩ C.curveSet i₀) ∧
      (∀ q ∈ ((V ∩ C.curveSet i₀) \ {p_s}),
        X₁ q - v q ∈ LinearMap.range (fderiv ℝ X₀.eval q).toLinearMap) ∧
      (∀ q ∈ V ∩ C.curveSet i₀, v q ∈ polyTangentLine (F i₀) q) ∧
      IsSingularCanard (C.curveSet i₀) p_s v) := by
  let denom : (ℝ × ℝ) → ℝ := fun q ↦ evalPlaneDeriv (F i₀) q (w q)
  have hdenom_cont : ContinuousOn denom U₀ := by
    rw [show denom = fun q ↦ evalPlane q (MvPolynomial.pderiv 0 (F i₀)) * (w q).1 +
        evalPlane q (MvPolynomial.pderiv 1 (F i₀)) * (w q).2 from
      funext fun q ↦ by simp [denom, evalPlaneDeriv_apply, polyGrad_def]]
    exact ((continuous_evalPlane _).continuousOn.mul (continuous_fst.comp_continuousOn hw_cont)).add
      ((continuous_evalPlane _).continuousOn.mul (continuous_snd.comp_continuousOn hw_cont))
  obtain ⟨W, hW_sub, hW_open, hpW⟩ := mem_nhds_iff.mp
    (((hdenom_cont p_s hpU₀).continuousAt (hU₀.mem_nhds hpU₀)).eventually_ne hw_trans)
  let V := U₀ ∩ C.branchOpen i₀ ∩ W
  have hV_open : IsOpen V := (hU₀.inter (C.isOpen_branchOpen i₀)).inter hW_open
  have hpV : p_s ∈ V := ⟨⟨hpU₀, C.mem_branchOpen i₀⟩, hpW⟩
  have hV_trans : ∀ q ∈ V, evalPlaneDeriv (F i₀) q (w q) ≠ 0 := fun q hq ↦ hW_sub hq.2
  let v := reducedBranchVF (F i₀) (fun q ↦ (evalPlane q A₁, evalPlane q B₁)) X₁ p_s
  let vS := fun q ↦ fastFiberProj (F i₀) (w q) q (X₁ q)
  have hv_eq : Set.EqOn v vS (V ∩ C.curveSet i₀) := fun q ⟨hqV, hqC⟩ ↦ by
    by_cases hqp : q = p_s
    · subst q
      dsimp only [v, vS]
      rw [reducedBranchVF_self]
      exact (fastFiberProj_eq_self hw_trans ((wedge2_polyTangentVec_eq_zero_iff
        (polyGrad_ne_zero_of_evalPlaneDeriv_ne_zero hw_trans) (X₁ p_s)).mp hX₁_tan)).symm
    · dsimp only [v, vS]
      rw [reducedBranchVF_ne _ _ _ hqp]
      obtain ⟨c, hc, hcw⟩ := halign q ⟨⟨hqV.1.1, hqC⟩, hqp⟩
      rw [hcw, fastFiberProj_smul hc]
  have hv_tan : ∀ q ∈ V ∩ C.curveSet i₀, v q ∈ polyTangentLine (F i₀) q := fun q hq ↦ by
    rw [hv_eq hq]; exact fastFiberProj_mem_polyTangentLine (hV_trans q hq.1) (X₁ q)
  have hwV : ContinuousOn w V := hw_cont.mono fun q hq ↦ hq.1.1
  have hX₁V : ContinuousOn X₁ V := hX₁_cont.mono fun q hq ↦ hq.1.1
  have hv_cont : ContinuousOn v (V ∩ C.curveSet i₀) :=
    ((fastFiberProj_contDiffOn (F i₀) (n := 0) (U := V)
      (contDiffOn_zero.mpr hwV) (contDiffOn_zero.mpr hX₁V) hV_trans).continuousOn.mono
      Set.inter_subset_left).congr hv_eq
  refine ⟨V, fun _ hq ↦ hq.1, hV_open, hpV, hV_trans, hv_eq, fun q hq ↦ ?_, hv_tan,
    (prop_singular_canards_local C i₀ hV_open hpV (by simpa [v] using hX₁_ne) hv_tan
      hv_cont).mono Set.inter_subset_right⟩
  rw [reducedBranchVF_ne _ _ _ hq.2]
  exact sub_fastFiberProj_mem_fderiv_range X₀ (F i₀) A₁ B₁ hA hB hq.1.2.1
    (C.polyGrad_ne_zero_of_mem_curveSet hq.1.2) (X₁ q)

/-- **Sharp `\label{prop:mult}` (`ContDiffOn ℝ ⊤` version)**: assuming fast-foliation
transversality at `p_s` along `w` proportional to `(A₁, B₁)` along `C.curveSet i₀ \ {p_s}`, the
reduced field agrees on `V ∩ C.curveSet i₀` with a `C^∞` field on `V` and yields a canard. -/
theorem prop_mult_sharp {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ} {p_s : ℝ × ℝ}
    (C : LocalTransverseChart F p_s) (i₀ : Fin N) (X₀ : PlanarPolyVF)
    (A₁ B₁ : MvPolynomial (Fin 2) ℝ) (hA : X₀.A = F i₀ * A₁) (hB : X₀.B = F i₀ * B₁)
    (w X₁ : (ℝ × ℝ) → ℝ × ℝ) {U₀ : Set (ℝ × ℝ)} (hU₀ : IsOpen U₀) (hpU₀ : p_s ∈ U₀)
    (hw_cd : ContDiffOn ℝ ⊤ w U₀) (hX₁_cd : ContDiffOn ℝ ⊤ X₁ U₀)
    (hw_trans : evalPlaneDeriv (F i₀) p_s (w p_s) ≠ 0) (hX₁_ne : X₁ p_s ≠ 0)
    (hX₁_tan : wedge2 (X₁ p_s) (polyTangentVec (F i₀) p_s) = 0)
    (halign : ∀ q ∈ ((U₀ ∩ C.curveSet i₀) \ {p_s}),
      ∃ c : ℝ, c ≠ 0 ∧ (evalPlane q A₁, evalPlane q B₁) = c • w q) :
    ∃ V : Set (ℝ × ℝ), V ⊆ U₀ ∩ C.branchOpen i₀ ∧ IsOpen V ∧ p_s ∈ V ∧
      ContDiffOn ℝ ⊤ (fun q ↦ fastFiberProj (F i₀) (w q) q (X₁ q)) V ∧
      (let v := reducedBranchVF (F i₀) (fun q ↦ (evalPlane q A₁, evalPlane q B₁)) X₁ p_s
      Set.EqOn v (fun q ↦ fastFiberProj (F i₀) (w q) q (X₁ q)) (V ∩ C.curveSet i₀) ∧
      (∀ q ∈ ((V ∩ C.curveSet i₀) \ {p_s}),
        X₁ q - v q ∈ LinearMap.range (fderiv ℝ X₀.eval q).toLinearMap) ∧
      (∀ q ∈ V ∩ C.curveSet i₀, v q ∈ polyTangentLine (F i₀) q) ∧
      IsSingularCanard (C.curveSet i₀) p_s v) := by
  obtain ⟨V, hV_sub, hV_open, hpV, hV_trans, hv_eq, hv_range, hv_tan, hcan⟩ :=
    prop_mult_sharp_core C i₀ X₀ A₁ B₁ hA hB w X₁ hU₀ hpU₀ hw_cd.continuousOn
      hX₁_cd.continuousOn hw_trans hX₁_ne hX₁_tan halign
  exact ⟨V, hV_sub, hV_open, hpV, fastFiberProj_contDiffOn (F i₀)
    (hw_cd.mono fun q hq ↦ (hV_sub hq).1) (hX₁_cd.mono fun q hq ↦ (hV_sub hq).1) hV_trans,
    hv_eq, hv_range, hv_tan, hcan⟩

/-- **Sharp `\label{prop:mult}` (`ContDiffAt ℝ ⊤` version)**: yields an open neighborhood `V` of
`p_s`, `C^n` regularity on `V_n ⊆ V` for every `n : ℕ`, and `IsSingularCanard`. -/
theorem prop_mult_sharp_of_contDiffAt {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ} {p_s : ℝ × ℝ}
    (C : LocalTransverseChart F p_s) (i₀ : Fin N) (X₀ : PlanarPolyVF)
    (A₁ B₁ : MvPolynomial (Fin 2) ℝ) (hA : X₀.A = F i₀ * A₁) (hB : X₀.B = F i₀ * B₁)
    (w X₁ : (ℝ × ℝ) → ℝ × ℝ) {U₀ : Set (ℝ × ℝ)} (hU₀ : IsOpen U₀) (hpU₀ : p_s ∈ U₀)
    (hw_cd : ContDiffAt ℝ ⊤ w p_s) (hX₁_cd : ContDiffAt ℝ ⊤ X₁ p_s)
    (hw_trans : evalPlaneDeriv (F i₀) p_s (w p_s) ≠ 0) (hX₁_ne : X₁ p_s ≠ 0)
    (hX₁_tan : wedge2 (X₁ p_s) (polyTangentVec (F i₀) p_s) = 0)
    (halign : ∀ q ∈ ((U₀ ∩ C.curveSet i₀) \ {p_s}),
      ∃ c : ℝ, c ≠ 0 ∧ (evalPlane q A₁, evalPlane q B₁) = c • w q) :
    ∃ V : Set (ℝ × ℝ), V ⊆ U₀ ∩ C.branchOpen i₀ ∧ IsOpen V ∧ p_s ∈ V ∧
      (∀ n : ℕ, ∃ V_n : Set (ℝ × ℝ), V_n ⊆ V ∧ IsOpen V_n ∧ p_s ∈ V_n ∧
        ContDiffOn ℝ n (fun q ↦ fastFiberProj (F i₀) (w q) q (X₁ q)) V_n) ∧
      (let v := reducedBranchVF (F i₀) (fun q ↦ (evalPlane q A₁, evalPlane q B₁)) X₁ p_s
      Set.EqOn v (fun q ↦ fastFiberProj (F i₀) (w q) q (X₁ q)) (V ∩ C.curveSet i₀) ∧
      (∀ q ∈ ((V ∩ C.curveSet i₀) \ {p_s}),
        X₁ q - v q ∈ LinearMap.range (fderiv ℝ X₀.eval q).toLinearMap) ∧
      (∀ q ∈ V ∩ C.curveSet i₀, v q ∈ polyTangentLine (F i₀) q) ∧
      IsSingularCanard (C.curveSet i₀) p_s v) := by
  obtain ⟨Uw, hUw_open, hpUw, hw_cd0⟩ := exists_open_nhd_contDiffOn_nat (n := 0) hw_cd
  obtain ⟨UX, hUX_open, hpUX, hX₁_cd0⟩ := exists_open_nhd_contDiffOn_nat (n := 0) hX₁_cd
  obtain ⟨V, hV_sub, hV_open, hpV, hV_trans, hv_eq, hv_range, hv_tan, hcan⟩ :=
    prop_mult_sharp_core C i₀ X₀ A₁ B₁ hA hB w X₁ ((hU₀.inter hUw_open).inter hUX_open)
      ⟨⟨hpU₀, hpUw⟩, hpUX⟩ (hw_cd0.continuousOn.mono fun q hq ↦ hq.1.2)
      (hX₁_cd0.continuousOn.mono fun q hq ↦ hq.2) hw_trans hX₁_ne hX₁_tan
      (fun q hq ↦ halign q ⟨⟨hq.1.1.1.1, hq.1.2⟩, hq.2⟩)
  refine ⟨V, fun q hq ↦ ⟨(hV_sub hq).1.1.1, (hV_sub hq).2⟩, hV_open, hpV, fun n ↦ ?_,
    hv_eq, hv_range, hv_tan, hcan⟩
  obtain ⟨Uwn, hUwn_open, hpUwn, hw_cdn⟩ := exists_open_nhd_contDiffOn_nat (n := n) hw_cd
  obtain ⟨UXn, hUXn_open, hpUXn, hX₁_cdn⟩ := exists_open_nhd_contDiffOn_nat (n := n) hX₁_cd
  exact ⟨V ∩ Uwn ∩ UXn, fun q hq ↦ hq.1.1, (hV_open.inter hUwn_open).inter hUXn_open,
    ⟨⟨hpV, hpUwn⟩, hpUXn⟩, fastFiberProj_contDiffOn (F i₀) (hw_cdn.mono fun q hq ↦ hq.1.2)
      (hX₁_cdn.mono fun q hq ↦ hq.2) (fun q hq ↦ hV_trans q hq.1.1)⟩

/-- **Sharp `\label{lm:condition}` (`ContDiffAt ℝ ⊤` version)**: if `X₀ = (F i₀ * A₁, F i₀ * B₁)`
has a smooth local fast-direction normalization `w` near `p_s` (`(A₁(q), B₁(q)) = c(q) • w(q)` with
`c(q) ≠ 0` along `(U₀ ∩ C.curveSet i₀) \ {p_s}`) that is transverse to `V(F i₀)` at `p_s`, `X₁`
is `C^∞` at `p_s` with `X₁ p_s ≠ 0`, and `X₁ p_s ∧ T_{p_s} V(F i₀) = 0`, then on an open
neighborhood `V ⊆ U₀ ∩ C.branchOpen i₀` of `p_s` the fast-projected vector field is smooth, agrees
with `reducedBranchVF` along `V ∩ C.curveSet i₀`,
  and gives a singular canard along `C.curveSet i₀`. -/
theorem lm_condition_sharp {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ} {p_s : ℝ × ℝ}
    (C : LocalTransverseChart F p_s) (i₀ : Fin N) (X₀ : PlanarPolyVF)
    (A₁ B₁ : MvPolynomial (Fin 2) ℝ) (hA : X₀.A = F i₀ * A₁) (hB : X₀.B = F i₀ * B₁)
    (w X₁ : (ℝ × ℝ) → ℝ × ℝ) {U₀ : Set (ℝ × ℝ)} (hU₀ : IsOpen U₀) (hpU₀ : p_s ∈ U₀)
    (hw_cd : ContDiffAt ℝ ⊤ w p_s) (hX₁_cd : ContDiffAt ℝ ⊤ X₁ p_s)
    (hw_trans : evalPlaneDeriv (F i₀) p_s (w p_s) ≠ 0)
    (hX₁_ne : X₁ p_s ≠ 0) (hX₁_tan : wedge2 (X₁ p_s) (polyTangentVec (F i₀) p_s) = 0)
    (halign : ∀ q ∈ ((U₀ ∩ C.curveSet i₀) \ {p_s}),
      ∃ c : ℝ, c ≠ 0 ∧ (evalPlane q A₁, evalPlane q B₁) = c • w q) :
    ∃ V : Set (ℝ × ℝ), V ⊆ U₀ ∩ C.branchOpen i₀ ∧ IsOpen V ∧ p_s ∈ V ∧
      (∀ n : ℕ, ∃ V_n : Set (ℝ × ℝ), V_n ⊆ V ∧ IsOpen V_n ∧ p_s ∈ V_n ∧
        ContDiffOn ℝ n (fun q ↦ fastFiberProj (F i₀) (w q) q (X₁ q)) V_n) ∧
      (let v := reducedBranchVF (F i₀) (fun q ↦ (evalPlane q A₁, evalPlane q B₁)) X₁ p_s
      Set.EqOn v (fun q ↦ fastFiberProj (F i₀) (w q) q (X₁ q)) (V ∩ C.curveSet i₀) ∧
      (∀ q ∈ ((V ∩ C.curveSet i₀) \ {p_s}),
        X₁ q - v q ∈ LinearMap.range (fderiv ℝ X₀.eval q).toLinearMap) ∧
      (∀ q ∈ V ∩ C.curveSet i₀, v q ∈ polyTangentLine (F i₀) q) ∧
      IsSingularCanard (C.curveSet i₀) p_s v) :=
  prop_mult_sharp_of_contDiffAt C i₀ X₀ A₁ B₁ hA hB w X₁ hU₀ hpU₀ hw_cd hX₁_cd
    hw_trans hX₁_ne hX₁_tan halign

/-- `ContDiffOn ℝ ⊤` version of `lm_condition_sharp`. -/
theorem lm_condition_sharp_contDiffOn {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ} {p_s : ℝ × ℝ}
    (C : LocalTransverseChart F p_s) (i₀ : Fin N) (X₀ : PlanarPolyVF)
    (A₁ B₁ : MvPolynomial (Fin 2) ℝ) (hA : X₀.A = F i₀ * A₁) (hB : X₀.B = F i₀ * B₁)
    (w X₁ : (ℝ × ℝ) → ℝ × ℝ) {U₀ : Set (ℝ × ℝ)} (hU₀ : IsOpen U₀) (hpU₀ : p_s ∈ U₀)
    (hw_cd : ContDiffOn ℝ ⊤ w U₀) (hX₁_cd : ContDiffOn ℝ ⊤ X₁ U₀)
    (hw_trans : evalPlaneDeriv (F i₀) p_s (w p_s) ≠ 0)
    (hX₁_ne : X₁ p_s ≠ 0) (hX₁_tan : wedge2 (X₁ p_s) (polyTangentVec (F i₀) p_s) = 0)
    (halign : ∀ q ∈ ((U₀ ∩ C.curveSet i₀) \ {p_s}),
      ∃ c : ℝ, c ≠ 0 ∧ (evalPlane q A₁, evalPlane q B₁) = c • w q) :
    ∃ V : Set (ℝ × ℝ), V ⊆ U₀ ∩ C.branchOpen i₀ ∧ IsOpen V ∧ p_s ∈ V ∧
      ContDiffOn ℝ ⊤ (fun q ↦ fastFiberProj (F i₀) (w q) q (X₁ q)) V ∧
      (let v := reducedBranchVF (F i₀) (fun q ↦ (evalPlane q A₁, evalPlane q B₁)) X₁ p_s
      Set.EqOn v (fun q ↦ fastFiberProj (F i₀) (w q) q (X₁ q)) (V ∩ C.curveSet i₀) ∧
      (∀ q ∈ ((V ∩ C.curveSet i₀) \ {p_s}),
        X₁ q - v q ∈ LinearMap.range (fderiv ℝ X₀.eval q).toLinearMap) ∧
      (∀ q ∈ V ∩ C.curveSet i₀, v q ∈ polyTangentLine (F i₀) q) ∧
      IsSingularCanard (C.curveSet i₀) p_s v) :=
  prop_mult_sharp C i₀ X₀ A₁ B₁ hA hB w X₁ hU₀ hpU₀ hw_cd hX₁_cd
    hw_trans hX₁_ne hX₁_tan halign

private lemma tendsto_inv_nat_add_one :
    Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- Obstruction: when `X₁(p_s)` is not tangent to `V(F_i)` at a
smooth point `p_s`, `X₁(p_s) ∉ T_{p_s} V(F_i)` and no vector field matching `X₁(p_s)` at `p_s`
admits a singular canard along `V(F_i)` through `p_s`. -/
theorem erratum_fig_connection1 {F_i : MvPolynomial (Fin 2) ℝ} {p_s : ℝ × ℝ}
    (hgrad : polyGrad F_i p_s ≠ 0) {v : (ℝ × ℝ) → ℝ × ℝ}
    (hw : wedge2 (v p_s) (polyTangentVec F_i p_s) ≠ 0) :
    v p_s ∉ polyTangentLine F_i p_s ∧ ¬ IsSingularCanard (zeroLocus F_i) p_s v := by
  refine ⟨by rwa [← wedge2_polyTangentVec_eq_zero_iff hgrad], ?_⟩
  rintro ⟨δ, hδ, γ, h0, hmaps, hic, _⟩
  have hmem0 : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hd : HasDerivAt γ (v p_s) 0 := by
    simpa only [h0] using (hic 0 hmem0).hasDerivAt (isOpen_Ioo.mem_nhds hmem0)
  have hfd : HasFDerivAt (fun p ↦ evalPlane p F_i) (evalPlaneDeriv F_i (γ 0)) (γ 0) :=
    h0.symm ▸ hasFDerivAt_evalPlane F_i p_s
  have hcomp := hfd.comp_hasDerivAt (0 : ℝ) hd
  rw [h0] at hcomp
  have hev : ((fun p ↦ evalPlane p F_i) ∘ γ) =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hmem0) fun s hs ↦ hmaps hs
  apply hw
  rw [wedge2_polyTangentVec_eq_zero_iff hgrad, polyTangentLine_eq_ker_evalPlaneDeriv hgrad]
  exact hcomp.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq hev)

/-- Blow-up counterexample: for `X₀(x, y) = (x y, x³ y)` and
`X₁(x, y) = (1, x + y)` along `V(y) = {y = 0}`, the oblique projection equals `(1 - 1 / x, 0)` on
`x ≠ 0` with opposing inward signs on `x < 0` and `0 < x < 1`, so no value `u` at `(0, 0)` yields
continuity along `V(y)`. -/
theorem erratum_fig_connection2_blowup :
    let F₀ : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
    let A₁ : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
    let B₁ : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 ^ 3
    let X₀ : PlanarPolyVF := ⟨F₀ * A₁, F₀ * B₁⟩
    let X₁ : (ℝ × ℝ) → ℝ × ℝ := fun q ↦ (1, q.1 + q.2)
    X₁ (0, 0) ≠ 0 ∧ wedge2 (X₁ (0, 0)) (polyTangentVec F₀ (0, 0)) = 0 ∧
    (∀ x : ℝ, (x, 0) ∈ zeroLocus F₀ ∧ X₀.eval (x, 0) = 0 ∧
      (x ≠ 0 → fastFiberProj F₀ (evalPlane (x, 0) A₁, evalPlane (x, 0) B₁) (x, 0) (X₁ (x, 0)) =
        (1 - 1 / x, 0) ∧
        fastFiberProj F₀ (1, x ^ 2) (x, 0) (X₁ (x, 0)) = (1 - 1 / x, 0))) ∧
    (∀ x : ℝ, x < 0 → 0 < (fastFiberProj F₀ (1, x ^ 2) (x, 0) (X₁ (x, 0))).1) ∧
    (∀ x : ℝ, 0 < x → x < 1 → (fastFiberProj F₀ (1, x ^ 2) (x, 0) (X₁ (x, 0))).1 < 0) ∧
    (∀ u : ℝ × ℝ,
      let v : (ℝ × ℝ) → ℝ × ℝ := fun q ↦
        if q = (0, 0) then u else fastFiberProj F₀ (evalPlane q A₁, evalPlane q B₁) q (X₁ q)
      ¬ ContinuousWithinAt v (zeroLocus F₀) (0, 0)) := by
  dsimp only
  refine ⟨by norm_num, by simp [wedge2_def, polyTangentVec_def], fun x ↦ ?_, fun x hx ↦ ?_,
    fun x hx0 hx1 ↦ ?_, fun u hv ↦ ?_⟩
  · refine ⟨by simp, by simp [PlanarPolyVF.eval_def], fun hx ↦ ?_⟩
    have hgrad := polyGrad_X_one (x, 0)
    have hfp : ∀ w : ℝ × ℝ, w = (x, x ^ 3) ∨ w = (1, x ^ 2) →
        fastFiberProj (MvPolynomial.X 1) w (x, 0) (1, x + 0) = (1 - 1 / x, 0) := by
      rintro w (rfl | rfl) <;>
      · simp only [fastFiberProj_apply, evalPlaneDeriv_apply, hgrad, zero_mul, one_mul,
          zero_add, add_zero]
        apply Prod.ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] <;> field_simp [hx]
        ring
    exact ⟨by simpa using hfp (x, x ^ 3) (Or.inl rfl), hfp (1, x ^ 2) (Or.inr rfl)⟩
  · have hgrad := polyGrad_X_one (x, 0)
    simp only [fastFiberProj_apply, evalPlaneDeriv_apply, hgrad, one_mul, zero_add, add_zero,
      Prod.fst_sub, Prod.smul_fst, smul_eq_mul, mul_one]
    rw [show x / x ^ 2 = 1 / x by field_simp [hx.ne]]
    linarith [div_neg_of_pos_of_neg one_pos hx]
  · have hgrad := polyGrad_X_one (x, 0)
    simp only [fastFiberProj_apply, evalPlaneDeriv_apply, hgrad, one_mul, zero_add, add_zero,
      Prod.fst_sub, Prod.smul_fst, smul_eq_mul, mul_one]
    rw [show x / x ^ 2 = 1 / x by field_simp [hx0.ne']]
    linarith [(one_lt_div hx0).mpr hx1]
  · let v : (ℝ × ℝ) → ℝ × ℝ := fun q ↦ if q = (0, 0) then u else fastFiberProj (MvPolynomial.X 1)
      (evalPlane q (MvPolynomial.X 0), evalPlane q (MvPolynomial.X 0 ^ 3)) q (1, q.1 + q.2)
    change ContinuousWithinAt v (zeroLocus (MvPolynomial.X 1)) (0, 0) at hv
    let seq : ℕ → ℝ × ℝ := fun k ↦ (1 / ((k : ℝ) + 1), 0)
    have hseq_lim : Tendsto seq atTop (𝓝 (0, 0)) := by
      simpa [seq, ← nhds_prod_eq] using tendsto_inv_nat_add_one.prodMk tendsto_const_nhds
    have h0 : (Prod.fst ∘ v) (0, 0) = u.1 := by simp [v]
    have hlim : Tendsto (fun k ↦ (v (seq k)).1) atTop (𝓝 u.1) := by
      simpa only [Function.comp_def, h0] using
        (continuousWithinAt_fst.comp hv (mapsTo_univ _ _)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
            (Eventually.of_forall fun k ↦ by simp [seq]))
    have hval : ∀ k : ℕ, (v (seq k)).1 = -(k : ℝ) := fun k ↦ by
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hne0 : seq k ≠ (0, 0) := fun h ↦ div_ne_zero one_ne_zero hk1 (congrArg Prod.fst h)
      dsimp only [v]
      split_ifs with h0
      · exact absurd h0 hne0
      · simp only [seq, fastFiberProj_apply, evalPlane_X_zero, evalPlane_pow, evalPlaneDeriv_apply,
          polyGrad_X_one, zero_mul, one_mul, zero_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
        field_simp [hk1]; ring
    exact not_tendsto_nhds_of_tendsto_atTop tendsto_natCast_atTop_atTop (-u.1)
      (by simpa using (hlim.congr hval).neg)

/-- Fold-vanishing counterexample showing necessity of fast-foliation transversality in
`\label{lm:condition}` and `\label{prop:mult}`: for `X₀(x, y) = (x (y - x²), 0)` and
`X₁(x, y) = (1, x² + y)` along `V(y - x²)`, `ρ ∘ X₁` equals `(x, 2 x²) ≠ 0` for `x ≠ 0` and jumps
to `(1, 0)` at `(0, 0)`, so `ρ ∘ X₁` is discontinuous and `(x, 2 x²)` admits no canard at
`(0, 0)`. -/
theorem erratum_lm_condition_fold_vanishing :
    let F₀ : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2
    let F₁ : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
    let X₀ : PlanarPolyVF := ⟨F₀ * F₁, 0⟩
    let X₁ : (ℝ × ℝ) → ℝ × ℝ := fun q ↦ (1, q.1 ^ 2 + q.2)
    let v : (ℝ × ℝ) → ℝ × ℝ :=
      reducedBranchVF F₀ (fun q ↦ (evalPlane q F₁, evalPlane q (0 : MvPolynomial (Fin 2) ℝ)))
        X₁ (0, 0)
    let vExt : (ℝ × ℝ) → ℝ × ℝ := fun q ↦ (q.1, 2 * q.1 ^ 2)
    IsPairwiseTransverseAt ![F₁, F₀] (0, 0) ∧ X₁ (0, 0) ≠ 0 ∧
    wedge2 (X₁ (0, 0)) (polyTangentVec F₀ (0, 0)) = 0 ∧ evalPlaneDeriv F₀ (0, 0) (1, 0) = 0 ∧
    (∀ x : ℝ, (x, x ^ 2) ∈ zeroLocus F₀ ∧ X₀.eval (x, x ^ 2) = 0 ∧
      (x ≠ 0 → v (x, x ^ 2) = (x, 2 * x ^ 2) ∧ v (x, x ^ 2) ≠ 0)) ∧
    ¬ ContinuousWithinAt v (zeroLocus F₀) (0, 0) ∧
    (∀ q ∈ zeroLocus F₀, vExt q ∈ polyTangentLine F₀ q) ∧
    ¬ IsSingularCanard (zeroLocus F₀) (0, 0) vExt := by
  dsimp only
  have hgradF₀ : ∀ q : ℝ × ℝ, polyGrad (MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2) q =
      (-2 * q.1, 1) := fun q ↦ by
    apply Prod.ext <;> simp [polyGrad_def, evalPlane_def, MvPolynomial.pderiv_X]
  have hpt : IsPairwiseTransverseAt
      ![MvPolynomial.X 0, MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2] (0, 0) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ⟨by simp, by simp, by simp [polyGrad_X_zero, hgradF₀, wedge2_def]⟩
    · exact ⟨by simp, by simp, by simp [polyGrad_X_zero, hgradF₀, wedge2_def]⟩
    · exact absurd rfl hij
  let v := reducedBranchVF (MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2)
    (fun q ↦ (evalPlane q (MvPolynomial.X 0), evalPlane q 0)) (fun q ↦ (1, q.1 ^ 2 + q.2)) (0, 0)
  refine ⟨hpt, by norm_num, by simp [wedge2_def, polyTangentVec_def, hgradF₀],
    by simp [evalPlaneDeriv_apply, hgradF₀], fun x ↦ ?_, fun hcont ↦ ?_, fun q _ ↦ ?_, ?_⟩
  · refine ⟨by simp [zeroLocus_def], by simp [PlanarPolyVF.eval_def], fun hx ↦ ?_⟩
    have hval : v (x, x ^ 2) = (x, 2 * x ^ 2) := by
      dsimp only [v]; rw [reducedBranchVF_ne _ _ _ (fun h ↦ hx (congrArg Prod.fst h))]
      simp only [fastFiberProj_apply, evalPlane_X_zero, evalPlane_zero, evalPlaneDeriv_apply,
        hgradF₀, mul_zero, add_zero]
      apply Prod.ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> field_simp [hx] <;> ring
    refine ⟨hval, ?_⟩
    change v (x, x ^ 2) ≠ 0
    rw [hval]
    exact fun h ↦ hx (congrArg Prod.fst h)
  · let seq : ℕ → ℝ × ℝ := fun k ↦ (1 / ((k : ℝ) + 1), (1 / ((k : ℝ) + 1)) ^ 2)
    have hseq_lim : Tendsto seq atTop (𝓝 (0, 0)) := by
      simpa [seq, ← nhds_prod_eq] using
        tendsto_inv_nat_add_one.prodMk (tendsto_inv_nat_add_one.pow 2)
    have hlim := (continuousWithinAt_fst.comp hcont (mapsTo_univ _ _)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
        (Eventually.of_forall fun k ↦ by simp [seq]))
    dsimp only [Function.comp_def] at hlim
    have h0 : (v (0, 0)).1 = 1 := by simp [v]
    rw [h0] at hlim
    have hval : ∀ k : ℕ, (v (seq k)).1 = 1 / ((k : ℝ) + 1) := fun k ↦ by
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [v, seq]; rw [reducedBranchVF_ne _ _ _
        (fun h ↦ div_ne_zero one_ne_zero hk1 (congrArg Prod.fst h))]
      simp only [fastFiberProj_apply, evalPlane_X_zero, evalPlane_zero, evalPlaneDeriv_apply,
        hgradF₀, mul_zero, add_zero, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
      field_simp [hk1]; ring
    have h10 := tendsto_nhds_unique (hlim.congr hval) tendsto_inv_nat_add_one
    norm_num at h10
  · have hgrad : polyGrad (MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2) q ≠ 0 := fun h0 ↦ by
      rw [hgradF₀] at h0; have h1 := congrArg Prod.snd h0; norm_num at h1
    rw [mem_polyTangentLine_iff hgrad, hgradF₀]; ring
  · rintro ⟨_, _, _, _, _, _, hne⟩; exact hne (by norm_num)

/-! ### 4. Bridge theorems to `DegenerateTranscritical` and `DegeneratePitchfork` -/

private lemma polyGrad_transcritical_branch (i : Fin 4) (q : ℝ × ℝ) :
    polyGrad (DegenerateTranscritical.branchPoly i) q =
      match i with | 0 => (-1, 1) | 1 => (1, 1) | 2 => (-(1 / 2 : ℝ), 1) | 3 => (1 / 2, 1) := by
  fin_cases i <;> simp [polyGrad_def, evalPlane_def, MvPolynomial.pderiv_X]

/-- The four critical lines of `DegenerateTranscritical` intersect pairwise transversely at
`(0, 0)`. -/
theorem transcritical_isPairwiseTransverseAt_origin :
    IsPairwiseTransverseAt DegenerateTranscritical.branchPoly (0, 0) := by
  intro i j hij
  have hzero : ∀ k : Fin 4, evalPlane (0, 0) (DegenerateTranscritical.branchPoly k) = 0 :=
    fun k ↦ by fin_cases k <;> simp
  have h0vec : (![(0 : ℝ), 0] : Fin 2 → ℝ) = 0 := by ext k; fin_cases k <;> rfl
  refine ⟨hzero i, hzero j, ?_⟩
  simpa only [wedge2_def, polyGrad_def, evalPlane_def, h0vec] using
    DegenerateTranscritical.branchPoly_grad_det_ne_zero hij

/-- In `DegenerateTranscritical`, the horizontal fast direction `(1, 0)` is transverse to the
canard branch `y - x / 2 = 0` at `(0, 0)`. -/
theorem transcritical_fastTransverse_at_origin :
    evalPlaneDeriv (DegenerateTranscritical.branchPoly 2) (0, 0) (1, 0) ≠ 0 := by
  simp [evalPlaneDeriv_apply]

/-- On any `LocalTransverseChart` for `DegenerateTranscritical.branchPoly` at `(0, 0)`, the fast
projection along `X₀ = (F₂ * A₁, 0)` satisfies `prop_mult_sharp` with normalized fast direction
`(1, 0)`, yielding a singular canard along `C.curveSet 2`. -/
theorem transcritical_isSingularCanard_of_chart
    (C : LocalTransverseChart DegenerateTranscritical.branchPoly (0, 0)) :
    let A₁ : MvPolynomial (Fin 2) ℝ := DegenerateTranscritical.branchPoly 0 *
      DegenerateTranscritical.branchPoly 1 * DegenerateTranscritical.branchPoly 3
    let v := reducedBranchVF (DegenerateTranscritical.branchPoly 2)
      (fun q ↦ (evalPlane q A₁, 0)) DegenerateTranscritical.X1 (0, 0)
    ∃ V : Set (ℝ × ℝ), V ⊆ C.branchOpen 2 ∧ IsOpen V ∧ (0, 0) ∈ V ∧
      (∀ q ∈ V ∩ C.curveSet 2, v q = DegenerateTranscritical.X1 q) ∧
      IsSingularCanard (C.curveSet 2) (0, 0) v := by
  let A₁ : MvPolynomial (Fin 2) ℝ := DegenerateTranscritical.branchPoly 0 *
    DegenerateTranscritical.branchPoly 1 * DegenerateTranscritical.branchPoly 3
  let X₀ : PlanarPolyVF := ⟨DegenerateTranscritical.branchPoly 2 * A₁, 0⟩
  have hX₁_cd : ContDiffOn ℝ ⊤ DegenerateTranscritical.X1 Set.univ := by
    rw [show DegenerateTranscritical.X1 = fun _ : ℝ × ℝ ↦ ((1 : ℝ), (1 / 2 : ℝ)) from
      funext DegenerateTranscritical.X1_def]
    exact contDiff_const.contDiffOn
  have hX₁_tan : wedge2 (DegenerateTranscritical.X1 (0, 0))
      (polyTangentVec (DegenerateTranscritical.branchPoly 2) (0, 0)) = 0 := by
    simp only [wedge2_def, polyTangentVec_def, DegenerateTranscritical.X1_def]
    rw [polyGrad_transcritical_branch]; norm_num
  have halign : ∀ q ∈ ((Set.univ ∩ C.curveSet 2) \ {(0, 0)}),
      ∃ c : ℝ, c ≠ 0 ∧ (evalPlane q A₁, evalPlane q 0) = c • ((1, 0) : ℝ × ℝ) := by
    intro q ⟨⟨_, hqC⟩, hq0⟩
    refine ⟨evalPlane q A₁, ?_, by simp⟩
    have hnot : ∀ j : Fin 4, j ≠ 2 → evalPlane q (DegenerateTranscritical.branchPoly j) ≠ 0 :=
      fun j hj hqj ↦ hq0 (by
        have hmem : q ∈ zeroLocus (DegenerateTranscritical.branchPoly j) ∩
            zeroLocus (DegenerateTranscritical.branchPoly 2) ∩ C.U :=
          ⟨⟨hqj, hqC.1⟩, C.branchOpen_subset 2 hqC.2⟩
        rwa [C.inter_U_eq j 2 hj, Set.mem_singleton_iff] at hmem)
    intro h; simp only [A₁, evalPlane_mul, mul_eq_zero] at h
    rcases h with (h | h) | h
    · exact hnot 0 (by decide) h
    · exact hnot 1 (by decide) h
    · exact hnot 3 (by decide) h
  obtain ⟨V, hV_sub, hV_open, hpV, _, hv_eq, _, _, hcan⟩ :=
    prop_mult_sharp C 2 X₀ A₁ 0 rfl (by simp [X₀]) (fun _ ↦ (1, 0)) DegenerateTranscritical.X1
      isOpen_univ (Set.mem_univ (0, 0)) contDiff_const.contDiffOn hX₁_cd
      transcritical_fastTransverse_at_origin (by simp [DegenerateTranscritical.X1_def])
      hX₁_tan halign
  refine ⟨V, fun q hq ↦ (hV_sub hq).2, hV_open, hpV, fun q hq ↦ ?_, hcan⟩
  have hv_q := hv_eq hq; simp only [evalPlane_zero] at hv_q; rw [hv_q]
  refine fastFiberProj_eq_self (by simp [evalPlaneDeriv_apply]) ?_
  rw [mem_polyTangentLine_iff (by rw [polyGrad_transcritical_branch]; simp),
    polyGrad_transcritical_branch]
  simp [DegenerateTranscritical.X1_def]

/-- Existence of a local transverse chart and singular canard along `V(y - x / 2)` for
`DegenerateTranscritical`. -/
theorem transcritical_exists_singularCanard :
    ∃ (C : LocalTransverseChart DegenerateTranscritical.branchPoly (0, 0))
      (V : Set (ℝ × ℝ)), V ⊆ C.branchOpen 2 ∧ IsOpen V ∧ (0, 0) ∈ V ∧
      let A₁ : MvPolynomial (Fin 2) ℝ := DegenerateTranscritical.branchPoly 0 *
        DegenerateTranscritical.branchPoly 1 * DegenerateTranscritical.branchPoly 3
      let v := reducedBranchVF (DegenerateTranscritical.branchPoly 2)
        (fun q ↦ (evalPlane q A₁, 0)) DegenerateTranscritical.X1 (0, 0)
      (∀ q ∈ V ∩ C.curveSet 2, v q = DegenerateTranscritical.X1 q) ∧
      IsSingularCanard (C.curveSet 2) (0, 0) v := by
  have hzero : ∀ i : Fin 4, evalPlane (0, 0) (DegenerateTranscritical.branchPoly i) = 0 :=
    fun i ↦ by fin_cases i <;> simp
  have hgrad : ∀ i : Fin 4, polyGrad (DegenerateTranscritical.branchPoly i) (0, 0) ≠ 0 :=
    fun i ↦ by rw [polyGrad_transcritical_branch]; fin_cases i <;> simp
  have hsmooth : ∀ i : Fin 4,
      singularLocus (DegenerateTranscritical.branchPoly i) ∩ Set.univ = ∅ := fun i ↦ by
    ext q; simp only [mem_inter_iff, mem_singularLocus, mem_univ, and_true, mem_empty_iff_false,
      iff_false]
    rintro ⟨_, hq⟩; rw [polyGrad_transcritical_branch] at hq; fin_cases i <;> simp at hq
  have hinter : ∀ i j : Fin 4, i ≠ j → zeroLocus (DegenerateTranscritical.branchPoly i) ∩
      zeroLocus (DegenerateTranscritical.branchPoly j) ∩ Set.univ = {(0, 0)} := fun i j hij ↦ by
    ext q; simp only [mem_inter_iff, mem_zeroLocus, mem_univ, and_true, mem_singleton_iff]
    refine ⟨fun ⟨hi, hj⟩ ↦ ?_, fun h ↦ h ▸ ⟨hzero i, hzero j⟩⟩
    have hev : ∀ k : Fin 4, evalPlane q (DegenerateTranscritical.branchPoly k) = 0 →
        k = 0 ∧ q.2 = q.1 ∨ k = 1 ∧ q.2 = -q.1 ∨
          k = 2 ∧ q.2 = q.1 / 2 ∨ k = 3 ∧ q.2 = -q.1 / 2 := fun k hk ↦ by
      fin_cases k <;> simp at hk
      · exact Or.inl ⟨rfl, by linarith⟩
      · exact Or.inr (Or.inl ⟨rfl, by linarith⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, by linarith⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, by linarith⟩))
    rcases hev i hi with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      rcases hev j hj with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      first | exact absurd rfl hij | exact Prod.ext (by linarith) (by linarith)
  obtain ⟨C⟩ := exists_localTransverseChart DegenerateTranscritical.branchPoly isOpen_univ
    (Set.mem_univ (0, 0)) hzero hgrad hsmooth hinter
  obtain ⟨V, hV_sub, hV_open, hpV, hv_eq, hcan⟩ := transcritical_isSingularCanard_of_chart C
  exact ⟨C, V, hV_sub, hV_open, hpV, hv_eq, hcan⟩

private lemma polyGrad_pitchfork_branch (i : Fin 3) (q : ℝ × ℝ) :
    polyGrad (DegeneratePitchfork.branchPoly i) q = DegeneratePitchfork.branchGrad i q := by rfl

/-- The three critical branches of `DegeneratePitchfork` intersect pairwise transversely at
`(0, 0)`. -/
theorem pitchfork_isPairwiseTransverseAt_origin :
    IsPairwiseTransverseAt DegeneratePitchfork.branchPoly (0, 0) := fun _ _ hij ↦
  ⟨DegeneratePitchfork.eval_branchPoly_origin _, DegeneratePitchfork.eval_branchPoly_origin _,
    by simpa only [wedge2_def, polyGrad_pitchfork_branch] using
      DegeneratePitchfork.branchGrad_det_origin_ne_zero hij⟩

/-- In `DegeneratePitchfork`, the horizontal fast direction `(1, 0)` is tangent (not transverse)
to the parabola branch `y - x² = 0` at `(0, 0)`. -/
theorem pitchfork_fastTangent_at_origin :
    evalPlaneDeriv (DegeneratePitchfork.branchPoly 2) (0, 0) (1, 0) = 0 := by
  simp [evalPlaneDeriv_apply]

private lemma pitchfork_inter_ball :
    ∀ i j : Fin 3, i ≠ j →
      zeroLocus (DegeneratePitchfork.branchPoly i) ∩
        zeroLocus (DegeneratePitchfork.branchPoly j) ∩ Metric.ball (0, 0) 2 = {(0, 0)} := by
  intro i j hij
  ext q; simp only [mem_inter_iff, mem_zeroLocus, mem_singleton_iff]
  refine ⟨fun ⟨⟨hi, hj⟩, hqU⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hlt : |q.1| < 2 :=
      (by simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using hqU :
        |q.1| < 2 ∧ |q.2| < 2).1
    have h02 : q.1 = -q.2 / 2 → q.2 = q.1 ^ 2 → q = (0, 0) := fun h1 h2 ↦ by
      rcases mul_eq_zero.mp (show q.1 * (2 + q.1) = 0 by linarith) with h | h
      · exact Prod.ext h (by nlinarith)
      · exfalso; linarith [(abs_lt.mp hlt).1]
    have h12 : q.1 = q.2 / 2 → q.2 = q.1 ^ 2 → q = (0, 0) := fun h1 h2 ↦ by
      rcases mul_eq_zero.mp (show q.1 * (2 - q.1) = 0 by linarith) with h | h
      · exact Prod.ext h (by nlinarith)
      · exfalso; linarith [(abs_lt.mp hlt).2]
    have hev : ∀ k : Fin 3, evalPlane q (DegeneratePitchfork.branchPoly k) = 0 →
        k = 0 ∧ q.1 = -q.2 / 2 ∨ k = 1 ∧ q.1 = q.2 / 2 ∨ k = 2 ∧ q.2 = q.1 ^ 2 :=
      fun k hk ↦ by
        fin_cases k <;> simp at hk
        · exact Or.inl ⟨rfl, by linarith⟩
        · exact Or.inr (Or.inl ⟨rfl, by linarith⟩)
        · exact Or.inr (Or.inr ⟨rfl, by linarith⟩)
    rcases hev i hi with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
      rcases hev j hj with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · exact absurd rfl hij
    · exact Prod.ext (by linarith) (by linarith)
    · exact h02 h1 h2
    · exact Prod.ext (by linarith) (by linarith)
    · exact absurd rfl hij
    · exact h12 h1 h2
    · exact h02 h2 h1
    · exact h12 h2 h1
    · exact absurd rfl hij
  · subst q
    exact ⟨⟨by simpa [evalPlane_def] using DegeneratePitchfork.eval_branchPoly_origin i,
      by simpa [evalPlane_def] using DegeneratePitchfork.eval_branchPoly_origin j⟩,
      Metric.mem_ball_self (by norm_num)⟩

private lemma pitchfork_chart_exists :
    Nonempty (LocalTransverseChart DegeneratePitchfork.branchPoly (0, 0)) := by
  have hzero : ∀ i : Fin 3, evalPlane (0, 0) (DegeneratePitchfork.branchPoly i) = 0 :=
    fun i ↦ by simpa [evalPlane_def] using DegeneratePitchfork.eval_branchPoly_origin i
  have hgrad : ∀ i : Fin 3, polyGrad (DegeneratePitchfork.branchPoly i) (0, 0) ≠ 0 :=
    fun i h0 ↦ by
      rw [polyGrad_pitchfork_branch] at h0
      fin_cases i <;> simp at h0
  have hsmooth : ∀ i : Fin 3,
      singularLocus (DegeneratePitchfork.branchPoly i) ∩ Metric.ball (0, 0) 2 = ∅ := by
    intro i; ext q; simp only [mem_inter_iff, mem_singularLocus, mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, hq⟩, _⟩
    rw [polyGrad_pitchfork_branch] at hq
    fin_cases i <;> simp at hq
  exact exists_localTransverseChart DegeneratePitchfork.branchPoly Metric.isOpen_ball
    (Metric.mem_ball_self (by norm_num)) hzero hgrad hsmooth pitchfork_inter_ball

/-- Existence of a local transverse chart for `DegeneratePitchfork.branchPoly` on
`Metric.ball (0, 0) 2`, where `q ↦ (-1 / 2, -q.1)` agrees with `fastFiberProj` on
`C.curveSet 2 \ {(0, 0)}` and yields a singular canard along `C.curveSet 2`, while
`reducedBranchVF` is discontinuous at `(0, 0)`. -/
theorem pitchfork_exists_singularCanard_parabola :
    ∃ C : LocalTransverseChart DegeneratePitchfork.branchPoly (0, 0),
      let A₁ : MvPolynomial (Fin 2) ℝ :=
        DegeneratePitchfork.branchPoly 0 * DegeneratePitchfork.branchPoly 1
      let v : (ℝ × ℝ) → ℝ × ℝ := reducedBranchVF (DegeneratePitchfork.branchPoly 2)
        (fun q ↦ (evalPlane q A₁, 0)) DegeneratePitchfork.X1 (0, 0)
      let vExt : (ℝ × ℝ) → ℝ × ℝ := fun q ↦ DegeneratePitchfork.reducedFlowParabola q.1
      (∀ q ∈ (C.curveSet 2 \ {(0, 0)}), v q = vExt q) ∧
      ¬ ContinuousWithinAt v (C.curveSet 2) (0, 0) ∧
      IsSingularCanard (C.curveSet 2) (0, 0) vExt := by
  obtain ⟨C⟩ := pitchfork_chart_exists
  have hv_ext : ∀ q ∈ (C.curveSet 2 \ {(0, 0)}),
      reducedBranchVF (DegeneratePitchfork.branchPoly 2)
        (fun q ↦ (evalPlane q (DegeneratePitchfork.branchPoly 0 * DegeneratePitchfork.branchPoly 1),
          0)) DegeneratePitchfork.X1 (0, 0) q =
        DegeneratePitchfork.reducedFlowParabola q.1 := by
    intro q ⟨hqC, hq0⟩
    have hq_par : q.2 = q.1 ^ 2 := by
      have h2 := hqC.1; simp only [mem_zeroLocus, DegeneratePitchfork.branchPoly_two, evalPlane_sub,
        evalPlane_X_one, evalPlane_pow, evalPlane_X_zero] at h2; linarith
    have hq1_ne : q.1 ≠ 0 := fun h0 ↦ hq0 (Prod.ext h0 (by rw [hq_par, h0]; norm_num))
    have hbr : ∀ k : Fin 3, k ≠ 2 → evalPlane q (DegeneratePitchfork.branchPoly k) ≠ 0 :=
      fun k hk hqk ↦ hq0 (by
        have hmem : q ∈ zeroLocus (DegeneratePitchfork.branchPoly k) ∩
            zeroLocus (DegeneratePitchfork.branchPoly 2) ∩ C.U :=
          ⟨⟨hqk, hqC.1⟩, C.branchOpen_subset 2 hqC.2⟩
        rwa [C.inter_U_eq k 2 hk, Set.mem_singleton_iff] at hmem)
    have hw0 : evalPlane q
        (DegeneratePitchfork.branchPoly 0 * DegeneratePitchfork.branchPoly 1) ≠ 0 := by
      rw [evalPlane_mul]; exact mul_ne_zero (hbr 0 (by decide)) (hbr 1 (by decide))
    have htrans : evalPlaneDeriv (DegeneratePitchfork.branchPoly 2) q (1, 0) ≠ 0 := by
      rw [evalPlaneDeriv_apply, polyGrad_pitchfork_branch, DegeneratePitchfork.branchGrad_two]
      simp [hq1_ne]
    rw [reducedBranchVF_ne _ _ _ hq0,
      show (evalPlane q (DegeneratePitchfork.branchPoly 0 * DegeneratePitchfork.branchPoly 1),
        (0 : ℝ)) = evalPlane q (DegeneratePitchfork.branchPoly 0 *
          DegeneratePitchfork.branchPoly 1) • ((1 : ℝ), 0) by simp,
      fastFiberProj_smul hw0]
    refine (fastFiberProj_unique htrans ?_ ?_).symm
    · rw [mem_polyTangentLine_iff (C.polyGrad_ne_zero_of_mem_curveSet hqC),
        polyGrad_pitchfork_branch, DegeneratePitchfork.branchGrad_two,
        DegeneratePitchfork.reducedFlowParabola_def]; ring
    · have hsub : DegeneratePitchfork.X1 (q.1, q.1 ^ 2) - (-1 / 2 : ℝ) •
          DegeneratePitchfork.parabolaTangent q.1 = (-1 / 2 : ℝ) • ((1 : ℝ), (0 : ℝ)) := by
        rw [← DegeneratePitchfork.X1_parabola_proj q.1]; abel
      have hq_eq : q = (q.1, q.1 ^ 2) := Prod.ext rfl hq_par
      rw [hq_eq, DegeneratePitchfork.reducedFlowParabola_eq_smul_tangent, hsub]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  refine ⟨C, hv_ext, fun hcont ↦ ?_, prop_singular_canards_of_tangent_continuousOn C 2
    (DegeneratePitchfork.reducedFlowParabola_ne_zero 0) (fun q hq ↦ ?_)
    (DegeneratePitchfork.contDiff_reducedFlowParabola.comp contDiff_fst).continuous.continuousOn⟩
  · have h0I : (0 : ℝ) ∈ Set.Ioo (-C.radius 2) (C.radius 2) :=
      ⟨neg_lt_zero.mpr (C.radius_pos 2), C.radius_pos 2⟩
    have hcont0 : ContinuousAt (C.param 2) 0 :=
      (C.param_contDiff 2 0 h0I).continuousWithinAt.continuousAt (isOpen_Ioo.mem_nhds h0I)
    have hzero_coord : C.coord 2 (0, 0) = 0 :=
      (congrArg (C.coord 2) (C.param_zero 2)).symm.trans (C.coord_param 2 0 h0I)
    have hne0 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), C.param 2 t ∈ (C.curveSet 2 \ {(0, 0)}) := by
      refine eventually_nhdsWithin_iff.mpr (Filter.Eventually.mono
        (isOpen_Ioo.mem_nhds h0I) fun t ht ht0 ↦ ⟨C.param_mapsTo 2 ht, fun h0 ↦ ht0 ?_⟩)
      have hc := congrArg (C.coord 2) (Set.mem_singleton_iff.mp h0)
      rw [C.coord_param 2 t ht, hzero_coord] at hc
      exact hc
    have hp0 : Tendsto (C.param 2) (𝓝[≠] (0 : ℝ)) (𝓝 (0, 0)) := by
      have hp0' : Tendsto (C.param 2) (𝓝[≠] (0 : ℝ)) (𝓝 (C.param 2 0)) :=
        hcont0.tendsto.mono_left nhdsWithin_le_nhds
      exact (congrArg (Tendsto (C.param 2) (𝓝[≠] (0 : ℝ)))
        (congrArg 𝓝 (C.param_zero 2))).mp hp0'
    have hlim_v := (hcont.tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hp0, hne0.mono fun _ h ↦ h.1⟩)).congr'
      (hne0.mono fun t ht ↦ hv_ext _ ht)
    have hlim_ext : Tendsto (fun t ↦ DegeneratePitchfork.reducedFlowParabola (C.param 2 t).1)
        (𝓝[≠] (0 : ℝ)) (𝓝 (DegeneratePitchfork.reducedFlowParabola (0, 0).1)) := by
      have hc : Continuous (fun p : ℝ × ℝ ↦ DegeneratePitchfork.reducedFlowParabola p.1) :=
        DegeneratePitchfork.contDiff_reducedFlowParabola.continuous.comp continuous_fst
      exact hc.continuousAt.tendsto.comp hp0
    exact DegeneratePitchfork.reducedFlowParabola_zero_ne_X1_zero
      (tendsto_nhds_unique hlim_ext (by simpa using hlim_v))
  · rw [mem_polyTangentLine_iff (C.polyGrad_ne_zero_of_mem_curveSet hq),
      polyGrad_pitchfork_branch, DegeneratePitchfork.branchGrad_two,
      DegeneratePitchfork.reducedFlowParabola_def]; ring

private lemma transcritical_chart_exists :
    Nonempty (LocalTransverseChart DegenerateTranscritical.branchPoly (0, 0)) := by
  have hzero : ∀ i : Fin 4, evalPlane (0, 0) (DegenerateTranscritical.branchPoly i) = 0 :=
    fun i ↦ by fin_cases i <;> simp
  have hgrad : ∀ i : Fin 4, polyGrad (DegenerateTranscritical.branchPoly i) (0, 0) ≠ 0 :=
    fun i ↦ by rw [polyGrad_transcritical_branch]; fin_cases i <;> simp
  have hsmooth : ∀ i : Fin 4,
      singularLocus (DegenerateTranscritical.branchPoly i) ∩ Set.univ = ∅ := fun i ↦ by
    ext q; simp only [mem_inter_iff, mem_singularLocus, mem_univ, and_true, mem_empty_iff_false,
      iff_false]
    rintro ⟨_, hq⟩; rw [polyGrad_transcritical_branch] at hq; fin_cases i <;> simp at hq
  have hinter : ∀ i j : Fin 4, i ≠ j → zeroLocus (DegenerateTranscritical.branchPoly i) ∩
      zeroLocus (DegenerateTranscritical.branchPoly j) ∩ Set.univ = {(0, 0)} := fun i j hij ↦ by
    ext q; simp only [mem_inter_iff, mem_zeroLocus, mem_univ, and_true, mem_singleton_iff]
    refine ⟨fun ⟨hi, hj⟩ ↦ ?_, fun h ↦ h ▸ ⟨hzero i, hzero j⟩⟩
    have hev : ∀ k : Fin 4, evalPlane q (DegenerateTranscritical.branchPoly k) = 0 →
        k = 0 ∧ q.2 = q.1 ∨ k = 1 ∧ q.2 = -q.1 ∨
          k = 2 ∧ q.2 = q.1 / 2 ∨ k = 3 ∧ q.2 = -q.1 / 2 := fun k hk ↦ by
      fin_cases k <;> simp at hk
      · exact Or.inl ⟨rfl, by linarith⟩
      · exact Or.inr (Or.inl ⟨rfl, by linarith⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, by linarith⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, by linarith⟩))
    rcases hev i hi with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      rcases hev j hj with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      first | exact absurd rfl hij | exact Prod.ext (by linarith) (by linarith)
  exact exists_localTransverseChart DegenerateTranscritical.branchPoly isOpen_univ
    (Set.mem_univ (0, 0)) hzero hgrad hsmooth hinter

/-- Unconditional joint-hypothesis witness for `IsStratifiedVectorField`,
`prop_singular_canards`, and `prop_singular_canards_reducedStratifiedVF` on the `N = 4`
degenerate transcritical system along branch `2` (`y = x / 2`). -/
theorem transcritical_exists_stratified_canard :
    ∃ (C : LocalTransverseChart DegenerateTranscritical.branchPoly (0, 0)),
      let w : Fin 4 → (ℝ × ℝ) → ℝ × ℝ := fun _ _ ↦ (1, 0)
      let v : RelaxedIndex 4 2 → (ℝ × ℝ) → ℝ × ℝ :=
        reducedStratifiedVF DegenerateTranscritical.branchPoly (0, 0) 2 w
          DegenerateTranscritical.X1
      IsStratifiedVectorField (C.relaxedStrata 2) relaxedDim v ∧
      IsSingularCanard (C.curveSet 2) (0, 0)
        (reducedBranchVF (DegenerateTranscritical.branchPoly 2) (w 2)
          DegenerateTranscritical.X1 (0, 0)) := by
  obtain ⟨C⟩ := transcritical_chart_exists
  let w : Fin 4 → (ℝ × ℝ) → ℝ × ℝ := fun _ _ ↦ (1, 0)
  let v : RelaxedIndex 4 2 → (ℝ × ℝ) → ℝ × ℝ :=
    reducedStratifiedVF DegenerateTranscritical.branchPoly (0, 0) 2 w DegenerateTranscritical.X1
  have hpart := C.isSmoothManifoldPartition_relaxedStrata 2
  have htrans : ∀ i : Fin 4, ∀ q : ℝ × ℝ,
      evalPlaneDeriv (DegenerateTranscritical.branchPoly i) q (1, 0) ≠ 0 := by
    intro i q
    rw [evalPlaneDeriv_apply, polyGrad_transcritical_branch]
    fin_cases i <;> norm_num
  have hX₁_cd : ContDiff ℝ ⊤ DegenerateTranscritical.X1 := by
    rw [show DegenerateTranscritical.X1 = fun _ : ℝ × ℝ ↦ ((1 : ℝ), (1 / 2 : ℝ)) from
      funext DegenerateTranscritical.X1_def]
    exact contDiff_const
  have hv_strat : IsStratifiedVectorField (C.relaxedStrata 2) relaxedDim v := by
    intro a
    refine ⟨hpart.2.2.2.2 a, ?_, ?_⟩
    · rcases a with ⟨⟨i, b⟩, hi⟩ | ⟨⟩
      · intro q hq
        have hq_hb : q ∈ C.halfBranch i b := hq
        rw [C.halfBranch_eq_inter_open] at hq_hb
        have hqC : q ∈ C.curveSet i := hq_hb.1
        have hopen_hb : IsOpen (C.coord i ⁻¹'
            (if b then Set.Ioo 0 (C.radius i) else Set.Ioo (-C.radius i) 0)) :=
          (C.continuous_coord i).isOpen_preimage _ (by cases b <;> simp [isOpen_Ioo])
        have hstr_eq : C.relaxedStrata 2 (Sum.inl ⟨(i, b), hi⟩) =
            C.curveSet i ∩ C.coord i ⁻¹'
              (if b then Set.Ioo 0 (C.radius i) else Set.Ioo (-C.radius i) 0) :=
          C.halfBranch_eq_inter_open i b
        have hreg : ∀ p ∈ zeroLocus (DegenerateTranscritical.branchPoly i) ∩ C.branchOpen i,
            polyGrad (DegenerateTranscritical.branchPoly i) p ≠ 0 :=
          fun _ hp ↦ C.polyGrad_ne_zero_of_mem_curveSet hp
        rw [hstr_eq, tangentSubspace2_inter_isOpen hopen_hb hq_hb.2, tangentSubspace2_def]
        change v (Sum.inl ⟨(i, b), hi⟩) q ∈ Submodule.map
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) q).toLinearMap
            (Manifold.submanifoldTangentSubspace 𝓘(ℝ, ℝ × ℝ)
              (zeroLocus (DegenerateTranscritical.branchPoly i) ∩ C.branchOpen i) q)
        rw [submanifoldTangentSubspace_zeroLocus_inter_open (C.isOpen_branchOpen i) hreg hqC]
        exact fastFiberProj_mem_polyTangentLine (htrans i q) (DegenerateTranscritical.X1 q)
      · intro q hq
        have hqC : q ∈ C.curveSet 2 := hq
        rw [tangentSubspace2_def]
        change v (Sum.inr ()) q ∈ Submodule.map
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) q).toLinearMap
            (Manifold.submanifoldTangentSubspace 𝓘(ℝ, ℝ × ℝ)
              (zeroLocus (DegenerateTranscritical.branchPoly 2) ∩ C.branchOpen 2) q)
        rw [submanifoldTangentSubspace_zeroLocus_inter_open (C.isOpen_branchOpen 2)
            (fun _ hp ↦ C.polyGrad_ne_zero_of_mem_curveSet hp) hqC]
        change reducedStratifiedVF DegenerateTranscritical.branchPoly (0, 0) 2 w
          DegenerateTranscritical.X1 (Sum.inr ()) q ∈ _
        rw [reducedStratifiedVF_inr]
        by_cases hqp : q = (0, 0)
        · subst hqp
          rw [reducedBranchVF_self,
            mem_polyTangentLine_iff (C.polyGrad_ne_zero_of_mem_curveSet hqC),
            polyGrad_transcritical_branch]
          simp [DegenerateTranscritical.X1_def]
        · rw [reducedBranchVF_ne _ _ _ hqp]
          exact fastFiberProj_mem_polyTangentLine (htrans 2 q) (DegenerateTranscritical.X1 q)
    · rcases a with ⟨⟨i, b⟩, hi⟩ | ⟨⟩
      · have hcd : ContDiffOn ℝ ⊤ (fun q ↦
            fastFiberProj (DegenerateTranscritical.branchPoly i) (1, 0) q
              (DegenerateTranscritical.X1 q)) Set.univ :=
          fastFiberProj_contDiffOn (DegenerateTranscritical.branchPoly i)
            contDiff_const.contDiffOn hX₁_cd.contDiffOn (fun q _ ↦ htrans i q)
        exact hcd.mono (Set.subset_univ _)
      · have h_eq : Set.EqOn (v (Sum.inr ()))
            (fun q ↦ fastFiberProj (DegenerateTranscritical.branchPoly 2) (1, 0) q
              (DegenerateTranscritical.X1 q)) (C.curveSet 2) := by
          intro q hq
          change reducedStratifiedVF DegenerateTranscritical.branchPoly (0, 0) 2 w
            DegenerateTranscritical.X1 (Sum.inr ()) q = _
          rw [reducedStratifiedVF_inr]
          by_cases hqp : q = (0, 0)
          · subst hqp
            rw [reducedBranchVF_self]
            refine (fastFiberProj_eq_self (htrans 2 (0, 0)) ?_).symm
            rw [mem_polyTangentLine_iff (C.polyGrad_ne_zero_of_mem_curveSet hq),
              polyGrad_transcritical_branch]
            simp [DegenerateTranscritical.X1_def]
          · rw [reducedBranchVF_ne _ _ _ hqp]
        have hcd : ContDiffOn ℝ ⊤ (fun q ↦
            fastFiberProj (DegenerateTranscritical.branchPoly 2) (1, 0) q
              (DegenerateTranscritical.X1 q)) (C.curveSet 2) :=
          fastFiberProj_contDiffOn (DegenerateTranscritical.branchPoly 2)
            contDiff_const.contDiffOn hX₁_cd.contDiffOn (fun q _ ↦ htrans 2 q)
        exact hcd.congr h_eq
  exact ⟨C, hv_strat, prop_singular_canards_reducedStratifiedVF C 2 w DegenerateTranscritical.X1
    hv_strat (by simp [DegenerateTranscritical.X1_def])⟩

/-- Unconditional joint-hypothesis witness for `lm_condition_sharp` on a concrete `N = 2`
transversely intersecting critical variety `X₀(x, y) = (x (y - x), 0)`, `X₁(x, y) = (0, 1)` at
`p_s = (0, 0)` along branch `F₀ = x` with normalized fast direction `w = (1, 0)`. -/
theorem twoBranch_exists_lm_condition_sharp :
    let F : Fin 2 → MvPolynomial (Fin 2) ℝ :=
      ![MvPolynomial.X 0, MvPolynomial.X 1 - MvPolynomial.X 0]
    let X₁ : (ℝ × ℝ) → ℝ × ℝ := fun _ ↦ (0, 1)
    let w : (ℝ × ℝ) → ℝ × ℝ := fun _ ↦ (1, 0)
    IsPairwiseTransverseAt F (0, 0) ∧
    ∃ (C : LocalTransverseChart F (0, 0)) (V : Set (ℝ × ℝ)),
      V ⊆ Set.univ ∩ C.branchOpen 0 ∧ IsOpen V ∧ (0, 0) ∈ V ∧
      ContDiffOn ℝ ⊤ (fun q ↦ fastFiberProj (F 0) (w q) q (X₁ q)) V ∧
      (∀ q ∈ V ∩ C.curveSet 0,
        reducedBranchVF (F 0) (fun p ↦ (evalPlane p (F 1), 0)) X₁ (0, 0) q = (0, 1)) ∧
      IsSingularCanard (C.curveSet 0) (0, 0)
        (reducedBranchVF (F 0) (fun p ↦ (evalPlane p (F 1), 0)) X₁ (0, 0)) := by
  let F : Fin 2 → MvPolynomial (Fin 2) ℝ := ![MvPolynomial.X 0, MvPolynomial.X 1 - MvPolynomial.X 0]
  let X₀ : PlanarPolyVF := ⟨F 0 * F 1, 0⟩
  let X₁ : (ℝ × ℝ) → ℝ × ℝ := fun _ ↦ (0, 1)
  let w : (ℝ × ℝ) → ℝ × ℝ := fun _ ↦ (1, 0)
  have hgradF : ∀ i : Fin 2, ∀ q : ℝ × ℝ,
      polyGrad (F i) q = match i with | 0 => (1, 0) | 1 => (-1, 1) := fun i q ↦ by
    fin_cases i <;> simp [F, polyGrad_def, evalPlane_def, MvPolynomial.pderiv_X]
  have hzero : ∀ i : Fin 2, evalPlane (0, 0) (F i) = 0 := fun i ↦ by
    fin_cases i <;> simp [F]
  have hpt : IsPairwiseTransverseAt F (0, 0) := fun i j hij ↦ by
    refine ⟨hzero i, hzero j, ?_⟩
    fin_cases i <;> fin_cases j <;> simp [hgradF, wedge2_def] at hij ⊢
  have hgrad : ∀ i : Fin 2, polyGrad (F i) (0, 0) ≠ 0 := fun i ↦ by
    rw [hgradF]; fin_cases i <;> simp
  have hsmooth : ∀ i : Fin 2, singularLocus (F i) ∩ Set.univ = ∅ := fun i ↦ by
    ext q; simp only [mem_inter_iff, mem_singularLocus, mem_univ, and_true, mem_empty_iff_false,
      iff_false]
    rintro ⟨_, hq⟩; rw [hgradF] at hq; fin_cases i <;> simp at hq
  have hinter : ∀ i j : Fin 2, i ≠ j →
      zeroLocus (F i) ∩ zeroLocus (F j) ∩ Set.univ = {(0, 0)} := fun i j hij ↦ by
    ext q; simp only [mem_inter_iff, mem_zeroLocus, mem_univ, and_true, mem_singleton_iff]
    refine ⟨fun ⟨hi, hj⟩ ↦ ?_, fun h ↦ h ▸ ⟨hzero i, hzero j⟩⟩
    have hev : ∀ k : Fin 2, evalPlane q (F k) = 0 →
        k = 0 ∧ q.1 = 0 ∨ k = 1 ∧ q.2 = q.1 := fun k hk ↦ by
      fin_cases k
      · exact Or.inl ⟨rfl, by simpa [F] using hk⟩
      · have hk' : q.2 - q.1 = 0 := by simpa [F] using hk
        exact Or.inr ⟨rfl, by linarith⟩
    rcases hev i hi with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      rcases hev j hj with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      first | exact absurd rfl hij | exact Prod.ext (by linarith) (by linarith)
  obtain ⟨C⟩ := exists_localTransverseChart F isOpen_univ (Set.mem_univ (0, 0))
    hzero hgrad hsmooth hinter
  have hw_trans : evalPlaneDeriv (F 0) (0, 0) (w (0, 0)) ≠ 0 := by
    simp [F, w, evalPlaneDeriv_apply]
  have hX₁_tan : wedge2 (X₁ (0, 0)) (polyTangentVec (F 0) (0, 0)) = 0 := by
    simp [F, X₁, polyTangentVec_def]
  have halign : ∀ q ∈ ((Set.univ ∩ C.curveSet 0) \ {(0, 0)}),
      ∃ c : ℝ, c ≠ 0 ∧ (evalPlane q (F 1), evalPlane q (0 : MvPolynomial (Fin 2) ℝ)) =
        c • w q := by
    intro q ⟨⟨_, hqC⟩, hq0⟩
    refine ⟨evalPlane q (F 1), fun hq1 ↦ hq0 ?_, by simp [w]⟩
    have hmem : q ∈ zeroLocus (F 1) ∩ zeroLocus (F 0) ∩ C.U :=
      ⟨⟨hq1, hqC.1⟩, C.branchOpen_subset 0 hqC.2⟩
    rwa [C.inter_U_eq 1 0 (by decide), Set.mem_singleton_iff] at hmem
  obtain ⟨V, hV_sub, hV_open, hpV, _, hv_eq, _, _, hcan⟩ :=
    lm_condition_sharp C 0 X₀ (F 1) 0 rfl (by simp [X₀]) w X₁ isOpen_univ (Set.mem_univ (0, 0))
      contDiffAt_const contDiffAt_const hw_trans (by simp [X₁]) hX₁_tan halign
  have hcd_V : ContDiffOn ℝ ⊤ (fun q ↦ fastFiberProj (F 0) (w q) q (X₁ q)) V := by
    have hfun : (fun q ↦ fastFiberProj (F 0) (w q) q (X₁ q)) = fun _ : ℝ × ℝ ↦ (0, 1) := by
      ext q <;> simp [F, w, X₁, fastFiberProj_apply, evalPlaneDeriv_apply]
    rw [hfun]
    exact contDiff_const.contDiffOn
  simp only [evalPlane_zero] at hv_eq hcan
  refine ⟨hpt, C, V, hV_sub, hV_open, hpV, hcd_V, fun q hq ↦ ?_, hcan⟩
  rw [hv_eq hq]
  simp [F, w, X₁, fastFiberProj_apply, evalPlaneDeriv_apply]

end Papers.arxiv_2304_10822
