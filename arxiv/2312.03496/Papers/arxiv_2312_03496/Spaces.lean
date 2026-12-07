module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kent-Andre Mardal, Jarle Sogn, Marius
   Zeinhofer, "Variational Formulations of the Strong Formulation -- Forward and Inverse
   Modeling using Isogeometric Analysis and Physics-Informed Networks", arXiv:2312.03496,
   https://arxiv.org/abs/2312.03496. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSobolev.Trace
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import TauCeti.Analysis.Sobolev.Wkp.Zero

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Weighted and Intersection Sobolev–Hilbert Spaces (`arXiv:2312.03496`, Section 1)

This module constructs concrete real Hilbert space carriers for the weighted and intersection
spaces introduced in Section 1 of Mardal–Sogn–Zeinhofer (`arXiv:2312.03496`):

1. **`WeightedLpSpace w μ` (`w L²(μ)`)**: `Lp ℝ 2 μ` equipped with the scaled inner product
   `⟪f, g⟫ = w² ⟪f, g⟫_{L²(μ)}`, realizing the control space `G_β = β L²(Ω)`, the Lagrange
   multiplier space `M_β = β⁻¹ L²(Ω)`, and the parameter-robust multiplier space
   `M_{\hat{β}} = (1/β² + 1/γ²)^{1/2} L²(Ω)`.
2. **`h2ZeroTraceSubmodule Ω` / `H2ZeroTraceSpace Ω` (`H₀²(Ω) := H²(Ω) ∩ H₀¹(Ω)`),
   `EllipticH2Regularity Ω C`, and `WeightedH20Space Ω Γ hΓΩ hreg β`
   (`V_β = L²(Γ) ∩ β H₀²(Ω)`)**:
   the closed homogeneous-Dirichlet trace-zero subspace
   `H²(Ω) ∩ H₀¹(Ω) = { u ∈ W^{2,2}(Ω) | Wkp.firstOrder 1 u ∈ W₀^{1,2}(Ω) }` (`main.tex`, lines 115,
   209, 452) equipped with the weighted intersection inner product
   `⟪u, v⟫ = ⟪u|_Γ, v|_Γ⟫_{L²(Γ)} + β² ⟪Δ_w u, Δ_w v⟫_{L²(Ω)}`, complete under elliptic
   `H²`-regularity (`‖u‖_{H²(Ω)} ≤ C ‖Δ_w u‖_{L²(Ω)}`).
3. **`WeightedBoundaryH2Space Ω μ∂Ω α` (`V_α = α L²(∂Ω) ∩ H²(Ω)`)**: closed trace–Laplacian
   graph Hilbert space inside the `α`-weighted `L²(∂Ω) × L²(Ω)` product with inner product
   `⟪u, v⟫ = α² ⟪u|_{∂Ω}, v|_{∂Ω}⟫_{L²(∂Ω)} + ⟪Δ_w u, Δ_w v⟫_{L²(Ω)}`, together with a canonical
   embedding `ofContDiff` for `C²` functions on bounded domains.

## Main declarations

- `WeightedLpSpace`, `WeightedLpSpace.inner_eq`, `WeightedLpSpace.norm_sq_eq`,
  `WeightedLpSpace.norm_eq`, `WeightedLpSpace.toLpL`, `ControlSpace`, `MultiplierSpace`,
  `RobustMultiplierSpace`, `robustWeight`.
- `h2ZeroTraceSubmodule`, `H2ZeroTraceSpace`, `mem_h2ZeroTraceSubmodule_iff`,
  `wkp0Submodule_le_h2ZeroTraceSubmodule`, `exists_mem_h2ZeroTraceSubmodule_of_contDiffOn_closure`,
  `EllipticH2Regularity`, `wkp2RestrGammaL`, `WeightedH20Space`,
  `WeightedH20Space.restrGammaL`, `WeightedH20Space.weakLaplacianL`,
  `WeightedH20Space.inner_eq`, `WeightedH20Space.norm_sq_eq`.
- `WeightedBoundaryH2Space`, `WeightedBoundaryH2Space.boundaryTraceL`,
  `WeightedBoundaryH2Space.weakLaplacianL`, `WeightedBoundaryH2Space.inner_eq`,
  `WeightedBoundaryH2Space.norm_sq_eq`, `WeightedBoundaryH2Space.ofContDiff`.

## Source correspondence

- `main.tex` (Section 1, lines 92–120; Section 2, line 124;
  Section 3, lines 212, 270–272):
  - Trace-zero Sobolev space `H₀²(Ω) = H²(Ω) ∩ H₀¹(Ω)` (lines 115, 209, 452):
    `h2ZeroTraceSubmodule`, `H2ZeroTraceSpace`.
  - Intersection space `V_α = α L²(∂Ω) ∩ H²(Ω)`: `WeightedBoundaryH2Space`.
  - Intersection space `V_β = L²(Γ) ∩ β H₀²(Ω)`: `WeightedH20Space`.
  - Weighted control and multiplier spaces `G_β = β L²(Ω)` and `M_β = (1/β) L²(Ω)`:
    `ControlSpace`, `MultiplierSpace`.
  - Parameter-robust modified spaces `V_{\hat{β}}` and `M_{\hat{β}}`: `robustWeight`,
    `RobustMultiplierSpace`.
  - Elliptic `H²`-regularity: `EllipticH2Regularity`.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Laplacian NNReal

namespace Papers.arxiv_2312_03496

/-! ### 1. Scaled `L²` Hilbert Spaces `w L²(μ)` -/

section WeightedLp

/-- Weighted Lebesgue space `w L²(μ)`, carrying elements of `Lp ℝ 2 μ` with inner product
scaled by `w²`. -/
@[ext]
structure WeightedLpSpace (w : ℝ) {E : Type*} [MeasurableSpace E] (μ : Measure E) where
  /-- Underlying `L²(μ)` equivalence class. -/
  toLp : Lp ℝ 2 μ

variable {w : ℝ} {E : Type*} [MeasurableSpace E] {μ : Measure E}

instance : Zero (WeightedLpSpace w μ) where zero := ⟨0⟩
instance : Add (WeightedLpSpace w μ) where add f g := ⟨f.toLp + g.toLp⟩
instance : Neg (WeightedLpSpace w μ) where neg f := ⟨-f.toLp⟩
instance : Sub (WeightedLpSpace w μ) where sub f g := ⟨f.toLp - g.toLp⟩
instance : SMul ℕ (WeightedLpSpace w μ) where smul n f := ⟨n • f.toLp⟩
instance : SMul ℤ (WeightedLpSpace w μ) where smul n f := ⟨n • f.toLp⟩
instance : SMul ℝ (WeightedLpSpace w μ) where smul c f := ⟨c • f.toLp⟩

@[simp] lemma WeightedLpSpace.zero_toLp : (0 : WeightedLpSpace w μ).toLp = 0 := rfl
@[simp] lemma WeightedLpSpace.add_toLp (f g : WeightedLpSpace w μ) :
    (f + g).toLp = f.toLp + g.toLp := rfl
@[simp] lemma WeightedLpSpace.neg_toLp (f : WeightedLpSpace w μ) : (-f).toLp = -f.toLp := rfl
@[simp] lemma WeightedLpSpace.sub_toLp (f g : WeightedLpSpace w μ) :
    (f - g).toLp = f.toLp - g.toLp := rfl
@[simp] lemma WeightedLpSpace.smul_toLp (c : ℝ) (f : WeightedLpSpace w μ) :
    (c • f).toLp = c • f.toLp := rfl

instance : AddCommGroup (WeightedLpSpace w μ) where
  add_assoc a b c := by ext1; exact add_assoc _ _ _
  zero_add a := by ext1; exact zero_add _
  add_zero a := by ext1; exact add_zero _
  nsmul n a := n • a
  nsmul_zero a := by ext1; exact zero_nsmul _
  nsmul_succ n a := by ext1; exact succ_nsmul _ _
  neg_add_cancel a := by ext1; exact neg_add_cancel _
  zsmul n a := n • a
  zsmul_zero' a := by ext1; exact zero_zsmul _
  zsmul_succ' n a := by ext1; exact SubNegMonoid.zsmul_succ' n a.toLp
  zsmul_neg' n a := by ext1; exact SubNegMonoid.zsmul_neg' n a.toLp
  add_comm a b := by ext1; exact add_comm _ _
  sub_eq_add_neg a b := by ext1; exact sub_eq_add_neg _ _

instance : Module ℝ (WeightedLpSpace w μ) where
  one_smul a := by ext1; exact one_smul ℝ _
  mul_smul c d a := by ext1; exact mul_smul c d _
  smul_zero c := by ext1; exact smul_zero c
  smul_add c a b := by ext1; exact smul_add c _ _
  add_smul c d a := by ext1; exact add_smul c d _
  zero_smul a := by ext1; exact zero_smul ℝ _

/-- Inner-product core on `WeightedLpSpace w μ` for `w ≠ 0`. -/
@[expose, instance_reducible]
def weightedLpCore (w : ℝ) (hw : w ≠ 0) (μ : Measure E) :
    InnerProductSpace.Core ℝ (WeightedLpSpace w μ) where
  inner f g := w ^ 2 * ⟪f.toLp, g.toLp⟫_ℝ
  conj_inner_symm f g := by simp [real_inner_comm]
  re_inner_nonneg f := mul_nonneg (sq_nonneg w) real_inner_self_nonneg
  definite f hf := by
    have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw
    have h0 : ⟪f.toLp, f.toLp⟫_ℝ = 0 := (mul_eq_zero.mp hf).resolve_left hw2
    ext1
    exact inner_self_eq_zero.mp h0
  add_left f₁ f₂ g := by simp [inner_add_left, mul_add]
  smul_left f g c := by simp [inner_smul_left]; ring

instance instNormedAddCommGroupWeightedLp [hw : Fact (0 < w)] :
    NormedAddCommGroup (WeightedLpSpace w μ) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (WeightedLpSpace w μ) _ _ _
    (weightedLpCore w hw.out.ne' μ)

instance instInnerProductSpaceWeightedLp [hw : Fact (0 < w)] :
    InnerProductSpace ℝ (WeightedLpSpace w μ) :=
  InnerProductSpace.ofCore (weightedLpCore w hw.out.ne' μ).toCore

/-- Exact inner product formula on `WeightedLpSpace w μ`: `⟪f, g⟫ = w² ⟪f.toLp, g.toLp⟫_{L²}`. -/
@[simp]
theorem WeightedLpSpace.inner_eq [Fact (0 < w)] (f g : WeightedLpSpace w μ) :
    ⟪f, g⟫_ℝ = w ^ 2 * ⟪f.toLp, g.toLp⟫_ℝ :=
  rfl

/-- Norm squared identity on `WeightedLpSpace w μ`: `‖f‖² = w² ‖f.toLp‖²`. -/
theorem WeightedLpSpace.norm_sq_eq [Fact (0 < w)] (f : WeightedLpSpace w μ) :
    ‖f‖ ^ 2 = w ^ 2 * ‖f.toLp‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, WeightedLpSpace.inner_eq, real_inner_self_eq_norm_sq]

/-- Norm identity on `WeightedLpSpace w μ`: `‖f‖ = w * ‖f.toLp‖`. -/
@[simp]
theorem WeightedLpSpace.norm_eq [hw : Fact (0 < w)] (f : WeightedLpSpace w μ) :
    ‖f‖ = w * ‖f.toLp‖ := by
  have hsq : ‖f‖ ^ 2 = (w * ‖f.toLp‖) ^ 2 := by
    rw [WeightedLpSpace.norm_sq_eq]
    ring
  exact (sq_eq_sq₀ (norm_nonneg f) (mul_nonneg hw.out.le (norm_nonneg _))).mp hsq

/-- Isometric equivalence `f ↦ w • f.toLp` between `WeightedLpSpace w μ` and `Lp ℝ 2 μ`. -/
def WeightedLpSpace.toScaledLpLIE [hw : Fact (0 < w)] :
    WeightedLpSpace w μ ≃ₗᵢ[ℝ] Lp ℝ 2 μ where
  toFun f := w • f.toLp
  invFun g := ⟨w⁻¹ • g⟩
  left_inv f := by
    ext1
    simp [smul_smul, inv_mul_cancel₀ hw.out.ne']
  right_inv g := by
    simp [smul_smul, mul_inv_cancel₀ hw.out.ne']
  map_add' f g := by
    change w • (f.toLp + g.toLp) = w • f.toLp + w • g.toLp
    exact smul_add w f.toLp g.toLp
  map_smul' c f := by
    change w • (c • f.toLp) = RingHom.id ℝ c • (w • f.toLp)
    rw [RingHom.id_apply, smul_smul, smul_smul, mul_comm]
  norm_map' f := by
    change ‖w • f.toLp‖ = ‖f‖
    rw [norm_smul, Real.norm_of_nonneg hw.out.le, WeightedLpSpace.norm_eq]

instance instCompleteSpaceWeightedLp [hw : Fact (0 < w)] :
    CompleteSpace (WeightedLpSpace w μ) :=
  (WeightedLpSpace.toScaledLpLIE (w := w) (μ := μ)).toIsometryEquiv.completeSpace

/-- Underlying linear map for `WeightedLpSpace.toLpL`. -/
@[expose]
def weightedLpToLpLinear : WeightedLpSpace w μ →ₗ[ℝ] Lp ℝ 2 μ where
  toFun f := f.toLp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Continuous linear map projecting `WeightedLpSpace w μ` to `Lp ℝ 2 μ`. -/
@[expose]
def WeightedLpSpace.toLpL [hw : Fact (0 < w)] :
    WeightedLpSpace w μ →L[ℝ] Lp ℝ 2 μ :=
  (weightedLpToLpLinear (w := w) (μ := μ)).mkContinuous w⁻¹ fun f ↦ by
    change ‖f.toLp‖ ≤ w⁻¹ * ‖f‖
    rw [WeightedLpSpace.norm_eq, ← mul_assoc, inv_mul_cancel₀ hw.out.ne', one_mul]

@[simp]
theorem WeightedLpSpace.toLpL_apply [Fact (0 < w)] (f : WeightedLpSpace w μ) :
    WeightedLpSpace.toLpL f = f.toLp :=
  rfl

/-- Control Hilbert space `G_β = β L²(Ω)` (`main.tex`, line 30). -/
abbrev ControlSpace {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (β : ℝ) :=
  WeightedLpSpace β (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))

/-- Lagrange multiplier Hilbert space `M_β = β⁻¹ L²(Ω)` (`main.tex`, line 33). -/
abbrev MultiplierSpace {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (β : ℝ) :=
  WeightedLpSpace β⁻¹ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))

/-- Parameter-robust weight `\hat{β} = (1/β² + 1/γ²)^{-1/2}` (`main.tex`, Remark 1, line 270). -/
def robustWeight (β γ : ℝ) : ℝ :=
  (1 / β ^ 2 + 1 / γ ^ 2) ^ (-(1 / 2 : ℝ))

theorem robustWeight_pos {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) : 0 < robustWeight β γ := by
  rw [robustWeight]
  positivity

theorem robustWeight_inv_sq {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    (robustWeight β γ)⁻¹ ^ 2 = 1 / β ^ 2 + 1 / γ ^ 2 := by
  rw [robustWeight, ← Real.rpow_neg (by positivity), neg_neg]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

/-- Parameter-robust multiplier space `M_{\hat{β}} = (1/β² + 1/γ²)^{1/2} L²(Ω)`
(`main.tex`, Remark 1, line 271). -/
abbrev RobustMultiplierSpace {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (β γ : ℝ) :=
  WeightedLpSpace (robustWeight β γ)⁻¹ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))

end WeightedLp

/-! ### 2. Homogeneous-Dirichlet Space `H₀²(Ω) = H²(Ω) ∩ H₀¹(Ω)` and `V_β = L²(Γ) ∩ β H₀²(Ω)` -/

section WeightedH20

variable {d : ℕ}

/-- Homogeneous-Dirichlet trace-zero second-order Sobolev submodule
`H₀²(Ω) := H²(Ω) ∩ H₀¹(Ω)` (`main.tex`, lines 115, 209, 452), defined as the closed preimage of
`TauCeti.w1p0Submodule volume Ω 2` under the continuous first-order forgetful map
`TauCeti.Wkp.firstOrderL 1 : W^{2,2}(Ω) →L[ℝ] W^{1,2}(Ω)`.

Unlike the clamped space `TauCeti.Wkp0 volume Ω 2 2` (which enforces both `u = 0` and `∇u = 0`
on `∂Ω`), this space enforces only the homogeneous Dirichlet condition `u|_{∂Ω} = 0`. -/
def h2ZeroTraceSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    ClosedSubmodule ℝ (TauCeti.Wkp volume Ω 2 2) :=
  (TauCeti.w1p0Submodule volume Ω 2).comap
    (TauCeti.Wkp.firstOrderL (mu := volume) (Omega := Ω) (p := 2) 1)

/-- Type-level carrier `H₀²(Ω) := H²(Ω) ∩ H₀¹(Ω)` of `h2ZeroTraceSubmodule Ω`. -/
abbrev H2ZeroTraceSpace (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  h2ZeroTraceSubmodule Ω

/-- Membership characterization of `h2ZeroTraceSubmodule Ω`: `u ∈ H²(Ω) ∩ H₀¹(Ω)` iff its
first-order Sobolev part lies in `W₀^{1,2}(Ω)`. -/
theorem mem_h2ZeroTraceSubmodule_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : TauCeti.Wkp volume Ω 2 2} :
    u ∈ h2ZeroTraceSubmodule Ω ↔
      TauCeti.Wkp.firstOrder 1 u ∈ TauCeti.w1p0Submodule volume Ω 2 := by
  change TauCeti.Wkp.firstOrderL (mu := volume) (Omega := Ω) (p := 2) 1 u ∈
    TauCeti.w1p0Submodule volume Ω 2 ↔ _
  rw [TauCeti.Wkp.firstOrderL_apply]

/-- The clamped Sobolev space `W₀^{2,2}(Ω)` embeds into the Dirichlet trace-zero space
`H²(Ω) ∩ H₀¹(Ω)`. -/
theorem wkp0Submodule_le_h2ZeroTraceSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    TauCeti.wkp0Submodule volume Ω 2 2 ≤ h2ZeroTraceSubmodule Ω := by
  intro u hu
  rw [mem_h2ZeroTraceSubmodule_iff, TauCeti.Wkp.firstOrder_one, ← TauCeti.wkp0Submodule_one]
  exact TauCeti.Wkp.lowerOrder_mem_wkp0Submodule 1 hu

/-- Any `C²` function on an open neighborhood `U ⊇ closure Ω` of a bounded open domain `Ω` that
vanishes on `frontier Ω` represents an element of `H2ZeroTraceSpace Ω = H²(Ω) ∩ H₀¹(Ω)`. -/
theorem exists_mem_h2ZeroTraceSubmodule_of_contDiffOn_closure
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hU : IsOpen U) (hsub : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ U)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 2 f U)
    (hf0 : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), f x = 0) :
    ∃ u : H2ZeroTraceSpace Ω,
      (TauCeti.Wkp.value 2 (u : TauCeti.Wkp volume Ω 2 2) : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f := by
  obtain ⟨u, hu⟩ :=
    TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := Ω)
      (p := 2) 2 hU hf hΩ.isCompact_closure subset_closure hsub
  have hu_mem : u ∈ h2ZeroTraceSubmodule Ω := by
    rw [mem_h2ZeroTraceSubmodule_iff]
    refine TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num) hΩ
      (hf.continuousOn.mono hsub) hf0 ?_
    rw [TauCeti.Wkp.value_firstOrder]
    exact hu
  exact ⟨⟨u, hu_mem⟩, hu⟩

/-- Elliptic `H²`-regularity estimate (Eq. (5), `main.tex`, lines 115–120):
for all `u ∈ H₀²(Ω) = H²(Ω) ∩ H₀¹(Ω)`, `‖u‖_{H²(Ω)} ≤ C ‖Δ_w u‖_{L²(Ω)}`. -/
@[expose]
def EllipticH2Regularity (Ω : Opens (EuclideanSpace ℝ (Fin d))) (C : ℝ) : Prop :=
  0 < C ∧
    ∀ u : H2ZeroTraceSpace Ω,
      ‖(u : TauCeti.Wkp volume Ω 2 2)‖ ≤
        C * ‖TauCeti.PDE.wkpWeakLaplacianL Ω 2 (u : TauCeti.Wkp volume Ω 2 2)‖

/-- Characterization of `EllipticH2Regularity Ω C`. -/
theorem ellipticH2Regularity_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))} {C : ℝ} :
    EllipticH2Regularity Ω C ↔
      0 < C ∧
        ∀ u : H2ZeroTraceSpace Ω,
          ‖(u : TauCeti.Wkp volume Ω 2 2)‖ ≤
            C * ‖TauCeti.PDE.wkpWeakLaplacianL Ω 2 (u : TauCeti.Wkp volume Ω 2 2)‖ :=
  Iff.rfl

/-- Linear restriction of `W^{2,2}(Ω)` values to an open subdomain `Γ ⊆ Ω`. -/
private def wkp2RestrGammaLinear {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω) :
    TauCeti.Wkp volume Ω 2 2 →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))) where
  toFun u :=
    ((Lp.memLp (TauCeti.Wkp.valueL 2 u)).mono_measure
      (Measure.restrict_mono hΓΩ le_rfl)).toLp (TauCeti.Wkp.valueL 2 u)
  map_add' u v := by
    ext1
    have hac : (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))) ≪
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      Measure.absolutelyContinuous_of_le (Measure.restrict_mono hΓΩ le_rfl)
    have h1 := ((Lp.memLp (TauCeti.Wkp.valueL 2 (u + v))).mono_measure
      (Measure.restrict_mono hΓΩ le_rfl)).coeFn_toLp
    have h2 := ((Lp.memLp (TauCeti.Wkp.valueL 2 u)).mono_measure
      (Measure.restrict_mono hΓΩ le_rfl)).coeFn_toLp
    have h3 := ((Lp.memLp (TauCeti.Wkp.valueL 2 v)).mono_measure
      (Measure.restrict_mono hΓΩ le_rfl)).coeFn_toLp
    have hadd := Lp.coeFn_add (TauCeti.Wkp.valueL 2 u) (TauCeti.Wkp.valueL 2 v)
    have hadd2 := Lp.coeFn_add
      (((Lp.memLp (TauCeti.Wkp.valueL 2 u)).mono_measure
        (Measure.restrict_mono hΓΩ le_rfl)).toLp (TauCeti.Wkp.valueL 2 u))
      (((Lp.memLp (TauCeti.Wkp.valueL 2 v)).mono_measure
        (Measure.restrict_mono hΓΩ le_rfl)).toLp (TauCeti.Wkp.valueL 2 v))
    have hval : TauCeti.Wkp.valueL 2 (u + v) =
        TauCeti.Wkp.valueL 2 u + TauCeti.Wkp.valueL 2 v :=
      map_add (TauCeti.Wkp.valueL 2) u v
    have hsub := hac.ae_le hadd
    filter_upwards [h1, h2, h3, hadd2, hsub] with x hx1 hx2 hx3 hxadd2 hx4
    dsimp only [Pi.add_apply] at hx4 hxadd2
    rw [hx1, hval, hx4, hxadd2, hx2, hx3]
  map_smul' c u := by
    ext1
    have hac : (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))) ≪
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      Measure.absolutelyContinuous_of_le (Measure.restrict_mono hΓΩ le_rfl)
    have h1 := ((Lp.memLp (TauCeti.Wkp.valueL 2 (c • u))).mono_measure
      (Measure.restrict_mono hΓΩ le_rfl)).coeFn_toLp
    have h2 := ((Lp.memLp (TauCeti.Wkp.valueL 2 u)).mono_measure
      (Measure.restrict_mono hΓΩ le_rfl)).coeFn_toLp
    have hsmul := Lp.coeFn_smul c (TauCeti.Wkp.valueL 2 u)
    have hsmul2 := Lp.coeFn_smul c
      (((Lp.memLp (TauCeti.Wkp.valueL 2 u)).mono_measure
        (Measure.restrict_mono hΓΩ le_rfl)).toLp (TauCeti.Wkp.valueL 2 u))
    have hval : TauCeti.Wkp.valueL 2 (c • u) = c • TauCeti.Wkp.valueL 2 u :=
      map_smul (TauCeti.Wkp.valueL 2) c u
    have hsub := hac.ae_le hsmul
    filter_upwards [h1, h2, hsmul2, hsub] with x hx1 hx2 hxsmul2 hx3
    dsimp only [Pi.smul_apply] at hx3 hxsmul2
    rw [hx1, hval, hx3, RingHom.id_apply, hxsmul2, hx2]

/-- Continuous linear restriction of `W^{2,2}(Ω)` values to an open subdomain `Γ ⊆ Ω`. -/
def wkp2RestrGammaL {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω) :
    TauCeti.Wkp volume Ω 2 2 →L[ℝ]
      Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))) :=
  (wkp2RestrGammaLinear hΓΩ).mkContinuous
    ‖TauCeti.Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) 2‖ fun u ↦ by
    change ‖((Lp.memLp (TauCeti.Wkp.valueL 2 u)).mono_measure
      (Measure.restrict_mono hΓΩ le_rfl)).toLp (TauCeti.Wkp.valueL 2 u)‖ ≤ _
    have h1 := ((Lp.memLp (TauCeti.Wkp.valueL 2 u)).mono_measure
      (Measure.restrict_mono hΓΩ le_rfl)).coeFn_toLp
    rw [Lp.norm_def]
    have hmono : eLpNorm
        (((Lp.memLp (TauCeti.Wkp.valueL 2 u)).mono_measure
          (Measure.restrict_mono hΓΩ le_rfl)).toLp (TauCeti.Wkp.valueL 2 u)) 2
        (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))) ≤
        eLpNorm (TauCeti.Wkp.valueL 2 u) 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
      rw [eLpNorm_congr_ae h1]
      exact eLpNorm_mono_measure _ (Measure.restrict_mono hΓΩ le_rfl)
    have hfin : eLpNorm (TauCeti.Wkp.valueL 2 u) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≠ ⊤ :=
      (Lp.memLp _).eLpNorm_ne_top
    calc (eLpNorm _ 2 _).toReal ≤ (eLpNorm (TauCeti.Wkp.valueL 2 u) 2 _).toReal :=
          ENNReal.toReal_mono hfin hmono
      _ = ‖TauCeti.Wkp.valueL 2 u‖ := by rw [Lp.norm_def]
      _ ≤ ‖TauCeti.Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) 2‖ * ‖u‖ :=
          (TauCeti.Wkp.valueL 2).le_opNorm u

/-- Pointwise `L²(Γ)` formula for `wkp2RestrGammaL`. -/
theorem wkp2RestrGammaL_apply {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (u : TauCeti.Wkp volume Ω 2 2) :
    wkp2RestrGammaL hΓΩ u =
      ((Lp.memLp (TauCeti.Wkp.valueL 2 u)).mono_measure
        (Measure.restrict_mono hΓΩ le_rfl)).toLp (TauCeti.Wkp.valueL 2 u) :=
  by rfl

/-- Weighted intersection Sobolev–Hilbert space `V_β = L²(Γ) ∩ β H₀²(Ω)` where
`H₀²(Ω) = H²(Ω) ∩ H₀¹(Ω)` (`main.tex`, lines 25–26, 115, 209, 212), equipped with the inner
product `⟪u, v⟫ = ⟪u|_Γ, v|_Γ⟫_{L²(Γ)} + β² ⟪Δ_w u, Δ_w v⟫_{L²(Ω)}`. -/
@[ext]
structure WeightedH20Space (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hreg : ∃ C, EllipticH2Regularity Ω C) (β : ℝ) where
  /-- Underlying `H²(Ω) ∩ H₀¹(Ω)` function with homogeneous Dirichlet trace. -/
  toH2ZeroTrace : H2ZeroTraceSpace Ω

section WeightedH20Ops

variable {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
  {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
  {hreg : ∃ C, EllipticH2Regularity Ω C} {β : ℝ}

instance : Zero (WeightedH20Space Ω Γ hΓΩ hreg β) where zero := ⟨0⟩
instance : Add (WeightedH20Space Ω Γ hΓΩ hreg β) where
  add u v := ⟨u.toH2ZeroTrace + v.toH2ZeroTrace⟩
instance : Neg (WeightedH20Space Ω Γ hΓΩ hreg β) where neg u := ⟨-u.toH2ZeroTrace⟩
instance : Sub (WeightedH20Space Ω Γ hΓΩ hreg β) where
  sub u v := ⟨u.toH2ZeroTrace - v.toH2ZeroTrace⟩
instance : SMul ℕ (WeightedH20Space Ω Γ hΓΩ hreg β) where smul n u := ⟨n • u.toH2ZeroTrace⟩
instance : SMul ℤ (WeightedH20Space Ω Γ hΓΩ hreg β) where smul n u := ⟨n • u.toH2ZeroTrace⟩
instance : SMul ℝ (WeightedH20Space Ω Γ hΓΩ hreg β) where smul c u := ⟨c • u.toH2ZeroTrace⟩

@[simp] lemma WeightedH20Space.zero_toH2ZeroTrace :
    (0 : WeightedH20Space Ω Γ hΓΩ hreg β).toH2ZeroTrace = 0 := rfl
@[simp] lemma WeightedH20Space.add_toH2ZeroTrace (u v : WeightedH20Space Ω Γ hΓΩ hreg β) :
    (u + v).toH2ZeroTrace = u.toH2ZeroTrace + v.toH2ZeroTrace := rfl
@[simp] lemma WeightedH20Space.neg_toH2ZeroTrace (u : WeightedH20Space Ω Γ hΓΩ hreg β) :
    (-u).toH2ZeroTrace = -u.toH2ZeroTrace := rfl
@[simp] lemma WeightedH20Space.sub_toH2ZeroTrace (u v : WeightedH20Space Ω Γ hΓΩ hreg β) :
    (u - v).toH2ZeroTrace = u.toH2ZeroTrace - v.toH2ZeroTrace := rfl
@[simp] lemma WeightedH20Space.smul_toH2ZeroTrace (c : ℝ) (u : WeightedH20Space Ω Γ hΓΩ hreg β) :
    (c • u).toH2ZeroTrace = c • u.toH2ZeroTrace := rfl

instance : AddCommGroup (WeightedH20Space Ω Γ hΓΩ hreg β) where
  add_assoc a b c := by ext1; exact add_assoc _ _ _
  zero_add a := by ext1; exact zero_add _
  add_zero a := by ext1; exact add_zero _
  nsmul n a := n • a
  nsmul_zero a := by ext1; exact zero_nsmul _
  nsmul_succ n a := by ext1; exact succ_nsmul _ _
  neg_add_cancel a := by ext1; exact neg_add_cancel _
  zsmul n a := n • a
  zsmul_zero' a := by ext1; exact zero_zsmul _
  zsmul_succ' n a := by ext1; exact SubNegMonoid.zsmul_succ' n a.toH2ZeroTrace
  zsmul_neg' n a := by ext1; exact SubNegMonoid.zsmul_neg' n a.toH2ZeroTrace
  add_comm a b := by ext1; exact add_comm _ _
  sub_eq_add_neg a b := by ext1; exact sub_eq_add_neg _ _

instance : Module ℝ (WeightedH20Space Ω Γ hΓΩ hreg β) where
  one_smul a := by ext1; exact one_smul ℝ _
  mul_smul c d a := by ext1; exact mul_smul c d _
  smul_zero c := by ext1; exact smul_zero c
  smul_add c a b := by ext1; exact smul_add c _ _
  add_smul c d a := by ext1; exact add_smul c d _
  zero_smul a := by ext1; exact zero_smul ℝ _

/-- Inner-product core on `WeightedH20Space Ω Γ hΓΩ hreg β` under elliptic `H²`-regularity. -/
@[expose, instance_reducible]
def weightedH20Core (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    {β C : ℝ} (hβ : 0 < β) (hregC : EllipticH2Regularity Ω C) :
    InnerProductSpace.Core ℝ (WeightedH20Space Ω Γ hΓΩ hreg β) where
  inner u v :=
    ⟪wkp2RestrGammaL hΓΩ (u.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2),
      wkp2RestrGammaL hΓΩ (v.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2)⟫_ℝ +
      β ^ 2 *
        ⟪TauCeti.PDE.wkpWeakLaplacianL Ω 2 (u.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2),
          TauCeti.PDE.wkpWeakLaplacianL Ω 2 (v.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2)⟫_ℝ
  conj_inner_symm u v := by
    simp only [RCLike.conj_to_real]
    rw [real_inner_comm (wkp2RestrGammaL hΓΩ _),
      real_inner_comm (TauCeti.PDE.wkpWeakLaplacianL Ω 2 _)]
  re_inner_nonneg u :=
    add_nonneg real_inner_self_nonneg (mul_nonneg (sq_nonneg β) real_inner_self_nonneg)
  definite u hu := by
    have h1 : 0 ≤ ⟪wkp2RestrGammaL hΓΩ (u.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2),
        wkp2RestrGammaL hΓΩ (u.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2)⟫_ℝ :=
      real_inner_self_nonneg
    have h2 : 0 ≤ β ^ 2 *
        ⟪TauCeti.PDE.wkpWeakLaplacianL Ω 2 (u.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2),
          TauCeti.PDE.wkpWeakLaplacianL Ω 2 (u.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2)⟫_ℝ :=
      mul_nonneg (sq_nonneg β) real_inner_self_nonneg
    have hlap0 :
        ⟪TauCeti.PDE.wkpWeakLaplacianL Ω 2 (u.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2),
          TauCeti.PDE.wkpWeakLaplacianL Ω 2 (u.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2)⟫_ℝ =
            0 := by
      have hmul : β ^ 2 *
          ⟪TauCeti.PDE.wkpWeakLaplacianL Ω 2 (u.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2),
            TauCeti.PDE.wkpWeakLaplacianL Ω 2 (u.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2)⟫_ℝ =
          0 := by
        linarith only [hu, h1, h2]
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hβ.ne')
    have hlap_eq :
        TauCeti.PDE.wkpWeakLaplacianL Ω 2 (u.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2) = 0 :=
      inner_self_eq_zero.mp hlap0
    have hnorm0 : ‖(u.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2)‖ ≤ 0 := by
      calc ‖(u.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2)‖
          ≤ C * ‖TauCeti.PDE.wkpWeakLaplacianL Ω 2 (u.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2)‖ :=
            hregC.2 u.toH2ZeroTrace
        _ = 0 := by rw [hlap_eq, norm_zero, mul_zero]
    have hu0 : (u.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2) = 0 :=
      norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _))
    ext1
    exact Subtype.ext hu0
  add_left u₁ u₂ v := by
    rw [WeightedH20Space.add_toH2ZeroTrace, AddMemClass.coe_add, map_add, map_add,
      inner_add_left, inner_add_left]
    ring
  smul_left u v c := by
    rw [WeightedH20Space.smul_toH2ZeroTrace, SetLike.val_smul, map_smul, map_smul,
      inner_smul_left, inner_smul_left, RCLike.conj_to_real]
    ring

instance instNormedAddCommGroupWeightedH20 [hβ : Fact (0 < β)] :
    NormedAddCommGroup (WeightedH20Space Ω Γ hΓΩ hreg β) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (WeightedH20Space Ω Γ hΓΩ hreg β) _ _ _
    (weightedH20Core hΓΩ hβ.out hreg.choose_spec)

instance instInnerProductSpaceWeightedH20 [hβ : Fact (0 < β)] :
    InnerProductSpace ℝ (WeightedH20Space Ω Γ hΓΩ hreg β) :=
  InnerProductSpace.ofCore
    (weightedH20Core hΓΩ hβ.out hreg.choose_spec).toCore

/-- Underlying linear map for `WeightedH20Space.restrGammaL`. -/
@[expose]
def weightedH20RestrGammaLinear (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hreg : ∃ C, EllipticH2Regularity Ω C) (β : ℝ) :
    WeightedH20Space Ω Γ hΓΩ hreg β →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))) where
  toFun u := wkp2RestrGammaL hΓΩ (u.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2)
  map_add' u v := by
    rw [WeightedH20Space.add_toH2ZeroTrace, AddMemClass.coe_add, map_add]
  map_smul' c u := by
    rw [WeightedH20Space.smul_toH2ZeroTrace, SetLike.val_smul, map_smul, RingHom.id_apply]

/-- Continuous linear restriction map `V_β →L[ℝ] L²(Γ)`. -/
@[expose]
def WeightedH20Space.restrGammaL [hβ : Fact (0 < β)] :
    WeightedH20Space Ω Γ hΓΩ hreg β →L[ℝ]
      Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))) :=
  (weightedH20RestrGammaLinear hΓΩ hreg β).mkContinuous 1 fun u ↦ by
    rw [one_mul]
    have hsq : ‖weightedH20RestrGammaLinear hΓΩ hreg β u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      have hinner : ⟪u, u⟫_ℝ =
          ⟪weightedH20RestrGammaLinear hΓΩ hreg β u,
            weightedH20RestrGammaLinear hΓΩ hreg β u⟫_ℝ +
          β ^ 2 *
            ⟪TauCeti.PDE.wkpWeakLaplacianL Ω 2 (u.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2),
              TauCeti.PDE.wkpWeakLaplacianL Ω 2 (u.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2)⟫_ℝ :=
        rfl
      rw [← real_inner_self_eq_norm_sq (weightedH20RestrGammaLinear hΓΩ hreg β u),
        ← real_inner_self_eq_norm_sq u, hinner]
      have h2 : 0 ≤ β ^ 2 *
          ⟪TauCeti.PDE.wkpWeakLaplacianL Ω 2 (u.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2),
            TauCeti.PDE.wkpWeakLaplacianL Ω 2 (u.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2)⟫_ℝ :=
        mul_nonneg (sq_nonneg β) real_inner_self_nonneg
      linarith only [h2]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg u)).mp hsq

/-- Underlying linear map for `WeightedH20Space.weakLaplacianL`. -/
@[expose]
def weightedH20WeakLaplacianLinear (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hreg : ∃ C, EllipticH2Regularity Ω C) (β : ℝ) :
    WeightedH20Space Ω Γ hΓΩ hreg β →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) where
  toFun u := TauCeti.PDE.wkpWeakLaplacianL Ω 2 (u.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2)
  map_add' u v := by
    rw [WeightedH20Space.add_toH2ZeroTrace, AddMemClass.coe_add, map_add]
  map_smul' c u := by
    rw [WeightedH20Space.smul_toH2ZeroTrace, SetLike.val_smul, map_smul, RingHom.id_apply]

/-- Continuous linear weak Laplacian `V_β →L[ℝ] L²(Ω)`. -/
@[expose]
def WeightedH20Space.weakLaplacianL [hβ : Fact (0 < β)] :
    WeightedH20Space Ω Γ hΓΩ hreg β →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (weightedH20WeakLaplacianLinear Ω Γ hΓΩ hreg β).mkContinuous β⁻¹ fun u ↦ by
    rw [inv_mul_eq_div, le_div_iff₀' hβ.out]
    have hsq : (β * ‖weightedH20WeakLaplacianLinear Ω Γ hΓΩ hreg β u‖) ^ 2 ≤ ‖u‖ ^ 2 := by
      have hinner : ⟪u, u⟫_ℝ =
          ⟪wkp2RestrGammaL hΓΩ (u.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2),
            wkp2RestrGammaL hΓΩ (u.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2)⟫_ℝ +
          β ^ 2 *
            ⟪weightedH20WeakLaplacianLinear Ω Γ hΓΩ hreg β u,
              weightedH20WeakLaplacianLinear Ω Γ hΓΩ hreg β u⟫_ℝ := rfl
      have hnonneg : 0 ≤ ⟪wkp2RestrGammaL hΓΩ (u.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2),
          wkp2RestrGammaL hΓΩ (u.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2)⟫_ℝ :=
        real_inner_self_nonneg
      calc (β * ‖weightedH20WeakLaplacianLinear Ω Γ hΓΩ hreg β u‖) ^ 2
          = β ^ 2 * ‖weightedH20WeakLaplacianLinear Ω Γ hΓΩ hreg β u‖ ^ 2 := by ring
        _ = β ^ 2 *
              ⟪weightedH20WeakLaplacianLinear Ω Γ hΓΩ hreg β u,
                weightedH20WeakLaplacianLinear Ω Γ hΓΩ hreg β u⟫_ℝ := by
              rw [real_inner_self_eq_norm_sq]
        _ ≤ ⟪wkp2RestrGammaL hΓΩ (u.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2),
              wkp2RestrGammaL hΓΩ (u.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2)⟫_ℝ +
            β ^ 2 *
              ⟪weightedH20WeakLaplacianLinear Ω Γ hΓΩ hreg β u,
                weightedH20WeakLaplacianLinear Ω Γ hΓΩ hreg β u⟫_ℝ := by linarith only [hnonneg]
        _ = ⟪u, u⟫_ℝ := hinner.symm
        _ = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
    exact (sq_le_sq₀ (mul_nonneg hβ.out.le (norm_nonneg _)) (norm_nonneg u)).mp hsq

/-- Exact inner product identity on `V_β = L²(Γ) ∩ β H₀²(Ω)`. -/
@[simp]
theorem WeightedH20Space.inner_eq [Fact (0 < β)]
    (u v : WeightedH20Space Ω Γ hΓΩ hreg β) :
    ⟪u, v⟫_ℝ =
      ⟪WeightedH20Space.restrGammaL u, WeightedH20Space.restrGammaL v⟫_ℝ +
        β ^ 2 * ⟪WeightedH20Space.weakLaplacianL u, WeightedH20Space.weakLaplacianL v⟫_ℝ :=
  rfl

/-- Norm squared identity on `V_β = L²(Γ) ∩ β H₀²(Ω)`:
`‖u‖² = ‖u|_Γ‖_{L²(Γ)}² + β² ‖Δ_w u‖_{L²(Ω)}²`. -/
theorem WeightedH20Space.norm_sq_eq [Fact (0 < β)]
    (u : WeightedH20Space Ω Γ hΓΩ hreg β) :
    ‖u‖ ^ 2 =
      ‖WeightedH20Space.restrGammaL u‖ ^ 2 + β ^ 2 * ‖WeightedH20Space.weakLaplacianL u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, WeightedH20Space.inner_eq,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Bi-Lipschitz linear equivalence between `WeightedH20Space Ω Γ hΓΩ hreg β` and
`H2ZeroTraceSpace Ω` (`H²(Ω) ∩ H₀¹(Ω)`), establishing completeness of `V_β`. -/
def WeightedH20Space.toH2ZeroTraceEquiv :
    WeightedH20Space Ω Γ hΓΩ hreg β ≃ₗ[ℝ] H2ZeroTraceSpace Ω where
  toFun u := u.toH2ZeroTrace
  invFun u := ⟨u⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instCompleteSpaceWeightedH20 [hβ : Fact (0 < β)] :
    CompleteSpace (WeightedH20Space Ω Γ hΓΩ hreg β) := by
  let C := hreg.choose
  have hC : EllipticH2Regularity Ω C := hreg.choose_spec
  let e := WeightedH20Space.toH2ZeroTraceEquiv
    (Ω := Ω) (Γ := Γ) (hΓΩ := hΓΩ) (hreg := hreg) (β := β)
  have hlow : ∀ u : WeightedH20Space Ω Γ hΓΩ hreg β, (β / C) * ‖e u‖ ≤ ‖u‖ := fun u ↦ by
    have h1 : ‖e u‖ ≤ C * ‖WeightedH20Space.weakLaplacianL u‖ := hC.2 u.toH2ZeroTrace
    have h2 : β * ‖WeightedH20Space.weakLaplacianL u‖ ≤ ‖u‖ := by
      have hsq := WeightedH20Space.norm_sq_eq u
      have hnonneg : 0 ≤ ‖WeightedH20Space.restrGammaL u‖ ^ 2 := sq_nonneg _
      have hsq2 : (β * ‖WeightedH20Space.weakLaplacianL u‖) ^ 2 ≤ ‖u‖ ^ 2 := by
        calc (β * ‖WeightedH20Space.weakLaplacianL u‖) ^ 2
            = β ^ 2 * ‖WeightedH20Space.weakLaplacianL u‖ ^ 2 := by ring
          _ ≤ ‖WeightedH20Space.restrGammaL u‖ ^ 2 +
              β ^ 2 * ‖WeightedH20Space.weakLaplacianL u‖ ^ 2 := by linarith only [hnonneg]
          _ = ‖u‖ ^ 2 := hsq.symm
      exact (sq_le_sq₀ (mul_nonneg hβ.out.le (norm_nonneg _)) (norm_nonneg u)).mp hsq2
    have hCpos : 0 < C := hC.1
    rw [div_mul_eq_mul_div, div_le_iff₀ hCpos]
    calc β * ‖e u‖ ≤ β * (C * ‖WeightedH20Space.weakLaplacianL u‖) :=
          mul_le_mul_of_nonneg_left h1 hβ.out.le
      _ = C * (β * ‖WeightedH20Space.weakLaplacianL u‖) := by ring
      _ ≤ C * ‖u‖ := mul_le_mul_of_nonneg_left h2 hCpos.le
      _ = ‖u‖ * C := mul_comm C ‖u‖
  let K : ℝ≥0 := ⟨C / β, div_nonneg hC.1.le hβ.out.le⟩
  have hlip_e : LipschitzWith K e := by
    simpa using AddMonoidHomClass.lipschitz_of_bound e.toLinearMap K fun u ↦ by
      change ‖e u‖ ≤ (C / β) * ‖u‖
      rw [div_mul_eq_mul_div, le_div_iff₀' hβ.out]
      have h3 : (β * ‖e u‖) / C ≤ ‖u‖ := by
        simpa [div_mul_eq_mul_div] using hlow u
      have h4 : β * ‖e u‖ ≤ ‖u‖ * C := (div_le_iff₀ hC.1).mp h3
      linarith only [h4]
  have hL_nonneg :
      0 ≤ ‖wkp2RestrGammaL hΓΩ‖ + β * ‖TauCeti.PDE.wkpWeakLaplacianL Ω 2‖ :=
    add_nonneg (norm_nonneg _) (mul_nonneg hβ.out.le (norm_nonneg _))
  let L : ℝ≥0 :=
    ⟨‖wkp2RestrGammaL hΓΩ‖ + β * ‖TauCeti.PDE.wkpWeakLaplacianL Ω 2‖, hL_nonneg⟩
  have hanti_e : AntilipschitzWith L e := by
    refine AddMonoidHomClass.antilipschitz_of_bound e.toLinearMap fun u ↦ ?_
    have h1 : ‖WeightedH20Space.restrGammaL u‖ ≤
        ‖wkp2RestrGammaL hΓΩ‖ * ‖e u‖ :=
      (wkp2RestrGammaL hΓΩ).le_opNorm (u.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2)
    have h2 : ‖WeightedH20Space.weakLaplacianL u‖ ≤
        ‖TauCeti.PDE.wkpWeakLaplacianL Ω 2‖ * ‖e u‖ :=
      (TauCeti.PDE.wkpWeakLaplacianL Ω 2).le_opNorm (u.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2)
    have hsq := WeightedH20Space.norm_sq_eq u
    have htri : ‖u‖ ≤
        ‖WeightedH20Space.restrGammaL u‖ + β * ‖WeightedH20Space.weakLaplacianL u‖ := by
      have hsq2 : ‖u‖ ^ 2 ≤
          (‖WeightedH20Space.restrGammaL u‖ + β * ‖WeightedH20Space.weakLaplacianL u‖) ^ 2 := by
        rw [hsq]
        have hcross : 0 ≤ 2 * β * ‖WeightedH20Space.restrGammaL u‖ *
            ‖WeightedH20Space.weakLaplacianL u‖ :=
          mul_nonneg
            (mul_nonneg (mul_nonneg zero_le_two hβ.out.le) (norm_nonneg _))
            (norm_nonneg _)
        have hexp : (‖WeightedH20Space.restrGammaL u‖ +
            β * ‖WeightedH20Space.weakLaplacianL u‖) ^ 2 =
            ‖WeightedH20Space.restrGammaL u‖ ^ 2 +
              β ^ 2 * ‖WeightedH20Space.weakLaplacianL u‖ ^ 2 +
              2 * β * ‖WeightedH20Space.restrGammaL u‖ *
                ‖WeightedH20Space.weakLaplacianL u‖ := by ring
        linarith only [hcross, hexp]
      have hsum_nonneg :
          0 ≤ ‖WeightedH20Space.restrGammaL u‖ + β * ‖WeightedH20Space.weakLaplacianL u‖ :=
        add_nonneg (norm_nonneg _) (mul_nonneg hβ.out.le (norm_nonneg _))
      exact (sq_le_sq₀ (norm_nonneg _) hsum_nonneg).mp hsq2
    have hβnonneg : 0 ≤ β := hβ.out.le
    calc ‖u‖ ≤ ‖WeightedH20Space.restrGammaL u‖ + β * ‖WeightedH20Space.weakLaplacianL u‖ := htri
      _ ≤ ‖wkp2RestrGammaL hΓΩ‖ * ‖e u‖ +
            β * (‖TauCeti.PDE.wkpWeakLaplacianL Ω 2‖ * ‖e u‖) := by gcongr
      _ = (‖wkp2RestrGammaL hΓΩ‖ + β * ‖TauCeti.PDE.wkpWeakLaplacianL Ω 2‖) * ‖e u‖ := by
          ring
  have hind : IsUniformInducing e := hanti_e.isUniformInducing hlip_e.uniformContinuous
  have : CompleteSpace (H2ZeroTraceSpace Ω) :=
    (h2ZeroTraceSubmodule Ω).isClosed.completeSpace_coe
  exact (hind.completeSpace_congr e.surjective).mpr this

end WeightedH20Ops

end WeightedH20

/-! ### 3. Forward Intersection Hilbert Space `V_α = α L²(∂Ω) ∩ H²(Ω)` -/

section WeightedBoundaryH2

variable {d : ℕ}

/-- Ambient `α`-weighted product Hilbert space `WithLp 2 (WeightedLpSpace α μb × L²(Ω))`
whose inner product is `α² ⟪u_∂, v_∂⟫_{L²(∂Ω)} + ⟪w_u, w_v⟫_{L²(Ω)}`. -/
abbrev WeightedTraceLaplacianProd (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (μb : Measure (EuclideanSpace ℝ (Fin d))) (α : ℝ) :=
  WithLp 2
    (WeightedLpSpace α μb ×
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))

/-- Smooth trace–Laplacian graph submodule inside `WeightedTraceLaplacianProd Ω μb α`,
spanned by pairs `(u|_{∂Ω}, Δu|_Ω)` for `C²` functions `u : EuclideanSpace ℝ (Fin d) → ℝ`
whose boundary values lie in `L²(μb)` and whose Laplacian lies in `L²(Ω)`. -/
@[expose]
def smoothTraceLaplacianGraph (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (μb : Measure (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    Submodule ℝ (WeightedTraceLaplacianProd Ω μb α) where
  carrier :=
    { p | ∃ (u : EuclideanSpace ℝ (Fin d) → ℝ) (hcd : ContDiff ℝ 2 u) (hb : MemLp u 2 μb)
        (hl : MemLp (Δ u) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
        p = WithLp.toLp 2 (⟨hb.toLp u⟩, hl.toLp (Δ u)) }
  zero_mem' := by
    have hlap0 : (Δ (0 : EuclideanSpace ℝ (Fin d) → ℝ)) = 0 := InnerProductSpace.laplacian_const
    have hl0 : MemLp (Δ (0 : EuclideanSpace ℝ (Fin d) → ℝ)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
      rw [hlap0]
      exact MemLp.zero
    refine ⟨0, contDiff_const, MemLp.zero, hl0, ?_⟩
    apply WithLp.ofLp_injective
    ext1
    · ext1
      simp
    · ext1
      have h1 := hl0.coeFn_toLp
      have h2 := Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
      filter_upwards [h1, h2] with x hx1 hx2
      simp [hlap0]
  add_mem' := by
    rintro _ _ ⟨u₁, hcd₁, hb₁, hl₁, rfl⟩ ⟨u₂, hcd₂, hb₂, hl₂, rfl⟩
    have hlap_add : Δ (u₁ + u₂) = Δ u₁ + Δ u₂ := by
      ext x
      exact ContDiffAt.laplacian_add hcd₁.contDiffAt hcd₂.contDiffAt
    have hl_add : MemLp (Δ (u₁ + u₂)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
      rw [hlap_add]
      exact hl₁.add hl₂
    refine ⟨u₁ + u₂, hcd₁.add hcd₂, hb₁.add hb₂, hl_add, ?_⟩
    apply WithLp.ofLp_injective
    ext1
    · ext1
      ext1
      simp only [WithLp.ofLp_add, Prod.fst_add, WeightedLpSpace.add_toLp]
      have h1 := (hb₁.add hb₂).coeFn_toLp
      have h2 := hb₁.coeFn_toLp
      have h3 := hb₂.coeFn_toLp
      have h4 := Lp.coeFn_add (hb₁.toLp u₁) (hb₂.toLp u₂)
      filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
      dsimp only [Pi.add_apply] at hx4
      rw [hx1, hx4, hx2, hx3]
      rfl
    · ext1
      simp only [WithLp.ofLp_add, Prod.snd_add]
      have h1 := hl_add.coeFn_toLp
      have h2 := hl₁.coeFn_toLp
      have h3 := hl₂.coeFn_toLp
      have h4 := Lp.coeFn_add (hl₁.toLp (Δ u₁)) (hl₂.toLp (Δ u₂))
      filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
      dsimp only [Pi.add_apply] at hx4
      rw [hx1, hx4, hx2, hx3, hlap_add]
      rfl
  smul_mem' := by
    rintro c _ ⟨u, hcd, hb, hl, rfl⟩
    have hlap_smul : Δ (c • u) = c • Δ u := by
      ext x
      exact InnerProductSpace.laplacian_smul c hcd.contDiffAt
    have hl_smul : MemLp (Δ (c • u)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
      rw [hlap_smul]
      exact hl.const_smul c
    refine ⟨c • u, hcd.const_smul c, hb.const_smul c, hl_smul, ?_⟩
    apply WithLp.ofLp_injective
    ext1
    · ext1
      ext1
      simp only [WithLp.ofLp_smul, Prod.smul_fst, WeightedLpSpace.smul_toLp]
      have h1 := (hb.const_smul c).coeFn_toLp
      have h2 := hb.coeFn_toLp
      have h3 := Lp.coeFn_smul c (hb.toLp u)
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
      dsimp only [Pi.smul_apply] at hx3
      rw [hx1, hx3, hx2]
      rfl
    · ext1
      simp only [WithLp.ofLp_smul, Prod.smul_snd]
      have h1 := hl_smul.coeFn_toLp
      have h2 := hl.coeFn_toLp
      have h3 := Lp.coeFn_smul c (hl.toLp (Δ u))
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
      dsimp only [Pi.smul_apply] at hx3
      rw [hx1, hx3, hx2, hlap_smul]
      rfl

/-- Forward intersection Hilbert space `V_α = α L²(∂Ω) ∩ H²(Ω)` (`main.tex`, lines 36–37,
99–102, 124), realized as the closure of the trace–Laplacian graph of `C²` functions in
`WithLp 2 (WeightedLpSpace α μb × L²(Ω))`. -/
abbrev WeightedBoundaryH2Space (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (μb : Measure (EuclideanSpace ℝ (Fin d))) (α : ℝ) [Fact (0 < α)] :=
  (smoothTraceLaplacianGraph Ω μb α).topologicalClosure

section WeightedBoundaryH2Ops

variable {Ω : Opens (EuclideanSpace ℝ (Fin d))}
variable {μb : Measure (EuclideanSpace ℝ (Fin d))} {α : ℝ}

/-- Underlying linear map for `WeightedBoundaryH2Space.boundaryTraceL`. -/
@[expose]
def boundaryTraceLinear [Fact (0 < α)] :
    WeightedBoundaryH2Space Ω μb α →ₗ[ℝ] Lp ℝ 2 μb where
  toFun u := (WithLp.ofLp u.val).1.toLp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Continuous linear boundary trace `V_α →L[ℝ] L²(∂Ω)`. -/
@[expose]
def WeightedBoundaryH2Space.boundaryTraceL [Fact (0 < α)] :
    WeightedBoundaryH2Space Ω μb α →L[ℝ] Lp ℝ 2 μb :=
  (boundaryTraceLinear (Ω := Ω) (μb := μb) (α := α)).mkContinuous α⁻¹ fun u ↦ by
    have hα : 0 < α := Fact.out
    rw [inv_mul_eq_div, le_div_iff₀' hα]
    change α * ‖(WithLp.ofLp u.val).1.toLp‖ ≤ ‖u‖
    have h1 : α * ‖(WithLp.ofLp u.val).1.toLp‖ = ‖(WithLp.ofLp u.val).1‖ :=
      (WeightedLpSpace.norm_eq (WithLp.ofLp u.val).1).symm
    rw [h1]
    have hsq : ‖(WithLp.ofLp u.val).1‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      have hp :=
        WithLp.prod_norm_sq_eq_of_L2
          (u.val : WithLp 2
            (WeightedLpSpace α μb ×
              Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
      change ‖u.val‖ ^ 2 = ‖(WithLp.ofLp u.val).1‖ ^ 2 + ‖(WithLp.ofLp u.val).2‖ ^ 2 at hp
      have hcoe_sq : ‖u.val‖ ^ 2 = ‖u‖ ^ 2 := rfl
      nlinarith [sq_nonneg ‖(WithLp.ofLp u.val).2‖]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg u)).mp hsq

/-- Underlying linear map for `WeightedBoundaryH2Space.weakLaplacianL`. -/
@[expose]
def boundaryH2WeakLaplacianLinear [Fact (0 < α)] :
    WeightedBoundaryH2Space Ω μb α →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) where
  toFun u := (WithLp.ofLp u.val).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Continuous linear weak Laplacian `V_α →L[ℝ] L²(Ω)`. -/
@[expose]
def WeightedBoundaryH2Space.weakLaplacianL [Fact (0 < α)] :
    WeightedBoundaryH2Space Ω μb α →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (boundaryH2WeakLaplacianLinear (Ω := Ω) (μb := μb) (α := α)).mkContinuous 1 fun u ↦ by
    rw [one_mul]
    change ‖(WithLp.ofLp u.val).2‖ ≤ ‖u‖
    have hsq : ‖(WithLp.ofLp u.val).2‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      have hp :=
        WithLp.prod_norm_sq_eq_of_L2
          (u.val : WithLp 2
            (WeightedLpSpace α μb ×
              Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
      change ‖u.val‖ ^ 2 = ‖(WithLp.ofLp u.val).1‖ ^ 2 + ‖(WithLp.ofLp u.val).2‖ ^ 2 at hp
      have hcoe_sq : ‖u.val‖ ^ 2 = ‖u‖ ^ 2 := rfl
      nlinarith [sq_nonneg ‖(WithLp.ofLp u.val).1‖]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg u)).mp hsq

/-- Exact inner product identity on `V_α = α L²(∂Ω) ∩ H²(Ω)` (`main.tex`, line 101):
`⟪u, v⟫ = α² ⟪u|_{∂Ω}, v|_{∂Ω}⟫_{L²(∂Ω)} + ⟪Δ u, Δ v⟫_{L²(Ω)}`. -/
theorem WeightedBoundaryH2Space.inner_eq [Fact (0 < α)]
    (u v : WeightedBoundaryH2Space Ω μb α) :
    ⟪u, v⟫_ℝ =
      α ^ 2 *
          ⟪WeightedBoundaryH2Space.boundaryTraceL u,
            WeightedBoundaryH2Space.boundaryTraceL v⟫_ℝ +
        ⟪WeightedBoundaryH2Space.weakLaplacianL u,
          WeightedBoundaryH2Space.weakLaplacianL v⟫_ℝ := by
  change ⟪u.val, v.val⟫_ℝ = _
  rw [WithLp.prod_inner_apply]
  rfl

/-- Norm squared identity on `V_α = α L²(∂Ω) ∩ H²(Ω)`:
`‖u‖² = α² ‖u|_{∂Ω}‖_{L²(∂Ω)}² + ‖Δ u‖_{L²(Ω)}²`. -/
theorem WeightedBoundaryH2Space.norm_sq_eq [Fact (0 < α)]
    (u : WeightedBoundaryH2Space Ω μb α) :
    ‖u‖ ^ 2 =
      α ^ 2 * ‖WeightedBoundaryH2Space.boundaryTraceL u‖ ^ 2 +
        ‖WeightedBoundaryH2Space.weakLaplacianL u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, WeightedBoundaryH2Space.inner_eq,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Canonical embedding of a `C²` function with `L²(∂Ω)` trace and `L²(Ω)` Laplacian into `V_α`. -/
@[expose]
def WeightedBoundaryH2Space.ofContDiff [Fact (0 < α)] (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (hcd : ContDiff ℝ 2 u) (hb : MemLp u 2 μb)
    (hl : MemLp (Δ u) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    WeightedBoundaryH2Space Ω μb α :=
  ⟨WithLp.toLp 2 (⟨hb.toLp u⟩, hl.toLp (Δ u)),
    Submodule.le_topologicalClosure _ ⟨u, hcd, hb, hl, rfl⟩⟩

@[simp]
theorem WeightedBoundaryH2Space.boundaryTraceL_ofContDiff [Fact (0 < α)]
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (hcd : ContDiff ℝ 2 u) (hb : MemLp u 2 μb)
    (hl : MemLp (Δ u) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    WeightedBoundaryH2Space.boundaryTraceL
        (WeightedBoundaryH2Space.ofContDiff (Ω := Ω) (α := α) u hcd hb hl) =
      hb.toLp u :=
  rfl

@[simp]
theorem WeightedBoundaryH2Space.weakLaplacianL_ofContDiff [Fact (0 < α)]
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (hcd : ContDiff ℝ 2 u) (hb : MemLp u 2 μb)
    (hl : MemLp (Δ u) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    WeightedBoundaryH2Space.weakLaplacianL
        (WeightedBoundaryH2Space.ofContDiff (Ω := Ω) (α := α) u hcd hb hl) =
      hl.toLp (Δ u) :=
  rfl

end WeightedBoundaryH2Ops

end WeightedBoundaryH2

end Papers.arxiv_2312_03496

end
