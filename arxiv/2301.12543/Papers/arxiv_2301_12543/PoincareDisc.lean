module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimo Marino, Doriano Brogioli,
   "Covariant Lyapunov vectors as global solutions of a partial differential equation on the
   phase space", arXiv:2301.12543v3, https://arxiv.org/abs/2301.12543, DOI:
   https://doi.org/10.1088/1751-8121/ae1f6d. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Homogeneous.Mautner
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Descent
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Related

/-!
# Unit Tangent Bundle of the Poincaré Disc and Geodesic-Flow CLFs

This module formalizes the Poincaré-disc phase space `(z, ϑ)` and the explicit solutions
`F, v_+, v_-` of the commutator PDE from Section 8 of Massimo Marino and Doriano Brogioli,
`arXiv:2301.12543v3` (`lyapunov.tex`, lines 1605–1676), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_12543.poincareDiscOpen`, `Papers.arxiv_2301_12543.PoincareAngle`,
  `Papers.arxiv_2301_12543.PoincareUTBBase`, `Papers.arxiv_2301_12543.poincareDiscMetric`,
  `Papers.arxiv_2301_12543.PoincareDiscUTB`: the smooth phase space `D × (ℝ / 2πℤ)` with the
  Sasaki metric induced by `ds = 2 / (1 - |z|²) |dz|`.
* `Papers.arxiv_2301_12543.poincareGeodesicField`, `Papers.arxiv_2301_12543.poincareUnstableField`,
  `Papers.arxiv_2301_12543.poincareStableField`: the geodesic vector field `F` and the two
  explicit fields `v_+`, `v_-` from Section 8, together with their constant Sasaki norms
  (`1`, `√2`, `√2`), pairwise orthogonality, linear independence, and Lie brackets
  `[F, v_+] = -1 • v_+`, `[F, v_-] = 1 • v_-`.

## Source correspondence

* Section 8 (`lyapunov.tex`, lines 1616–1676 of `arXiv:2301.12543v3`): `poincareDiscMetric`,
  `PoincareDiscUTB`, `poincareGeodesicField`, `poincareUnstableField`, `poincareStableField`,
  `mlieBracket_poincareGeodesicField_poincareUnstableField`,
  `mlieBracket_poincareGeodesicField_poincareStableField`.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_12543

open Bundle Filter Function Matrix.SpecialLinearGroup MulAction Set TauCeti TopologicalSpace
open scoped ContDiff Manifold MatrixGroups RealInnerProductSpace Topology

/-! ### 1. Poincaré disc, angle circle `ℝ / 2πℤ`, and Sasaki metric -/

/-- Open unit disc `{z : ℂ | ‖z‖ < 1}` as a `TopologicalSpace.Opens ℂ`. -/
def poincareDiscOpen : Opens ℂ := ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩

theorem mem_poincareDiscOpen_iff (z : ℂ) : z ∈ poincareDiscOpen ↔ ‖z‖ < 1 := by
  simp [poincareDiscOpen]

/-- Scoped positivity witness `0 < 2 * π` for `PoincareAngle = AddCircle (2 * π)`. -/
scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

open scoped Papers.arxiv_2301_12543

/-- Quotient angle circle `ℝ / (2πℤ)` with period `2π`. -/
abbrev PoincareAngle : Type := AddCircle (2 * Real.pi)

/-- Quotient projection `ℝ → PoincareAngle` (`θ ↦ θ mod 2π`). -/
abbrev toPoincareAngle : ℝ → PoincareAngle :=
  ((↑) : ℝ → AddCircle (2 * Real.pi))

theorem toPoincareAngle_eq_iff (a b : ℝ) :
    toPoincareAngle a = toPoincareAngle b ↔ ∃ k : ℤ, b = a + k * (2 * Real.pi) := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [zsmul_eq_mul] at hk
    linarith [hk]
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    rw [zsmul_eq_mul]
    ring

/-- Unit complex phase `e^{iϑ}` for `ϑ : PoincareAngle` (well-defined modulo `2π`). -/
def poincareExpI (ϑ : PoincareAngle) : ℂ :=
  Quotient.liftOn' ϑ (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)) fun a b hab ↦ by
    have hmod : toPoincareAngle a = toPoincareAngle b := Quotient.sound' hab
    obtain ⟨k, rfl⟩ := (toPoincareAngle_eq_iff a b).mp hmod
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_mul,
      Complex.ofReal_ofNat, add_mul, Complex.exp_add, mul_assoc,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]

@[simp, grind =]
theorem poincareExpI_toPoincareAngle (θ : ℝ) :
    poincareExpI (toPoincareAngle θ) = Complex.exp ((θ : ℂ) * Complex.I) := by rfl

@[simp]
theorem poincareExpI_zero : poincareExpI 0 = 1 := by
  change Complex.exp ((0 : ℂ) * Complex.I) = 1
  simp

@[simp]
theorem poincareExpI_add (ϑ₁ ϑ₂ : PoincareAngle) :
    poincareExpI (ϑ₁ + ϑ₂) = poincareExpI ϑ₁ * poincareExpI ϑ₂ := by
  obtain ⟨θ₁, rfl⟩ := QuotientAddGroup.mk_surjective ϑ₁
  obtain ⟨θ₂, rfl⟩ := QuotientAddGroup.mk_surjective ϑ₂
  change poincareExpI (toPoincareAngle (θ₁ + θ₂)) = _
  rw [poincareExpI_toPoincareAngle, poincareExpI_toPoincareAngle,
    poincareExpI_toPoincareAngle, Complex.ofReal_add, add_mul, Complex.exp_add]

@[simp]
theorem poincareExpI_neg (ϑ : PoincareAngle) :
    poincareExpI (-ϑ) = star (poincareExpI ϑ) := by
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective ϑ
  change poincareExpI (toPoincareAngle (-θ)) = _
  rw [poincareExpI_toPoincareAngle, poincareExpI_toPoincareAngle,
    Complex.ofReal_neg, neg_mul, Complex.star_def, ← Complex.exp_conj]
  simp

@[simp]
theorem normSq_poincareExpI (ϑ : PoincareAngle) :
    Complex.normSq (poincareExpI ϑ) = 1 := by
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective ϑ
  rw [poincareExpI_toPoincareAngle, ← Complex.sq_norm, Complex.norm_exp_ofReal_mul_I, one_pow]

@[simp]
theorem norm_poincareExpI (ϑ : PoincareAngle) : ‖poincareExpI ϑ‖ = 1 := by
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective ϑ
  rw [poincareExpI_toPoincareAngle, Complex.norm_exp_ofReal_mul_I]

/-- Smooth underlying product manifold `D × (ℝ / 2πℤ)` of the Poincaré disc unit tangent
bundle. -/
abbrev PoincareUTBBase : Type := poincareDiscOpen × PoincareAngle

/-- Smooth boundaryless model with corners `𝓘(ℝ, ℂ).prod 𝓘(ℝ)` for `PoincareUTBBase`. -/
abbrev PoincareModel : ModelWithCorners ℝ (ℂ × ℝ) (ModelProd ℂ ℝ) :=
  𝓘(ℝ, ℂ).prod 𝓘(ℝ)

/-- Open covering domain `{(z, θ) : ℂ × ℝ | ‖z‖ < 1}` in `ℂ × ℝ`. -/
def poincareCoverOpen : Opens (ℂ × ℝ) :=
  ⟨{p : ℂ × ℝ | p.1 ∈ Metric.ball (0 : ℂ) 1}, Metric.isOpen_ball.preimage continuous_fst⟩

@[simp]
theorem mem_poincareCoverOpen_iff (p : ℂ × ℝ) : p ∈ poincareCoverOpen ↔ p.1 ∈ poincareDiscOpen :=
  Iff.rfl

/-- Covering projection `poincareCoverOpen → PoincareUTBBase` modulo `2π` in the angle factor. -/
def poincareCoverProj (p : poincareCoverOpen) : PoincareUTBBase :=
  (⟨p.1.1, p.2⟩, toPoincareAngle p.1.2)

theorem surjective_poincareCoverProj : Surjective poincareCoverProj := fun ⟨z, ϑ⟩ ↦ by
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective ϑ
  exact ⟨⟨(z.1, θ), z.2⟩, rfl⟩

private lemma chartAt_poincareCoverOpen_eq (a b : poincareCoverOpen) :
    chartAt (ℂ × ℝ) a = chartAt (ℂ × ℝ) b := rfl

private lemma mem_baseSet_trivializationAt_poincareCoverOpen (x₀ x : poincareCoverOpen) :
    x ∈ (trivializationAt (ℂ × ℝ) (TangentSpace 𝓘(ℝ, ℂ × ℝ)) x₀).baseSet := by
  change x ∈ (chartAt (ℂ × ℝ) x₀).source
  rw [← chartAt_poincareCoverOpen_eq x x₀]
  exact mem_chart_source (ℂ × ℝ) x

private lemma trivializationAt_tangentSpace_poincareCoverOpen_symmL (x₀ x : poincareCoverOpen) :
    Trivialization.symmL ℝ (trivializationAt (ℂ × ℝ) (TangentSpace 𝓘(ℝ, ℂ × ℝ)) x₀) x =
      ContinuousLinearMap.id ℝ (ℂ × ℝ) := by
  let Z := tangentBundleCore 𝓘(ℝ, ℂ × ℝ) poincareCoverOpen
  have hmem0 := mem_baseSet_trivializationAt_poincareCoverOpen x₀ x
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have h1 : (Trivialization.symmL ℝ (Z.localTriv (achart (ℂ × ℝ) x₀)) x) v =
      (Z.coordChange (achart (ℂ × ℝ) x₀) (Z.indexAt x) x) v :=
    congrFun (congrArg DFunLike.coe (Z.localTriv_symmL hmem0)) v
  change (Trivialization.symmL ℝ (Z.localTriv (achart (ℂ × ℝ) x₀)) x) v = v
  rw [h1]
  have ha : achart (ℂ × ℝ) x₀ = Z.indexAt x :=
    Subtype.ext (chartAt_poincareCoverOpen_eq x₀ x)
  rw [← ha]
  exact Z.coordChange_self (achart (ℂ × ℝ) x₀) x hmem0 v

private lemma trivializationAt_tangentSpace_poincareCoverOpen_apply (x₀ x : poincareCoverOpen)
    (v : TangentSpace 𝓘(ℝ, ℂ × ℝ) x) :
    (trivializationAt (ℂ × ℝ) (TangentSpace 𝓘(ℝ, ℂ × ℝ)) x₀ ⟨x, v⟩).2 = v := by
  let Z := tangentBundleCore 𝓘(ℝ, ℂ × ℝ) poincareCoverOpen
  have hmem0 := mem_baseSet_trivializationAt_poincareCoverOpen x₀ x
  have ha : achart (ℂ × ℝ) x₀ = Z.indexAt x :=
    Subtype.ext (chartAt_poincareCoverOpen_eq x₀ x)
  have h1 : (Z.localTriv (achart (ℂ × ℝ) x₀) ⟨x, v⟩).2 =
      (Z.coordChange (Z.indexAt x) (achart (ℂ × ℝ) x₀) x) v := by
    change ((Z.localTriv (achart (ℂ × ℝ) x₀)).toFun ⟨x, v⟩).2 = _
    simp only [Z, VectorBundleCore.localTriv]
    rfl
  change (Z.localTriv (achart (ℂ × ℝ) x₀) ⟨x, v⟩).2 = v
  rw [h1, ← ha]
  exact Z.coordChange_self (achart (ℂ × ℝ) x₀) x hmem0 v

private lemma hasMFDerivAt_opens_subtypeVal {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (U : Opens V) (x : U) :
    HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, V) (Subtype.val : U → V) x (ContinuousLinearMap.id ℝ V) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have heq : (writtenInExtChartAt 𝓘(ℝ, V) 𝓘(ℝ, V) x (Subtype.val : U → V)) =ᶠ[𝓝 x.1] id := by
    filter_upwards [(chartAt V x).open_target.mem_nhds (mem_chart_target V x)] with y hy
    change ((chartAt V x) ((chartAt V x).symm y : U) : V) = y
    exact (chartAt V x).right_inv hy
  exact (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq (heq.filter_mono nhdsWithin_le_nhds)
    ((chartAt V x).right_inv (mem_chart_target V x))

private lemma hasMFDerivAt_opens_chartSymm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (U : Opens V) (x : U) :
    HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x).symm x.1 (ContinuousLinearMap.id ℝ V) := by
  have hcont : ContinuousAt (chartAt V x).symm x.1 :=
    (chartAt V x).continuousOn_symm.continuousAt
      ((chartAt V x).open_target.mem_nhds (mem_chart_target V x))
  refine ⟨hcont, ?_⟩
  have heq : (writtenInExtChartAt 𝓘(ℝ, V) 𝓘(ℝ, V) x.1 (chartAt V x).symm) =ᶠ[𝓝 x.1] id := by
    filter_upwards [(chartAt V x).open_target.mem_nhds (mem_chart_target V x)] with y hy
    change (chartAt V x) ((chartAt V x).symm y) = y
    exact (chartAt V x).right_inv hy
  exact (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq (heq.filter_mono nhdsWithin_le_nhds)
    ((chartAt V x).right_inv (mem_chart_target V x))

private lemma contMDiffAt_opens_chartSymm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (U : Opens V) (x : U) :
    ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (chartAt V x).symm x.1 :=
  (contMDiffOn_chart_symm (I := 𝓘(ℝ, V)) (x := x) (n := ∞)).contMDiffAt
    ((chartAt V x).open_target.mem_nhds (mem_chart_target V x))

private lemma contMDiff_poincareCoverOpen_of_ambient {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℂ × ℝ → F}
    (hf : ∀ p : poincareCoverOpen, ContDiffAt ℝ ∞ f p.1) :
    ContMDiff 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, F) ∞ (fun p : poincareCoverOpen ↦ f p.1) := fun p₀ ↦
  ((hf p₀).contMDiffAt).comp p₀ (contMDiff_subtype_val p₀)

private lemma contMDiff_tangentSection_poincareCoverOpen
    (V : ℂ × ℝ → ℂ × ℝ) (hV : ∀ p : poincareCoverOpen, ContDiffAt ℝ ∞ V p.1) :
    ContMDiff 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℂ × ℝ)).tangent ∞
      (T% (show (p : poincareCoverOpen) → TangentSpace 𝓘(ℝ, ℂ × ℝ) p from fun p ↦ V p.1)) := by
  intro p₀
  rw [Bundle.contMDiffAt_section_iff]
  have heq : (fun p : poincareCoverOpen ↦
      (trivializationAt (ℂ × ℝ) (TangentSpace 𝓘(ℝ, ℂ × ℝ)) p₀
        ⟨p, (V p.1 : TangentSpace 𝓘(ℝ, ℂ × ℝ) p)⟩).2) = fun p : poincareCoverOpen ↦ V p.1 := by
    funext p
    exact trivializationAt_tangentSpace_poincareCoverOpen_apply p₀ p _
  rw [heq]
  exact contMDiff_poincareCoverOpen_of_ambient hV p₀

private lemma trivializationAt_bilCover (B : poincareCoverOpen → (ℂ × ℝ) →L[ℝ] (ℂ × ℝ) →L[ℝ] ℝ)
    (x₀ x : poincareCoverOpen) :
    (trivializationAt ((ℂ × ℝ) →L[ℝ] (ℂ × ℝ) →L[ℝ] ℝ)
      (fun q : poincareCoverOpen ↦
        TangentSpace 𝓘(ℝ, ℂ × ℝ) q →L[ℝ] TangentSpace 𝓘(ℝ, ℂ × ℝ) q →L[ℝ] ℝ) x₀
      ⟨x, (B x : TangentSpace 𝓘(ℝ, ℂ × ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ × ℝ) x →L[ℝ] ℝ)⟩).2 =
      B x := by
  have hmem0 := mem_baseSet_trivializationAt_poincareCoverOpen x₀ x
  have hsymm := trivializationAt_tangentSpace_poincareCoverOpen_symmL x₀ x
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  change (Trivialization.continuousLinearMap (RingHom.id ℝ)
      (trivializationAt (ℂ × ℝ) (TangentSpace 𝓘(ℝ, ℂ × ℝ)) x₀)
      (trivializationAt ((ℂ × ℝ) →L[ℝ] ℝ)
        (fun q : poincareCoverOpen ↦ TangentSpace 𝓘(ℝ, ℂ × ℝ) q →L[ℝ] ℝ) x₀)
      ⟨x, (B x : TangentSpace 𝓘(ℝ, ℂ × ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ × ℝ) x →L[ℝ] ℝ)⟩).2 u v =
      B x u v
  rw [Bundle.Trivialization.continuousLinearMap_apply]
  dsimp only
  simp only [ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_apply,
    Trivialization.linearMapAt_apply, hsymm]
  have hmem1 : x ∈ (trivializationAt (ℂ × ℝ →L[ℝ] ℝ)
      (fun q : poincareCoverOpen ↦ TangentSpace 𝓘(ℝ, ℂ × ℝ) q →L[ℝ] ℝ) x₀).baseSet :=
    ⟨hmem0, trivial⟩
  simp only [hmem1]
  change (Trivialization.continuousLinearMap (RingHom.id ℝ)
      (trivializationAt (ℂ × ℝ) (TangentSpace 𝓘(ℝ, ℂ × ℝ)) x₀)
      (trivializationAt ℝ (Bundle.Trivial poincareCoverOpen ℝ) x₀)
      ⟨x, _⟩).2 _ = _
  rw [Bundle.Trivialization.continuousLinearMap_apply]
  simp [trivializationAt, hsymm]
  rfl

private lemma chartAt_poincareDiscOpen_eq (a b : poincareDiscOpen) :
    chartAt ℂ a = chartAt ℂ b := rfl

private def poincareCoverDiffeo :
    poincareCoverOpen ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℝ), PoincareModel⟯ (poincareDiscOpen × ℝ) where
  toFun p := (⟨p.1.1, p.2⟩, p.1.2)
  invFun q := ⟨(q.1.1, q.2), q.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := by
    intro p₀
    have hfst : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ) ∞
        (fun p : poincareCoverOpen ↦ p.1.1) p₀ :=
      (contDiff_fst.contMDiff.comp (contMDiff_subtype_val :
        ContMDiff 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ Subtype.val)) p₀
    have hsnd : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ) ∞
        (fun p : poincareCoverOpen ↦ p.1.2) p₀ :=
      (contDiff_snd.contMDiff.comp (contMDiff_subtype_val :
        ContMDiff 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ Subtype.val)) p₀
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ) ∞
        (fun p : poincareCoverOpen ↦ (⟨p.1.1, p.2⟩ : poincareDiscOpen)) p₀ := by
      refine ((contMDiffAt_opens_chartSymm poincareDiscOpen
        (⟨p₀.1.1, p₀.2⟩ : poincareDiscOpen)).comp p₀ hfst).congr_of_eventuallyEq
        (Eventually.of_forall fun p ↦ ?_)
      have hp : p.1.1 ∈ (chartAt ℂ (⟨p₀.1.1, p₀.2⟩ : poincareDiscOpen)).target := by
        rw [← chartAt_poincareDiscOpen_eq (⟨p.1.1, p.2⟩ : poincareDiscOpen)]
        exact mem_chart_target ℂ (⟨p.1.1, p.2⟩ : poincareDiscOpen)
      exact Subtype.ext ((chartAt ℂ (⟨p₀.1.1, p₀.2⟩ : poincareDiscOpen)).right_inv hp).symm
    exact h1.prodMk hsnd
  contMDiff_invFun := by
    intro q₀
    have hfst : ContMDiffAt PoincareModel 𝓘(ℝ, ℂ) ∞
        (fun q : poincareDiscOpen × ℝ ↦ (q.1 : ℂ)) q₀ :=
      (contMDiff_subtype_val (I := 𝓘(ℝ, ℂ)) q₀.1).comp q₀ contMDiffAt_fst
    have hsnd : ContMDiffAt PoincareModel 𝓘(ℝ) ∞ (fun q : poincareDiscOpen × ℝ ↦ q.2) q₀ :=
      contMDiffAt_snd
    have hpair : ContMDiffAt PoincareModel 𝓘(ℝ, ℂ × ℝ) ∞
        (fun q : poincareDiscOpen × ℝ ↦ (q.1.1, q.2)) q₀ :=
      ((contDiff_id : ContDiff ℝ ∞ (fun x : ℂ × ℝ ↦ x)).contMDiff.contMDiffAt).comp q₀
        (hfst.prodMk_space hsnd)
    refine ((contMDiffAt_opens_chartSymm poincareCoverOpen
      (⟨(q₀.1.1, q₀.2), q₀.1.2⟩ : poincareCoverOpen)).comp q₀ hpair).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ ?_)
    have hq : (q.1.1, q.2) ∈
        (chartAt (ℂ × ℝ) (⟨(q₀.1.1, q₀.2), q₀.1.2⟩ : poincareCoverOpen)).target := by
      rw [← chartAt_poincareCoverOpen_eq (⟨(q.1.1, q.2), q.1.2⟩ : poincareCoverOpen)]
      exact mem_chart_target (ℂ × ℝ) (⟨(q.1.1, q.2), q.1.2⟩ : poincareCoverOpen)
    exact Subtype.ext
      ((chartAt (ℂ × ℝ) (⟨(q₀.1.1, q₀.2), q₀.1.2⟩ : poincareCoverOpen)).right_inv hq).symm

private lemma isLocalDiffeomorph_poincareCoverProj :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) PoincareModel ∞ poincareCoverProj := by
  have hprod : IsLocalDiffeomorph PoincareModel PoincareModel ∞
      (Prod.map (id : poincareDiscOpen → poincareDiscOpen) toPoincareAngle) :=
    (Diffeomorph.refl 𝓘(ℝ, ℂ) poincareDiscOpen ∞).isLocalDiffeomorph.prodMap
      (AddCircle.isLocalDiffeomorph_coe (2 * Real.pi) ∞)
  have heq : poincareCoverProj =
      (Prod.map (id : poincareDiscOpen → poincareDiscOpen) toPoincareAngle) ∘
        poincareCoverDiffeo := rfl
  rw [heq]
  exact fun p ↦ (poincareCoverDiffeo.isLocalDiffeomorph p).comp _ _ (hprod _)

private lemma mfderiv_poincareCoverProj (p : poincareCoverOpen) :
    mfderiv 𝓘(ℝ, ℂ × ℝ) PoincareModel poincareCoverProj p =
      ContinuousLinearMap.id ℝ (ℂ × ℝ) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ)
      (fun q : poincareCoverOpen ↦ (poincareCoverProj q).1) p
      (ContinuousLinearMap.fst ℝ ℂ ℝ) := by
    have hmap : (fun q : poincareCoverOpen ↦ (poincareCoverProj q).1) =
        (chartAt ℂ (⟨p.1.1, p.2⟩ : poincareDiscOpen)).symm ∘
          (fun q : poincareCoverOpen ↦ q.1.1) := by
      funext q
      have hq : q.1.1 ∈ (chartAt ℂ (⟨p.1.1, p.2⟩ : poincareDiscOpen)).target := by
        rw [← chartAt_poincareDiscOpen_eq (⟨q.1.1, q.2⟩ : poincareDiscOpen)]
        exact mem_chart_target ℂ (⟨q.1.1, q.2⟩ : poincareDiscOpen)
      exact Subtype.ext ((chartAt ℂ (⟨p.1.1, p.2⟩ : poincareDiscOpen)).right_inv hq).symm
    rw [hmap]
    have hs := hasMFDerivAt_opens_chartSymm poincareDiscOpen (⟨p.1.1, p.2⟩ : poincareDiscOpen)
    have ha := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℝ) (p := p.1)).hasMFDerivAt.comp p
      (hasMFDerivAt_opens_subtypeVal poincareCoverOpen p)
    exact (hs.comp p ha).congr_mfderiv rfl
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ)
      (fun q : poincareCoverOpen ↦ (poincareCoverProj q).2) p
      (ContinuousLinearMap.snd ℝ ℂ ℝ) := by
    have hcoe : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) toPoincareAngle p.1.2 (ContinuousLinearMap.id ℝ ℝ) := by
      have hm := ((AddCircle.contMDiff_coe (2 * Real.pi) ∞) p.1.2).mdifferentiableAt
        (by simp) |>.hasMFDerivAt
      rwa [AddCircle.mfderiv_coe] at hm
    have ha := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℂ) (F := ℝ) (p := p.1)).hasMFDerivAt.comp p
      (hasMFDerivAt_opens_subtypeVal poincareCoverOpen p)
    exact (hcoe.comp p ha).congr_mfderiv rfl
  exact (h1.prodMk h2).mfderiv

/-- Conformal factor `2 / (1 - |z|²)` of the Poincaré disc metric (`lyapunov.tex`, Eq. (70)). -/
def poincareScale (z : ℂ) : ℝ := 2 / (1 - Complex.normSq z)

theorem poincareScale_def (z : ℂ) : poincareScale z = 2 / (1 - Complex.normSq z) := by rfl

theorem one_sub_normSq_pos {z : ℂ} (hz : z ∈ poincareDiscOpen) :
    0 < 1 - Complex.normSq z := by
  rw [mem_poincareDiscOpen_iff] at hz
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg z]

theorem poincareScale_pos {z : ℂ} (hz : z ∈ poincareDiscOpen) : 0 < poincareScale z :=
  div_pos two_pos (one_sub_normSq_pos hz)

theorem poincareScale_ne_zero {z : ℂ} (hz : z ∈ poincareDiscOpen) : poincareScale z ≠ 0 :=
  (poincareScale_pos hz).ne'

private lemma contDiffAt_poincareScale {z : ℂ} (hz : z ∈ poincareDiscOpen) :
    ContDiffAt ℝ ∞ poincareScale z := by
  have hns : ContDiff ℝ ∞ (fun w : ℂ ↦ 1 - Complex.normSq w) := by
    have heq : (fun w : ℂ ↦ 1 - Complex.normSq w) = fun w : ℂ ↦ 1 - ‖w‖ ^ 2 := by
      funext w
      rw [Complex.normSq_eq_norm_sq]
    rw [heq]
    exact contDiff_const.sub ((contDiff_id : ContDiff ℝ ∞ (fun w : ℂ ↦ w)).norm_sq ℝ)
  exact contDiff_const.contDiffAt.div (hns.contDiffAt) (one_sub_normSq_pos hz).ne'

/-- Real inner product on `ℂ` as an `ℝ`-bilinear continuous map `ℂ →L[ℝ] ℂ →L[ℝ] ℝ`. -/
private def complexRealInnerBL : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun w ↦ inner ℝ u w
          map_add' := fun w₁ w₂ ↦ inner_add_right u w₁ w₂
          map_smul' := fun c w ↦ by simp; ring }
      map_add' := fun u₁ u₂ ↦ by ext w; simp [inner_add_left]
      map_smul' := fun c u ↦ by ext w; simp; ring }
    1 (fun u w ↦ by simpa using abs_real_inner_le_norm u w)

private lemma complexRealInnerBL_apply (u w : ℂ) : complexRealInnerBL u w = inner ℝ u w := rfl

/-- Sasaki connection 1-form `ω_z(u₁, u₂) = u₂ + (2 / (1 - |z|²)) Im(conj z * u₁)` as a
continuous linear form on `ℂ × ℝ`. -/
def poincareSasakiForm (z : ℂ) : (ℂ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ ℂ ℝ +
    poincareScale z •
      (Complex.imCLM.comp
        ((ContinuousLinearMap.mul ℝ ℂ (star z)).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)))

@[simp, grind =]
theorem poincareSasakiForm_apply (z : ℂ) (u : ℂ × ℝ) :
    poincareSasakiForm z u = u.2 + poincareScale z * (star z * u.1).im := by rfl

private def poincareSasakiLinearPart : ℂ →L[ℝ] ((ℂ × ℝ) →L[ℝ] ℝ) :=
  ((ContinuousLinearMap.compL ℝ (ℂ × ℝ) ℂ ℝ Complex.imCLM).comp
      ((ContinuousLinearMap.compL ℝ (ℂ × ℝ) ℂ ℂ).flip (ContinuousLinearMap.fst ℝ ℂ ℝ) |>.comp
        (ContinuousLinearMap.mul ℝ ℂ : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ)))).comp
    Complex.conjCLE.toContinuousLinearMap

private lemma poincareSasakiForm_eq (z : ℂ) :
    poincareSasakiForm z =
      ContinuousLinearMap.snd ℝ ℂ ℝ + poincareScale z • poincareSasakiLinearPart z := rfl

private lemma contDiffAt_poincareSasakiForm {z : ℂ} (hz : z ∈ poincareDiscOpen) :
    ContDiffAt ℝ ∞ poincareSasakiForm z := by
  have heq : poincareSasakiForm = fun w ↦
      ContinuousLinearMap.snd ℝ ℂ ℝ + poincareScale w • poincareSasakiLinearPart w :=
    funext poincareSasakiForm_eq
  rw [heq]
  exact contDiffAt_const.add
    ((contDiffAt_poincareScale hz).smul poincareSasakiLinearPart.contDiff.contDiffAt)

/-- Sasaki bilinear metric tensor on `ℂ × ℝ` at base point `z`:
`g((u₁, u₂), (w₁, w₂)) = (2 / (1 - |z|²))² ⟪u₁, w₁⟫_ℝ + ω_z(u) ω_z(w)`. -/
def poincareBilinearAt (z : ℂ) : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ) →L[ℝ] ℝ :=
  (poincareScale z ^ 2) •
      (complexRealInnerBL.bilinearComp
        (ContinuousLinearMap.fst ℝ ℂ ℝ) (ContinuousLinearMap.fst ℝ ℂ ℝ)) +
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (poincareSasakiForm z) (poincareSasakiForm z)

@[simp, grind =]
theorem poincareBilinearAt_apply (z : ℂ) (u w : ℂ × ℝ) :
    poincareBilinearAt z u w =
      poincareScale z ^ 2 * inner ℝ u.1 w.1 +
        (u.2 + poincareScale z * (star z * u.1).im) *
          (w.2 + poincareScale z * (star z * w.1).im) := by
  simp [poincareBilinearAt, complexRealInnerBL_apply, poincareSasakiForm_apply]
  ring

private lemma contDiffAt_poincareBilinearAt {z : ℂ} (hz : z ∈ poincareDiscOpen) :
    ContDiffAt ℝ ∞ poincareBilinearAt z := by
  have hsc := contDiffAt_poincareScale hz
  have hterm1 : ContDiffAt ℝ ∞
      (fun w : ℂ ↦ (poincareScale w ^ 2) •
        (complexRealInnerBL.bilinearComp
          (ContinuousLinearMap.fst ℝ ℂ ℝ) (ContinuousLinearMap.fst ℝ ℂ ℝ))) z :=
    (hsc.pow 2).smul contDiffAt_const
  have hf := contDiffAt_poincareSasakiForm hz
  let bcomp : ((ℂ × ℝ) →L[ℝ] ℝ) →L[ℝ] ((ℂ × ℝ) →L[ℝ] ℝ) →L[ℝ] ((ℂ × ℝ) →L[ℝ] (ℂ × ℝ) →L[ℝ] ℝ) :=
    LinearMap.mkContinuous₂
      { toFun := fun φ ↦
          { toFun := fun ψ ↦ (ContinuousLinearMap.mul ℝ ℝ).bilinearComp φ ψ
            map_add' := fun ψ₁ ψ₂ ↦ ContinuousLinearMap.ext fun u ↦
              ContinuousLinearMap.ext fun v ↦ by
                change φ u * (ψ₁ v + ψ₂ v) = φ u * ψ₁ v + φ u * ψ₂ v; ring
            map_smul' := fun c ψ ↦ ContinuousLinearMap.ext fun u ↦
              ContinuousLinearMap.ext fun v ↦ by
                change φ u * (c * ψ v) = c * (φ u * ψ v); ring }
        map_add' := fun φ₁ φ₂ ↦ LinearMap.ext fun ψ ↦ ContinuousLinearMap.ext fun u ↦
          ContinuousLinearMap.ext fun v ↦ by
            change (φ₁ u + φ₂ u) * ψ v = φ₁ u * ψ v + φ₂ u * ψ v; ring
        map_smul' := fun c φ ↦ LinearMap.ext fun ψ ↦ ContinuousLinearMap.ext fun u ↦
          ContinuousLinearMap.ext fun v ↦ by
            change (c * φ u) * ψ v = c * (φ u * ψ v); ring }
      1 (fun φ ψ ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        simp only [Real.norm_eq_abs, one_mul]
        calc |φ u * ψ v|
            = |φ u| * |ψ v| := abs_mul _ _
          _ ≤ (‖φ‖ * ‖u‖) * (‖ψ‖ * ‖v‖) :=
              mul_le_mul (φ.le_opNorm u) (ψ.le_opNorm v) (abs_nonneg _) (by positivity)
          _ = ‖φ‖ * ‖ψ‖ * ‖u‖ * ‖v‖ := by ring)
  have hterm2 : ContDiffAt ℝ ∞
      (fun w : ℂ ↦ (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
        (poincareSasakiForm w) (poincareSasakiForm w)) z :=
    (bcomp.contDiff.contDiffAt.comp z hf).clm_apply hf
  exact hterm1.add hterm2

private lemma poincareBilinearAt_symm (z : ℂ) (u w : ℂ × ℝ) :
    poincareBilinearAt z u w = poincareBilinearAt z w u := by
  simp only [poincareBilinearAt_apply, real_inner_comm]
  ring

private lemma poincareBilinearAt_pos {z : ℂ} (hz : z ∈ poincareDiscOpen) {u : ℂ × ℝ}
    (hu : u ≠ 0) : 0 < poincareBilinearAt z u u := by
  rw [poincareBilinearAt_apply, real_inner_self_eq_norm_sq]
  have hsc := poincareScale_pos hz
  have ht2 : 0 ≤ (u.2 + poincareScale z * (star z * u.1).im) ^ 2 := sq_nonneg _
  by_cases hu1 : u.1 = 0
  · have hu2 : u.2 ≠ 0 := fun h0 ↦ hu (Prod.ext hu1 h0)
    simp only [hu1, mul_zero, Complex.zero_im, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    have : 0 < u.2 * u.2 := mul_self_pos.mpr hu2
    linarith
  · have hpos1 : 0 < poincareScale z ^ 2 * ‖u.1‖ ^ 2 :=
      mul_pos (pow_pos hsc 2) (pow_pos (norm_pos_iff.mpr hu1) 2)
    nlinarith

private lemma poincareBilinearAt_isVonNBounded {z : ℂ} (hz : z ∈ poincareDiscOpen) :
    Bornology.IsVonNBounded ℝ {u : ℂ × ℝ | poincareBilinearAt z u u < 1} := by
  have hsc := poincareScale_pos hz
  set R : ℝ := max (1 / poincareScale z) 2
  rw [NormedSpace.isVonNBounded_iff]
  refine Metric.isBounded_iff_subset_closedBall (0 : ℂ × ℝ) |>.mpr ⟨R, fun u hu ↦ ?_⟩
  rw [mem_ofPred_eq, poincareBilinearAt_apply, real_inner_self_eq_norm_sq] at hu
  have ht1 : 0 ≤ poincareScale z ^ 2 * ‖u.1‖ ^ 2 := by positivity
  have ht2 : 0 ≤ (u.2 + poincareScale z * (star z * u.1).im) ^ 2 := sq_nonneg _
  have h1sq : (poincareScale z * ‖u.1‖) ^ 2 < 1 := by
    have : (poincareScale z * ‖u.1‖) ^ 2 = poincareScale z ^ 2 * ‖u.1‖ ^ 2 := by ring
    nlinarith
  have h1 : ‖u.1‖ ≤ 1 / poincareScale z := by
    have hlt : poincareScale z * ‖u.1‖ < 1 := by nlinarith [norm_nonneg u.1]
    exact (le_div_iff₀' hsc).mpr hlt.le
  have h2sq : (u.2 + poincareScale z * (star z * u.1).im) ^ 2 ≤ 1 := by nlinarith
  have h2abs : |u.2 + poincareScale z * (star z * u.1).im| ≤ 1 :=
    abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have him : |poincareScale z * (star z * u.1).im| ≤ 1 := by
    rw [abs_mul, abs_of_pos hsc]
    calc poincareScale z * |(star z * u.1).im|
        ≤ poincareScale z * ‖star z * u.1‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) hsc.le
      _ = poincareScale z * (‖z‖ * ‖u.1‖) := by rw [norm_mul, norm_star]
      _ ≤ poincareScale z * (1 * (1 / poincareScale z)) := by
          have hz1 : ‖z‖ ≤ 1 := ((mem_poincareDiscOpen_iff z).mp hz).le
          gcongr
      _ = 1 := by field_simp [hsc.ne']
  have hu2 : ‖u.2‖ ≤ 2 := by
    rw [Real.norm_eq_abs]
    calc |u.2| = |(u.2 + poincareScale z * (star z * u.1).im) -
          poincareScale z * (star z * u.1).im| := by ring_nf
      _ ≤ |u.2 + poincareScale z * (star z * u.1).im| +
          |poincareScale z * (star z * u.1).im| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add h2abs him
      _ = 2 := by norm_num
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact max_le (h1.trans (le_max_left _ _)) (hu2.trans (le_max_right _ _))

private def toBilPoincareCover (B : poincareCoverOpen → (ℂ × ℝ) →L[ℝ] (ℂ × ℝ) →L[ℝ] ℝ) :
    (p : poincareCoverOpen) →
      (TangentSpace 𝓘(ℝ, ℂ × ℝ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℂ × ℝ) p →L[ℝ] ℝ) :=
  fun p ↦ B p

/-- Smooth Sasaki Riemannian metric on the open covering space `poincareCoverOpen`. -/
def poincareCoverMetric :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ × ℝ) ∞ (ℂ × ℝ)
      (fun p : poincareCoverOpen ↦ TangentSpace 𝓘(ℝ, ℂ × ℝ) p) where
  inner := toBilPoincareCover (fun p ↦ poincareBilinearAt p.1.1)
  symm p u w := poincareBilinearAt_symm p.1.1 u w
  pos p u hu := poincareBilinearAt_pos p.2 hu
  isVonNBounded p := poincareBilinearAt_isVonNBounded p.2
  contMDiff := by
    intro p₀
    rw [Bundle.contMDiffAt_section_iff]
    have heq : (fun x : poincareCoverOpen ↦
        (trivializationAt ((ℂ × ℝ) →L[ℝ] (ℂ × ℝ) →L[ℝ] ℝ)
          (fun q : poincareCoverOpen ↦
            TangentSpace 𝓘(ℝ, ℂ × ℝ) q →L[ℝ] TangentSpace 𝓘(ℝ, ℂ × ℝ) q →L[ℝ] ℝ) p₀
          ⟨x, toBilPoincareCover (fun q ↦ poincareBilinearAt q.1.1) x⟩).2) =
        fun x : poincareCoverOpen ↦ poincareBilinearAt x.1.1 := by
      funext x
      exact trivializationAt_bilCover (fun q ↦ poincareBilinearAt q.1.1) p₀ x
    rw [heq]
    have hfst : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ) ∞
        (fun x : poincareCoverOpen ↦ x.1.1) p₀ :=
      (contDiff_fst.contMDiff.comp (contMDiff_subtype_val :
        ContMDiff 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ Subtype.val)) p₀
    exact ((contDiffAt_poincareBilinearAt p₀.2).contMDiffAt).comp p₀ hfst

/-- Smooth Sasaki Riemannian metric descended to `PoincareUTBBase = D × (ℝ / 2πℤ)`. -/
def poincareDiscMetric :
    Bundle.ContMDiffRiemannianMetric PoincareModel ∞ (ℂ × ℝ)
      (fun q : PoincareUTBBase ↦ TangentSpace PoincareModel q) :=
  poincareCoverMetric.descend
    (show IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) PoincareModel (∞ + 1) poincareCoverProj from
      isLocalDiffeomorph_poincareCoverProj)
    surjective_poincareCoverProj
    (by
      intro x x' v w v' w' hx hv hw
      rw [mfderiv_poincareCoverProj, mfderiv_poincareCoverProj] at hv hw
      have hz : x.1.1 = x'.1.1 := congrArg (fun q : PoincareUTBBase ↦ (q.1 : ℂ)) hx
      change poincareBilinearAt x.1.1 v w = poincareBilinearAt x'.1.1 v' w'
      have hv' : (v : ℂ × ℝ) = v' := hv
      have hw' : (w : ℂ × ℝ) = w' := hw
      rw [hz, hv', hw'])

/-- Smooth three-dimensional unit tangent bundle `T¹ D` of the Poincaré disc (`lyapunov.tex`,
Section 8). -/
abbrev PoincareDiscUTB : Type := TauCeti.WithMetric poincareDiscMetric

/-- Projection `(z, ϑ) ↦ (z, ϑ) ∈ PoincareDiscUTB`. -/
def poincareMk (z : poincareDiscOpen) (ϑ : PoincareAngle) : PoincareDiscUTB :=
  TauCeti.WithMetric.toWithMetric poincareDiscMetric (z, ϑ)

/-- Covering map `poincareCoverOpen → PoincareDiscUTB`. -/
def poincareCoverMk : poincareCoverOpen → PoincareDiscUTB :=
  TauCeti.WithMetric.toWithMetric poincareDiscMetric ∘ poincareCoverProj

@[simp, grind =]
theorem ofWithMetric_poincareMk (z : poincareDiscOpen) (ϑ : PoincareAngle) :
    (poincareMk z ϑ).ofWithMetric = (z, ϑ) := by rw [poincareMk]

@[simp]
theorem poincareMk_ofWithMetric (p : PoincareDiscUTB) :
    poincareMk p.ofWithMetric.1 p.ofWithMetric.2 = p := by rw [poincareMk]

theorem poincareMk_toPoincareAngle (z : poincareDiscOpen) (θ : ℝ) :
    poincareMk z (toPoincareAngle θ) =
      poincareCoverMk ⟨(z.1, θ), (mem_poincareCoverOpen_iff _).mpr z.2⟩ := by
  rw [poincareMk, poincareCoverMk, Function.comp_apply, poincareCoverProj]

theorem poincareCoverMk_surjective : Surjective poincareCoverMk := by
  rw [poincareCoverMk, ← TauCeti.WithMetric.coe_diffeomorph_symm (g := poincareDiscMetric) ∞]
  exact (TauCeti.WithMetric.diffeomorph poincareDiscMetric ∞).symm.surjective.comp
    surjective_poincareCoverProj

theorem isLocalDiffeomorph_poincareCoverMk :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) PoincareModel ∞ poincareCoverMk := fun p ↦ by
  have hto : IsLocalDiffeomorph PoincareModel PoincareModel ∞
      (TauCeti.WithMetric.toWithMetric poincareDiscMetric) := by
    rw [← TauCeti.WithMetric.coe_diffeomorph_symm (g := poincareDiscMetric) ∞]
    exact (TauCeti.WithMetric.diffeomorph poincareDiscMetric ∞).symm.isLocalDiffeomorph
  exact (isLocalDiffeomorph_poincareCoverProj p).comp _ _ (hto _)

theorem contMDiff_poincareCoverMk :
    ContMDiff 𝓘(ℝ, ℂ × ℝ) PoincareModel ∞ poincareCoverMk :=
  isLocalDiffeomorph_poincareCoverMk.contMDiff

theorem poincareDiscUTB_t2Space : T2Space PoincareDiscUTB :=
  (TauCeti.WithMetric.homeomorph poincareDiscMetric).symm.t2Space

scoped instance instT2SpacePoincareDiscUTB : T2Space PoincareDiscUTB :=
  poincareDiscUTB_t2Space

theorem poincareDiscUTB_secondCountableTopology : SecondCountableTopology PoincareDiscUTB :=
  (TauCeti.WithMetric.homeomorph poincareDiscMetric).secondCountableTopology

scoped instance instSecondCountableTopologyPoincareDiscUTB :
    SecondCountableTopology PoincareDiscUTB := poincareDiscUTB_secondCountableTopology

theorem poincareDiscUTB_boundaryless : BoundarylessManifold PoincareModel PoincareDiscUTB :=
  (TauCeti.WithMetric.diffeomorph poincareDiscMetric ∞).isLocalDiffeomorph.boundarylessManifold
    (by simp)

scoped instance instBoundarylessPoincareDiscUTB :
    BoundarylessManifold PoincareModel PoincareDiscUTB := poincareDiscUTB_boundaryless

theorem mfderiv_poincareCoverMk (p : poincareCoverOpen) :
    mfderiv 𝓘(ℝ, ℂ × ℝ) PoincareModel poincareCoverMk p =
      ContinuousLinearMap.id ℝ (ℂ × ℝ) := by
  have h1 : MDifferentiableAt PoincareModel PoincareModel
      (TauCeti.WithMetric.toWithMetric poincareDiscMetric) (poincareCoverProj p) := by
    rw [← TauCeti.WithMetric.coe_diffeomorph_symm (g := poincareDiscMetric) ∞]
    exact ((TauCeti.WithMetric.diffeomorph poincareDiscMetric ∞).symm.contMDiffAt).mdifferentiableAt
      (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) PoincareModel poincareCoverProj p :=
    (isLocalDiffeomorph_poincareCoverProj p).contMDiffAt.mdifferentiableAt (by simp)
  rw [poincareCoverMk, mfderiv_comp p h1 h2, TauCeti.WithMetric.mfderiv_toWithMetric,
    mfderiv_poincareCoverProj]
  rfl

private lemma poincareDiscMetric_inner (y : PoincareUTBBase)
    (u w : TangentSpace PoincareModel y) :
    poincareDiscMetric.inner y u w = poincareBilinearAt (y.1 : ℂ) u w := by
  obtain ⟨q, rfl⟩ := surjective_poincareCoverProj y
  let uq : TangentSpace 𝓘(ℝ, ℂ × ℝ) q := (u : ℂ × ℝ)
  let wq : TangentSpace 𝓘(ℝ, ℂ × ℝ) q := (w : ℂ × ℝ)
  have hu : mfderiv 𝓘(ℝ, ℂ × ℝ) PoincareModel poincareCoverProj q uq = u := by
    rw [mfderiv_poincareCoverProj]; rfl
  have hw : mfderiv 𝓘(ℝ, ℂ × ℝ) PoincareModel poincareCoverProj q wq = w := by
    rw [mfderiv_poincareCoverProj]; rfl
  have hd := poincareCoverMetric.descend_inner_mfderiv
    (show IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) PoincareModel (∞ + 1) poincareCoverProj from
      isLocalDiffeomorph_poincareCoverProj)
    surjective_poincareCoverProj
    (by
      intro x x' v₁ v₂ v₁' v₂' hx hv₁ hv₂
      rw [mfderiv_poincareCoverProj, mfderiv_poincareCoverProj] at hv₁ hv₂
      have hz : x.1.1 = x'.1.1 := congrArg (fun a : PoincareUTBBase ↦ (a.1 : ℂ)) hx
      change poincareBilinearAt x.1.1 v₁ v₂ = poincareBilinearAt x'.1.1 v₁' v₂'
      have hv₁' : (v₁ : ℂ × ℝ) = v₁' := hv₁
      have hv₂' : (v₂ : ℂ × ℝ) = v₂' := hv₂
      rw [hz, hv₁', hv₂'])
    q uq wq
  change poincareDiscMetric.inner (poincareCoverProj q) u w =
    poincareBilinearAt q.1.1 u w
  dsimp only [poincareDiscMetric]
  conv_lhs => rw [← hu, ← hw]
  exact hd

@[simp, grind =]
theorem inner_poincareDiscUTB (p : PoincareDiscUTB) (u w : TangentSpace PoincareModel p) :
    inner ℝ u w = poincareBilinearAt (p.ofWithMetric.1 : ℂ) u w := by
  rw [TauCeti.WithMetric.inner_def, TauCeti.WithMetric.mfderiv_ofWithMetric,
    poincareDiscMetric_inner]
  rfl

/-! ### 2. Geodesic field `F`, PDE solutions `v_+`, `v_-`, norms, and Lie brackets -/

private def poincareGeodesicAmbient (p : ℂ × ℝ) : ℂ × ℝ :=
  (((1 - Complex.normSq p.1) / 2 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I),
    (p.1 * Complex.exp (-(p.2 : ℂ) * Complex.I)).im)

private def poincareUnstableAmbient (p : ℂ × ℝ) : ℂ × ℝ :=
  (Complex.I * (((1 - Complex.normSq p.1) / 2 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)),
    1 - (p.1 * Complex.exp (-(p.2 : ℂ) * Complex.I)).re)

private def poincareStableAmbient (p : ℂ × ℝ) : ℂ × ℝ :=
  (-Complex.I * (((1 - Complex.normSq p.1) / 2 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)),
    1 + (p.1 * Complex.exp (-(p.2 : ℂ) * Complex.I)).re)

/-- Geodesic vector field `F(z, ϑ) = (((1 - |z|²)/2) e^{iϑ}, Im(z e^{-iϑ}))` on `PoincareDiscUTB`
(`lyapunov.tex`, Eq. (69)). -/
def poincareGeodesicField (p : PoincareDiscUTB) : TangentSpace PoincareModel p :=
  (((1 - Complex.normSq (p.ofWithMetric.1 : ℂ)) / 2 : ℂ) * poincareExpI p.ofWithMetric.2,
    ((p.ofWithMetric.1 : ℂ) * star (poincareExpI p.ofWithMetric.2)).im)

theorem poincareGeodesicField_def (p : PoincareDiscUTB) :
    poincareGeodesicField p =
      (((1 - Complex.normSq (p.ofWithMetric.1 : ℂ)) / 2 : ℂ) * poincareExpI p.ofWithMetric.2,
        ((p.ofWithMetric.1 : ℂ) * star (poincareExpI p.ofWithMetric.2)).im) := by
  rw [poincareGeodesicField]

/-- Unstable PDE solution `v_+(z, ϑ) = (i((1 - |z|²)/2) e^{iϑ}, 1 - Re(z e^{-iϑ}))` on
`PoincareDiscUTB` (`lyapunov.tex`, Eq. (70)). -/
def poincareUnstableField (p : PoincareDiscUTB) : TangentSpace PoincareModel p :=
  (Complex.I * (((1 - Complex.normSq (p.ofWithMetric.1 : ℂ)) / 2 : ℂ) *
      poincareExpI p.ofWithMetric.2),
    1 - ((p.ofWithMetric.1 : ℂ) * star (poincareExpI p.ofWithMetric.2)).re)

theorem poincareUnstableField_def (p : PoincareDiscUTB) :
    poincareUnstableField p = (Complex.I * (((1 - Complex.normSq
      (p.ofWithMetric.1 : ℂ)) / 2 : ℂ) * poincareExpI p.ofWithMetric.2),
      1 - ((p.ofWithMetric.1 : ℂ) * star (poincareExpI p.ofWithMetric.2)).re) := by
  rw [poincareUnstableField]

/-- Stable PDE solution `v_-(z, ϑ) = (-i((1 - |z|²)/2) e^{iϑ}, 1 + Re(z e^{-iϑ}))` on
`PoincareDiscUTB` (`lyapunov.tex`, Eq. (71)). -/
def poincareStableField (p : PoincareDiscUTB) : TangentSpace PoincareModel p :=
  (-Complex.I * (((1 - Complex.normSq (p.ofWithMetric.1 : ℂ)) / 2 : ℂ) *
      poincareExpI p.ofWithMetric.2),
    1 + ((p.ofWithMetric.1 : ℂ) * star (poincareExpI p.ofWithMetric.2)).re)

theorem poincareStableField_def (p : PoincareDiscUTB) :
    poincareStableField p = (-Complex.I * (((1 - Complex.normSq
      (p.ofWithMetric.1 : ℂ)) / 2 : ℂ) * poincareExpI p.ofWithMetric.2),
      1 + ((p.ofWithMetric.1 : ℂ) * star (poincareExpI p.ofWithMetric.2)).re) := by
  rw [poincareStableField]

private lemma star_poincareExpI_toPoincareAngle (t : ℝ) :
    star (poincareExpI (toPoincareAngle t)) = Complex.exp (-(t : ℂ) * Complex.I) := by
  rw [poincareExpI_toPoincareAngle, Complex.star_def, ← Complex.exp_conj]; simp [neg_mul]

private lemma poincareGeodesicField_coverMk (q : poincareCoverOpen) :
    poincareGeodesicField (poincareCoverMk q) =
      mfderiv 𝓘(ℝ, ℂ × ℝ) PoincareModel poincareCoverMk q
        (poincareGeodesicAmbient q.1 : TangentSpace 𝓘(ℝ, ℂ × ℝ) q) := by
  rw [mfderiv_poincareCoverMk]
  simp only [poincareGeodesicField, poincareCoverMk, TauCeti.WithMetric.ofWithMetric_toWithMetric,
    poincareCoverProj, poincareGeodesicAmbient, Function.comp_apply]
  rw [star_poincareExpI_toPoincareAngle, poincareExpI_toPoincareAngle]; rfl

private lemma poincareUnstableField_coverMk (q : poincareCoverOpen) :
    poincareUnstableField (poincareCoverMk q) =
      mfderiv 𝓘(ℝ, ℂ × ℝ) PoincareModel poincareCoverMk q
        (poincareUnstableAmbient q.1 : TangentSpace 𝓘(ℝ, ℂ × ℝ) q) := by
  rw [mfderiv_poincareCoverMk]
  simp only [poincareUnstableField, poincareCoverMk, TauCeti.WithMetric.ofWithMetric_toWithMetric,
    poincareCoverProj, poincareUnstableAmbient, Function.comp_apply]
  rw [star_poincareExpI_toPoincareAngle, poincareExpI_toPoincareAngle]; rfl

private lemma poincareStableField_coverMk (q : poincareCoverOpen) :
    poincareStableField (poincareCoverMk q) =
      mfderiv 𝓘(ℝ, ℂ × ℝ) PoincareModel poincareCoverMk q
        (poincareStableAmbient q.1 : TangentSpace 𝓘(ℝ, ℂ × ℝ) q) := by
  rw [mfderiv_poincareCoverMk]
  simp only [poincareStableField, poincareCoverMk, TauCeti.WithMetric.ofWithMetric_toWithMetric,
    poincareCoverProj, poincareStableAmbient, Function.comp_apply]
  rw [star_poincareExpI_toPoincareAngle, poincareExpI_toPoincareAngle]; rfl

private lemma contDiff_poincareGeodesicAmbient : ContDiff ℝ ∞ poincareGeodesicAmbient := by
  have hrad : ContDiff ℝ ∞ (fun p : ℂ × ℝ ↦ (Complex.ofRealCLM (((1 : ℝ) - ‖p.1‖ ^ 2) / 2))) :=
    Complex.ofRealCLM.contDiff.comp
      (((contDiff_const (c := (1 : ℝ))).sub (contDiff_fst.norm_sq ℝ)).div_const 2)
  have heip : ContDiff ℝ ∞ (fun p : ℂ × ℝ ↦ Complex.exp ((p.2 : ℂ) * Complex.I)) :=
    Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
  have heim : ContDiff ℝ ∞ (fun p : ℂ × ℝ ↦ Complex.exp (-(p.2 : ℂ) * Complex.I)) :=
    Complex.contDiff_exp.comp
      (((Complex.ofRealCLM.contDiff.comp contDiff_snd).neg).mul contDiff_const)
  have h1 : ContDiff ℝ ∞ (fun p : ℂ × ℝ ↦
      (((1 - Complex.normSq p.1) / 2 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))) := by
    have heq : (fun p : ℂ × ℝ ↦ (((1 - Complex.normSq p.1) / 2 : ℂ) *
        Complex.exp ((p.2 : ℂ) * Complex.I))) =
        fun p : ℂ × ℝ ↦ (Complex.ofRealCLM (((1 : ℝ) - ‖p.1‖ ^ 2) / 2) *
          Complex.exp ((p.2 : ℂ) * Complex.I)) := by
      funext p
      rw [Complex.normSq_eq_norm_sq]
      dsimp [Complex.ofRealCLM]
      push_cast
      rfl
    rw [heq]
    exact hrad.mul heip
  exact h1.prodMk (Complex.imCLM.contDiff.comp (contDiff_fst.mul heim))

private lemma contDiff_poincareUnstableAmbient : ContDiff ℝ ∞ poincareUnstableAmbient := by
  have h1 := (contDiff_const (c := Complex.I)).mul
    (contDiff_fst.comp contDiff_poincareGeodesicAmbient)
  have heim : ContDiff ℝ ∞ (fun p : ℂ × ℝ ↦ Complex.exp (-(p.2 : ℂ) * Complex.I)) :=
    Complex.contDiff_exp.comp
      (((Complex.ofRealCLM.contDiff.comp contDiff_snd).neg).mul contDiff_const)
  exact h1.prodMk (contDiff_const.sub (Complex.reCLM.contDiff.comp (contDiff_fst.mul heim)))

private lemma contDiff_poincareStableAmbient : ContDiff ℝ ∞ poincareStableAmbient := by
  have h1 := (contDiff_const (c := -Complex.I)).mul
    (contDiff_fst.comp contDiff_poincareGeodesicAmbient)
  have heim : ContDiff ℝ ∞ (fun p : ℂ × ℝ ↦ Complex.exp (-(p.2 : ℂ) * Complex.I)) :=
    Complex.contDiff_exp.comp
      (((Complex.ofRealCLM.contDiff.comp contDiff_snd).neg).mul contDiff_const)
  exact h1.prodMk (contDiff_const.add (Complex.reCLM.contDiff.comp (contDiff_fst.mul heim)))

private lemma contMDiff_descend_poincareField
    {V_amb : ℂ × ℝ → ℂ × ℝ} (hV_amb : ContDiff ℝ ∞ V_amb)
    {V : (p : PoincareDiscUTB) → TangentSpace PoincareModel p}
    (hV : ∀ q : poincareCoverOpen,
      V (poincareCoverMk q) = mfderiv 𝓘(ℝ, ℂ × ℝ) PoincareModel poincareCoverMk q
        (V_amb q.1 : TangentSpace 𝓘(ℝ, ℂ × ℝ) q)) :
    ContMDiff PoincareModel PoincareModel.tangent ∞ (T% V) := fun p₀ ↦ by
  obtain ⟨q₀, rfl⟩ := poincareCoverMk_surjective p₀
  have hloc := isLocalDiffeomorph_poincareCoverMk q₀
  set s := hloc.localInverse
  let Vc : (q : poincareCoverOpen) → TangentSpace 𝓘(ℝ, ℂ × ℝ) q := fun q ↦ V_amb q.1
  have hV_sec : ContMDiff 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℂ × ℝ)).tangent ∞ (T% Vc) :=
    contMDiff_tangentSection_poincareCoverOpen V_amb fun q ↦ hV_amb.contDiffAt
  have hcomp : ContMDiffAt PoincareModel PoincareModel.tangent ∞
      (tangentMap 𝓘(ℝ, ℂ × ℝ) PoincareModel poincareCoverMk ∘ (T% Vc) ∘ s)
      (poincareCoverMk q₀) :=
    (contMDiff_poincareCoverMk.contMDiff_tangentMap le_rfl).contMDiffAt.comp (poincareCoverMk q₀)
      ((hV_sec (s (poincareCoverMk q₀))).comp (poincareCoverMk q₀) hloc.contMDiffAt_localInverse)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [s.open_source.mem_nhds hloc.localInverse_mem_source] with p hp
  have hright : poincareCoverMk (s p) = p := hloc.localInverse_right_inv hp
  have heq_sec : (⟨p, V p⟩ : TangentBundle PoincareModel PoincareDiscUTB) =
      ⟨poincareCoverMk (s p), mfderiv 𝓘(ℝ, ℂ × ℝ) PoincareModel poincareCoverMk (s p)
        (V_amb (s p).1 : TangentSpace 𝓘(ℝ, ℂ × ℝ) (s p))⟩ := by
    rw [← hV (s p), hright]
  exact heq_sec

/-- Smoothness of `poincareGeodesicField` on `PoincareDiscUTB`. -/
theorem contMDiff_poincareGeodesicField :
    ContMDiff PoincareModel PoincareModel.tangent ∞ (T% poincareGeodesicField) :=
  contMDiff_descend_poincareField contDiff_poincareGeodesicAmbient poincareGeodesicField_coverMk

/-- Smoothness of `poincareUnstableField` on `PoincareDiscUTB`. -/
theorem contMDiff_poincareUnstableField :
    ContMDiff PoincareModel PoincareModel.tangent ∞ (T% poincareUnstableField) :=
  contMDiff_descend_poincareField contDiff_poincareUnstableAmbient poincareUnstableField_coverMk

/-- Smoothness of `poincareStableField` on `PoincareDiscUTB`. -/
theorem contMDiff_poincareStableField :
    ContMDiff PoincareModel PoincareModel.tangent ∞ (T% poincareStableField) :=
  contMDiff_descend_poincareField contDiff_poincareStableAmbient poincareStableField_coverMk

private lemma inner_complex_mul_exp (u v : ℂ) (ϑ : PoincareAngle) :
    inner ℝ (u * poincareExpI ϑ) (v * poincareExpI ϑ) = inner ℝ u v := by
  have hre : ∀ a b : ℂ, inner ℝ a b = (star a * b).re := by
    intro a b
    rw [Complex.inner]
    simp [mul_comm]
  rw [hre, hre]
  have hconj : star (poincareExpI ϑ) * poincareExpI ϑ = 1 := by
    rw [← poincareExpI_neg, ← poincareExpI_add, neg_add_cancel, poincareExpI_zero]
  have h1 : star (u * poincareExpI ϑ) * (v * poincareExpI ϑ) = star u * v := by
    rw [star_mul]
    calc (star (poincareExpI ϑ) * star u) * (v * poincareExpI ϑ)
        = (star u * v) * (star (poincareExpI ϑ) * poincareExpI ϑ) := by ring
      _ = star u * v := by rw [hconj, mul_one]
  rw [h1]

private lemma im_star_mul_exp (z u : ℂ) (ϑ : PoincareAngle) :
    (star z * (u * poincareExpI ϑ)).im =
      (star (z * star (poincareExpI ϑ)) * u).im := by
  have heq : star z * (u * poincareExpI ϑ) = star (z * star (poincareExpI ϑ)) * u := by
    rw [star_mul, star_star]
    ring
  rw [heq]

/-- Pairwise Sasaki inner products of `(F, v_+, v_-)`: constant norms `1`, `√2`, `√2` and
everywhere orthogonal. -/
theorem inner_poincareFrame (p : PoincareDiscUTB) :
    inner ℝ (poincareGeodesicField p) (poincareGeodesicField p) = 1 ∧
      inner ℝ (poincareUnstableField p) (poincareUnstableField p) = 2 ∧
      inner ℝ (poincareStableField p) (poincareStableField p) = 2 ∧
      inner ℝ (poincareGeodesicField p) (poincareUnstableField p) = 0 ∧
      inner ℝ (poincareGeodesicField p) (poincareStableField p) = 0 ∧
      inner ℝ (poincareUnstableField p) (poincareStableField p) = 0 := by
  set z : ℂ := (p.ofWithMetric.1 : ℂ)
  set ϑ : PoincareAngle := p.ofWithMetric.2
  have hz : z ∈ poincareDiscOpen := p.ofWithMetric.1.2
  have hns : 1 - Complex.normSq z ≠ 0 := (one_sub_normSq_pos hz).ne'
  set w : ℂ := z * star (poincareExpI ϑ)
  have hsc_half : poincareScale z * ((1 - Complex.normSq z) / 2) = 1 := by
    rw [poincareScale_def]
    field_simp [hns]
  have hF_form :
      (poincareGeodesicField p).2 +
        poincareScale z * (star z * (poincareGeodesicField p).1).im = 0 := by
    simp only [poincareGeodesicField]
    change w.im + poincareScale z * (star z * (((1 - Complex.normSq z) / 2 : ℂ) *
      poincareExpI ϑ)).im = 0
    have him : (star z * (((1 - Complex.normSq z) / 2 : ℂ) * poincareExpI ϑ)).im =
        ((1 - Complex.normSq z) / 2) * (-w.im) := by
      have hcast : ((1 - Complex.normSq z : ℝ) / 2 : ℂ) =
          (((1 - Complex.normSq z) / 2 : ℝ) : ℂ) := by
        push_cast; rfl
      have hm : star z * (((1 - Complex.normSq z) / 2 : ℂ) * poincareExpI ϑ) =
          ((((1 - Complex.normSq z) / 2 : ℝ) : ℂ) * star w) := by
        rw [← hcast]
        simp only [w, star_mul, star_star, Complex.ofReal_sub, Complex.ofReal_one]
        ring
      rw [hm, Complex.im_ofReal_mul]
      simp [Complex.conj_im]
    rw [him]
    calc w.im + poincareScale z * (((1 - Complex.normSq z) / 2) * -w.im)
        = w.im - (poincareScale z * ((1 - Complex.normSq z) / 2)) * w.im := by ring
      _ = 0 := by rw [hsc_half]; ring
  have hvp_form :
      (poincareUnstableField p).2 +
        poincareScale z * (star z * (poincareUnstableField p).1).im = 1 := by
    simp only [poincareUnstableField]
    change (1 - w.re) + poincareScale z * (star z * (Complex.I *
      (((1 - Complex.normSq z) / 2 : ℂ) * poincareExpI ϑ))).im = 1
    have him : (star z * (Complex.I * (((1 - Complex.normSq z) / 2 : ℂ) * poincareExpI ϑ))).im =
        ((1 - Complex.normSq z) / 2) * w.re := by
      have hcast : ((1 - Complex.normSq z : ℝ) / 2 : ℂ) =
          (((1 - Complex.normSq z) / 2 : ℝ) : ℂ) := by
        push_cast; rfl
      have hm : star z * (Complex.I * (((1 - Complex.normSq z) / 2 : ℂ) * poincareExpI ϑ)) =
          ((((1 - Complex.normSq z) / 2 : ℝ) : ℂ) * (Complex.I * star w)) := by
        rw [← hcast]
        simp only [w, star_mul, star_star, Complex.ofReal_sub, Complex.ofReal_one]
        ring
      rw [hm, Complex.im_ofReal_mul]
      simp [Complex.conj_re]
    rw [him]
    calc (1 - w.re) + poincareScale z * (((1 - Complex.normSq z) / 2) * w.re)
        = (1 - w.re) + (poincareScale z * ((1 - Complex.normSq z) / 2)) * w.re := by ring
      _ = 1 := by rw [hsc_half]; ring
  have hvm_form :
      (poincareStableField p).2 +
        poincareScale z * (star z * (poincareStableField p).1).im = 1 := by
    simp only [poincareStableField]
    change (1 + w.re) + poincareScale z * (star z * (-Complex.I *
      (((1 - Complex.normSq z) / 2 : ℂ) * poincareExpI ϑ))).im = 1
    have him : (star z * (-Complex.I * (((1 - Complex.normSq z) / 2 : ℂ) * poincareExpI ϑ))).im =
        -((1 - Complex.normSq z) / 2) * w.re := by
      have hcast : ((1 - Complex.normSq z : ℝ) / 2 : ℂ) =
          (((1 - Complex.normSq z) / 2 : ℝ) : ℂ) := by
        push_cast; rfl
      have hm : star z * (-Complex.I * (((1 - Complex.normSq z) / 2 : ℂ) * poincareExpI ϑ)) =
          ((((1 - Complex.normSq z) / 2 : ℝ) : ℂ) * (-Complex.I * star w)) := by
        rw [← hcast]
        simp only [w, star_mul, star_star, Complex.ofReal_sub, Complex.ofReal_one]
        ring
      rw [hm, Complex.im_ofReal_mul]
      simp [Complex.conj_re]
    rw [him]
    calc (1 + w.re) + poincareScale z * (-((1 - Complex.normSq z) / 2) * w.re)
        = (1 + w.re) - (poincareScale z * ((1 - Complex.normSq z) / 2)) * w.re := by ring
      _ = 1 := by rw [hsc_half]; ring
  have hscale_sq : poincareScale z ^ 2 * ((1 - Complex.normSq z) / 2) ^ 2 = 1 := by
    rw [← mul_pow, hsc_half, one_pow]
  have hF1 : (poincareGeodesicField p).1 =
      (((1 - Complex.normSq z) / 2 : ℝ) : ℂ) * poincareExpI ϑ := by
    change ((1 - ↑(Complex.normSq z)) / 2 : ℂ) * poincareExpI ϑ = _
    push_cast; rfl
  have hvp1 : (poincareUnstableField p).1 =
      (Complex.I * (((1 - Complex.normSq z) / 2 : ℝ) : ℂ)) * poincareExpI ϑ := by
    change Complex.I * (((1 - ↑(Complex.normSq z)) / 2 : ℂ) * poincareExpI ϑ) = _
    push_cast; ring
  have hvm1 : (poincareStableField p).1 =
      (-Complex.I * (((1 - Complex.normSq z) / 2 : ℝ) : ℂ)) * poincareExpI ϑ := by
    change -Complex.I * (((1 - ↑(Complex.normSq z)) / 2 : ℂ) * poincareExpI ϑ) = _
    push_cast; ring
  have hin_FF : inner ℝ (poincareGeodesicField p).1 (poincareGeodesicField p).1 =
      ((1 - Complex.normSq z) / 2) ^ 2 := by
    rw [hF1, inner_complex_mul_exp, real_inner_self_eq_norm_sq, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  have hin_vpvp : inner ℝ (poincareUnstableField p).1 (poincareUnstableField p).1 =
      ((1 - Complex.normSq z) / 2) ^ 2 := by
    rw [hvp1, inner_complex_mul_exp, real_inner_self_eq_norm_sq, norm_mul, Complex.norm_I,
      one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hin_vmvm : inner ℝ (poincareStableField p).1 (poincareStableField p).1 =
      ((1 - Complex.normSq z) / 2) ^ 2 := by
    rw [hvm1, inner_complex_mul_exp, real_inner_self_eq_norm_sq, norm_mul, norm_neg,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hin_Fvp : inner ℝ (poincareGeodesicField p).1 (poincareUnstableField p).1 = 0 := by
    rw [hF1, hvp1, inner_complex_mul_exp, Complex.inner]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  have hin_Fvm : inner ℝ (poincareGeodesicField p).1 (poincareStableField p).1 = 0 := by
    rw [hF1, hvm1, inner_complex_mul_exp, Complex.inner]
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  have hin_vpvm : inner ℝ (poincareUnstableField p).1 (poincareStableField p).1 =
      -((1 - Complex.normSq z) / 2) ^ 2 := by
    rw [hvp1, hvm1, inner_complex_mul_exp, Complex.inner]
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  have hbil : ∀ u w : TangentSpace PoincareModel p,
      poincareBilinearAt (p.ofWithMetric.1 : ℂ) u w =
        poincareScale z ^ 2 * inner ℝ u.1 w.1 +
          (u.2 + poincareScale z * (star z * u.1).im) *
            (w.2 + poincareScale z * (star z * w.1).im) :=
    fun u w ↦ poincareBilinearAt_apply z u w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [inner_poincareDiscUTB, hbil, hin_FF, hF_form, hscale_sq]; norm_num
  · rw [inner_poincareDiscUTB, hbil, hin_vpvp, hvp_form, hscale_sq]; norm_num
  · rw [inner_poincareDiscUTB, hbil, hin_vmvm, hvm_form, hscale_sq]; norm_num
  · rw [inner_poincareDiscUTB, hbil, hin_Fvp, hF_form, hvp_form]; norm_num
  · rw [inner_poincareDiscUTB, hbil, hin_Fvm, hF_form, hvm_form]; norm_num
  · rw [inner_poincareDiscUTB, hbil, hin_vpvm, hvp_form, hvm_form]
    linarith [hscale_sq]

@[simp, grind =]
theorem norm_poincareGeodesicField (p : PoincareDiscUTB) :
    ‖poincareGeodesicField p‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq,
    (inner_poincareFrame p).1, one_pow]

@[simp, grind =]
theorem norm_poincareUnstableField (p : PoincareDiscUTB) :
    ‖poincareUnstableField p‖ = Real.sqrt 2 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), ← real_inner_self_eq_norm_sq,
    (inner_poincareFrame p).2.1, Real.sq_sqrt (by norm_num)]

@[simp, grind =]
theorem norm_poincareStableField (p : PoincareDiscUTB) :
    ‖poincareStableField p‖ = Real.sqrt 2 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), ← real_inner_self_eq_norm_sq,
    (inner_poincareFrame p).2.2.1, Real.sq_sqrt (by norm_num)]

/-- Pointwise linear independence of `(F, v_+, v_-)` everywhere on `PoincareDiscUTB`. -/
theorem linearIndependent_poincareFrame (p : PoincareDiscUTB) :
    LinearIndependent ℝ
      ![poincareGeodesicField p, poincareUnstableField p, poincareStableField p] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hfr := inner_poincareFrame p
  have h10 : inner ℝ (poincareUnstableField p) (poincareGeodesicField p) = 0 :=
    (real_inner_comm _ _).trans hfr.2.2.2.1
  have h20 : inner ℝ (poincareStableField p) (poincareGeodesicField p) = 0 :=
    (real_inner_comm _ _).trans hfr.2.2.2.2.1
  have h21 : inner ℝ (poincareStableField p) (poincareUnstableField p) = 0 :=
    (real_inner_comm _ _).trans hfr.2.2.2.2.2
  have hsum : c 0 • poincareGeodesicField p + c 1 • poincareUnstableField p +
      c 2 • poincareStableField p = 0 := by
    simpa [Fin.sum_univ_three] using hc
  fin_cases i
  · have hi0 := congrArg (inner ℝ (poincareGeodesicField p)) hsum
    simp only [inner_add_right, inner_smul_right, inner_zero_right, hfr.1, hfr.2.2.2.1,
      hfr.2.2.2.2.1, mul_one, mul_zero, add_zero] at hi0
    exact hi0
  · have hi1 := congrArg (inner ℝ (poincareUnstableField p)) hsum
    simp only [inner_add_right, inner_smul_right, inner_zero_right, h10, hfr.2.1,
      hfr.2.2.2.2.2, mul_zero, zero_add, add_zero] at hi1
    exact mul_right_cancel₀ two_ne_zero (by rw [zero_mul]; exact hi1)
  · have hi2 := congrArg (inner ℝ (poincareStableField p)) hsum
    simp only [inner_add_right, inner_smul_right, inner_zero_right, h20, h21, hfr.2.2.1,
      mul_zero, zero_add] at hi2
    exact mul_right_cancel₀ two_ne_zero (by rw [zero_mul]; exact hi2)

/-! ### 3. Commutator Lie-bracket equations `[F, v_+] = -v_+` and `[F, v_-] = v_-` -/

private lemma hasFDerivAt_poincareExpIMin (p : ℂ × ℝ) :
    HasFDerivAt (fun x : ℂ × ℝ ↦ Complex.exp (-(x.2 : ℂ) * Complex.I))
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun u : ℂ × ℝ ↦
             -Complex.I * (u.2 : ℂ) * Complex.exp (-(p.2 : ℂ) * Complex.I)
           map_add' := fun u₁ u₂ ↦ by simp; ring
           map_smul' := fun c u ↦ by simp; ring } : (ℂ × ℝ) →ₗ[ℝ] ℂ)) p := by
  have hs := (Complex.ofRealCLM.hasFDerivAt.comp p
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℂ) (F := ℝ) (p := p))).neg
  refine ((hs.mul_const Complex.I).cexp).congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
  simp [mul_assoc, mul_comm]

private lemma hasFDerivAt_poincareGeodesicAmbient (p : ℂ × ℝ) :
    HasFDerivAt poincareGeodesicAmbient
      (ContinuousLinearMap.mk
        ({ toFun := fun u : ℂ × ℝ ↦
             (((-inner ℝ p.1 u.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) +
               (((1 - Complex.normSq p.1) / 2 : ℂ) *
                 (Complex.I * (u.2 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))),
             ((u.1 - Complex.I * (u.2 : ℂ) * p.1) * Complex.exp (-(p.2 : ℂ) * Complex.I)).im)
           map_add' := fun u₁ u₂ ↦ by
             apply Prod.ext
             · simp [inner_add_right]; ring
             · simp [sub_eq_add_neg]; ring_nf
           map_smul' := fun c u ↦ by
             apply Prod.ext
             · simp; ring
             · have heq : ((c • u).1 - Complex.I * ((c • u).2 : ℂ) * p.1) *
                   Complex.exp (-(p.2 : ℂ) * Complex.I) =
                   (c : ℂ) * ((u.1 - Complex.I * (u.2 : ℂ) * p.1) *
                     Complex.exp (-(p.2 : ℂ) * Complex.I)) := by
                 simp [Complex.real_smul]; ring
               rw [heq, Complex.im_ofReal_mul]; rfl } : (ℂ × ℝ) →ₗ[ℝ] (ℂ × ℝ))
        (by
          refine Continuous.prodMk (by fun_prop) ?_
          refine Complex.continuous_im.comp
            ((Continuous.sub continuous_fst ?_).mul continuous_const)
          exact ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
            continuous_const)))
      p := by
  have h1 : HasFDerivAt (fun x : ℂ × ℝ ↦ (1 - Complex.normSq x.1) / 2)
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun u : ℂ × ℝ ↦ -inner ℝ p.1 u.1
           map_add' := fun _ _ ↦ by simp [inner_add_right]; ring
           map_smul' := fun c u ↦ by simp; ring } : (ℂ × ℝ) →ₗ[ℝ] ℝ)) p := by
    have hns : HasFDerivAt (fun z : ℂ ↦ (1 - Complex.normSq z) / 2)
        (LinearMap.toContinuousLinearMap
          ({ toFun := fun w : ℂ ↦ -inner ℝ p.1 w
             map_add' := fun _ _ ↦ by simp [inner_add_right]; ring
             map_smul' := fun c w ↦ by simp; ring } : ℂ →ₗ[ℝ] ℝ)) p.1 := by
      have hn := ((hasFDerivAt_const (1 : ℝ) p.1).sub
        ((Complex.reCLM.hasFDerivAt.pow 2).add
          (Complex.imCLM.hasFDerivAt.pow 2))).mul_const (2⁻¹ : ℝ)
      refine (hn.congr_of_eventuallyEq (Eventually.of_forall fun z : ℂ ↦ by
        simp [Complex.normSq_apply, sq, div_eq_mul_inv])).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ by simp [Complex.inner, smul_eq_mul]; ring)
    exact (hns.comp p (hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℝ) (p := p))).congr_fderiv
      (ContinuousLinearMap.ext fun u ↦ by simp)
  have h1c := Complex.ofRealCLM.hasFDerivAt.comp p h1
  have heip : HasFDerivAt (fun x : ℂ × ℝ ↦ Complex.exp ((x.2 : ℂ) * Complex.I))
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun u : ℂ × ℝ ↦
             Complex.I * (u.2 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
           map_add' := fun u₁ u₂ ↦ by simp; ring
           map_smul' := fun c u ↦ by simp; ring } : (ℂ × ℝ) →ₗ[ℝ] ℂ)) p := by
    have hs := Complex.ofRealCLM.hasFDerivAt.comp p
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℂ) (F := ℝ) (p := p))
    refine ((hs.mul_const Complex.I).cexp).congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
    simp [mul_comm, mul_left_comm]
  have hcomp1 := h1c.mul heip
  have hcomp2 := Complex.imCLM.hasFDerivAt.comp p
    ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℝ) (p := p)).mul (hasFDerivAt_poincareExpIMin p))
  refine ((hcomp1.prodMk hcomp2).congr_of_eventuallyEq (Eventually.of_forall fun x : ℂ × ℝ ↦ by
    simp only [poincareGeodesicAmbient, Prod.mk.injEq, Function.comp_apply, Pi.mul_apply,
      Complex.ofRealCLM_apply]
    refine ⟨by push_cast; rfl, rfl⟩)).congr_fderiv
    (ContinuousLinearMap.ext fun u ↦ Prod.ext (by simp; ring) (by simp; ring))

private lemma hasFDerivAt_poincareUnstableAmbient (p : ℂ × ℝ) :
    HasFDerivAt poincareUnstableAmbient
      (ContinuousLinearMap.mk
        ({ toFun := fun u : ℂ × ℝ ↦
             (Complex.I * (((-inner ℝ p.1 u.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) +
               (((1 - Complex.normSq p.1) / 2 : ℂ) *
                 (Complex.I * (u.2 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))),
             -((u.1 - Complex.I * (u.2 : ℂ) * p.1) * Complex.exp (-(p.2 : ℂ) * Complex.I)).re)
           map_add' := fun u₁ u₂ ↦ by
             apply Prod.ext
             · simp [inner_add_right]; ring
             · simp [sub_eq_add_neg]; ring_nf
           map_smul' := fun c u ↦ by
             apply Prod.ext
             · simp; ring
             · have heq : ((c • u).1 - Complex.I * ((c • u).2 : ℂ) * p.1) *
                   Complex.exp (-(p.2 : ℂ) * Complex.I) =
                   (c : ℂ) * ((u.1 - Complex.I * (u.2 : ℂ) * p.1) *
                     Complex.exp (-(p.2 : ℂ) * Complex.I)) := by
                 simp [Complex.real_smul]; ring
               rw [heq, Complex.re_ofReal_mul]; simp [smul_eq_mul]; ring } : (ℂ × ℝ) →ₗ[ℝ] (ℂ × ℝ))
        (by
          refine Continuous.prodMk (by fun_prop) ?_
          refine Continuous.neg (Complex.continuous_re.comp
            ((Continuous.sub continuous_fst ?_).mul continuous_const))
          exact ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
            continuous_const)))
      p := by
  have hf := hasFDerivAt_poincareGeodesicAmbient p
  have h1 := ((ContinuousLinearMap.mul ℝ ℂ Complex.I).hasFDerivAt.comp p
    ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℝ) (p := poincareGeodesicAmbient p)).comp p hf))
  have h2 := (hasFDerivAt_const (1 : ℝ) p).sub
    (Complex.reCLM.hasFDerivAt.comp p
      ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℝ) (p := p)).mul (hasFDerivAt_poincareExpIMin p)))
  refine ((h1.prodMk h2).congr_of_eventuallyEq
      (Eventually.of_forall fun _ : ℂ × ℝ ↦ rfl)).congr_fderiv
    (ContinuousLinearMap.ext fun u ↦ Prod.ext (by simp) (by simp; ring))

private lemma hasFDerivAt_poincareStableAmbient (p : ℂ × ℝ) :
    HasFDerivAt poincareStableAmbient
      (ContinuousLinearMap.mk
        ({ toFun := fun u : ℂ × ℝ ↦
             (-Complex.I * (((-inner ℝ p.1 u.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) +
               (((1 - Complex.normSq p.1) / 2 : ℂ) *
                 (Complex.I * (u.2 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))),
             ((u.1 - Complex.I * (u.2 : ℂ) * p.1) * Complex.exp (-(p.2 : ℂ) * Complex.I)).re)
           map_add' := fun u₁ u₂ ↦ by
             apply Prod.ext
             · simp [inner_add_right]; ring
             · simp [sub_eq_add_neg]; ring_nf
           map_smul' := fun c u ↦ by
             apply Prod.ext
             · simp; ring
             · have heq : ((c • u).1 - Complex.I * ((c • u).2 : ℂ) * p.1) *
                   Complex.exp (-(p.2 : ℂ) * Complex.I) =
                   (c : ℂ) * ((u.1 - Complex.I * (u.2 : ℂ) * p.1) *
                     Complex.exp (-(p.2 : ℂ) * Complex.I)) := by
                 simp [Complex.real_smul]; ring
               rw [heq, Complex.re_ofReal_mul]; rfl } : (ℂ × ℝ) →ₗ[ℝ] (ℂ × ℝ))
        (by
          refine Continuous.prodMk (by fun_prop) ?_
          refine Complex.continuous_re.comp
            ((Continuous.sub continuous_fst ?_).mul continuous_const)
          exact ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
            continuous_const)))
      p := by
  have hf := hasFDerivAt_poincareGeodesicAmbient p
  have h1 := ((ContinuousLinearMap.mul ℝ ℂ (-Complex.I)).hasFDerivAt.comp p
    ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℝ) (p := poincareGeodesicAmbient p)).comp p hf))
  have h2 := (hasFDerivAt_const (1 : ℝ) p).add
    (Complex.reCLM.hasFDerivAt.comp p
      ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℝ) (p := p)).mul (hasFDerivAt_poincareExpIMin p)))
  refine ((h1.prodMk h2).congr_of_eventuallyEq
      (Eventually.of_forall fun _ : ℂ × ℝ ↦ rfl)).congr_fderiv
    (ContinuousLinearMap.ext fun u ↦ Prod.ext (by simp) (by simp; ring))

private lemma poincareAmbient_inner_facts (p : ℂ × ℝ) :
    let e := Complex.exp ((p.2 : ℂ) * Complex.I)
    let e' := Complex.exp (-(p.2 : ℂ) * Complex.I)
    let w := p.1 * e'
    e * e' = 1 ∧ star e = e' ∧
      inner ℝ p.1 (poincareGeodesicAmbient p).1 = ((1 - Complex.normSq p.1) / 2) * w.re ∧
      inner ℝ p.1 (poincareUnstableAmbient p).1 = ((1 - Complex.normSq p.1) / 2) * w.im ∧
      inner ℝ p.1 (poincareStableAmbient p).1 = -((1 - Complex.normSq p.1) / 2) * w.im ∧
      w.re ^ 2 + w.im ^ 2 = Complex.normSq p.1 := by
  dsimp only
  set e : ℂ := Complex.exp ((p.2 : ℂ) * Complex.I)
  set e' : ℂ := Complex.exp (-(p.2 : ℂ) * Complex.I)
  set w : ℂ := p.1 * e'
  set r : ℝ := (1 - Complex.normSq p.1) / 2
  have hee' : e * e' = 1 := by simp [e, e', ← Complex.exp_add]
  have hconj : star e = e' := by rw [Complex.star_def, ← Complex.exp_conj]; simp [e', neg_mul]
  have hconje' : star e' = e := by rw [← hconj, star_star]
  have hcast : ((1 - ↑(Complex.normSq p.1)) / 2 : ℂ) = (r : ℂ) := by simp [r]
  have hF_in : inner ℝ p.1 (poincareGeodesicAmbient p).1 = r * w.re := by
    change inner ℝ p.1 (((1 - ↑(Complex.normSq p.1)) / 2 : ℂ) * e) = _
    rw [hcast, Complex.inner]
    have h1 : ((r : ℂ) * e) * star p.1 = (r : ℂ) * star w := by
      simp only [w, star_mul, hconje']; ring
    have := congrArg Complex.re h1
    simpa [Complex.re_ofReal_mul, Complex.conj_re] using this
  have hvp_in : inner ℝ p.1 (poincareUnstableAmbient p).1 = r * w.im := by
    change inner ℝ p.1 (Complex.I * (((1 - ↑(Complex.normSq p.1)) / 2 : ℂ) * e)) = _
    rw [hcast, Complex.inner]
    have h1 : (Complex.I * ((r : ℂ) * e)) * star p.1 = (r : ℂ) * (Complex.I * star w) := by
      simp only [w, star_mul, hconje']; ring
    have := congrArg Complex.re h1
    simpa [Complex.re_ofReal_mul, Complex.conj_im] using this
  have hvm_in : inner ℝ p.1 (poincareStableAmbient p).1 = -r * w.im := by
    change inner ℝ p.1 (-Complex.I * (((1 - ↑(Complex.normSq p.1)) / 2 : ℂ) * e)) = _
    rw [hcast, Complex.inner]
    have h1 : (-Complex.I * ((r : ℂ) * e)) * star p.1 = (r : ℂ) * (-Complex.I * star w) := by
      simp only [w, star_mul, hconje']; ring
    have := congrArg Complex.re h1
    simpa [Complex.re_ofReal_mul, Complex.conj_im] using this
  have hw2 : w.re ^ 2 + w.im ^ 2 = Complex.normSq p.1 := by
    have hns := Complex.normSq_mul p.1 e'
    have he' : e' = Complex.exp (((-p.2 : ℝ) : ℂ) * Complex.I) := by simp [e']
    have hens : Complex.normSq e' = 1 := by
      rw [Complex.normSq_eq_norm_sq, he', Complex.norm_exp_ofReal_mul_I, one_pow]
    rw [hens, mul_one] at hns
    rw [← hns, Complex.normSq_apply]; ring
  exact ⟨hee', hconj, hF_in, hvp_in, hvm_in, hw2⟩

private lemma lieBracket_poincareGeodesicAmbient_unstable (p : ℂ × ℝ) :
    VectorField.lieBracket ℝ poincareGeodesicAmbient poincareUnstableAmbient p =
      (-1 : ℝ) • poincareUnstableAmbient p := by
  rw [VectorField.lieBracket_eq]
  dsimp only
  rw [(hasFDerivAt_poincareUnstableAmbient p).fderiv,
    (hasFDerivAt_poincareGeodesicAmbient p).fderiv]
  set e : ℂ := Complex.exp ((p.2 : ℂ) * Complex.I)
  set e' : ℂ := Complex.exp (-(p.2 : ℂ) * Complex.I)
  set w : ℂ := p.1 * e'
  obtain ⟨hee', _, hF_in, hvp_in, _, hw2⟩ := poincareAmbient_inner_facts p
  apply Prod.ext
  · simp only [Prod.fst_sub, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    rw [hF_in, hvp_in]
    simp only [poincareGeodesicAmbient, poincareUnstableAmbient, Prod.smul_fst, Complex.real_smul,
      Complex.ofReal_neg, Complex.ofReal_one, e]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  · have hc1 : ((poincareGeodesicAmbient p).1 -
        Complex.I * ((poincareGeodesicAmbient p).2 : ℂ) * p.1) *
          Complex.exp (-(p.2 : ℂ) * Complex.I) =
        (((1 - Complex.normSq p.1) / 2 : ℝ) : ℂ) - Complex.I * (w.im : ℂ) * w := by
      simp only [poincareGeodesicAmbient]
      change (((1 - Complex.normSq p.1) / 2 : ℂ) * e - Complex.I * (w.im : ℂ) * p.1) * e' = _
      calc (((1 - Complex.normSq p.1) / 2 : ℂ) * e - Complex.I * (w.im : ℂ) * p.1) * e'
          = ((1 - Complex.normSq p.1) / 2 : ℂ) * (e * e') -
            Complex.I * (w.im : ℂ) * (p.1 * e') := by ring
        _ = (((1 - Complex.normSq p.1) / 2 : ℝ) : ℂ) - Complex.I * (w.im : ℂ) * w := by
            rw [hee', mul_one]; push_cast; rfl
    have hc2 : ((poincareUnstableAmbient p).1 -
        Complex.I * ((poincareUnstableAmbient p).2 : ℂ) * p.1) *
          Complex.exp (-(p.2 : ℂ) * Complex.I) =
        Complex.I * (((1 - Complex.normSq p.1) / 2 : ℝ) : ℂ) -
          Complex.I * (1 - w.re : ℂ) * w := by
      simp only [poincareUnstableAmbient]
      change (Complex.I * (((1 - Complex.normSq p.1) / 2 : ℂ) * e) -
            Complex.I * ((1 - w.re : ℝ) : ℂ) * p.1) * e' = _
      calc (Complex.I * (((1 - Complex.normSq p.1) / 2 : ℂ) * e) -
            Complex.I * ((1 - w.re : ℝ) : ℂ) * p.1) * e'
          = Complex.I * ((1 - Complex.normSq p.1) / 2 : ℂ) * (e * e') -
            Complex.I * ((1 - w.re : ℝ) : ℂ) * (p.1 * e') := by ring
        _ = Complex.I * (((1 - Complex.normSq p.1) / 2 : ℝ) : ℂ) -
            Complex.I * (1 - w.re : ℂ) * w := by rw [hee', mul_one]; push_cast; rfl
    have hrhs : ((-1 : ℝ) • poincareUnstableAmbient p).2 = -(1 - w.re) := by
      simp [poincareUnstableAmbient, w, e']
    simp only [Prod.snd_sub, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    rw [hrhs, hc1, hc2]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
    linarith [hw2]

private lemma lieBracket_poincareGeodesicAmbient_stable (p : ℂ × ℝ) :
    VectorField.lieBracket ℝ poincareGeodesicAmbient poincareStableAmbient p =
      (1 : ℝ) • poincareStableAmbient p := by
  rw [VectorField.lieBracket_eq]
  dsimp only
  rw [(hasFDerivAt_poincareStableAmbient p).fderiv,
    (hasFDerivAt_poincareGeodesicAmbient p).fderiv]
  set e : ℂ := Complex.exp ((p.2 : ℂ) * Complex.I)
  set e' : ℂ := Complex.exp (-(p.2 : ℂ) * Complex.I)
  set w : ℂ := p.1 * e'
  obtain ⟨hee', _, hF_in, _, hvm_in, hw2⟩ := poincareAmbient_inner_facts p
  apply Prod.ext
  · simp only [Prod.fst_sub, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    rw [hF_in, hvm_in]
    simp only [poincareGeodesicAmbient, poincareStableAmbient, one_smul, e]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  · have hc1 : ((poincareGeodesicAmbient p).1 -
        Complex.I * ((poincareGeodesicAmbient p).2 : ℂ) * p.1) *
          Complex.exp (-(p.2 : ℂ) * Complex.I) =
        (((1 - Complex.normSq p.1) / 2 : ℝ) : ℂ) - Complex.I * (w.im : ℂ) * w := by
      simp only [poincareGeodesicAmbient]
      change (((1 - Complex.normSq p.1) / 2 : ℂ) * e - Complex.I * (w.im : ℂ) * p.1) * e' = _
      calc (((1 - Complex.normSq p.1) / 2 : ℂ) * e - Complex.I * (w.im : ℂ) * p.1) * e'
          = ((1 - Complex.normSq p.1) / 2 : ℂ) * (e * e') -
            Complex.I * (w.im : ℂ) * (p.1 * e') := by ring
        _ = (((1 - Complex.normSq p.1) / 2 : ℝ) : ℂ) - Complex.I * (w.im : ℂ) * w := by
            rw [hee', mul_one]; push_cast; rfl
    have hc2 : ((poincareStableAmbient p).1 -
        Complex.I * ((poincareStableAmbient p).2 : ℂ) * p.1) *
          Complex.exp (-(p.2 : ℂ) * Complex.I) =
        -Complex.I * (((1 - Complex.normSq p.1) / 2 : ℝ) : ℂ) -
          Complex.I * (1 + w.re : ℂ) * w := by
      simp only [poincareStableAmbient]
      change (-Complex.I * (((1 - Complex.normSq p.1) / 2 : ℂ) * e) -
            Complex.I * ((1 + w.re : ℝ) : ℂ) * p.1) * e' = _
      calc (-Complex.I * (((1 - Complex.normSq p.1) / 2 : ℂ) * e) -
            Complex.I * ((1 + w.re : ℝ) : ℂ) * p.1) * e'
          = -Complex.I * ((1 - Complex.normSq p.1) / 2 : ℂ) * (e * e') -
            Complex.I * ((1 + w.re : ℝ) : ℂ) * (p.1 * e') := by ring
        _ = -Complex.I * (((1 - Complex.normSq p.1) / 2 : ℝ) : ℂ) -
            Complex.I * (1 + w.re : ℂ) * w := by rw [hee', mul_one]; push_cast; rfl
    have hrhs : ((1 : ℝ) • poincareStableAmbient p).2 = 1 + w.re := by
      simp [poincareStableAmbient, w, e']
    simp only [Prod.snd_sub, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    rw [hrhs, hc1, hc2]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
    linarith [hw2]

private lemma mlieBracket_poincare_descend
    {W_amb : ℂ × ℝ → ℂ × ℝ} (hW_cont : ContDiff ℝ ∞ W_amb)
    {W : (p : PoincareDiscUTB) → TangentSpace PoincareModel p}
    (hW_diff : ContMDiff PoincareModel PoincareModel.tangent ∞ (T% W))
    (hW_rel : ∀ q : poincareCoverOpen,
      W (poincareCoverMk q) = mfderiv 𝓘(ℝ, ℂ × ℝ) PoincareModel poincareCoverMk q
        (W_amb q.1 : TangentSpace 𝓘(ℝ, ℂ × ℝ) q))
    (c : ℝ)
    (hbr : ∀ x : ℂ × ℝ,
      VectorField.lieBracket ℝ poincareGeodesicAmbient W_amb x = c • W_amb x)
    (p : PoincareDiscUTB) :
    VectorField.mlieBracket PoincareModel poincareGeodesicField W p = c • W p := by
  obtain ⟨q, rfl⟩ := poincareCoverMk_surjective p
  let Vc : (x : poincareCoverOpen) → TangentSpace 𝓘(ℝ, ℂ × ℝ) x :=
    fun x ↦ (poincareGeodesicAmbient x.1 : TangentSpace 𝓘(ℝ, ℂ × ℝ) x)
  let Wc : (x : poincareCoverOpen) → TangentSpace 𝓘(ℝ, ℂ × ℝ) x :=
    fun x ↦ (W_amb x.1 : TangentSpace 𝓘(ℝ, ℂ × ℝ) x)
  have hVc_diff : ContMDiff 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℂ × ℝ)).tangent ∞ (T% Vc) :=
    contMDiff_tangentSection_poincareCoverOpen poincareGeodesicAmbient
      fun _ ↦ contDiff_poincareGeodesicAmbient.contDiffAt
  have hWc_diff : ContMDiff 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℂ × ℝ)).tangent ∞ (T% Wc) :=
    contMDiff_tangentSection_poincareCoverOpen W_amb fun _ ↦ hW_cont.contDiffAt
  have hrel := TauCeti.mfderiv_mlieBracket_of_eventually_related
    (f := poincareCoverMk) (V := Vc) (W := Wc) (V' := poincareGeodesicField) (W' := W)
    (y := q) (contMDiff_poincareCoverMk q) (by simp : minSmoothness ℝ 2 ≤ ∞)
    ((hVc_diff q).mdifferentiableAt (by simp)) ((hWc_diff q).mdifferentiableAt (by simp))
    ((contMDiff_poincareGeodesicField (poincareCoverMk q)).mdifferentiableAt (by simp))
    ((hW_diff (poincareCoverMk q)).mdifferentiableAt (by simp))
    (Eventually.of_forall fun x ↦ (poincareGeodesicField_coverMk x).symm)
    (Eventually.of_forall fun x ↦ (hW_rel x).symm)
  let Va : (x : ℂ × ℝ) → TangentSpace 𝓘(ℝ, ℂ × ℝ) x := poincareGeodesicAmbient
  let Wa : (x : ℂ × ℝ) → TangentSpace 𝓘(ℝ, ℂ × ℝ) x := W_amb
  have hVa_diff : ContMDiff 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℂ × ℝ)).tangent ∞ (T% Va) :=
    (contMDiff_vectorSpace_iff_contDiff (V := Va)).2 contDiff_poincareGeodesicAmbient
  have hWa_diff : ContMDiff 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℂ × ℝ)).tangent ∞ (T% Wa) :=
    (contMDiff_vectorSpace_iff_contDiff (V := Wa)).2 hW_cont
  have hsub_rel := TauCeti.mfderiv_mlieBracket_of_eventually_related
    (f := (Subtype.val : poincareCoverOpen → ℂ × ℝ)) (V := Vc) (W := Wc) (V' := Va) (W' := Wa)
    (y := q) (contMDiff_subtype_val q) (by simp : minSmoothness ℝ 2 ≤ ∞)
    ((hVc_diff q).mdifferentiableAt (by simp)) ((hWc_diff q).mdifferentiableAt (by simp))
    ((hVa_diff q.1).mdifferentiableAt (by simp)) ((hWa_diff q.1).mdifferentiableAt (by simp))
    (Eventually.of_forall fun x ↦ by
      rw [(hasMFDerivAt_opens_subtypeVal poincareCoverOpen x).mfderiv]; rfl)
    (Eventually.of_forall fun x ↦ by
      rw [(hasMFDerivAt_opens_subtypeVal poincareCoverOpen x).mfderiv]; rfl)
  rw [(hasMFDerivAt_opens_subtypeVal poincareCoverOpen q).mfderiv] at hsub_rel
  change VectorField.mlieBracket 𝓘(ℝ, ℂ × ℝ) Vc Wc q =
    VectorField.mlieBracket 𝓘(ℝ, ℂ × ℝ) Va Wa q.1 at hsub_rel
  rw [VectorField.mlieBracket_eq_lieBracket, hbr q.1] at hsub_rel
  have hWc_br : VectorField.mlieBracket 𝓘(ℝ, ℂ × ℝ) Vc Wc q = c • Wc q := hsub_rel
  rw [← hrel, hWc_br, map_smul, ← hW_rel q]

/-- Commutator equation `[F, v_+] = -1 • v_+` (`lyapunov.tex`, Eq. (70) with `b = 1`). -/
@[simp, grind =]
theorem mlieBracket_poincareGeodesicField_poincareUnstableField (p : PoincareDiscUTB) :
    VectorField.mlieBracket PoincareModel poincareGeodesicField poincareUnstableField p =
      (-1 : ℝ) • poincareUnstableField p :=
  mlieBracket_poincare_descend contDiff_poincareUnstableAmbient contMDiff_poincareUnstableField
    poincareUnstableField_coverMk (-1) lieBracket_poincareGeodesicAmbient_unstable p

/-- Commutator equation `[F, v_-] = 1 • v_-` (`lyapunov.tex`, Eq. (71) with `b = -1`). -/
@[simp, grind =]
theorem mlieBracket_poincareGeodesicField_poincareStableField (p : PoincareDiscUTB) :
    VectorField.mlieBracket PoincareModel poincareGeodesicField poincareStableField p =
      (1 : ℝ) • poincareStableField p :=
  mlieBracket_poincare_descend contDiff_poincareStableAmbient contMDiff_poincareStableField
    poincareStableField_coverMk 1 lieBracket_poincareGeodesicAmbient_stable p

end Papers.arxiv_2301_12543
