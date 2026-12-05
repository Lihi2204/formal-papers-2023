module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Castillo-Felisola, Bastian Grez, Jose
   Perdiguero, Aureliano Skirzewski, "Inflationary scenarios in an effective polynomial affine
   model of gravity", arXiv:2312.07312 (v1), https://arxiv.org/abs/2312.07312. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_07312.Setup
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
import TauCeti.Geometry.Manifold.VectorBundle.Translate
import TauCeti.Geometry.Manifold.VectorField.Prod
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Global Cosmological Product Connection, Ricci Tensor, and Appendix A Characterization

Global coordinate-free formalization of the isotropic and homogeneous 4D cosmological product
manifold $\mathbb{R} \times \Sigma$ from Section 2 (`sec:setup`) and Appendix A
(`app:parallel-tensor`) of *Inflationary scenarios in an effective polynomial affine model of
gravity* (`arXiv:2312.07312v1`).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold TauCeti Topology

noncomputable section

namespace Papers.arxiv_2312_07312

/-! ### 1. Cosmological Affine Connection (`eq:ansatz-connection`) -/

section CosmologicalConnection

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [RiemannianBundle (fun y : S ↦ TangentSpace I y)]

/-- The symmetric $(1,2)$-difference tensor `cosmologicalOneForm f g h` (`eq:ansatz-connection`)
sending `(v, w)` with components `(v₁, v₂)` and `(w₁, w₂)` at `p = (t, y)` to
`(f t * (v₁ * w₁) + g t * ⟪v₂, w₂⟫, h t • (v₁ • w₂ + w₁ • v₂))`. -/
def cosmologicalOneForm (f g h : ℝ → ℝ) (p : ℝ × S) :
    TangentSpace (𝓘(ℝ).prod I) p →L[ℝ]
      TangentSpace (𝓘(ℝ).prod I) p →L[ℝ] TangentSpace (𝓘(ℝ).prod I) p :=
  let e := tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) p
  let c := tangentSpaceCastModel 𝓘(ℝ) p.1
  let _ : FiniteDimensional ℝ (TangentSpace (𝓘(ℝ).prod I) p) :=
    (e.symm.toLinearEquiv.trans
      (c.toLinearEquiv.prodCongr (LinearEquiv.refl ℝ _))).symm.finiteDimensional
  have mk_add {x₁ x₂ : ℝ} {y₁ y₂ : TangentSpace I p.2} {x : ℝ} {y : TangentSpace I p.2}
      (hx : x = x₁ + x₂) (hy : y = y₁ + y₂) :
      e.symm (c.symm x, y) = e.symm (c.symm x₁, y₁) + e.symm (c.symm x₂, y₂) := by
    rw [hx, hy, map_add, ← Prod.mk_add_mk, map_add]
  have mk_smul {r x₁ x : ℝ} {y₁ y : TangentSpace I p.2}
      (hx : x = r * x₁) (hy : y = r • y₁) :
      e.symm (c.symm x, y) = r • e.symm (c.symm x₁, y₁) := by
    rw [hx, hy, ← smul_eq_mul, map_smul, ← Prod.smul_mk, map_smul]
  let L (v : TangentSpace (𝓘(ℝ).prod I) p) :
      TangentSpace (𝓘(ℝ).prod I) p →L[ℝ] TangentSpace (𝓘(ℝ).prod I) p :=
    ({ toFun w := e.symm
        (c.symm (f p.1 * (c (e v).1 * c (e w).1) + g p.1 * inner ℝ (e v).2 (e w).2),
          h p.1 • (c (e v).1 • (e w).2 + c (e w).1 • (e v).2))
       map_add' u₁ u₂ := mk_add
         (by simp only [map_add, Prod.fst_add, Prod.snd_add, inner_add_right]; ring)
         (by simp only [map_add, Prod.fst_add, Prod.snd_add]; module)
       map_smul' r u := by
         rw [RingHom.id_apply]
         exact mk_smul
           (by simp only [map_smul, Prod.smul_fst, Prod.smul_snd, real_inner_smul_right,
             smul_eq_mul]; ring)
           (by simp only [map_smul, Prod.smul_fst, Prod.smul_snd]; module) } :
      TangentSpace (𝓘(ℝ).prod I) p →ₗ[ℝ]
        TangentSpace (𝓘(ℝ).prod I) p).toContinuousLinearMap
  have hL (v w : TangentSpace (𝓘(ℝ).prod I) p) :
      L v w = e.symm
        (c.symm (f p.1 * (c (e v).1 * c (e w).1) + g p.1 * inner ℝ (e v).2 (e w).2),
          h p.1 • (c (e v).1 • (e w).2 + c (e w).1 • (e v).2)) := rfl
  ({ toFun := L
     map_add' u₁ u₂ := by
       ext w; rw [add_apply, hL, hL, hL]
       exact mk_add (by simp only [map_add, Prod.fst_add, Prod.snd_add, inner_add_left]; ring)
         (by simp only [map_add, Prod.fst_add, Prod.snd_add]; module)
     map_smul' r u := by
       ext w; rw [RingHom.id_apply, smul_apply, hL, hL]
       exact mk_smul
         (by simp only [map_smul, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left,
           smul_eq_mul]; ring)
         (by simp only [map_smul, Prod.smul_fst, Prod.smul_snd]; module) } :
    TangentSpace (𝓘(ℝ).prod I) p →ₗ[ℝ]
      TangentSpace (𝓘(ℝ).prod I) p →L[ℝ] TangentSpace (𝓘(ℝ).prod I) p).toContinuousLinearMap

@[simp, grind =]
theorem cosmologicalOneForm_apply (f g h : ℝ → ℝ) (p : ℝ × S)
    (v w : TangentSpace (𝓘(ℝ).prod I) p) :
    cosmologicalOneForm (I := I) f g h p v w =
      (tangentSpaceProdEquiv p).symm
        ((tangentSpaceCastModel 𝓘(ℝ) p.1).symm
          (f p.1 * (tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p v).1 *
            tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p w).1) +
          g p.1 * inner ℝ (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2),
        h p.1 • (tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p v).1 •
            (tangentSpaceProdEquiv p w).2 +
          tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p w).1 •
            (tangentSpaceProdEquiv p v).2)) := by rfl

theorem cosmologicalOneForm_comm (f g h : ℝ → ℝ) (p : ℝ × S)
    (v w : TangentSpace (𝓘(ℝ).prod I) p) :
    cosmologicalOneForm (I := I) f g h p v w = cosmologicalOneForm (I := I) f g h p w v := by
  simp only [cosmologicalOneForm_apply, mul_comm, real_inner_comm, add_comm]

end Defs

section Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [RiemannianBundle (fun y : S ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : S ↦ TangentSpace I y)]

/-- The global torsion-free cosmological affine connection on $\mathbb{R} \times \Sigma$
(`eq:ansatz-connection`), obtained by adding `cosmologicalOneForm f g h` to the product
Levi-Civita connection. -/
def cosmologicalConn (f g h : ℝ → ℝ) :
    CovariantDerivative (𝓘(ℝ).prod I) (ℝ × E)
      (TangentSpace (𝓘(ℝ).prod I) : ℝ × S → Type _) :=
  (leviCivitaConnection (𝓘(ℝ).prod I) (ℝ × S)).addOneForm
    (cosmologicalOneForm (I := I) f g h)

theorem cosmologicalConn_def (f g h : ℝ → ℝ) :
    cosmologicalConn (I := I) (S := S) f g h =
      (leviCivitaConnection (𝓘(ℝ).prod I) (ℝ × S)).addOneForm
        (cosmologicalOneForm (I := I) f g h) := by rfl

@[simp, grind =]
theorem cosmologicalConn_apply (f g h : ℝ → ℝ)
    (σ : Π p : ℝ × S, TangentSpace (𝓘(ℝ).prod I) p) (p : ℝ × S)
    (v : TangentSpace (𝓘(ℝ).prod I) p) :
    cosmologicalConn (I := I) f g h σ p v =
      leviCivitaConnection (𝓘(ℝ).prod I) (ℝ × S) σ p v +
        cosmologicalOneForm (I := I) f g h p (σ p) v := by rfl

/-- The cosmological connection is torsion-free (`IsTorsionFree`). -/
theorem isTorsionFree_cosmologicalConn (f g h : ℝ → ℝ) :
    (cosmologicalConn (I := I) (S := S) f g h).IsTorsionFree :=
  CovariantDerivative.isTorsionFree_addOneForm
    ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).mpr
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (𝓘(ℝ).prod I) (M := ℝ × S)))
    (cosmologicalOneForm_comm f g h)

/-- The torsion tensor of `cosmologicalConn f g h` vanishes identically. -/
theorem torsion_cosmologicalConn_eq_zero (f g h : ℝ → ℝ) :
    (cosmologicalConn (I := I) (S := S) f g h).torsion = 0 :=
  (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).mp
    (isTorsionFree_cosmologicalConn (I := I) (S := S) f g h)

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun y : S ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : S ↦ TangentSpace I y)] in
private lemma contMDiff_timeProdComp {n : ℕ∞ω}
    {σ : Π p : ℝ × S, TangentSpace (𝓘(ℝ).prod I) p} (hσ : CMDiff n (T% σ)) :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) n
      (fun p ↦ tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p (σ p)).1) := by
  have h1 := (contMDiff_equivTangentBundleProd (I := 𝓘(ℝ)) (M := ℝ) (I' := I) (M' := S)).comp hσ
  have h2 : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) n
      (fun p ↦ ((equivTangentBundleProd 𝓘(ℝ) ℝ I S (T% σ p)).1).2) :=
    (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ)).comp (contMDiff_fst.comp h1)
  exact h2.congr fun p ↦ by
    dsimp only [Function.comp_def]
    rw [equivTangentBundleProd_apply, tangentSpaceProdEquiv_apply]; rfl

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun y : S ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : S ↦ TangentSpace I y)] in
private lemma contMDiff_spaceProdComp {n : ℕ∞ω}
    {σ : Π p : ℝ × S, TangentSpace (𝓘(ℝ).prod I) p} (hσ : CMDiff n (T% σ)) :
    ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) n
      (fun p ↦ TotalSpace.mk' E p.2 (tangentSpaceProdEquiv p (σ p)).2) := by
  have h1 := (contMDiff_equivTangentBundleProd (I := 𝓘(ℝ)) (M := ℝ) (I' := I) (M' := S)).comp hσ
  exact (contMDiff_snd.comp h1).congr fun p ↦ by
    dsimp only [Function.comp_def]; rw [equivTangentBundleProd_apply, tangentSpaceProdEquiv_apply]

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun y : S ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : S ↦ TangentSpace I y)] in
private lemma contMDiff_prodTangentMk {n : ℕ∞ω}
    {a : ℝ × S → ℝ} {b : Π p : ℝ × S, TangentSpace I p.2}
    (ha : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) n a)
    (hb : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) n (fun p ↦ TotalSpace.mk' E p.2 (b p))) :
    CMDiff n (T% (fun p ↦ (tangentSpaceProdEquiv p).symm
      ((tangentSpaceCastModel 𝓘(ℝ) p.1).symm (a p), b p))) := by
  have ha' : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod 𝓘(ℝ, ℝ)) n
      (fun p : ℝ × S ↦ TotalSpace.mk' ℝ p.1 ((tangentSpaceCastModel 𝓘(ℝ) p.1).symm (a p))) := by
    intro p₀; rw [Bundle.contMDiffAt_totalSpace_iff]; refine ⟨contMDiffAt_fst, ?_⟩
    rw [show (fun q : ℝ × S ↦ (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) p₀.1
        (TotalSpace.mk' ℝ q.1 ((tangentSpaceCastModel 𝓘(ℝ) q.1).symm (a q)))).2) = a from
      funext fun q ↦ by rw [trivializationAt_model_space_apply]; rfl]; exact ha p₀
  exact ((contMDiff_equivTangentBundleProd_symm
    (I := 𝓘(ℝ)) (M := ℝ) (I' := I) (M' := S)).comp (ha'.prodMk hb)).congr fun p ↦
    congrArg (TotalSpace.mk' (ℝ × E) p)
      (tangentSpaceProdEquiv_symm_apply p ((tangentSpaceCastModel 𝓘(ℝ) p.1).symm (a p), b p))

private lemma contMDiff_cosmologicalOneForm_apply {f g h : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    {σ τ : Π p : ℝ × S, TangentSpace (𝓘(ℝ).prod I) p}
    (hσ : CMDiff ∞ (T% σ)) (hτ : CMDiff ∞ (T% τ)) :
    CMDiff ∞ (T% (fun p ↦ cosmologicalOneForm (I := I) f g h p (σ p) (τ p))) := by
  have hσ₁ := contMDiff_timeProdComp hσ; have hτ₁ := contMDiff_timeProdComp hτ
  have hσ₂ := contMDiff_spaceProdComp hσ; have hτ₂ := contMDiff_spaceProdComp hτ
  have hinn := ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : S ↦ TangentSpace I y)
    (b := Prod.snd) hσ₂ hτ₂
  have ht1 : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞ (fun p ↦ TotalSpace.mk' E p.2
      (tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p (σ p)).1 •
        (tangentSpaceProdEquiv p (τ p)).2)) :=
    hσ₁.smul_totalSpace hτ₂
  have ht2 : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞ (fun p ↦ TotalSpace.mk' E p.2
      (tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p (τ p)).1 •
        (tangentSpaceProdEquiv p (σ p)).2)) :=
    hτ₁.smul_totalSpace hσ₂
  have htime : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun p ↦
      f p.1 * (tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p (σ p)).1 *
        tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p (τ p)).1) +
      g p.1 * inner ℝ (tangentSpaceProdEquiv p (σ p)).2 (tangentSpaceProdEquiv p (τ p)).2) :=
    ((hf.contMDiff.comp contMDiff_fst).mul (hσ₁.mul hτ₁)).add
      ((hg.contMDiff.comp contMDiff_fst).mul hinn)
  have hspace : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞ (fun p ↦ TotalSpace.mk' E p.2
      (h p.1 • (tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p (σ p)).1 •
          (tangentSpaceProdEquiv p (τ p)).2 +
        tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p (τ p)).1 •
          (tangentSpaceProdEquiv p (σ p)).2))) :=
    (hh.contMDiff.comp contMDiff_fst).smul_totalSpace (ht1.add_sectionAlong ht2)
  exact (contMDiff_prodTangentMk htime hspace).congr fun p ↦
    congrArg (TotalSpace.mk' (ℝ × E) p) (cosmologicalOneForm_apply f g h p (σ p) (τ p)).symm

/-- When `f`, `g`, `h` are smooth, `cosmologicalConn f g h` is a `C^∞` covariant derivative. -/
theorem contMDiffCovariantDerivative_cosmologicalConn [T2Space S] {f g h : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    ContMDiffCovariantDerivative (cosmologicalConn (I := I) (S := S) f g h) ∞ where
  contMDiff.contMDiff {σ} hσ := by
    let _ : NormedAddCommGroup ((ℝ × E) →L[ℝ] (ℝ × E)) := ContinuousLinearMap.toNormedAddCommGroup
    let _ : NormedSpace ℝ ((ℝ × E) →L[ℝ] (ℝ × E)) := ContinuousLinearMap.toNormedSpace
    rw [contMDiffOn_univ] at hσ ⊢
    have hσ' : CMDiff ∞ (T% σ) := by simpa using hσ
    refine (TauCeti.Manifold.contMDiff_hom_iff (I := 𝓘(ℝ).prod I) (F := ℝ × E)
      (V := TangentSpace (𝓘(ℝ).prod I)) (G := ℝ × E) (W := TangentSpace (𝓘(ℝ).prod I))
      (fun p ↦ cosmologicalConn (I := I) (S := S) f g h σ p)).2 fun τ hτ ↦ ?_
    exact ((leviCivitaConnection (𝓘(ℝ).prod I) (ℝ × S)).contMDiff_apply hτ
      (by simpa using hσ')).add_section (contMDiff_cosmologicalOneForm_apply hf hg hh hσ' hτ)

/-- Evaluation of `cosmologicalConn` on product vector fields `prodVectorField`. -/
theorem cosmologicalConn_prodVectorField (f g h : ℝ → ℝ)
    {X₁ Y₁ : Π t : ℝ, TangentSpace 𝓘(ℝ) t} {X₂ Y₂ : Π y : S, TangentSpace I y}
    {p : ℝ × S} (hY₁ : MDiffAt (T% Y₁) p.1) (hY₂ : MDiffAt (T% Y₂) p.2) :
    cosmologicalConn (I := I) f g h (prodVectorField Y₁ Y₂) p (prodVectorField X₁ X₂ p) =
      prodVectorField (fun t ↦ leviCivitaConnection 𝓘(ℝ) ℝ Y₁ t (X₁ t))
        (fun y ↦ leviCivitaConnection I S Y₂ y (X₂ y)) p +
      cosmologicalOneForm (I := I) f g h p (prodVectorField Y₁ Y₂ p)
        (prodVectorField X₁ X₂ p) := by
  rw [cosmologicalConn_apply, leviCivitaConnection_prodVectorField hY₁ hY₂]

/-- Componentwise evaluation of `cosmologicalConn` on product vector fields via
`tangentSpaceProdEquiv`. -/
theorem tangentSpaceProdEquiv_cosmologicalConn_prodVectorField (f g h : ℝ → ℝ)
    {X₁ Y₁ : Π t : ℝ, TangentSpace 𝓘(ℝ) t} {X₂ Y₂ : Π y : S, TangentSpace I y}
    {p : ℝ × S} (hY₁ : MDiffAt (T% Y₁) p.1) (hY₂ : MDiffAt (T% Y₂) p.2) :
    tangentSpaceProdEquiv p
        (cosmologicalConn (I := I) f g h (prodVectorField Y₁ Y₂) p (prodVectorField X₁ X₂ p)) =
      ((tangentSpaceCastModel 𝓘(ℝ) p.1).symm
        (deriv (fun t ↦ tangentSpaceCastModel 𝓘(ℝ) t (Y₁ t)) p.1 *
            tangentSpaceCastModel 𝓘(ℝ) p.1 (X₁ p.1) +
          f p.1 * (tangentSpaceCastModel 𝓘(ℝ) p.1 (Y₁ p.1) *
            tangentSpaceCastModel 𝓘(ℝ) p.1 (X₁ p.1)) +
          g p.1 * inner ℝ (Y₂ p.2) (X₂ p.2)),
       leviCivitaConnection I S Y₂ p.2 (X₂ p.2) +
         h p.1 • (tangentSpaceCastModel 𝓘(ℝ) p.1 (Y₁ p.1) • X₂ p.2 +
           tangentSpaceCastModel 𝓘(ℝ) p.1 (X₁ p.1) • Y₂ p.2)) := by
  let Y₁' : ℝ → ℝ := fun t ↦ tangentSpaceCastModel 𝓘(ℝ) t (Y₁ t)
  have hY₁' : DifferentiableAt ℝ Y₁' p.1 :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hY₁
  have hlc : tangentSpaceCastModel 𝓘(ℝ) p.1
      (leviCivitaConnection 𝓘(ℝ) ℝ Y₁ p.1 (X₁ p.1)) =
      deriv Y₁' p.1 * tangentSpaceCastModel 𝓘(ℝ) p.1 (X₁ p.1) := by
    have h := leviCivitaConnection_eq_fderiv_model_space (F := ℝ) (V := Y₁) (x := p.1)
      hY₁' (tangentSpaceCastModel 𝓘(ℝ) p.1 (X₁ p.1))
    simp only [ContinuousLinearEquiv.symm_apply_apply] at h
    have hfd : fderiv ℝ Y₁' p.1 (tangentSpaceCastModel 𝓘(ℝ) p.1 (X₁ p.1)) =
        deriv Y₁' p.1 * tangentSpaceCastModel 𝓘(ℝ) p.1 (X₁ p.1) := by
      rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]
    exact h.trans hfd
  rw [cosmologicalConn_prodVectorField f g h hY₁ hY₂, map_add,
    tangentSpaceProdEquiv_prodVectorField, cosmologicalOneForm_apply,
    ContinuousLinearEquiv.apply_symm_apply, tangentSpaceProdEquiv_prodVectorField,
    tangentSpaceProdEquiv_prodVectorField]
  refine Prod.ext ?_ rfl
  apply (tangentSpaceCastModel 𝓘(ℝ) p.1).injective
  simp only [map_add, Prod.fst_add, ContinuousLinearEquiv.apply_symm_apply, hlc, Y₁']; ring

end Connection

end CosmologicalConnection

/-! ### 2. Curvature and Ricci Tensor of the Gauge-Fixed Connection (`aff_inflation.tex:294-298`) -/

section RicciTensor

private def constTimeField (c : ℝ) : Π t : ℝ, TangentSpace 𝓘(ℝ) t :=
  fun t ↦ (tangentSpaceCastModel 𝓘(ℝ) t).symm c

private lemma contMDiff_constTimeField (c : ℝ) : CMDiff ∞ (T% (constTimeField c)) :=
  (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const

private lemma leviCivitaConnection_constTimeField (c t : ℝ) :
    leviCivitaConnection 𝓘(ℝ) ℝ (constTimeField c) t = 0 :=
  leviCivitaConnection_const_model_space c t

section ProdHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

private lemma prodVectorField_constTime_eq {p : ℝ × S} {v : TangentSpace (𝓘(ℝ).prod I) p}
    {V₂ : Π y : S, TangentSpace I y} (hV₂p : V₂ p.2 = (tangentSpaceProdEquiv p v).2) :
    prodVectorField
      (constTimeField (tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p v).1)) V₂ p = v :=
  (tangentSpaceProdEquiv p).injective (by
    rw [tangentSpaceProdEquiv_prodVectorField, hV₂p]
    exact Prod.ext (ContinuousLinearEquiv.symm_apply_apply _ _) rfl)

private lemma mvfderiv_fst_mul_const {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ)
    (p : ℝ × S) (u : TangentSpace (𝓘(ℝ).prod I) p) :
    mvfderiv (𝓘(ℝ).prod I) (fun q : ℝ × S ↦ f q.1 * c) p u =
      deriv f p.1 * c * tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p u).1 := by
  have hd : HasDerivAt (fun t : ℝ ↦ f t * c) (deriv f p.1 * c) p.1 :=
    (hf.contDiffAt.differentiableAt (by simp)).hasDerivAt.mul_const c
  rw [show (fun q : ℝ × S ↦ f q.1 * c) = (fun t : ℝ ↦ f t * c) ∘ Prod.fst from rfl,
    hd.mvfderiv_comp_fst_apply, smul_eq_mul, tangentSpaceProdEquiv_apply]
  change tangentSpaceCastModel 𝓘(ℝ) p.1 u.1 * (deriv f p.1 * c) = _; ring

end ProdHelpers

section RicciProofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  [RiemannianBundle (fun y : S ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : S ↦ TangentSpace I y)]

omit [T2Space S] in
private lemma leviCivitaConnection_prod_constTime (c : ℝ)
    {Y₂ : Π y : S, TangentSpace I y} (hY₂ : CMDiff ∞ (T% Y₂))
    (p : ℝ × S) (v : TangentSpace (𝓘(ℝ).prod I) p) :
    tangentSpaceProdEquiv p
        (leviCivitaConnection (𝓘(ℝ).prod I) (ℝ × S)
          (prodVectorField (constTimeField c) Y₂) p v) =
      (0, leviCivitaConnection I S Y₂ p.2 (tangentSpaceProdEquiv p v).2) := by
  have hY₁ : MDiffAt (T% (constTimeField c)) p.1 :=
    (contMDiff_constTimeField c).mdifferentiableAt (by simp)
  rw [tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField (I := 𝓘(ℝ)) (J := I)
    (M := ℝ) (N := S) hY₁ (hY₂.mdifferentiableAt (by simp)),
    leviCivitaConnection_constTimeField c p.1, zero_apply]

omit [T2Space S] in
private lemma nabla_cosmologicalOneForm_zero_apply {g h : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (p : ℝ × S)
    (x₁ y₁ z₁ : ℝ) {X₂ Y₂ Z₂ : Π y : S, TangentSpace I y}
    (_hX₂ : CMDiff ∞ (T% X₂)) (hY₂ : CMDiff ∞ (T% Y₂)) (hZ₂ : CMDiff ∞ (T% Z₂)) :
    let cov0 := leviCivitaConnection (𝓘(ℝ).prod I) (ℝ × S)
    let A := cosmologicalOneForm (I := I) (S := S) 0 g h
    let X := prodVectorField (constTimeField x₁) X₂
    let Y := prodVectorField (constTimeField y₁) Y₂
    let Z := prodVectorField (constTimeField z₁) Z₂
    tangentSpaceProdEquiv p
        (cov0 (fun q ↦ A q (Z q) (Y q)) p (X p) -
          A p (cov0 Z p (X p)) (Y p) - A p (Z p) (cov0 Y p (X p))) =
      ((tangentSpaceCastModel 𝓘(ℝ) p.1).symm
        (deriv g p.1 * x₁ * inner ℝ (Z₂ p.2) (Y₂ p.2)),
       deriv h p.1 • (x₁ • (z₁ • Y₂ p.2 + y₁ • Z₂ p.2))) := by
  intro cov0 A X Y Z
  let e₀ := prodVectorField (constTimeField 1) (0 : Π y : S, TangentSpace I y)
  let Y₀ := prodVectorField (constTimeField 0) Y₂
  let Z₀ := prodVectorField (constTimeField 0) Z₂
  let φ : ℝ × S → ℝ := fun q ↦ g q.1 * inner ℝ (Z₂ q.2) (Y₂ q.2)
  let ψ₁ : ℝ × S → ℝ := fun q ↦ h q.1 * z₁
  let ψ₂ : ℝ × S → ℝ := fun q ↦ h q.1 * y₁
  have h0s : CMDiff ∞ (T% (0 : Π y : S, TangentSpace I y)) := contMDiff_zeroSection ℝ _
  have he₀ : CMDiff ∞ (T% e₀) := contMDiff_prodVectorField (contMDiff_constTimeField 1) h0s
  have hY₀ : CMDiff ∞ (T% Y₀) := contMDiff_prodVectorField (contMDiff_constTimeField 0) hY₂
  have hZ₀ : CMDiff ∞ (T% Z₀) := contMDiff_prodVectorField (contMDiff_constTimeField 0) hZ₂
  have hinn : MDiffAt (fun y : S ↦ inner ℝ (Z₂ y) (Y₂ y)) p.2 :=
    MDifferentiableAt.inner_bundle (IB := I) (F := E) (E := fun y : S ↦ TangentSpace I y)
      (b := id) (hZ₂.mdifferentiableAt (by simp)) (hY₂.mdifferentiableAt (by simp))
  have hg_md : MDiffAt g p.1 := (hg.contDiffAt.differentiableAt (by simp)).mdifferentiableAt
  have hh_md : MDiffAt h p.1 := (hh.contDiffAt.differentiableAt (by simp)).mdifferentiableAt
  have hφ : MDiffAt φ p :=
    (hg_md.comp p mdifferentiableAt_fst).mul (hinn.comp p mdifferentiableAt_snd)
  have hψ₁ : MDiffAt ψ₁ p := (hh_md.comp p mdifferentiableAt_fst).mul mdifferentiableAt_const
  have hψ₂ : MDiffAt ψ₂ p := (hh_md.comp p mdifferentiableAt_fst).mul mdifferentiableAt_const
  have hAeq : (fun q ↦ A q (Z q) (Y q)) = φ • e₀ + ψ₁ • Y₀ + ψ₂ • Z₀ := by
    funext q; dsimp only [A, Z, Y, φ, e₀, ψ₁, Y₀, ψ₂, Z₀]
    refine (tangentSpaceProdEquiv q).injective
      (Prod.ext ((tangentSpaceCastModel 𝓘(ℝ) q.1).injective ?_) ?_)
    · simp only [Pi.add_apply, Pi.smul_apply', map_add, map_smul, cosmologicalOneForm_apply,
        Prod.fst_add, Prod.smul_fst, ContinuousLinearEquiv.apply_symm_apply, smul_eq_mul,
        tangentSpaceProdEquiv_prodVectorField, Pi.zero_apply, constTimeField]; ring
    · simp only [Pi.add_apply, Pi.smul_apply', map_add, map_smul, cosmologicalOneForm_apply,
        Prod.snd_add, Prod.smul_snd, ContinuousLinearEquiv.apply_symm_apply,
        tangentSpaceProdEquiv_prodVectorField, Pi.zero_apply, smul_zero, zero_add,
        constTimeField]; module
  have hcove₀ : cov0 e₀ p (X p) = 0 := by
    apply (tangentSpaceProdEquiv p).injective; dsimp only [cov0, e₀]
    rw [map_zero, leviCivitaConnection_prod_constTime 1 h0s p (X p),
      (leviCivitaConnection I S).isCovariantDerivativeOnUniv.zero, zero_apply]; rfl
  have hcov_fn (c : ℝ) {U₂ : Π y : S, TangentSpace I y} (hU₂ : CMDiff ∞ (T% U₂)) :
      tangentSpaceProdEquiv p (cov0 (prodVectorField (constTimeField c) U₂) p (X p)) =
        (0, leviCivitaConnection I S U₂ p.2 (X₂ p.2)) := by
    dsimp only [cov0, X]
    rw [leviCivitaConnection_prod_constTime c hU₂ p _, tangentSpaceProdEquiv_prodVectorField]
  have hmφ : mvfderiv (𝓘(ℝ).prod I) φ p (X p) =
      deriv g p.1 * x₁ * inner ℝ (Z₂ p.2) (Y₂ p.2) +
        g p.1 * (inner ℝ (leviCivitaConnection I S Z₂ p.2 (X₂ p.2)) (Y₂ p.2) +
          inner ℝ (Z₂ p.2) (leviCivitaConnection I S Y₂ p.2 (X₂ p.2))) := by
    have hmul := TauCeti.mvfderiv_comp_fst_mul_comp_snd_apply hg_md hinn (X p)
    have hgderiv : mvfderiv 𝓘(ℝ) g p.1 (X p).1 = deriv g p.1 * x₁ := by
      rw [show (X p).1 = constTimeField x₁ p.1 from prodVectorField_fst _ _ p,
        mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv, smul_eq_mul]
      change tangentSpaceCastModel 𝓘(ℝ) p.1 (constTimeField x₁ p.1) * deriv g p.1 = _
      simp [constTimeField, mul_comm]
    have hinner : mvfderiv I (fun y : S ↦ inner ℝ (Z₂ y) (Y₂ y)) p.2 (X p).2 =
        inner ℝ (leviCivitaConnection I S Z₂ p.2 (X₂ p.2)) (Y₂ p.2) +
          inner ℝ (Z₂ p.2) (leviCivitaConnection I S Y₂ p.2 (X₂ p.2)) := by
      rw [show (X p).2 = X₂ p.2 from prodVectorField_snd _ _ p]
      exact (CovariantDerivative.isMetricCompatible_leviCivitaConnection I
        (M := S)).mvfderiv_inner_eq X₂ (hZ₂.mdifferentiableAt (by simp))
        (hY₂.mdifferentiableAt (by simp))
    simpa only [φ, hgderiv, hinner] using hmul
  have hmψ (c : ℝ) : mvfderiv (𝓘(ℝ).prod I) (fun q : ℝ × S ↦ h q.1 * c) p (X p) =
      deriv h p.1 * x₁ * c := by
    rw [mvfderiv_fst_mul_const hh c p (X p)]
    simp only [X, tangentSpaceProdEquiv_prodVectorField, constTimeField,
      ContinuousLinearEquiv.apply_symm_apply]; ring
  have ht0 := hφ.smul_section (he₀.mdifferentiableAt (by simp))
  have ht1 := hψ₁.smul_section (hY₀.mdifferentiableAt (by simp))
  have ht2 := hψ₂.smul_section (hZ₀.mdifferentiableAt (by simp))
  rw [hAeq, cov0.isCovariantDerivativeOnUniv.add (mdifferentiableAt_add_section ht0 ht1) ht2,
    cov0.isCovariantDerivativeOnUniv.add ht0 ht1,
    cov0.isCovariantDerivativeOnUniv.leibniz (he₀.mdifferentiableAt (by simp)) hφ,
    cov0.isCovariantDerivativeOnUniv.leibniz (hY₀.mdifferentiableAt (by simp)) hψ₁,
    cov0.isCovariantDerivativeOnUniv.leibniz (hZ₀.mdifferentiableAt (by simp)) hψ₂]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hcove₀, smul_zero,
    zero_add, hmφ, ψ₁, ψ₂, hmψ z₁, hmψ y₁, map_sub, map_add, map_smul]
  rw [hcov_fn 0 hY₂, hcov_fn 0 hZ₂]
  have hA1 : tangentSpaceProdEquiv p (A p (cov0 Z p (X p)) (Y p)) =
      ((tangentSpaceCastModel 𝓘(ℝ) p.1).symm
        (g p.1 * inner ℝ (leviCivitaConnection I S Z₂ p.2 (X₂ p.2)) (Y₂ p.2)),
       (h p.1 * y₁) • leviCivitaConnection I S Z₂ p.2 (X₂ p.2)) := by
    rw [cosmologicalOneForm_apply, ContinuousLinearEquiv.apply_symm_apply, hcov_fn z₁ hZ₂,
      tangentSpaceProdEquiv_prodVectorField]
    refine Prod.ext ((tangentSpaceCastModel 𝓘(ℝ) p.1).injective (by simp))
      (by simp [smul_smul, constTimeField])
  have hA2 : tangentSpaceProdEquiv p (A p (Z p) (cov0 Y p (X p))) =
      ((tangentSpaceCastModel 𝓘(ℝ) p.1).symm
        (g p.1 * inner ℝ (Z₂ p.2) (leviCivitaConnection I S Y₂ p.2 (X₂ p.2))),
       (h p.1 * z₁) • leviCivitaConnection I S Y₂ p.2 (X₂ p.2)) := by
    rw [cosmologicalOneForm_apply, ContinuousLinearEquiv.apply_symm_apply, hcov_fn y₁ hY₂,
      tangentSpaceProdEquiv_prodVectorField]
    refine Prod.ext ((tangentSpaceCastModel 𝓘(ℝ) p.1).injective (by simp))
      (by simp [smul_smul, constTimeField])
  rw [hA1, hA2]; simp only [e₀, Y₀, Z₀, tangentSpaceProdEquiv_prodVectorField, Pi.zero_apply,
    Prod.smul_mk, smul_zero, Prod.mk_add_mk, Prod.mk_sub_mk, zero_add]
  refine Prod.ext ((tangentSpaceCastModel 𝓘(ℝ) p.1).injective ?_) ?_
  · simp only [map_sub, map_add, map_zero, map_smul, ContinuousLinearEquiv.apply_symm_apply,
      smul_eq_mul, mul_zero, mul_one, add_zero, constTimeField]; ring
  · simp only [sub_eq_add_neg, ← neg_smul]; module

omit [IsManifold I ∞ S] [T2Space S]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : S ↦ TangentSpace I y)] in
private lemma cosmologicalOneForm_zero_iter (g h : ℝ → ℝ) (p : ℝ × S)
    (v u w : TangentSpace (𝓘(ℝ).prod I) p) :
    let v₁ := tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p v).1
    let v₂ := (tangentSpaceProdEquiv p v).2
    let u₁ := tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p u).1
    let u₂ := (tangentSpaceProdEquiv p u).2
    let w₁ := tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p w).1
    let w₂ := (tangentSpaceProdEquiv p w).2
    let A := cosmologicalOneForm (I := I) (S := S) 0 g h
    tangentSpaceProdEquiv p (A p (A p v u) w) =
      ((tangentSpaceCastModel 𝓘(ℝ) p.1).symm
        (g p.1 * h p.1 * (v₁ * inner ℝ u₂ w₂ + u₁ * inner ℝ v₂ w₂)),
       (g p.1 * h p.1 * inner ℝ v₂ u₂) • w₂ +
         (h p.1 ^ 2 * w₁ * v₁) • u₂ + (h p.1 ^ 2 * w₁ * u₁) • v₂) := by
  intro v₁ v₂ u₁ u₂ w₁ w₂ A
  simp only [A, cosmologicalOneForm_apply, ContinuousLinearEquiv.apply_symm_apply]
  refine Prod.ext ((tangentSpaceCastModel 𝓘(ℝ) p.1).injective ?_) ?_
  · simp only [ContinuousLinearEquiv.apply_symm_apply, Pi.zero_apply, zero_mul, zero_add,
      real_inner_smul_left, inner_add_left]; ring
  · have hsc1 : h p.1 * g p.1 = g p.1 * h p.1 := mul_comm _ _
    simp only [Pi.zero_apply, zero_mul, zero_add, smul_add, smul_smul, ← mul_assoc, hsc1]; module

private lemma tangentSpaceProdEquiv_curvatureTensor_cosmologicalConn_zero {g h : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (p : ℝ × S)
    (w u v : TangentSpace (𝓘(ℝ).prod I) p) :
    let _ := contMDiffCovariantDerivative_cosmologicalConn (I := I) (S := S)
      (f := 0) contDiff_const hg hh
    let w₁ := tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p w).1
    let w₂ := (tangentSpaceProdEquiv p w).2
    let u₁ := tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p u).1
    let u₂ := (tangentSpaceProdEquiv p u).2
    let v₁ := tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p v).1
    let v₂ := (tangentSpaceProdEquiv p v).2
    tangentSpaceProdEquiv p ((cosmologicalConn (I := I) (S := S) 0 g h).curvatureTensor p w u v) =
      ((tangentSpaceCastModel 𝓘(ℝ) p.1).symm
        ((deriv g p.1 - g p.1 * h p.1) * (w₁ * inner ℝ v₂ u₂ - u₁ * inner ℝ v₂ w₂)),
       (leviCivitaConnection I S).curvatureTensor p.2 w₂ u₂ v₂ +
         ((deriv h p.1 + h p.1 ^ 2) * v₁) • (w₁ • u₂ - u₁ • w₂) +
         (g p.1 * h p.1) • (inner ℝ v₂ u₂ • w₂ - inner ℝ v₂ w₂ • u₂)) := by
  intro _ w₁ w₂ u₁ u₂ v₁ v₂
  let cov0 := leviCivitaConnection (𝓘(ℝ).prod I) (ℝ × S)
  let A := cosmologicalOneForm (I := I) (S := S) 0 g h
  obtain ⟨W₂, hW₂, hW₂p⟩ := exists_contMDiff_section_eq I E ∞ w₂
  obtain ⟨U₂, hU₂, hU₂p⟩ := exists_contMDiff_section_eq I E ∞ u₂
  obtain ⟨V₂, hV₂, hV₂p⟩ := exists_contMDiff_section_eq I E ∞ v₂
  let W := prodVectorField (constTimeField w₁) W₂
  let U := prodVectorField (constTimeField u₁) U₂
  let V := prodVectorField (constTimeField v₁) V₂
  have hW_cmd : CMDiff ∞ (T% W) := contMDiff_prodVectorField (contMDiff_constTimeField w₁) hW₂
  have hU_cmd : CMDiff ∞ (T% U) := contMDiff_prodVectorField (contMDiff_constTimeField u₁) hU₂
  have hV_cmd : CMDiff ∞ (T% V) := contMDiff_prodVectorField (contMDiff_constTimeField v₁) hV₂
  have hWp : W p = w := prodVectorField_constTime_eq hW₂p
  have hUp : U p = u := prodVectorField_constTime_eq hU₂p
  have hVp : V p = v := prodVectorField_constTime_eq hV₂p
  have hVW : MDiffAt (T% (fun q ↦ cov0 V q (W q))) p :=
    (cov0.contMDiff_apply hW_cmd hV_cmd).mdifferentiableAt (by simp)
  have hVU : MDiffAt (T% (fun q ↦ cov0 V q (U q))) p :=
    (cov0.contMDiff_apply hU_cmd hV_cmd).mdifferentiableAt (by simp)
  have hAW : MDiffAt (T% (fun q ↦ A q (V q) (W q))) p :=
    (contMDiff_cosmologicalOneForm_apply contDiff_const hg hh hV_cmd hW_cmd).mdifferentiableAt
      (by simp)
  have hAU : MDiffAt (T% (fun q ↦ A q (V q) (U q))) p :=
    (contMDiff_cosmologicalOneForm_apply contDiff_const hg hh hV_cmd hU_cmd).mdifferentiableAt
      (by simp)
  rw [← hWp, ← hUp, ← hVp, curvatureTensor_apply _ p hW_cmd hU_cmd hV_cmd, cosmologicalConn_def,
    CovariantDerivative.curvatureOperator_addOneForm_of_torsion_eq_zero cov0
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (𝓘(ℝ).prod I) (M := ℝ × S))
      A (hW_cmd.mdifferentiableAt (by simp)) (hU_cmd.mdifferentiableAt (by simp))
      hVW hVU hAW hAU,
    ← curvatureTensor_apply cov0 p hW_cmd hU_cmd hV_cmd]
  have hR0 : tangentSpaceProdEquiv p (cov0.curvatureTensor p (W p) (U p) (V p)) =
      (0, (leviCivitaConnection I S).curvatureTensor p.2 w₂ u₂ v₂) := by
    rw [hWp, hUp, hVp,
      TauCeti.Manifold.tangentSpaceProdEquiv_curvatureTensor_leviCivitaConnection_prod,
      TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space]
    exact Prod.ext (by simp) rfl
  have hNabla1 := nabla_cosmologicalOneForm_zero_apply hg hh p w₁ u₁ v₁ hW₂ hU₂ hV₂
  have hNabla2 := nabla_cosmologicalOneForm_zero_apply hg hh p u₁ w₁ v₁ hU₂ hW₂ hV₂
  have hQ₁ := cosmologicalOneForm_zero_iter (I := I) (S := S) g h p v u w
  have hQ₂ := cosmologicalOneForm_zero_iter (I := I) (S := S) g h p v w u
  dsimp only at hNabla1 hNabla2 hQ₁ hQ₂; simp only [map_sub] at hNabla1 hNabla2
  simp only [map_add, map_sub]; rw [hR0, hNabla1, hNabla2, hWp, hUp, hVp, hQ₁, hQ₂]
  simp only [hW₂p, hU₂p, hV₂p, Prod.mk_add_mk, Prod.mk_sub_mk, zero_add]
  refine Prod.ext ((tangentSpaceCastModel 𝓘(ℝ) p.1).injective ?_) ?_
  · simp only [map_add, map_sub, ContinuousLinearEquiv.apply_symm_apply]
    rw [real_inner_comm u₂ w₂]; ring
  · simp only [smul_add, smul_sub, smul_smul]; module

/-- **Global Ricci tensor of the gauge-fixed cosmological connection**
(`aff_inflation.tex:294-298`): for `f = 0` on `ℝ × S` with `dim S = 3` and `Ric^S = 2 κ g_S`,
`Ric((u₁, u₂), (v₁, v₂)) = -3 (h' + h²) u₁ v₁ + (g' + g h + 2 κ) ⟪u₂, v₂⟫`. -/
theorem ricciTensor_cosmologicalConn_apply {g h : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    {κ : ℝ} (hdim : Module.finrank ℝ E = 3)
    (hRic : ∀ (y : S) (u v : TangentSpace I y),
      (leviCivitaConnection I S).ricciTensor y u v = 2 * κ * inner ℝ u v)
    (p : ℝ × S) (u v : TangentSpace (𝓘(ℝ).prod I) p) :
    let _ := contMDiffCovariantDerivative_cosmologicalConn (I := I) (S := S)
      (f := 0) contDiff_const hg hh
    (cosmologicalConn (I := I) (S := S) 0 g h).ricciTensor p u v =
      -3 * (deriv h p.1 + h p.1 ^ 2) *
        (tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p u).1 *
          tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p v).1) +
      (deriv g p.1 + g p.1 * h p.1 + 2 * κ) *
        inner ℝ (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 := by
  intro _
  let u₁ := tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p u).1
  let u₂ := (tangentSpaceProdEquiv p u).2
  let v₁ := tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p v).1
  let v₂ := (tangentSpaceProdEquiv p v).2
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ) p.1)
  let c := stdOrthonormalBasis ℝ (TangentSpace I p.2)
  rw [CovariantDerivative.ricciTensor_eq_sum_factor_basis]
  have h1 : (∑ i, inner ℝ (b i)
      (tangentSpaceProdEquiv p
        ((cosmologicalConn (I := I) (S := S) 0 g h).curvatureTensor p
          ((tangentSpaceProdEquiv p).symm (b i, 0)) u v)).1) =
      (deriv g p.1 - g p.1 * h p.1) * inner ℝ u₂ v₂ := by
    have hterm (i) : inner ℝ (b i)
        (tangentSpaceProdEquiv p
          ((cosmologicalConn (I := I) (S := S) 0 g h).curvatureTensor p
            ((tangentSpaceProdEquiv p).symm (b i, 0)) u v)).1 =
        (deriv g p.1 - g p.1 * h p.1) * inner ℝ u₂ v₂ := by
      rw [tangentSpaceProdEquiv_curvatureTensor_cosmologicalConn_zero hg hh p
        ((tangentSpaceProdEquiv p).symm (b i, 0)) u v]
      simp only [ContinuousLinearEquiv.apply_symm_apply, inner_zero_right, mul_zero, sub_zero]
      have hvec : (tangentSpaceCastModel 𝓘(ℝ) p.1).symm
          ((deriv g p.1 - g p.1 * h p.1) *
            (tangentSpaceCastModel 𝓘(ℝ) p.1 (b i) * inner ℝ v₂ u₂)) =
          ((deriv g p.1 - g p.1 * h p.1) * inner ℝ u₂ v₂) • b i :=
        (tangentSpaceCastModel 𝓘(ℝ) p.1).injective (by
          simp only [ContinuousLinearEquiv.apply_symm_apply, map_smul, smul_eq_mul]
          rw [real_inner_comm v₂ u₂]; ring)
      rw [hvec, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      TauCeti.finrank_tangentSpace, Module.finrank_self, one_smul]
  have h2 : (∑ j, inner ℝ (c j)
      (tangentSpaceProdEquiv p
        ((cosmologicalConn (I := I) (S := S) 0 g h).curvatureTensor p
          ((tangentSpaceProdEquiv p).symm (0, c j)) u v)).2) =
      -3 * (deriv h p.1 + h p.1 ^ 2) * (u₁ * v₁) + (2 * (g p.1 * h p.1) + 2 * κ) *
        inner ℝ u₂ v₂ := by
    have hterm (j) : inner ℝ (c j)
        (tangentSpaceProdEquiv p
          ((cosmologicalConn (I := I) (S := S) 0 g h).curvatureTensor p
            ((tangentSpaceProdEquiv p).symm (0, c j)) u v)).2 =
        inner ℝ (c j) ((leviCivitaConnection I S).curvatureTensor p.2 (c j) u₂ v₂) -
          (deriv h p.1 + h p.1 ^ 2) * (u₁ * v₁) + (g p.1 * h p.1) * inner ℝ v₂ u₂ -
          (g p.1 * h p.1) * (inner ℝ v₂ (c j) * inner ℝ (c j) u₂) := by
      rw [tangentSpaceProdEquiv_curvatureTensor_cosmologicalConn_zero hg hh p
        ((tangentSpaceProdEquiv p).symm (0, c j)) u v]
      simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero, zero_smul, zero_sub,
        inner_add_right, inner_sub_right, inner_smul_right, inner_neg_right,
        real_inner_self_eq_norm_sq, c.orthonormal.1 j, one_pow, mul_one]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hRsum : ∑ j, inner ℝ (c j)
        ((leviCivitaConnection I S).curvatureTensor p.2 (c j) u₂ v₂) = 2 * κ * inner ℝ u₂ v₂ := by
      rw [← (leviCivitaConnection I S).ricciTensor_eq_sum_inner p.2 c u₂ v₂, hRic p.2 u₂ v₂]
    have hparseval : ∑ j, inner ℝ v₂ (c j) * inner ℝ (c j) u₂ = inner ℝ v₂ u₂ := by
      simpa only [real_inner_comm (c _)] using c.sum_inner_mul_inner v₂ u₂
    have hsum_const (r : ℝ) :
        ∑ _j : Fin (Module.finrank ℝ (TangentSpace I p.2)), r = 3 * r := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, TauCeti.finrank_tangentSpace, hdim]
      norm_num
    rw [hRsum, hsum_const, hsum_const, ← Finset.mul_sum, hparseval, real_inner_comm v₂ u₂]; ring
  rw [h1, h2]; dsimp only [u₁, u₂, v₁, v₂]; ring

/-- Time-time component of `(cosmologicalConn 0 g h).ricciTensor`:
`Ric(∂_t, ∂_t) = -3 (h' + h²)`. -/
theorem ricciTensor_cosmologicalConn_time_time {g h : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    {κ : ℝ} (hdim : Module.finrank ℝ E = 3)
    (hRic : ∀ (y : S) (u v : TangentSpace I y),
      (leviCivitaConnection I S).ricciTensor y u v = 2 * κ * inner ℝ u v)
    (p : ℝ × S) (u₁ v₁ : ℝ) :
    let _ := contMDiffCovariantDerivative_cosmologicalConn (I := I) (S := S)
      (f := 0) contDiff_const hg hh
    (cosmologicalConn (I := I) (S := S) 0 g h).ricciTensor p
        ((tangentSpaceProdEquiv p).symm ((tangentSpaceCastModel 𝓘(ℝ) p.1).symm u₁, 0))
        ((tangentSpaceProdEquiv p).symm ((tangentSpaceCastModel 𝓘(ℝ) p.1).symm v₁, 0)) =
      -3 * (deriv h p.1 + h p.1 ^ 2) * (u₁ * v₁) := by
  intro _; rw [ricciTensor_cosmologicalConn_apply hg hh hdim hRic]
  simp only [ContinuousLinearEquiv.apply_symm_apply, inner_zero_right, mul_zero, add_zero]

/-- Mixed time-space component of `(cosmologicalConn 0 g h).ricciTensor` vanishes identically. -/
theorem ricciTensor_cosmologicalConn_time_space {g h : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    {κ : ℝ} (hdim : Module.finrank ℝ E = 3)
    (hRic : ∀ (y : S) (u v : TangentSpace I y),
      (leviCivitaConnection I S).ricciTensor y u v = 2 * κ * inner ℝ u v)
    (p : ℝ × S) (u₁ : ℝ) (v₂ : TangentSpace I p.2) :
    let _ := contMDiffCovariantDerivative_cosmologicalConn (I := I) (S := S)
      (f := 0) contDiff_const hg hh
    (cosmologicalConn (I := I) (S := S) 0 g h).ricciTensor p
        ((tangentSpaceProdEquiv p).symm ((tangentSpaceCastModel 𝓘(ℝ) p.1).symm u₁, 0))
        ((tangentSpaceProdEquiv p).symm (0, v₂)) = 0 := by
  intro _; rw [ricciTensor_cosmologicalConn_apply hg hh hdim hRic]
  simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero, mul_zero, inner_zero_left, add_zero]

/-- Space-space component of `(cosmologicalConn 0 g h).ricciTensor`:
`Ric((0, u₂), (0, v₂)) = (g' + g h + 2 κ) ⟪u₂, v₂⟫`. -/
theorem ricciTensor_cosmologicalConn_space_space {g h : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    {κ : ℝ} (hdim : Module.finrank ℝ E = 3)
    (hRic : ∀ (y : S) (u v : TangentSpace I y),
      (leviCivitaConnection I S).ricciTensor y u v = 2 * κ * inner ℝ u v)
    (p : ℝ × S) (u₂ v₂ : TangentSpace I p.2) :
    let _ := contMDiffCovariantDerivative_cosmologicalConn (I := I) (S := S)
      (f := 0) contDiff_const hg hh
    (cosmologicalConn (I := I) (S := S) 0 g h).ricciTensor p
        ((tangentSpaceProdEquiv p).symm (0, u₂))
        ((tangentSpaceProdEquiv p).symm (0, v₂)) =
      (deriv g p.1 + g p.1 * h p.1 + 2 * κ) * inner ℝ u₂ v₂ := by
  intro _; rw [ricciTensor_cosmologicalConn_apply hg hh hdim hRic]
  simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero, mul_zero, zero_add]

end RicciProofs

end RicciTensor

/-! ### 3. Isotropic and Homogeneous Bilinear Tensors, Parallelism, and Codazzi Reduction -/

section IsoHomogBilin

section BilinDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [RiemannianBundle (fun y : S ↦ TangentSpace I y)]

/-- Isotropic and homogeneous symmetric $(0,2)$-tensor on $\mathbb{R} \times \Sigma$:
$B_{(t, y)}(v, w) = \alpha(t) v_1 w_1 + \beta(t) \langle v_2, w_2 \rangle$. -/
def isoHomogBilin (α β : ℝ → ℝ) (p : ℝ × S) :
    TangentSpace (𝓘(ℝ).prod I) p →L[ℝ] TangentSpace (𝓘(ℝ).prod I) p →L[ℝ] ℝ :=
  let e := tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) p
  let c := tangentSpaceCastModel 𝓘(ℝ) p.1
  let _ : FiniteDimensional ℝ (TangentSpace (𝓘(ℝ).prod I) p) :=
    (e.symm.toLinearEquiv.trans
      (c.toLinearEquiv.prodCongr (LinearEquiv.refl ℝ _))).symm.finiteDimensional
  let L (v : TangentSpace (𝓘(ℝ).prod I) p) : TangentSpace (𝓘(ℝ).prod I) p →L[ℝ] ℝ :=
    ({ toFun w := α p.1 * (c (e v).1 * c (e w).1) + β p.1 * inner ℝ (e v).2 (e w).2
       map_add' u₁ u₂ := by simp only [map_add, Prod.fst_add, Prod.snd_add, inner_add_right]; ring
       map_smul' r u := by
         simp only [map_smul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply,
           real_inner_smul_right, smul_eq_mul]; ring } :
      TangentSpace (𝓘(ℝ).prod I) p →ₗ[ℝ] ℝ).toContinuousLinearMap
  have hL (v w : TangentSpace (𝓘(ℝ).prod I) p) :
      L v w = α p.1 * (c (e v).1 * c (e w).1) + β p.1 * inner ℝ (e v).2 (e w).2 := rfl
  ({ toFun := L
     map_add' u₁ u₂ := by
       ext w; rw [add_apply, hL, hL, hL]
       simp only [map_add, Prod.fst_add, Prod.snd_add, inner_add_left]; ring
     map_smul' r u := by
       ext w; rw [RingHom.id_apply, smul_apply, hL, hL]
       simp only [map_smul, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, smul_eq_mul]
       ring } :
    TangentSpace (𝓘(ℝ).prod I) p →ₗ[ℝ]
      TangentSpace (𝓘(ℝ).prod I) p →L[ℝ] ℝ).toContinuousLinearMap

@[simp, grind =]
theorem isoHomogBilin_apply (α β : ℝ → ℝ) (p : ℝ × S)
    (v w : TangentSpace (𝓘(ℝ).prod I) p) :
    isoHomogBilin (I := I) α β p v w =
      α p.1 * (tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p v).1 *
        tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p w).1) +
      β p.1 * inner ℝ (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2 := by rfl

theorem isoHomogBilin_comm (α β : ℝ → ℝ) (p : ℝ × S)
    (v w : TangentSpace (𝓘(ℝ).prod I) p) :
    isoHomogBilin (I := I) α β p v w = isoHomogBilin (I := I) α β p w v := by
  simp only [isoHomogBilin_apply, mul_comm, real_inner_comm]

end BilinDefs

section BilinDeriv

section ProdMDiffAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

private lemma mdiffAt_timeProdComp {p : ℝ × S}
    {σ : Π q : ℝ × S, TangentSpace (𝓘(ℝ).prod I) q} (hσ : MDiffAt (T% σ) p) :
    MDiffAt (fun q ↦ tangentSpaceCastModel 𝓘(ℝ) q.1 (tangentSpaceProdEquiv q (σ q)).1) p := by
  have h1 : MDiffAt (fun q ↦ equivTangentBundleProd 𝓘(ℝ) ℝ I S (T% σ q)) p :=
    ((contMDiff_equivTangentBundleProd (I := 𝓘(ℝ)) (M := ℝ) (I' := I) (M' := S)
      (n := 1)).mdifferentiable one_ne_zero _).comp p hσ
  have hsnd : MDiffAt (fun q : TangentBundle 𝓘(ℝ) ℝ ↦ @id ℝ q.2)
      ((equivTangentBundleProd 𝓘(ℝ) ℝ I S (T% σ p)).1) :=
    (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ) (n := 1)).mdifferentiable
      one_ne_zero |>.mdifferentiableAt
  exact (hsnd.comp p (mdifferentiableAt_fst.comp p h1)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q ↦ by
      dsimp only [Function.comp_def]
      rw [equivTangentBundleProd_apply, tangentSpaceProdEquiv_apply]; rfl)

private lemma mdiffAt_spaceProdComp {p : ℝ × S}
    {σ : Π q : ℝ × S, TangentSpace (𝓘(ℝ).prod I) q} (hσ : MDiffAt (T% σ) p) :
    MDiffAt (fun q ↦ TotalSpace.mk' E q.2 (tangentSpaceProdEquiv q (σ q)).2) p := by
  have h1 : MDiffAt (fun q ↦ equivTangentBundleProd 𝓘(ℝ) ℝ I S (T% σ q)) p :=
    ((contMDiff_equivTangentBundleProd (I := 𝓘(ℝ)) (M := ℝ) (I' := I) (M' := S)
      (n := 1)).mdifferentiable one_ne_zero _).comp p hσ
  exact (mdifferentiableAt_snd.comp p h1).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q ↦ by
      dsimp only [Function.comp_def]
      rw [equivTangentBundleProd_apply, tangentSpaceProdEquiv_apply])

end ProdMDiffAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  [RiemannianBundle (fun y : S ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : S ↦ TangentSpace I y)]

omit [T2Space S] in
private lemma mdifferentiableAt_isoHomogBilin {α β : ℝ → ℝ}
    (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) (p : ℝ × S) :
    ∀ ⦃σ τ : Π q : ℝ × S, TangentSpace (𝓘(ℝ).prod I) q⦄,
      MDiffAt (T% σ) p → MDiffAt (T% τ) p →
      MDiffAt (fun q ↦ isoHomogBilin (I := I) α β q (σ q) (τ q)) p := by
  intro σ τ hσ hτ
  have hα' : MDiffAt (fun q : ℝ × S ↦ α q.1) p :=
    ((hα.contDiffAt.differentiableAt (by simp)).mdifferentiableAt).comp p mdifferentiableAt_fst
  have hβ' : MDiffAt (fun q : ℝ × S ↦ β q.1) p :=
    ((hβ.contDiffAt.differentiableAt (by simp)).mdifferentiableAt).comp p mdifferentiableAt_fst
  have hinn : MDiffAt (fun q ↦ inner ℝ (tangentSpaceProdEquiv q (σ q)).2
      (tangentSpaceProdEquiv q (τ q)).2) p :=
    MDifferentiableAt.inner_bundle (IB := I) (F := E) (E := fun y : S ↦ TangentSpace I y)
      (b := Prod.snd) (mdiffAt_spaceProdComp hσ) (mdiffAt_spaceProdComp hτ)
  have heq : (fun q ↦ isoHomogBilin (I := I) α β q (σ q) (τ q)) =
      (fun q : ℝ × S ↦ α q.1) *
        ((fun q ↦ tangentSpaceCastModel 𝓘(ℝ) q.1 (tangentSpaceProdEquiv q (σ q)).1) *
          (fun q ↦ tangentSpaceCastModel 𝓘(ℝ) q.1 (tangentSpaceProdEquiv q (τ q)).1)) +
      (fun q : ℝ × S ↦ β q.1) *
        (fun q ↦ inner ℝ (tangentSpaceProdEquiv q (σ q)).2
          (tangentSpaceProdEquiv q (τ q)).2) :=
    funext fun q ↦ isoHomogBilin_apply α β q (σ q) (τ q)
  rw [heq]
  exact (hα'.mul ((mdiffAt_timeProdComp hσ).mul (mdiffAt_timeProdComp hτ))).add (hβ'.mul hinn)

omit [T2Space S] in
private lemma isoHomogBilin_cosmologicalConn_apply {α β g h : ℝ → ℝ} (p : ℝ × S)
    {v₁ w₁ u₁ : ℝ} {V₂ : Π y : S, TangentSpace I y} (hV₂ : CMDiff ∞ (T% V₂))
    {U₂ : Π y : S, TangentSpace I y} {w₂ : TangentSpace I p.2} :
    let V := prodVectorField (constTimeField v₁) V₂
    let U := prodVectorField (constTimeField u₁) U₂
    let w := (tangentSpaceProdEquiv p).symm ((tangentSpaceCastModel 𝓘(ℝ) p.1).symm w₁, w₂)
    isoHomogBilin (I := I) α β p (cosmologicalConn (I := I) (S := S) 0 g h V p (U p)) w =
      α p.1 * (g p.1 * inner ℝ (V₂ p.2) (U₂ p.2) * w₁) +
        β p.1 * (inner ℝ (leviCivitaConnection I S V₂ p.2 (U₂ p.2)) w₂ +
          h p.1 * (v₁ * inner ℝ (U₂ p.2) w₂ + u₁ * inner ℝ (V₂ p.2) w₂)) := by
  intro V U w
  have hcov : tangentSpaceProdEquiv p (cosmologicalConn (I := I) 0 g h V p (U p)) =
      ((tangentSpaceCastModel 𝓘(ℝ) p.1).symm (g p.1 * inner ℝ (V₂ p.2) (U₂ p.2)),
       leviCivitaConnection I S V₂ p.2 (U₂ p.2) + h p.1 • (v₁ • U₂ p.2 + u₁ • V₂ p.2)) := by
    dsimp only [V, U]
    rw [tangentSpaceProdEquiv_cosmologicalConn_prodVectorField 0 g h
      ((contMDiff_constTimeField v₁).mdifferentiableAt (by simp))
      (hV₂.mdifferentiableAt (by simp))]
    simp only [constTimeField, ContinuousLinearEquiv.apply_symm_apply, deriv_const, Pi.zero_apply,
      zero_mul, zero_add]
  rw [isoHomogBilin_apply, hcov]
  simp only [w, ContinuousLinearEquiv.apply_symm_apply, inner_add_left, real_inner_smul_left]

/-- Exact covariant derivative `(∇_u B)(v, w)` of `isoHomogBilin α β` under
`cosmologicalConn 0 g h`:
`α' v₁ w₁ u₁ + (β' - 2 h β) u₁ ⟪v₂, w₂⟫ - (h β + g α) (v₁ ⟪w₂, u₂⟫ + w₁ ⟪v₂, u₂⟫)`. -/
theorem derivBilinearTensor_cosmologicalConn_isoHomogBilin {α β g h : ℝ → ℝ}
    (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β)
    (p : ℝ × S) (v w u : TangentSpace (𝓘(ℝ).prod I) p) :
    (cosmologicalConn (I := I) (S := S) 0 g h).derivBilinearTensor
        (isoHomogBilin (I := I) α β) p v w u =
      deriv α p.1 *
        (tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p v).1 *
          tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p w).1 *
          tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p u).1) +
      (deriv β p.1 - 2 * h p.1 * β p.1) *
        (tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p u).1 *
          inner ℝ (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2) -
      (h p.1 * β p.1 + g p.1 * α p.1) *
        (tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p v).1 *
            inner ℝ (tangentSpaceProdEquiv p w).2 (tangentSpaceProdEquiv p u).2 +
          tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p w).1 *
            inner ℝ (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p u).2) := by
  let v₁ := tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p v).1
  let v₂ := (tangentSpaceProdEquiv p v).2
  let w₁ := tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p w).1
  let w₂ := (tangentSpaceProdEquiv p w).2
  let u₁ := tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p u).1
  let u₂ := (tangentSpaceProdEquiv p u).2
  obtain ⟨V₂, hV₂, hV₂p⟩ := exists_contMDiff_section_eq I E ∞ v₂
  obtain ⟨W₂, hW₂, hW₂p⟩ := exists_contMDiff_section_eq I E ∞ w₂
  obtain ⟨U₂, -, hU₂p⟩ := exists_contMDiff_section_eq I E ∞ u₂
  let V := prodVectorField (constTimeField v₁) V₂
  let W := prodVectorField (constTimeField w₁) W₂
  have hV_md : MDiffAt (T% V) p :=
    (contMDiff_prodVectorField (contMDiff_constTimeField v₁) hV₂).mdifferentiableAt (by simp)
  have hW_md : MDiffAt (T% W) p :=
    (contMDiff_prodVectorField (contMDiff_constTimeField w₁) hW₂).mdifferentiableAt (by simp)
  have hVp : V p = v := prodVectorField_constTime_eq hV₂p
  have hWp : W p = w := prodVectorField_constTime_eq hW₂p
  rw [← hVp, ← hWp, (cosmologicalConn (I := I) (S := S) 0 g h).derivBilinearTensor_apply
    (mdifferentiableAt_isoHomogBilin hα hβ p) hV_md hW_md u]
  have hfun_eq : (fun q ↦ isoHomogBilin (I := I) α β q (V q) (W q)) =
      (fun q ↦ α q.1 * (v₁ * w₁)) + (fun q ↦ β q.1 * inner ℝ (V₂ q.2) (W₂ q.2)) := by
    funext q; simp only [Pi.add_apply, isoHomogBilin_apply, V, W,
      tangentSpaceProdEquiv_prodVectorField, constTimeField, ContinuousLinearEquiv.apply_symm_apply]
  have hda : MDiffAt (fun q : ℝ × S ↦ α q.1 * (v₁ * w₁)) p :=
    (((hα.contDiffAt.differentiableAt (by simp)).mul_const _).mdifferentiableAt).comp p
      mdifferentiableAt_fst
  have hinn : MDiffAt (fun y : S ↦ inner ℝ (V₂ y) (W₂ y)) p.2 :=
    MDifferentiableAt.inner_bundle (IB := I) (F := E) (E := fun y : S ↦ TangentSpace I y)
      (b := id) (hV₂.mdifferentiableAt (by simp)) (hW₂.mdifferentiableAt (by simp))
  have hβ_md : MDiffAt β p.1 := (hβ.contDiffAt.differentiableAt (by simp)).mdifferentiableAt
  have hdb : MDiffAt (fun q : ℝ × S ↦ β q.1 * inner ℝ (V₂ q.2) (W₂ q.2)) p :=
    (hβ_md.comp p mdifferentiableAt_fst).mul (hinn.comp p mdifferentiableAt_snd)
  have hderiv2 : mvfderiv (𝓘(ℝ).prod I) (fun q ↦ β q.1 * inner ℝ (V₂ q.2) (W₂ q.2)) p u =
      deriv β p.1 * u₁ * inner ℝ v₂ w₂ +
        β p.1 * (inner ℝ (leviCivitaConnection I S V₂ p.2 u₂) w₂ +
          inner ℝ v₂ (leviCivitaConnection I S W₂ p.2 u₂)) := by
    let F : TangentSpace 𝓘(ℝ) p.1 × TangentSpace I p.2 → ℝ := fun x ↦
      mvfderiv 𝓘(ℝ) β p.1 x.1 * inner ℝ (V₂ p.2) (W₂ p.2) +
        β p.1 * mvfderiv I (fun y : S ↦ inner ℝ (V₂ y) (W₂ y)) p.2 x.2
    have hhmul : mvfderiv (𝓘(ℝ).prod I) (fun q ↦ β q.1 * inner ℝ (V₂ q.2) (W₂ q.2)) p u =
        F (tangentSpaceProdEquiv p u) :=
      (TauCeti.mvfderiv_comp_fst_mul_comp_snd_apply hβ_md hinn u).trans
        (congrArg F (tangentSpaceProdEquiv_apply p u).symm)
    have hβderiv : mvfderiv 𝓘(ℝ) β p.1 (tangentSpaceProdEquiv p u).1 = deriv β p.1 * u₁ := by
      have hd : HasDerivAt β (deriv β p.1) p.1 :=
        (hβ.contDiffAt.differentiableAt (by simp)).hasDerivAt
      rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, hd.hasFDerivAt.fderiv,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      change u₁ * deriv β p.1 = _; ring
    have hinner : mvfderiv I (fun y : S ↦ inner ℝ (V₂ y) (W₂ y)) p.2 (tangentSpaceProdEquiv p u).2 =
        inner ℝ (leviCivitaConnection I S V₂ p.2 u₂) w₂ +
          inner ℝ v₂ (leviCivitaConnection I S W₂ p.2 u₂) := by
      have hmc := (CovariantDerivative.isMetricCompatible_leviCivitaConnection I
        (M := S)).mvfderiv_inner_eq U₂ (hV₂.mdifferentiableAt (by simp))
        (hW₂.mdifferentiableAt (by simp)) (x := p.2)
      dsimp only at hmc; rwa [hV₂p, hW₂p, hU₂p] at hmc
    dsimp only [F] at hhmul; rw [hhmul, hβderiv, hinner, hV₂p, hW₂p]
  have hderiv : mvfderiv (𝓘(ℝ).prod I) (fun q ↦ isoHomogBilin (I := I) α β q (V q) (W q)) p u =
      deriv α p.1 * (v₁ * w₁ * u₁) + deriv β p.1 * u₁ * inner ℝ v₂ w₂ +
        β p.1 * (inner ℝ (leviCivitaConnection I S V₂ p.2 u₂) w₂ +
          inner ℝ v₂ (leviCivitaConnection I S W₂ p.2 u₂)) := by
    rw [hfun_eq, mvfderiv_add hda hdb, add_apply,
      mvfderiv_fst_mul_const (S := S) hα (v₁ * w₁) p u, hderiv2]
    change deriv α p.1 * (v₁ * w₁) * u₁ + _ = _; ring
  have htermV := isoHomogBilin_cosmologicalConn_apply (α := α) (β := β) (g := g) (h := h) p
    (v₁ := v₁) (w₁ := w₁) (u₁ := u₁) hV₂ (U₂ := U₂) (w₂ := w₂)
  have htermW := isoHomogBilin_cosmologicalConn_apply (α := α) (β := β) (g := g) (h := h) p
    (v₁ := w₁) (w₁ := v₁) (u₁ := u₁) hW₂ (U₂ := U₂) (w₂ := v₂)
  dsimp only at htermV htermW
  have hw_sym : (tangentSpaceProdEquiv p).symm ((tangentSpaceCastModel 𝓘(ℝ) p.1).symm w₁, w₂) =
      W p := by rw [hWp]; exact (tangentSpaceProdEquiv p).symm_apply_apply _
  have hv_sym : (tangentSpaceProdEquiv p).symm ((tangentSpaceCastModel 𝓘(ℝ) p.1).symm v₁, v₂) =
      V p := by rw [hVp]; exact (tangentSpaceProdEquiv p).symm_apply_apply _
  rw [prodVectorField_constTime_eq hU₂p, hw_sym, hV₂p, hU₂p] at htermV
  rw [prodVectorField_constTime_eq hU₂p, hv_sym, hW₂p, hU₂p] at htermW
  rw [isoHomogBilin_comm α β p (V p) _, hderiv, htermV, htermW, hVp, hWp]
  dsimp only [v₁, v₂, w₁, w₂, u₁, u₂]
  rw [real_inner_comm (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2,
    real_inner_comm (tangentSpaceProdEquiv p w).2 (tangentSpaceProdEquiv p v).2,
    real_inner_comm (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p w).2,
    real_inner_comm (leviCivitaConnection I S W₂ p.2 (tangentSpaceProdEquiv p u).2)
      (tangentSpaceProdEquiv p v).2]; ring

omit [IsManifold I ∞ S] [T2Space S]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : S ↦ TangentSpace I y)] in
private lemma exists_unit_spatial_tangent [Nonempty S] (hdim : 1 ≤ Module.finrank ℝ E) :
    ∃ (y : S) (e₂ : TangentSpace I y), inner ℝ e₂ e₂ ≠ 0 := by
  obtain ⟨y⟩ := ‹Nonempty S›
  have hpos : 0 < Module.finrank ℝ (TangentSpace I y) :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one (by rw [TauCeti.finrank_tangentSpace]; exact hdim)
  have _ : Nontrivial (TangentSpace I y) :=
    (Module.finrank_pos_iff (R := ℝ) (M := TangentSpace I y)).mp hpos
  obtain ⟨e₂, he₂⟩ := exists_ne (0 : TangentSpace I y)
  exact ⟨y, e₂, inner_self_ne_zero.mpr he₂⟩

/-- **Parallel tensor equations (`eq:parallel-000`–`eq:parallel-i0j`)**:
`isoHomogBilin α β` is parallel for `cosmologicalConn 0 g h` iff
`α' = 0`, `β' - 2 h β = 0`, and `h β + g α = 0`. -/
theorem isParallelBilin_cosmologicalConn_isoHomogBilin_iff [Nonempty S]
    (hdim : 1 ≤ Module.finrank ℝ E) {α β g h : ℝ → ℝ}
    (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) :
    IsParallelBilin (cosmologicalConn (I := I) (S := S) 0 g h)
        (isoHomogBilin (I := I) α β) ↔
      ∀ t, deriv α t = 0 ∧ deriv β t - 2 * h t * β t = 0 ∧ h t * β t + g t * α t = 0 := by
  rw [isParallelBilin_iff]
  constructor
  · intro hpar t
    obtain ⟨y, e₂, he₂⟩ := exists_unit_spatial_tangent (I := I) (S := S) hdim
    let e₀ : TangentSpace (𝓘(ℝ).prod I) (t, y) :=
      (tangentSpaceProdEquiv (t, y)).symm ((tangentSpaceCastModel 𝓘(ℝ) t).symm 1, 0)
    let s₀ : TangentSpace (𝓘(ℝ).prod I) (t, y) := (tangentSpaceProdEquiv (t, y)).symm (0, e₂)
    have h000 := hpar (t, y) e₀ e₀ e₀
    have h0ij := hpar (t, y) e₀ s₀ s₀
    have hi0j := hpar (t, y) s₀ s₀ e₀
    rw [derivBilinearTensor_cosmologicalConn_isoHomogBilin hα hβ] at h000 h0ij hi0j
    simp only [e₀, s₀, ContinuousLinearEquiv.apply_symm_apply, map_zero, inner_zero_right,
      inner_zero_left, mul_zero, add_zero, zero_add, sub_zero, one_mul, mul_one] at h000 h0ij hi0j
    exact ⟨h000, eq_zero_of_ne_zero_of_mul_right_eq_zero he₂ h0ij,
      eq_zero_of_ne_zero_of_mul_right_eq_zero he₂ (by linarith :
        (h t * β t + g t * α t) * inner ℝ e₂ e₂ = 0)⟩
  · intro heq p u v w
    rw [derivBilinearTensor_cosmologicalConn_isoHomogBilin hα hβ]
    obtain ⟨h1, h2, h3⟩ := heq p.1; rw [h1, h2, h3]; ring

/-- **Codazzi reduction for isotropic homogeneous bilinear forms**:
`isoHomogBilin α β` is Codazzi for `cosmologicalConn 0 g h` iff `β' - h β + g α = 0`. -/
theorem isCodazziBilin_cosmologicalConn_isoHomogBilin_iff [Nonempty S]
    (hdim : 1 ≤ Module.finrank ℝ E) {α β g h : ℝ → ℝ}
    (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) :
    IsCodazziBilin (cosmologicalConn (I := I) (S := S) 0 g h)
        (isoHomogBilin (I := I) α β) ↔
      ∀ t, deriv β t - h t * β t + g t * α t = 0 := by
  rw [isCodazziBilin_iff]
  constructor
  · intro hcod t
    obtain ⟨y, e₂, he₂⟩ := exists_unit_spatial_tangent (I := I) (S := S) hdim
    let e₀ : TangentSpace (𝓘(ℝ).prod I) (t, y) :=
      (tangentSpaceProdEquiv (t, y)).symm ((tangentSpaceCastModel 𝓘(ℝ) t).symm 1, 0)
    let s₀ : TangentSpace (𝓘(ℝ).prod I) (t, y) := (tangentSpaceProdEquiv (t, y)).symm (0, e₂)
    have hcomp := hcod (t, y) e₀ s₀ s₀
    rw [derivBilinearTensor_cosmologicalConn_isoHomogBilin hα hβ,
      derivBilinearTensor_cosmologicalConn_isoHomogBilin hα hβ] at hcomp
    simp only [e₀, s₀, ContinuousLinearEquiv.apply_symm_apply, map_zero, inner_zero_right,
      inner_zero_left, mul_zero, add_zero, zero_add, sub_zero, one_mul, mul_one] at hcomp
    exact eq_zero_of_ne_zero_of_mul_right_eq_zero he₂ (by linarith :
      (deriv β t - h t * β t + g t * α t) * inner ℝ e₂ e₂ = 0)
  · intro heq p u v w
    rw [derivBilinearTensor_cosmologicalConn_isoHomogBilin hα hβ,
      derivBilinearTensor_cosmologicalConn_isoHomogBilin hα hβ,
      real_inner_comm (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p w).2]
    linear_combination
      (tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p u).1 *
        inner ℝ (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2 -
      tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p w).1 *
        inner ℝ (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p u).2) * (heq p.1)

/-- **Harmonic curvature / Codazzi Ricci field equation (`eq:harmonic-curvature`)**:
for `f = 0` on `ℝ × S` with `dim S = 3` and `Ric^S = 2 κ g_S`, the Ricci tensor of
`cosmologicalConn 0 g h` is Codazzi iff `4 g h² + 2 κ h + 2 g h' - g'' = 0`. -/
theorem isCodazziBilin_cosmologicalConn_ricci_iff [Nonempty S]
    {g h : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    {κ : ℝ} (hdim : Module.finrank ℝ E = 3)
    (hRic : ∀ (y : S) (u v : TangentSpace I y),
      (leviCivitaConnection I S).ricciTensor y u v = 2 * κ * inner ℝ u v) :
    let _ := contMDiffCovariantDerivative_cosmologicalConn (I := I) (S := S)
      (f := 0) contDiff_const hg hh
    IsCodazziBilin (cosmologicalConn (I := I) (S := S) 0 g h)
        (fun p ↦ ((cosmologicalConn (I := I) (S := S) 0 g h).ricciTensor
          p).toContinuousBilinearMap) ↔
      ∀ t, 4 * g t * h t ^ 2 + 2 * κ * h t + 2 * g t * deriv h t - deriv (deriv g) t = 0 := by
  intro _
  let α : ℝ → ℝ := fun t ↦ -3 * (deriv h t + h t ^ 2)
  let β : ℝ → ℝ := fun t ↦ deriv g t + g t * h t + 2 * κ
  have hg' : ContDiff ℝ ∞ (deriv g) := hg.deriv'
  have hh' : ContDiff ℝ ∞ (deriv h) := hh.deriv'
  have hα : ContDiff ℝ ∞ α := contDiff_const.mul (hh'.add (hh.pow 2))
  have hβ : ContDiff ℝ ∞ β := (hg'.add (hg.mul hh)).add contDiff_const
  have hRicEq : (fun p : ℝ × S ↦
      ((cosmologicalConn (I := I) (S := S) 0 g h).ricciTensor p).toContinuousBilinearMap) =
      isoHomogBilin (I := I) α β := by
    funext p; ext u v; exact ricciTensor_cosmologicalConn_apply hg hh hdim hRic p u v
  rw [hRicEq, isCodazziBilin_cosmologicalConn_isoHomogBilin_iff (I := I) (S := S)
    (by rw [hdim]; norm_num : 1 ≤ Module.finrank ℝ E) hα hβ]
  refine forall_congr' fun t ↦ ?_
  have hd1 : HasDerivAt (deriv g) (deriv (deriv g) t) t :=
    (hg'.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have hdg : HasDerivAt g (deriv g t) t := (hg.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have hdh : HasDerivAt h (deriv h t) t := (hh.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have hderivβ : deriv β t = deriv (deriv g) t + (deriv g t * h t + g t * deriv h t) := by
    rw [show β = fun x ↦ (deriv g + g * h) x + 2 * κ from rfl]
    simpa only [add_zero] using ((hd1.add (hdg.mul hdh)).add_const (2 * κ)).deriv
  dsimp only [α, β] at hderivβ ⊢; rw [hderivβ]; constructor <;> intro ht <;> linarith

end BilinDeriv

end IsoHomogBilin

/-! ### 4. FRW Metric Characterization and Appendix A (`aff_inflation.tex:778-815`) -/

section FRWCharacterization

section MetricDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [RiemannianBundle (fun y : S ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : S ↦ TangentSpace I y)]

private lemma contMDiff_isoHomogBilin (α β : ℝ → ℝ)
    (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) :
    ContMDiff (𝓘(ℝ).prod I) ((𝓘(ℝ).prod I).prod 𝓘(ℝ, (ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ)) ∞
      (fun p : ℝ × S ↦ TotalSpace.mk' ((ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ) p
        (isoHomogBilin (I := I) α β p)) := by
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ) ∞ ℝ (fun t : ℝ ↦ TangentSpace 𝓘(ℝ) t) :=
    IsContMDiffRiemannianBundle.of_le le_top
  let g₁ := ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ) ℝ
  let g₂ := ContMDiffNondegenerateMetric.ofRiemannianBundle I S
  let s₁ : Cₛ^∞⟮𝓘(ℝ).prod I; (ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ,
      fun p : ℝ × S ↦ TangentSpace (𝓘(ℝ).prod I) p →L[ℝ]
        TangentSpace (𝓘(ℝ).prod I) p →L[ℝ] ℝ⟯ :=
    ⟨fun p ↦ (ContinuousLinearMap.precomp ℝ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) Prod.fst p)).comp
        ((g₁ p.1).comp (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) Prod.fst p)),
      fun p₀ ↦ Bundle.contMDiffAt_bilinearForm_pullback (g₁.contMDiff p₀.1) (contMDiff_fst p₀)⟩
  let s₂ : Cₛ^∞⟮𝓘(ℝ).prod I; (ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ,
      fun p : ℝ × S ↦ TangentSpace (𝓘(ℝ).prod I) p →L[ℝ]
        TangentSpace (𝓘(ℝ).prod I) p →L[ℝ] ℝ⟯ :=
    ⟨fun p ↦ (ContinuousLinearMap.precomp ℝ (mfderiv (𝓘(ℝ).prod I) I Prod.snd p)).comp
        ((g₂ p.2).comp (mfderiv (𝓘(ℝ).prod I) I Prod.snd p)),
      fun p₀ ↦ Bundle.contMDiffAt_bilinearForm_pullback (g₂.contMDiff p₀.2) (contMDiff_snd p₀)⟩
  let fα : C^∞⟮𝓘(ℝ).prod I, ℝ × S; ℝ⟯ := ⟨fun p ↦ α p.1, hα.contMDiff.comp contMDiff_fst⟩
  let fβ : C^∞⟮𝓘(ℝ).prod I, ℝ × S; ℝ⟯ := ⟨fun p ↦ β p.1, hβ.contMDiff.comp contMDiff_fst⟩
  let s := fα • s₁ + fβ • s₂
  have heq : (fun p : ℝ × S ↦ s p) = isoHomogBilin (I := I) α β := by
    funext p; ext u v
    have hfst (w : TangentSpace (𝓘(ℝ).prod I) p) :
        mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) Prod.fst p w = (tangentSpaceProdEquiv p w).1 := by
      rw [mfderiv_fst, tangentSpaceProdEquiv_apply]; rfl
    have hsnd (w : TangentSpace (𝓘(ℝ).prod I) p) :
        mfderiv (𝓘(ℝ).prod I) I Prod.snd p w = (tangentSpaceProdEquiv p w).2 := by
      rw [mfderiv_snd, tangentSpaceProdEquiv_apply]; rfl
    simp only [s, ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.smul_apply,
      add_apply, smul_apply, smul_eq_mul]
    change α p.1 * (g₁ p.1 (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) Prod.fst p u)
        (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) Prod.fst p v)) +
      β p.1 * (g₂ p.2 (mfderiv (𝓘(ℝ).prod I) I Prod.snd p u)
        (mfderiv (𝓘(ℝ).prod I) I Prod.snd p v)) = _
    rw [hfst, hfst, hsnd, hsnd, ContMDiffNondegenerateMetric.ofRiemannianBundle_apply,
      ContMDiffNondegenerateMetric.ofRiemannianBundle_apply, isoHomogBilin_apply]
    rw [show inner ℝ (tangentSpaceProdEquiv p u).1 (tangentSpaceProdEquiv p v).1 =
        tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p u).1 *
          tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p v).1 from by
      change tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p v).1 *
        tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p u).1 = _; ring]
  exact s.contMDiff.congr fun p ↦ congrArg (TotalSpace.mk' ((ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ) p)
    (congrFun heq p).symm

/-- Smooth nondegenerate isotropic and homogeneous metric on $\mathbb{R} \times \Sigma$ defined by
nowhere-vanishing smooth functions `α` and `β`. -/
def isoHomogMetric (α β : ℝ → ℝ) (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β)
    (hα_ne : ∀ t, α t ≠ 0) (hβ_ne : ∀ t, β t ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod I) (M := ℝ × S) where
  toContMDiffSection := ⟨isoHomogBilin (I := I) α β, contMDiff_isoHomogBilin α β hα hβ⟩
  symm p := ⟨fun u v ↦ isoHomogBilin_comm α β p u v⟩
  nondegenerate p := by
    have hleft : ∀ u : TangentSpace (𝓘(ℝ).prod I) p,
        (∀ v, (isoHomogBilin (I := I) α β p).toBilinForm u v = 0) → u = 0 := by
      intro u hu; apply (tangentSpaceProdEquiv p).injective; rw [map_zero]
      have hu1 := hu ((tangentSpaceProdEquiv p).symm ((tangentSpaceProdEquiv p u).1, 0))
      have hu2 := hu ((tangentSpaceProdEquiv p).symm (0, (tangentSpaceProdEquiv p u).2))
      simp only [ContinuousLinearMap.toBilinForm_apply, isoHomogBilin_apply,
        ContinuousLinearEquiv.apply_symm_apply, inner_zero_right, mul_zero, add_zero,
        map_zero, zero_add] at hu1 hu2
      have h1 : (tangentSpaceProdEquiv p u).1 = 0 := (tangentSpaceCastModel 𝓘(ℝ) p.1).injective
        (by rw [map_zero]
            exact mul_self_eq_zero.mp (eq_zero_of_ne_zero_of_mul_left_eq_zero (hα_ne p.1) hu1))
      exact Prod.ext h1 (inner_self_eq_zero.mp
        (eq_zero_of_ne_zero_of_mul_left_eq_zero (hβ_ne p.1) hu2))
    exact ⟨hleft, fun u hu ↦ hleft u fun v ↦ by
      rw [ContinuousLinearMap.toBilinForm_apply, isoHomogBilin_comm]; exact hu v⟩

theorem isoHomogMetric_def (α β : ℝ → ℝ) (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β)
    (hα_ne : ∀ t, α t ≠ 0) (hβ_ne : ∀ t, β t ≠ 0) :
    (isoHomogMetric (I := I) (S := S) α β hα hβ hα_ne hβ_ne :
      ∀ p : ℝ × S, TangentSpace (𝓘(ℝ).prod I) p →L[ℝ]
        TangentSpace (𝓘(ℝ).prod I) p →L[ℝ] ℝ) = isoHomogBilin (I := I) α β := by rfl

@[simp, grind =]
theorem isoHomogMetric_apply (α β : ℝ → ℝ) (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β)
    (hα_ne : ∀ t, α t ≠ 0) (hβ_ne : ∀ t, β t ≠ 0) (p : ℝ × S)
    (u v : TangentSpace (𝓘(ℝ).prod I) p) :
    isoHomogMetric (I := I) (S := S) α β hα hβ hα_ne hβ_ne p u v =
      α p.1 * (tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p u).1 *
        tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p v).1) +
      β p.1 * inner ℝ (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 := by rfl

/-- Smooth Lorentzian FRW metric $g_{\mathrm{FRW}} = -\mathrm{d}t^2 + a(t)^2 g_\Sigma$ on
$\mathbb{R} \times \Sigma$ for a smooth nowhere-vanishing scale factor `a`. -/
def frwMetric (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (ha_ne : ∀ t, a t ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod I) (M := ℝ × S) :=
  isoHomogMetric (fun _ ↦ -1) (fun t ↦ a t ^ 2) contDiff_const (ha.pow 2)
    (fun _ ↦ by norm_num) (fun t ↦ pow_ne_zero 2 (ha_ne t))

theorem frwMetric_def (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (ha_ne : ∀ t, a t ≠ 0) :
    frwMetric (I := I) (S := S) a ha ha_ne =
      isoHomogMetric (fun _ ↦ -1) (fun t ↦ a t ^ 2) contDiff_const (ha.pow 2)
        (fun _ ↦ by norm_num) (fun t ↦ pow_ne_zero 2 (ha_ne t)) := by rfl

@[simp, grind =]
theorem frwMetric_apply (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (ha_ne : ∀ t, a t ≠ 0) (p : ℝ × S)
    (u v : TangentSpace (𝓘(ℝ).prod I) p) :
    frwMetric (I := I) (S := S) a ha ha_ne p u v =
      -(tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p u).1 *
          tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p v).1) +
        a p.1 ^ 2 * inner ℝ (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 := by
  simp only [frwMetric_def, isoHomogMetric_apply, neg_one_mul]

private lemma isParallelBilin_metric_iff_isLeviCivita {g h : ℝ → ℝ}
    (m : ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod I) (M := ℝ × S))
    {B : ∀ p : ℝ × S, TangentSpace (𝓘(ℝ).prod I) p →L[ℝ]
      TangentSpace (𝓘(ℝ).prod I) p →L[ℝ] ℝ} (hB : B = fun p ↦ m p) :
    IsParallelBilin (cosmologicalConn (I := I) (S := S) 0 g h) B ↔
      m.IsLeviCivitaConnection (cosmologicalConn (I := I) (S := S) 0 g h) := by
  subst hB
  rw [isParallelBilin_iff_derivBilinearTensor_eq_zero,
    ← ContMDiffNondegenerateMetric.isMetricCompatible_iff_derivBilinearTensor_eq_zero]
  exact ⟨fun hMC ↦ ⟨hMC, torsion_cosmologicalConn_eq_zero 0 g h⟩, fun hLC ↦ hLC.isMetricCompatible⟩

/-- **Appendix A nondegenerate characterization (`aff_inflation.tex:778-815`)**:
for `b₀ ≠ 0` and nowhere-vanishing `β`, `isoHomogBilin (fun _ ↦ -b₀) β` is parallel for
`cosmologicalConn 0 g h` iff `cosmologicalConn 0 g h` is the Levi-Civita connection of the
metric `isoHomogMetric (fun _ ↦ -b₀) β`. -/
theorem isParallelBilin_const_iff_isLeviCivitaConnection {b₀ : ℝ} (hb₀ : b₀ ≠ 0)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (hβ_ne : ∀ t, β t ≠ 0) {g h : ℝ → ℝ} :
    IsParallelBilin (cosmologicalConn (I := I) (S := S) 0 g h)
        (isoHomogBilin (I := I) (fun _ ↦ -b₀) β) ↔
      (isoHomogMetric (I := I) (S := S) (fun _ ↦ -b₀) β contDiff_const hβ
        (fun _ ↦ neg_ne_zero.mpr hb₀) hβ_ne).IsLeviCivitaConnection
          (cosmologicalConn (I := I) (S := S) 0 g h) :=
  isParallelBilin_metric_iff_isLeviCivita _ rfl

end MetricDefs

section MetricEq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  [RiemannianBundle (fun y : S ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : S ↦ TangentSpace I y)]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S]
  [RiemannianBundle (fun y : S ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : S ↦ TangentSpace I y)] in
private lemma frw_ode_iff {b₀ x dx g h : ℝ} (hb₀ : b₀ ≠ 0) (hx : x ≠ 0) :
    (0 : ℝ) = 0 ∧ b₀ * (2 * x * dx) - 2 * h * (b₀ * x ^ 2) = 0 ∧
      h * (b₀ * x ^ 2) + g * -b₀ = 0 ↔ g = x * dx ∧ h = dx / x := by
  constructor
  · rintro ⟨_, h2, h3⟩
    have hsub := eq_zero_of_ne_zero_of_mul_left_eq_zero
      (mul_ne_zero two_ne_zero (mul_ne_zero hb₀ hx))
      (by linarith : 2 * (b₀ * x) * (dx - h * x) = 0)
    have hh : h = dx / x := by rw [eq_div_iff hx]; linarith
    have hsub2 := eq_zero_of_ne_zero_of_mul_left_eq_zero hb₀
      (by linarith : b₀ * (h * x ^ 2 - g) = 0)
    exact ⟨by rw [show g = h * x ^ 2 by linarith, hh]; field_simp [hx], hh⟩
  · rintro ⟨hg, hh⟩
    refine ⟨rfl, ?_, ?_⟩ <;> [rw [hh]; rw [hg, hh]] <;> field_simp [hx] <;> ring

/-- **FRW Levi-Civita equivalence (`aff_inflation.tex:287 fn.`)**:
`cosmologicalConn 0 g h` is the Levi-Civita connection of `frwMetric a` if and only if
`g = a a'` and `h = a' / a`. -/
theorem frwMetric_isLeviCivitaConnection [Nonempty S] (hdim : 1 ≤ Module.finrank ℝ E)
    {a g h : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_ne : ∀ t, a t ≠ 0) :
    (frwMetric (I := I) (S := S) a ha ha_ne).IsLeviCivitaConnection
        (cosmologicalConn (I := I) (S := S) 0 g h) ↔
      ∀ t, g t = a t * deriv a t ∧ h t = deriv a t / a t := by
  rw [(isParallelBilin_metric_iff_isLeviCivita (frwMetric (I := I) (S := S) a ha ha_ne)
      (B := isoHomogBilin (I := I) (fun _ ↦ -1) (fun t ↦ a t ^ 2)) rfl).symm,
    isParallelBilin_cosmologicalConn_isoHomogBilin_iff hdim contDiff_const (ha.pow 2)]
  refine forall_congr' fun t ↦ ?_
  have hd : HasDerivAt (fun s ↦ a s ^ 2) (2 * a t ^ (2 - 1) * deriv a t) t :=
    (ha.contDiffAt.differentiableAt (by simp)).hasDerivAt.pow 2
  have hda : deriv (fun s ↦ a s ^ 2) t = 2 * a t * deriv a t := by simpa using hd.deriv
  rw [deriv_const, hda]
  simpa only [one_mul] using frw_ode_iff one_ne_zero (ha_ne t)

/-- **Appendix A positive branch (`aff_inflation.tex:790-804`)**:
when `b₀ > 0` and `β t > 0` for all `t`, defining `a t = √(β t / b₀)` identifies parallelism of
`isoHomogBilin (fun _ ↦ -b₀) β` with Levi-Civita compatibility of `frwMetric a`. -/
theorem isParallelBilin_const_pos_iff_frwMetric [Nonempty S]
    (hdim : 1 ≤ Module.finrank ℝ E) {b₀ : ℝ} (hb₀ : 0 < b₀)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (hβ_pos : ∀ t, 0 < β t) {g h : ℝ → ℝ} :
    let a : ℝ → ℝ := fun t ↦ Real.sqrt (β t / b₀)
    have ha : ContDiff ℝ ∞ a := (hβ.div_const b₀).sqrt fun t ↦ (div_pos (hβ_pos t) hb₀).ne'
    have ha_ne : ∀ t, a t ≠ 0 := fun t ↦ (Real.sqrt_pos.mpr (div_pos (hβ_pos t) hb₀)).ne'
    IsParallelBilin (cosmologicalConn (I := I) (S := S) 0 g h)
        (isoHomogBilin (I := I) (fun _ ↦ -b₀) β) ↔
      (frwMetric (I := I) (S := S) a ha ha_ne).IsLeviCivitaConnection
        (cosmologicalConn (I := I) (S := S) 0 g h) := by
  intro a ha ha_ne
  rw [isParallelBilin_cosmologicalConn_isoHomogBilin_iff hdim contDiff_const hβ,
    frwMetric_isLeviCivitaConnection hdim ha ha_ne]
  have hβ_eq (t) : β t = b₀ * a t ^ 2 := by
    dsimp only [a]; rw [Real.sq_sqrt (div_nonneg (hβ_pos t).le hb₀.le)]; field_simp [hb₀.ne']
  refine forall_congr' fun t ↦ ?_
  have hda : deriv β t = b₀ * (2 * a t * deriv a t) := by
    have hd : HasDerivAt (fun s ↦ b₀ * a s ^ 2) (b₀ * (2 * a t ^ (2 - 1) * deriv a t)) t :=
      ((ha.contDiffAt.differentiableAt (by simp)).hasDerivAt.pow 2).const_mul b₀
    rw [show β = fun s ↦ b₀ * a s ^ 2 from funext hβ_eq]; simpa using hd.deriv
  rw [deriv_const, hda, hβ_eq t]
  exact frw_ode_iff hb₀.ne' (ha_ne t)

/-- **Appendix A degenerate counterexample (`aff_inflation.tex:805-815`)**:
for `b₀ = 0`, `β = 1`, `g = 1`, `h = 0`, the degenerate tensor `isoHomogBilin 0 1` is parallel
with respect to `cosmologicalConn 0 1 0`. -/
theorem isParallelBilin_cosmologicalConn_degenerate_witness [Nonempty S]
    (hdim : 1 ≤ Module.finrank ℝ E) :
    IsParallelBilin (cosmologicalConn (I := I) (S := S) 0 (fun _ ↦ 1) (fun _ ↦ 0))
      (isoHomogBilin (I := I) (fun _ ↦ 0) (fun _ ↦ 1)) := by
  rw [isParallelBilin_cosmologicalConn_isoHomogBilin_iff hdim contDiff_const contDiff_const]
  intro t; simp

/-- **Appendix A degenerate non-metricity witness (`aff_inflation.tex:805-815`)**:
no smooth FRW metric `frwMetric a` has `cosmologicalConn 0 1 0` as its Levi-Civita connection. -/
theorem not_exists_frwMetric_isLeviCivitaConnection_degenerate_witness [Nonempty S]
    (hdim : 1 ≤ Module.finrank ℝ E) :
    ¬ ∃ (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (ha_ne : ∀ t, a t ≠ 0),
      (frwMetric (I := I) (S := S) a ha ha_ne).IsLeviCivitaConnection
        (cosmologicalConn (I := I) (S := S) 0 (fun _ ↦ 1) (fun _ ↦ 0)) := by
  rintro ⟨a, ha, ha_ne, hLC⟩
  have hsol := (frwMetric_isLeviCivitaConnection hdim ha ha_ne).mp hLC 0
  have hda : deriv a 0 = 0 := (div_eq_zero_iff.mp hsol.2.symm).resolve_right (ha_ne 0)
  have h1 : (1 : ℝ) = 0 := by simpa [hda] using hsol.1
  norm_num at h1

end MetricEq

end FRWCharacterization

/-! ### 5. Concrete Constant-Curvature 3-Manifold Space-Form Witnesses (`κ ∈ {0, 1, -1}`) -/

section SpaceFormWitnesses

/-- Flat 3D Euclidean space `EuclideanSpace ℝ (Fin 3)` has dimension `3`. -/
theorem euclidean3_finrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 :=
  finrank_euclideanSpace_fin

/-- Flat 3D Euclidean space `EuclideanSpace ℝ (Fin 3)` is nonempty. -/
theorem euclidean3_nonempty : Nonempty (EuclideanSpace ℝ (Fin 3)) := inferInstance

/-- Flat 3D Euclidean space has Ricci tensor `2 * 0 * inner` (`κ = 0`). -/
theorem euclidean3_ricciTensor :
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (EuclideanSpace ℝ (Fin 3)) (fun y : EuclideanSpace ℝ (Fin 3) ↦
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y) :=
      IsContMDiffRiemannianBundle.of_le le_top
    ∀ (y : EuclideanSpace ℝ (Fin 3)) (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y),
      (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))).ricciTensor y u v = 2 * (0 : ℝ) * inner ℝ u v := by
  intro _ y u v; rw [TauCeti.Manifold.ricciTensor_leviCivitaConnection_model_space]; simp

/-- Global Ricci tensor specialization on `ℝ × EuclideanSpace ℝ (Fin 3)` (`κ = 0`). -/
theorem cosmologicalConn_ricciTensor_euclidean3 {g h : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (p : ℝ × EuclideanSpace ℝ (Fin 3))
    (u v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) p) :
    let _ := contMDiffCovariantDerivative_cosmologicalConn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (S := EuclideanSpace ℝ (Fin 3)) (f := 0) contDiff_const hg hh
    (cosmologicalConn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (S := EuclideanSpace ℝ (Fin 3)) 0 g h).ricciTensor p u v =
      -3 * (deriv h p.1 + h p.1 ^ 2) *
        (tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p u).1 *
          tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p v).1) +
      (deriv g p.1 + g p.1 * h p.1) *
        inner ℝ (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 := by
  intro _
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (EuclideanSpace ℝ (Fin 3)) (fun y : EuclideanSpace ℝ (Fin 3) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y) :=
    IsContMDiffRiemannianBundle.of_le le_top
  rw [ricciTensor_cosmologicalConn_apply hg hh (κ := 0) euclidean3_finrank
    euclidean3_ricciTensor p u v]; ring

/-- The round 3-sphere model space `EuclideanSpace ℝ (Fin 3)` has dimension `3`. -/
theorem sphere3_finrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 :=
  finrank_euclideanSpace_fin

/-- The unit 3-sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1` is nonempty. -/
theorem sphere3_nonempty : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  refine ⟨⟨EuclideanSpace.single 0 (1 : ℝ), ?_⟩⟩
  rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single]; norm_num

/-- The unit 3-sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1` has Ricci tensor
`2 * 1 * inner` (`κ = 1`). -/
theorem sphere3_ricciTensor :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let _ : IsManifold (𝓡 3) ∞ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      IsManifold.of_le (m := ∞) le_top
    let _ : IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ TangentSpace (𝓡 3) y) :=
      IsContMDiffRiemannianBundle.of_le le_top
    ∀ (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (u v : TangentSpace (𝓡 3) y),
      (leviCivitaConnection (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).ricciTensor
        y u v = 2 * (1 : ℝ) * inner ℝ u v := by
  intro _ _ _ y u v
  rw [TauCeti.ricciTensor_sphere (E := EuclideanSpace ℝ (Fin 4)) (n := 3) y u v]; norm_num

/-- Global Ricci tensor specialization on `ℝ × S³` (`κ = 1`). -/
theorem cosmologicalConn_ricciTensor_sphere3 {g h : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let _ : IsManifold (𝓡 3) ∞ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      IsManifold.of_le (m := ∞) le_top
    let _ : IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ TangentSpace (𝓡 3) y) :=
      IsContMDiffRiemannianBundle.of_le le_top
    let _ := contMDiffCovariantDerivative_cosmologicalConn (I := 𝓡 3)
      (S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (f := 0) contDiff_const hg hh
    ∀ (p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (u v : TangentSpace (𝓘(ℝ).prod (𝓡 3)) p),
      (cosmologicalConn (I := 𝓡 3) (S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          0 g h).ricciTensor p u v =
        -3 * (deriv h p.1 + h p.1 ^ 2) *
          (tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p u).1 *
            tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p v).1) +
        (deriv g p.1 + g p.1 * h p.1 + 2) *
          inner ℝ (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 := by
  intro _ _ _ _ p u v
  rw [ricciTensor_cosmologicalConn_apply hg hh (κ := 1) sphere3_finrank
    sphere3_ricciTensor p u v]; ring

/-- The upper half-space model space `WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)` has dimension
`3`. -/
theorem upperHalfSpace3_finrank :
    Module.finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) = 3 := by
  rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)).finrank_eq,
    Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]

/-- The 3D hyperbolic upper half-space `TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))` is
nonempty. -/
theorem upperHalfSpace3_nonempty :
    Nonempty (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) :=
  ⟨TauCeti.UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) (by simp)⟩

/-- The 3D hyperbolic upper half-space has Ricci tensor `2 * (-1) * inner` (`κ = -1`). -/
theorem upperHalfSpace3_ricciTensor :
    let _ : IsManifold 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) ∞
        (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) := IsManifold.of_le (m := ∞) le_top
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) ∞
        (WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
        (fun y : TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2)) ↦
          TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) y) :=
      IsContMDiffRiemannianBundle.of_le le_top
    ∀ (y : TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2)))
      (u v : TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) y),
      (leviCivitaConnection 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
        (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2)))).ricciTensor y u v =
        2 * (-1 : ℝ) * inner ℝ u v := by
  intro _ _ y u v
  rw [TauCeti.UpperHalfSpace.ricciTensor_eq (E := EuclideanSpace ℝ (Fin 2)) y u v,
    finrank_euclideanSpace_fin]; norm_num

/-- Global Ricci tensor specialization on `ℝ × ℍ³` (`κ = -1`). -/
theorem cosmologicalConn_ricciTensor_upperHalfSpace3 {g h : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    let _ : IsManifold 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) ∞
        (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) := IsManifold.of_le (m := ∞) le_top
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) ∞
        (WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
        (fun y : TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2)) ↦
          TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) y) :=
      IsContMDiffRiemannianBundle.of_le le_top
    let _ := contMDiffCovariantDerivative_cosmologicalConn (f := 0) contDiff_const hg hh
      (I := 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)))
      (S := TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2)))
    ∀ (p : ℝ × TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2)))
      (u v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))) p),
      (cosmologicalConn (I := 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)))
          (S := TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) 0 g h).ricciTensor p u v =
        -3 * (deriv h p.1 + h p.1 ^ 2) *
          (tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p u).1 *
            tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p v).1) +
        (deriv g p.1 + g p.1 * h p.1 - 2) *
          inner ℝ (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 := by
  intro _ _ _ p u v
  rw [ricciTensor_cosmologicalConn_apply hg hh (κ := -1) upperHalfSpace3_finrank
    upperHalfSpace3_ricciTensor p u v]; ring

end SpaceFormWitnesses

end Papers.arxiv_2312_07312
