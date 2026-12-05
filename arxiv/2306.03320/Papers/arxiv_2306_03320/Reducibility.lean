module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sören von der Gracht, Eddie Nijholt, Bob
   Rink, "A parametrisation method for high-order phase reduction in coupled oscillator
   networks", arXiv:2306.03320 (v1), https://arxiv.org/abs/2306.03320. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Topology.Maps.Basic
public import Papers.arxiv_2306_03320.ConjugacyScheme

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Separation.Hausdorff

/-!
# Reducibility, Fast Fibre Maps, and Normal Hyperbolicity

Formalization of Section 3 (`tangentembedding`, `reducibledefi`, `variationalparametrisation`) of
`arXiv:2306.03320v1`, covering tangent and normal maps on `Torus2Pi m`, torus immersions and
embeddings, transverse splittings, hyperbolicity of real linear operators, reducibility and normal
hyperbolicity predicates, the variational PDE, and a planar limit-cycle witness under standard
Lean axioms.

## Main declarations

* `tangentMap`, `variationalField`, `tangentembedding`, `tangentembedding_infinitesimal`
* `IsImmersionOnTorus`, `IsEmbeddingOnTorus`, `normalMap`, `continuous_normalMap`,
  `injective_normalMap`, `isEmbedding_normalMap`, `IsTransverseSplitting`
* `complexifyMatrix`, `complexifyCLM`, `IsHyperbolicLinearMap`,
  `continuous_resolvent_imaginary_of_isHyperbolic`,
  `exists_bound_norm_resolvent_imaginary_of_isHyperbolic`
* `IsReducibleImmersionWith`, `IsReducibleWith`, `IsReducibleTorus`,
  `IsNormallyHyperbolicImmersionWith`, `IsNormallyHyperbolicWith`, `variationalparametrisation`,
  `variationalparametrisation_infinitesimal`
* `circleField`, `circleOrbit`, `circleNormalFrame`, `circleFloquetOp`,
  `circleOrbit_isNormallyHyperbolicWith`

## Source correspondence

* Equations `\eqref{def:Te0}`, `\eqref{def:TF0}`, Lemma `\ref{tangentembedding}`: `tangentMap`,
  `variationalField`, `tangentembedding`, `tangentembedding_infinitesimal`.
* Definition `\ref{reducibledefi}` (`\eqref{NGammadefgeneral}`, `\eqref{transversality}`):
  `normalMap`, `isEmbedding_normalMap`, `IsTransverseSplitting`, `IsHyperbolicLinearMap`,
  `IsReducibleImmersionWith`, `IsReducibleWith`, `IsNormallyHyperbolicImmersionWith`,
  `IsNormallyHyperbolicWith`.
* Lemma `\ref{variationalparametrisation}` (`\eqref{N0M0}`): `variationalparametrisation`,
  `variationalparametrisation_infinitesimal`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Real

namespace Papers.arxiv_2306_03320

/-! ### 1. Tangent maps, variational vector fields, and tangent trivialization -/

/-- The tangent map ${\bf T}e_0(\phi, u) = (e_0(\phi), e_0'(\phi) \cdot u)$. -/
@[expose]
noncomputable def tangentMap {m M : ℕ} (e₀ : Torus2Pi m → Vec M) (φ : Torus2Pi m)
    (u : Vec m) : Vec M × Vec M := (e₀ φ, torusDeriv e₀ φ u)

theorem tangentMap_def {m M : ℕ} (e₀ : Torus2Pi m → Vec M) (φ : Torus2Pi m) (u : Vec m) :
    tangentMap e₀ φ u = (e₀ φ, torusDeriv e₀ φ u) := rfl

@[simp, grind =]
theorem tangentMap_apply {m M : ℕ} (e₀ : Torus2Pi m → Vec M) (φ : Torus2Pi m) (u : Vec m) :
    tangentMap e₀ φ u = (e₀ φ, torusDeriv e₀ φ u) := rfl

/-- The variational vector field
${\bf T}{\bf F}_0(x, v) = ({\bf F}_0(x), {\bf F}_0'(x) \cdot v)$. -/
@[expose]
noncomputable def variationalField {M : ℕ} (F₀ : Vec M → Vec M) (x v : Vec M) :
    Vec M × Vec M := (F₀ x, fderiv ℝ F₀ x v)

theorem variationalField_def {M : ℕ} (F₀ : Vec M → Vec M) (x v : Vec M) :
    variationalField F₀ x v = (F₀ x, fderiv ℝ F₀ x v) := rfl

@[simp, grind =]
theorem variationalField_apply {M : ℕ} (F₀ : Vec M → Vec M) (x v : Vec M) :
    variationalField F₀ x v = (F₀ x, fderiv ℝ F₀ x v) := rfl

/-- Integral-curve form of the tangent-bundle trivialization: when $e_0$ semi-conjugates $\omega$
to ${\bf F}_0$, ${\bf T}e_0$ sends solution curves of $\dot\phi = \omega, \dot u = 0$ to
integral curves of ${\bf T}{\bf F}_0$. -/
theorem tangentembedding {m M : ℕ} {e₀ : Torus2Pi m → Vec M} {ω : Vec m} {F₀ : Vec M → Vec M}
    (he₀ : ContDiff ℝ 2 (torusLift e₀)) (hF₀ : Differentiable ℝ F₀)
    (hconj : IsSemiConjugate e₀ ω F₀) (φ₀ : Torus2Pi m) (u : Vec m) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ tangentMap e₀ (φ₀ + torusCoe (s • ω)) u)
      (variationalField F₀ (tangentMap e₀ (φ₀ + torusCoe (t • ω)) u).1
        (tangentMap e₀ (φ₀ + torusCoe (t • ω)) u).2) t := by
  obtain ⟨x₀, rfl⟩ := surjective_torusCoe φ₀
  have hlin : HasDerivAt (fun s : ℝ ↦ x₀ + s • ω) ω t := by
    simpa using ((hasDerivAt_id t).smul_const ω).const_add x₀
  have h1 : HasDerivAt (fun s : ℝ ↦ e₀ (torusCoe x₀ + torusCoe (s • ω)))
      (F₀ (e₀ (torusCoe x₀ + torusCoe (t • ω)))) t := by
    have he₁ : Differentiable ℝ (torusLift e₀) := he₀.differentiable (by simp)
    rw [show (fun s : ℝ ↦ e₀ (torusCoe x₀ + torusCoe (s • ω))) =
      fun s ↦ torusLift e₀ (x₀ + s • ω) from funext fun s ↦ by rw [← torusCoe_add, torusLift_apply]]
    have heq' : F₀ (e₀ (torusCoe x₀ + torusCoe (t • ω))) =
        fderiv ℝ (torusLift e₀) (x₀ + t • ω) ω := by
      rw [← hconj (torusCoe x₀ + torusCoe (t • ω)), ← torusCoe_add,
        torusDirDeriv_torusCoe ω (he₁ _)]
    exact heq' ▸ (he₁ _).hasFDerivAt.comp_hasDerivAt t hlin
  have h2 : HasDerivAt (fun s : ℝ ↦ torusDeriv e₀ (torusCoe x₀ + torusCoe (s • ω)) u)
      (fderiv ℝ F₀ (e₀ (torusCoe x₀ + torusCoe (t • ω)))
        (torusDeriv e₀ (torusCoe x₀ + torusCoe (t • ω)) u)) t := by
    rw [show (fun s : ℝ ↦ torusDeriv e₀ (torusCoe x₀ + torusCoe (s • ω)) u) =
      fun s ↦ fderiv ℝ (torusLift e₀) (x₀ + s • ω) u from funext fun s ↦ by
      rw [← torusCoe_add, torusDeriv_torusCoe]]
    have hfd : DifferentiableAt ℝ (fderiv ℝ (torusLift e₀)) (x₀ + t • ω) :=
      (((contDiff_succ_iff_fderiv (𝕜 := ℝ) (n := 1)).1 (he₀.of_le le_rfl)).2.2.differentiable
        one_ne_zero) _
    have hsec : fderiv ℝ F₀ (e₀ (torusCoe x₀ + torusCoe (t • ω)))
        (torusDeriv e₀ (torusCoe x₀ + torusCoe (t • ω)) u) =
        fderiv ℝ (fderiv ℝ (torusLift e₀)) (x₀ + t • ω) ω u := by
      rw [← torusSecondDeriv_torusCoe e₀ (x₀ + t • ω), torusCoe_add]
      exact (torusSecondDeriv_eq_fderiv_torusDeriv he₀ hF₀ hconj _ u).symm
    rw [hsec]
    simpa using (hfd.hasFDerivAt.comp_hasDerivAt t hlin).clm_apply (hasDerivAt_const t u)
  exact h1.prodMk h2

/-- Infinitesimal form of `tangentembedding`:
$\left.\frac{d}{ds}\right|_{s=0} {\bf T}e_0(\phi + s\omega, u) =
{\bf T}{\bf F}_0(e_0(\phi), e_0'(\phi) \cdot u)$. -/
theorem tangentembedding_infinitesimal {m M : ℕ} {e₀ : Torus2Pi m → Vec M} {ω : Vec m}
    {F₀ : Vec M → Vec M} (he₀ : ContDiff ℝ 2 (torusLift e₀)) (hF₀ : Differentiable ℝ F₀)
    (hconj : IsSemiConjugate e₀ ω F₀) (φ : Torus2Pi m) (u : Vec m) :
    deriv (fun s : ℝ ↦ tangentMap e₀ (φ + torusCoe (s • ω)) u) 0 =
      variationalField F₀ (e₀ φ) (torusDeriv e₀ φ u) := by
  simpa using (tangentembedding he₀ hF₀ hconj φ u 0).deriv

/-! ### 2. Torus immersions, embeddings, normal maps, and transverse splittings -/

/-- A smooth immersion `e₀ : Torus2Pi m → Vec M` on the compact torus `Torus2Pi m`. -/
@[expose]
def IsImmersionOnTorus {m M : ℕ} (e₀ : Torus2Pi m → Vec M) : Prop :=
  IsSmoothOnTorus e₀ ∧ ∀ φ : Torus2Pi m, Function.Injective (torusDeriv e₀ φ)

theorem isImmersionOnTorus_def {m M : ℕ} (e₀ : Torus2Pi m → Vec M) :
    IsImmersionOnTorus e₀ ↔
      IsSmoothOnTorus e₀ ∧ ∀ φ : Torus2Pi m, Function.Injective (torusDeriv e₀ φ) := Iff.rfl

/-- A smooth injective immersion `e₀ : Torus2Pi m → Vec M` on the compact torus `Torus2Pi m`. -/
@[expose]
def IsEmbeddingOnTorus {m M : ℕ} (e₀ : Torus2Pi m → Vec M) : Prop :=
  IsSmoothOnTorus e₀ ∧ Function.Injective e₀ ∧
    ∀ φ : Torus2Pi m, Function.Injective (torusDeriv e₀ φ)

theorem isEmbeddingOnTorus_def {m M : ℕ} (e₀ : Torus2Pi m → Vec M) :
    IsEmbeddingOnTorus e₀ ↔
      IsSmoothOnTorus e₀ ∧ Function.Injective e₀ ∧
        ∀ φ : Torus2Pi m, Function.Injective (torusDeriv e₀ φ) := Iff.rfl

/-- Every smooth embedding on `Torus2Pi m` is in particular a smooth immersion. -/
theorem IsEmbeddingOnTorus.isImmersionOnTorus {m M : ℕ} {e₀ : Torus2Pi m → Vec M}
    (he₀ : IsEmbeddingOnTorus e₀) : IsImmersionOnTorus e₀ :=
  ⟨he₀.1, he₀.2.2⟩

/-- Every smooth injective immersion on `Torus2Pi m` is a topological embedding. -/
theorem IsEmbeddingOnTorus.isEmbedding {m M : ℕ} {e₀ : Torus2Pi m → Vec M}
    (he₀ : IsEmbeddingOnTorus e₀) : Topology.IsEmbedding e₀ := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  exact ((continuous_of_isSmoothOnTorus he₀.1).isClosedEmbedding he₀.2.1).isEmbedding

/-- The normal-bundle map ${\bf N}e_0(\phi, u) = (e_0(\phi), N(\phi) \cdot u)$. -/
@[expose]
def normalMap {m M : ℕ} (e₀ : Torus2Pi m → Vec M)
    (N : Torus2Pi m → (Vec (M - m) →L[ℝ] Vec M))
    (φ : Torus2Pi m) (u : Vec (M - m)) : Vec M × Vec M := (e₀ φ, N φ u)

theorem normalMap_def {m M : ℕ} (e₀ : Torus2Pi m → Vec M)
    (N : Torus2Pi m → (Vec (M - m) →L[ℝ] Vec M))
    (φ : Torus2Pi m) (u : Vec (M - m)) : normalMap e₀ N φ u = (e₀ φ, N φ u) := rfl

@[simp, grind =]
theorem normalMap_apply {m M : ℕ} (e₀ : Torus2Pi m → Vec M)
    (N : Torus2Pi m → (Vec (M - m) →L[ℝ] Vec M))
    (φ : Torus2Pi m) (u : Vec (M - m)) : normalMap e₀ N φ u = (e₀ φ, N φ u) := rfl

/-- Continuity of the uncurried normal map `(φ, u) ↦ normalMap e₀ N φ u`. -/
theorem continuous_normalMap {m M : ℕ} {e₀ : Torus2Pi m → Vec M}
    {N : Torus2Pi m → (Vec (M - m) →L[ℝ] Vec M)}
    (he₀ : Continuous e₀) (hN : Continuous N) :
    Continuous (fun p : Torus2Pi m × Vec (M - m) ↦ normalMap e₀ N p.1 p.2) :=
  (he₀.comp continuous_fst).prodMk ((hN.comp continuous_fst).clm_apply continuous_snd)

/-- Transversality of `N` to `e₀'`: $\mathbb{R}^M = \mathrm{im}\, e_0'(\phi) \oplus
\mathrm{im}\, N(\phi)$ for every $\phi \in (\mathbb{R}/2\pi\mathbb{Z})^m$. -/
@[expose]
def IsTransverseSplitting {m M : ℕ} (e₀ : Torus2Pi m → Vec M)
    (N : Torus2Pi m → (Vec (M - m) →L[ℝ] Vec M)) : Prop :=
  ∀ φ : Torus2Pi m,
    IsCompl (LinearMap.range (torusDeriv e₀ φ).toLinearMap) (LinearMap.range (N φ).toLinearMap)

theorem isTransverseSplitting_def {m M : ℕ} (e₀ : Torus2Pi m → Vec M)
    (N : Torus2Pi m → (Vec (M - m) →L[ℝ] Vec M)) :
    IsTransverseSplitting e₀ N ↔
      ∀ φ : Torus2Pi m, IsCompl (LinearMap.range (torusDeriv e₀ φ).toLinearMap)
        (LinearMap.range (N φ).toLinearMap) := Iff.rfl

/-- Rank-nullity criterion for complementary ranges: if $m \le M$ and
$\mathbb{R}^M = \mathrm{im}\, A \oplus \mathrm{im}\, B$ for $A : \mathbb{R}^m \to \mathbb{R}^M$
and $B : \mathbb{R}^{M-m} \to \mathbb{R}^M$, then both $A$ and $B$ are injective. -/
theorem injective_of_isCompl_range {m M : ℕ} (hm : m ≤ M)
    (A : Vec m →ₗ[ℝ] Vec M) (B : Vec (M - m) →ₗ[ℝ] Vec M)
    (hcomp : IsCompl (LinearMap.range A) (LinearMap.range B)) :
    Function.Injective A ∧ Function.Injective B := by
  have hsum : Module.finrank ℝ (LinearMap.range A) + Module.finrank ℝ (LinearMap.range B) = M := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_add_eq_of_isCompl hcomp
  have hA : Module.finrank ℝ (LinearMap.range A) + Module.finrank ℝ (LinearMap.ker A) = m := by
    simpa [Module.finrank_fin_fun] using A.finrank_range_add_finrank_ker
  have hB : Module.finrank ℝ (LinearMap.range B) + Module.finrank ℝ (LinearMap.ker B) = M - m := by
    simpa [Module.finrank_fin_fun] using B.finrank_range_add_finrank_ker
  exact ⟨LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (by omega)),
    LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (by omega))⟩

/-- Under `m ≤ M` and `IsTransverseSplitting e₀ N`, every `torusDeriv e₀ φ` is injective. -/
theorem IsTransverseSplitting.injective_tangent {m M : ℕ} (hm : m ≤ M)
    {e₀ : Torus2Pi m → Vec M} {N : Torus2Pi m → (Vec (M - m) →L[ℝ] Vec M)}
    (h : IsTransverseSplitting e₀ N) (φ : Torus2Pi m) :
    Function.Injective (torusDeriv e₀ φ) := (injective_of_isCompl_range hm _ _ (h φ)).1

/-- Under `m ≤ M` and `IsTransverseSplitting e₀ N`, every `N φ` is injective. -/
theorem IsTransverseSplitting.injective_normal {m M : ℕ} (hm : m ≤ M)
    {e₀ : Torus2Pi m → Vec M} {N : Torus2Pi m → (Vec (M - m) →L[ℝ] Vec M)}
    (h : IsTransverseSplitting e₀ N) (φ : Torus2Pi m) :
    Function.Injective (N φ) := (injective_of_isCompl_range hm _ _ (h φ)).2

/-- Equivalence between complementary ranges (plus injectivity) and unique decomposition
$x = A u + B v$. -/
theorem isCompl_range_iff_existsUnique {m k M : ℕ} (A : Vec m →ₗ[ℝ] Vec M)
    (B : Vec k →ₗ[ℝ] Vec M) :
    (IsCompl (LinearMap.range A) (LinearMap.range B) ∧
        Function.Injective A ∧ Function.Injective B) ↔
      ∀ x : Vec M, ∃! p : Vec m × Vec k, A p.1 + B p.2 = x := by
  constructor
  · rintro ⟨hcomp, hA, hB⟩ x
    have hsup : x ∈ LinearMap.range A ⊔ LinearMap.range B := by
      rw [hcomp.codisjoint.eq_top]; trivial
    rcases Submodule.mem_sup.1 hsup with ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, huv⟩
    refine ⟨(u, v), huv, fun ⟨u', v'⟩ huv' ↦ ?_⟩
    have h1 : A u' + B v' = A u + B v := huv'.trans huv.symm
    have hmem : A (u' - u) ∈ LinearMap.range A ⊓ LinearMap.range B :=
      ⟨⟨u' - u, rfl⟩, ⟨v - v', by
        rw [map_sub, map_sub]; ext i; have hi := congrFun h1 i
        simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; linarith⟩⟩
    rw [hcomp.disjoint.eq_bot, Submodule.mem_bot] at hmem
    have hu : u' = u := sub_eq_zero.1 (hA (hmem.trans (map_zero A).symm))
    exact Prod.ext hu (hB (add_left_cancel (hu ▸ h1)))
  · intro huniq
    have hsup : LinearMap.range A ⊔ LinearMap.range B = ⊤ := eq_top_iff.2 fun x _ ↦ by
      rcases huniq x with ⟨⟨u, v⟩, huv, _⟩
      exact Submodule.mem_sup.2 ⟨A u, ⟨u, rfl⟩, B v, ⟨v, rfl⟩, huv⟩
    have hinf : LinearMap.range A ⊓ LinearMap.range B = ⊥ :=
      eq_bot_iff.2 fun w ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ↦ by
        rcases huniq (A u) with ⟨p, _, hp⟩
        have h0 : A (0 : Vec m) + B v = A u := by rw [map_zero, zero_add, hv, hu]
        have hu0 : u = 0 :=
          congrArg Prod.fst ((hp (u, 0) (by simp)).trans (hp (0, v) h0).symm)
        rw [← hu, hu0, map_zero, Submodule.mem_bot]
    refine ⟨⟨disjoint_iff.2 hinf, codisjoint_iff.2 hsup⟩, ?_, ?_⟩
    · intro u₁ u₂ hu; rcases huniq (A u₁) with ⟨p, _, hp⟩
      exact congrArg Prod.fst ((hp (u₁, 0) (by simp)).trans (hp (u₂, 0) (by simp [hu])).symm)
    · intro v₁ v₂ hv; rcases huniq (B v₁) with ⟨p, _, hp⟩
      exact congrArg Prod.snd ((hp (0, v₁) (by simp)).trans (hp (0, v₂) (by simp [hv])).symm)

/-- Under `m ≤ M`, `IsTransverseSplitting e₀ N` holds if and only if every vector in `Vec M`
decomposes uniquely as `torusDeriv e₀ φ u + N φ v`. -/
theorem isTransverseSplitting_iff_existsUnique {m M : ℕ} (hm : m ≤ M)
    (e₀ : Torus2Pi m → Vec M) (N : Torus2Pi m → (Vec (M - m) →L[ℝ] Vec M)) :
    IsTransverseSplitting e₀ N ↔
      ∀ φ : Torus2Pi m, ∀ x : Vec M,
        ∃! p : Vec m × Vec (M - m), torusDeriv e₀ φ p.1 + N φ p.2 = x :=
  ⟨fun h φ ↦ (isCompl_range_iff_existsUnique _ _).1 ⟨h φ, injective_of_isCompl_range hm _ _ (h φ)⟩,
    fun h φ ↦ ((isCompl_range_iff_existsUnique _ _).2 (h φ)).1⟩

/-- Under `IsEmbeddingOnTorus e₀`, `m ≤ M`, and `IsTransverseSplitting e₀ N`, the uncurried
normal map `(φ, u) ↦ (e₀ φ, N φ u)` is injective. -/
theorem injective_normalMap {m M : ℕ} (hm : m ≤ M) {e₀ : Torus2Pi m → Vec M}
    {N : Torus2Pi m → (Vec (M - m) →L[ℝ] Vec M)}
    (he₀ : IsEmbeddingOnTorus e₀) (hN : IsTransverseSplitting e₀ N) :
    Function.Injective (fun p : Torus2Pi m × Vec (M - m) ↦ normalMap e₀ N p.1 p.2) := by
  rintro ⟨φ₁, u₁⟩ ⟨φ₂, u₂⟩ h
  have h1 : φ₁ = φ₂ := he₀.2.1 (congrArg Prod.fst h)
  subst h1
  exact Prod.ext rfl ((hN.injective_normal hm φ₁) (congrArg Prod.snd h))

private theorem exists_pos_le_norm_of_continuous_injective {m k M : ℕ}
    {N : Torus2Pi m → (Vec k →L[ℝ] Vec M)} (hN_cont : Continuous N)
    (hN_inj : ∀ φ : Torus2Pi m, Function.Injective (N φ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (φ : Torus2Pi m) (u : Vec k), c * ‖u‖ ≤ ‖N φ u‖ := by
  by_cases hk : k = 0
  · subst hk
    refine ⟨1, one_pos, fun φ u ↦ ?_⟩
    rw [Subsingleton.elim u 0, norm_zero, mul_zero]; exact norm_nonneg _
  · have hpos : 0 < k := Nat.pos_of_ne_zero hk
    let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    let S : Set (Vec k) := Metric.sphere (0 : Vec k) 1
    have hK : IsCompact (Set.univ ×ˢ S : Set (Torus2Pi m × Vec k)) :=
      isCompact_univ.prod (isCompact_sphere 0 1)
    have hne : (Set.univ ×ˢ S : Set (Torus2Pi m × Vec k)).Nonempty :=
      ⟨(0, Pi.single ⟨0, hpos⟩ 1), Set.mem_univ 0, by simp [S, Pi.norm_single]⟩
    have hg : Continuous (fun p : Torus2Pi m × Vec k ↦ ‖N p.1 p.2‖) :=
      ((hN_cont.comp continuous_fst).clm_apply continuous_snd).norm
    obtain ⟨⟨φ₀, v₀⟩, hv₀_mem, hv₀_min⟩ := hK.exists_isMinOn hne hg.continuousOn
    have hv₀_norm : ‖v₀‖ = 1 := by simpa [S] using hv₀_mem.2
    have hc_pos : 0 < ‖N φ₀ v₀‖ :=
      norm_pos_iff.2 ((map_ne_zero_iff _ (hN_inj φ₀)).2 (fun h ↦ by simp [h] at hv₀_norm))
    refine ⟨‖N φ₀ v₀‖, hc_pos, fun φ u ↦ ?_⟩
    by_cases hu : u = 0
    · simp [hu]
    · have hunorm : 0 < ‖u‖ := norm_pos_iff.2 hu
      have hmem : (φ, ‖u‖⁻¹ • u) ∈ (Set.univ ×ˢ S : Set (Torus2Pi m × Vec k)) :=
        ⟨Set.mem_univ φ, by simp [S, norm_smul, inv_mul_cancel₀ hunorm.ne']⟩
      have hmin := hv₀_min hmem
      change ‖N φ₀ v₀‖ ≤ ‖N φ (‖u‖⁻¹ • u)‖ at hmin
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hunorm.le)] at hmin
      calc ‖N φ₀ v₀‖ * ‖u‖ ≤ (‖u‖⁻¹ * ‖N φ u‖) * ‖u‖ := by gcongr
        _ = ‖N φ u‖ := by rw [mul_right_comm, inv_mul_cancel₀ hunorm.ne', one_mul]

/-- Under `IsEmbeddingOnTorus e₀`, `m ≤ M`, continuity of `N`, and `IsTransverseSplitting e₀ N`,
the uncurried normal map `(φ, u) ↦ (e₀ φ, N φ u)` is a topological embedding. -/
theorem isEmbedding_normalMap {m M : ℕ} (hm : m ≤ M) {e₀ : Torus2Pi m → Vec M}
    {N : Torus2Pi m → (Vec (M - m) →L[ℝ] Vec M)}
    (he₀ : IsEmbeddingOnTorus e₀) (hN_cont : Continuous N) (hN : IsTransverseSplitting e₀ N) :
    Topology.IsEmbedding (fun p : Torus2Pi m × Vec (M - m) ↦ normalMap e₀ N p.1 p.2) := by
  let F : Torus2Pi m × Vec (M - m) → Vec M × Vec M := fun p ↦ normalMap e₀ N p.1 p.2
  have hcont : Continuous F := continuous_normalMap (continuous_of_isSmoothOnTorus he₀.1) hN_cont
  have hinj : Function.Injective F := injective_normalMap hm he₀ hN
  obtain ⟨c, hc_pos, hbound⟩ :=
    exists_pos_le_norm_of_continuous_injective hN_cont (hN.injective_normal hm)
  refine ⟨Topology.isInducing_iff_nhds.2 fun p ↦
    le_antisymm hcont.continuousAt.tendsto.le_comap ?_, hinj⟩
  let l : Filter (Torus2Pi m × Vec (M - m)) := Filter.comap F (𝓝 (F p))
  have hl : Tendsto F l (𝓝 (F p)) := Filter.tendsto_comap
  have hfst : Tendsto Prod.fst l (𝓝 p.1) :=
    he₀.isEmbedding.isInducing.tendsto_nhds_iff.2 (continuous_fst.continuousAt.tendsto.comp hl)
  have hdiff : Tendsto (fun q ↦ N q.1 (q.2 - p.2)) l (𝓝 0) := by
    have hsnd_N : Tendsto (fun q ↦ N q.1 q.2) l (𝓝 (N p.1 p.2)) :=
      continuous_snd.continuousAt.tendsto.comp hl
    have hsnd_N0 : Tendsto (fun q ↦ N q.1 p.2) l (𝓝 (N p.1 p.2)) :=
      (ContinuousLinearMap.apply ℝ (Vec M) p.2).continuous.continuousAt.tendsto.comp
        (hN_cont.continuousAt.tendsto.comp hfst)
    simpa [map_sub, sub_self] using hsnd_N.sub hsnd_N0
  have hnorm_c : Tendsto (fun q ↦ c * ‖q.2 - p.2‖) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hdiff.norm)
      (fun q ↦ mul_nonneg hc_pos.le (norm_nonneg _)) (fun q ↦ hbound q.1 (q.2 - p.2))
  have hsnd : Tendsto Prod.snd l (𝓝 p.2) :=
    tendsto_iff_norm_sub_tendsto_zero.2 (by simpa [hc_pos.ne'] using hnorm_c.const_mul c⁻¹)
  exact (hfst.prodMk_nhds hsnd : Tendsto id l (𝓝 p))

/-! ### 3. Complexification, hyperbolicity characterizations, and resolvent bounds -/

/-- The complexified matrix of a continuous linear endomorphism `L : Vec k →L[ℝ] Vec k`. -/
@[expose]
noncomputable def complexifyMatrix {k : ℕ} (L : Vec k →L[ℝ] Vec k) : Matrix (Fin k) (Fin k) ℂ :=
  (LinearMap.toMatrix' L.toLinearMap).map Complex.ofReal

/-- The complexification of `L : Vec k →L[ℝ] Vec k` as a continuous `ℂ`-linear endomorphism of
`Fin k → ℂ`. -/
@[expose]
noncomputable def complexifyCLM {k : ℕ} (L : Vec k →L[ℝ] Vec k) :
    (Fin k → ℂ) →L[ℂ] (Fin k → ℂ) :=
  (Matrix.toLin' (complexifyMatrix L)).toContinuousLinearMap

private noncomputable def matrixToCLMAlgEquiv (k : ℕ) :
    Matrix (Fin k) (Fin k) ℂ ≃ₐ[ℂ] ((Fin k → ℂ) →L[ℂ] (Fin k → ℂ)) where
  toFun A := (Matrix.toLin' A).toContinuousLinearMap
  invFun L := LinearMap.toMatrix' L.toLinearMap
  left_inv A := by simp
  right_inv L := by ext v i; simp
  map_mul' A B := by ext v i; simp
  map_add' A B := by ext v i; simp
  commutes' c := by ext v i; simp [Algebra.algebraMap_eq_smul_one]

@[simp]
theorem complexifyCLM_apply {k : ℕ} (L : Vec k →L[ℝ] Vec k) (v : Fin k → ℂ) :
    complexifyCLM L v = (complexifyMatrix L).mulVec v := by simp [complexifyCLM]

/-- Action of `complexifyCLM L` on real-cast coordinate vectors. -/
theorem complexifyCLM_ofReal {k : ℕ} (L : Vec k →L[ℝ] Vec k) (x : Vec k) :
    complexifyCLM L (fun i ↦ (x i : ℂ)) = fun i ↦ (L x i : ℂ) := by
  ext i
  have hL : L x = (LinearMap.toMatrix' L.toLinearMap).mulVec x := by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl
  have hLi := congrFun hL i
  simp only [complexifyCLM_apply, complexifyMatrix, Matrix.mulVec, dotProduct,
    Matrix.map_apply] at hLi ⊢
  rw [hLi]; push_cast; rfl

/-- A real linear operator $L : \mathbb{R}^k \to \mathbb{R}^k$ is hyperbolic if no eigenvalue
(spectral value over $\mathbb{C}$) lies on the imaginary axis. -/
@[expose]
def IsHyperbolicLinearMap {k : ℕ} (L : Vec k →L[ℝ] Vec k) : Prop :=
  ∀ μ : ℂ, μ ∈ spectrum ℂ (complexifyCLM L) → μ.re ≠ 0

theorem isHyperbolicLinearMap_def {k : ℕ} (L : Vec k →L[ℝ] Vec k) :
    IsHyperbolicLinearMap L ↔ ∀ μ : ℂ, μ ∈ spectrum ℂ (complexifyCLM L) → μ.re ≠ 0 := Iff.rfl

/-- Hyperbolicity is equivalent to invertibility of $iyI - L$ over $\mathbb{C}$ for every
$y \in \mathbb{R}$. -/
theorem isHyperbolicLinearMap_iff_isUnit_imaginary {k : ℕ} (L : Vec k →L[ℝ] Vec k) :
    IsHyperbolicLinearMap L ↔
      ∀ y : ℝ, IsUnit ((Complex.I * (y : ℂ)) • ContinuousLinearMap.id ℂ (Fin k → ℂ) -
        complexifyCLM L) := by
  constructor
  · intro h y; by_contra hnu
    have hre := h (Complex.I * (y : ℂ)) (by
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]; exact hnu)
    simp at hre
  · intro h μ hμ hre
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ
    exact hμ ((show μ = Complex.I * (μ.im : ℂ) from Complex.ext (by simp [hre]) (by simp)) ▸ h μ.im)

/-- Hyperbolicity is equivalent to bijectivity of $v \mapsto (iy) v - L_{\mathbb{C}} v$ on
$\mathbb{C}^k$ for every $y \in \mathbb{R}$. -/
theorem isHyperbolicLinearMap_iff_bijective {k : ℕ} (L : Vec k →L[ℝ] Vec k) :
    IsHyperbolicLinearMap L ↔
      ∀ y : ℝ, Function.Bijective
        (fun v : Fin k → ℂ ↦ (Complex.I * (y : ℂ)) • v - complexifyCLM L v) := by
  rw [isHyperbolicLinearMap_iff_isUnit_imaginary]
  refine forall_congr' fun y ↦ ?_
  rw [← show ⇑((Complex.I * (y : ℂ)) • ContinuousLinearMap.id ℂ (Fin k → ℂ) - complexifyCLM L) =
    fun v : Fin k → ℂ ↦ (Complex.I * (y : ℂ)) • v - complexifyCLM L v from funext fun _ ↦ by simp]
  exact ContinuousLinearMap.isUnit_iff_bijective

/-- Hyperbolicity is equivalent to invertibility of the complex matrix $iy I - L_{\mathbb{C}}$
for every $y \in \mathbb{R}$. -/
theorem isHyperbolicLinearMap_iff_isUnit_matrix {k : ℕ} (L : Vec k →L[ℝ] Vec k) :
    IsHyperbolicLinearMap L ↔
      ∀ y : ℝ, IsUnit ((Complex.I * (y : ℂ)) • (1 : Matrix (Fin k) (Fin k) ℂ) -
        complexifyMatrix L) := by
  rw [isHyperbolicLinearMap_iff_isUnit_imaginary]
  refine forall_congr' fun y ↦ ?_
  have hmap : (matrixToCLMAlgEquiv k).toMulEquiv ((Complex.I * (y : ℂ)) •
      (1 : Matrix (Fin k) (Fin k) ℂ) - complexifyMatrix L) =
      (Complex.I * (y : ℂ)) • ContinuousLinearMap.id ℂ (Fin k → ℂ) - complexifyCLM L := by
    change matrixToCLMAlgEquiv k _ = _
    rw [map_sub, map_smul, map_one]; rfl
  rw [← hmap]
  exact MulEquiv.isUnit_map (matrixToCLMAlgEquiv k).toMulEquiv

/-- Hyperbolicity is equivalent to $\det(iy I - L_{\mathbb{C}}) \neq 0$ for every
$y \in \mathbb{R}$. -/
theorem isHyperbolicLinearMap_iff_det_ne_zero {k : ℕ} (L : Vec k →L[ℝ] Vec k) :
    IsHyperbolicLinearMap L ↔
      ∀ y : ℝ, Matrix.det ((Complex.I * (y : ℂ)) • (1 : Matrix (Fin k) (Fin k) ℂ) -
        complexifyMatrix L) ≠ 0 := by
  rw [isHyperbolicLinearMap_iff_isUnit_matrix]
  exact forall_congr' fun y ↦ by rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- Hyperbolicity is equivalent to the characteristic polynomial having no purely imaginary
roots. -/
theorem isHyperbolicLinearMap_iff_not_isRoot_charpoly {k : ℕ} (L : Vec k →L[ℝ] Vec k) :
    IsHyperbolicLinearMap L ↔
      ∀ y : ℝ,
        ¬ Polynomial.IsRoot (Matrix.charpoly (complexifyMatrix L)) (Complex.I * (y : ℂ)) := by
  rw [isHyperbolicLinearMap_iff_isUnit_matrix]
  exact forall_congr' fun y ↦ by
    rw [← Matrix.mem_spectrum_iff_isRoot_charpoly, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
      not_not]

/-- Continuity of the imaginary-axis resolvent $y \mapsto (iy I - L_{\mathbb{C}})^{-1}$ for a
hyperbolic operator `L`. -/
theorem continuous_resolvent_imaginary_of_isHyperbolic {k : ℕ} {L : Vec k →L[ℝ] Vec k}
    (hL : IsHyperbolicLinearMap L) :
    Continuous (fun y : ℝ ↦
      Ring.inverse ((Complex.I * (y : ℂ)) • ContinuousLinearMap.id ℂ (Fin k → ℂ) -
        complexifyCLM L)) := by
  rw [continuous_iff_continuousAt]; intro y
  have hu := (isHyperbolicLinearMap_iff_isUnit_imaginary L).1 hL y
  have hinv := NormedRing.inverse_continuousAt hu.unit
  rw [hu.unit_spec] at hinv
  let g : ℝ → (Fin k → ℂ) →L[ℂ] (Fin k → ℂ) := fun z ↦
    (Complex.I * (z : ℂ)) • ContinuousLinearMap.id ℂ (Fin k → ℂ) - complexifyCLM L
  have hmap : Continuous g :=
    ((continuous_const.mul Complex.continuous_ofReal).smul continuous_const).sub continuous_const
  exact ContinuousAt.comp (f := g) hinv hmap.continuousAt

/-- Uniform operator-norm bound on the imaginary-axis resolvent
$y \mapsto \|(iy I - L_{\mathbb{C}})^{-1}\|$ for a hyperbolic operator `L`. -/
theorem exists_bound_norm_resolvent_imaginary_of_isHyperbolic {k : ℕ} {L : Vec k →L[ℝ] Vec k}
    (hL : IsHyperbolicLinearMap L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ,
      ‖Ring.inverse ((Complex.I * (y : ℂ)) • ContinuousLinearMap.id ℂ (Fin k → ℂ) -
        complexifyCLM L)‖ ≤ C := by
  let R : ℝ → (Fin k → ℂ) →L[ℂ] (Fin k → ℂ) := fun y ↦
    Ring.inverse ((Complex.I * (y : ℂ)) • ContinuousLinearMap.id ℂ (Fin k → ℂ) -
      complexifyCLM L)
  let M₀ : ℝ := ‖complexifyCLM L‖ + 1
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc (a := -M₀) (b := M₀)).exists_bound_of_continuousOn
    (continuous_resolvent_imaginary_of_isHyperbolic hL).continuousOn
  refine ⟨max C₀ 1, le_max_of_le_right zero_le_one, fun y ↦ ?_⟩
  by_cases hy : |y| ≤ M₀
  · exact (hC₀ y (abs_le.1 hy)).trans (le_max_left C₀ 1)
  · push Not at hy
    refine (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_).trans
      (le_max_right C₀ 1)
    have hu := (isHyperbolicLinearMap_iff_isUnit_imaginary L).1 hL y
    have hmul : ((Complex.I * (y : ℂ)) • ContinuousLinearMap.id ℂ (Fin k → ℂ) -
        complexifyCLM L) (R y v) = v := by
      have hid := congrArg (fun T : (Fin k → ℂ) →L[ℂ] (Fin k → ℂ) ↦ T v)
        (Ring.mul_inverse_cancel _ hu)
      simpa [R] using hid
    have hid : (Complex.I * (y : ℂ)) • R y v = v + complexifyCLM L (R y v) := by
      simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply] at hmul
      exact eq_add_of_sub_eq hmul
    have hnorm : |y| * ‖R y v‖ ≤ ‖v‖ + ‖complexifyCLM L‖ * ‖R y v‖ := by
      have h1 : ‖(Complex.I * (y : ℂ)) • R y v‖ = |y| * ‖R y v‖ := by
        rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [← h1, hid]
      exact (norm_add_le _ _).trans (add_le_add le_rfl ((complexifyCLM L).le_opNorm (R y v)))
    have hdiff : 1 * ‖R y v‖ ≤ (|y| - ‖complexifyCLM L‖) * ‖R y v‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith

/-! ### 4. Reducibility, normal hyperbolicity, and the variational PDE -/

/-- Reducibility data predicate for an immersed invariant torus `e₀`: `N` and `L` witness
reducibility of the smooth immersion $e_0$ for ${\bf F}_0$ with frequency vector $\omega$. -/
@[expose]
def IsReducibleImmersionWith {m M : ℕ} (F₀ : Vec M → Vec M) (e₀ : Torus2Pi m → Vec M) (ω : Vec m)
    (N : Torus2Pi m → Vec (M - m) →L[ℝ] Vec M) (L : Vec (M - m) →L[ℝ] Vec (M - m)) : Prop :=
  m ≤ M ∧ IsImmersionOnTorus e₀ ∧ IsSemiConjugate e₀ ω F₀ ∧ IsSmoothOnTorus N ∧
  IsTransverseSplitting e₀ N ∧
  ∀ (φ₀ : Torus2Pi m) (u : ℝ → Vec (M - m)),
    (∀ t : ℝ, HasDerivAt u (L (u t)) t) →
    ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ normalMap e₀ N (φ₀ + torusCoe (s • ω)) (u s))
      (variationalField F₀ (normalMap e₀ N (φ₀ + torusCoe (t • ω)) (u t)).1
        (normalMap e₀ N (φ₀ + torusCoe (t • ω)) (u t)).2) t

theorem isReducibleImmersionWith_def {m M : ℕ} (F₀ : Vec M → Vec M) (e₀ : Torus2Pi m → Vec M)
    (ω : Vec m) (N : Torus2Pi m → Vec (M - m) →L[ℝ] Vec M) (L : Vec (M - m) →L[ℝ] Vec (M - m)) :
    IsReducibleImmersionWith F₀ e₀ ω N L ↔
      m ≤ M ∧ IsImmersionOnTorus e₀ ∧ IsSemiConjugate e₀ ω F₀ ∧ IsSmoothOnTorus N ∧
      IsTransverseSplitting e₀ N ∧
      ∀ (φ₀ : Torus2Pi m) (u : ℝ → Vec (M - m)),
        (∀ t : ℝ, HasDerivAt u (L (u t)) t) →
        ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ normalMap e₀ N (φ₀ + torusCoe (s • ω)) (u s))
          (variationalField F₀ (normalMap e₀ N (φ₀ + torusCoe (t • ω)) (u t)).1
            (normalMap e₀ N (φ₀ + torusCoe (t • ω)) (u t)).2) t := Iff.rfl

/-- Reducibility data predicate: `N` and `L` witness reducibility of the embedded torus $e_0$
for ${\bf F}_0$ with frequency vector $\omega$. -/
@[expose]
def IsReducibleWith {m M : ℕ} (F₀ : Vec M → Vec M) (e₀ : Torus2Pi m → Vec M) (ω : Vec m)
    (N : Torus2Pi m → Vec (M - m) →L[ℝ] Vec M) (L : Vec (M - m) →L[ℝ] Vec (M - m)) : Prop :=
  m ≤ M ∧ IsEmbeddingOnTorus e₀ ∧ IsSemiConjugate e₀ ω F₀ ∧ IsSmoothOnTorus N ∧
  IsTransverseSplitting e₀ N ∧
  ∀ (φ₀ : Torus2Pi m) (u : ℝ → Vec (M - m)),
    (∀ t : ℝ, HasDerivAt u (L (u t)) t) →
    ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ normalMap e₀ N (φ₀ + torusCoe (s • ω)) (u s))
      (variationalField F₀ (normalMap e₀ N (φ₀ + torusCoe (t • ω)) (u t)).1
        (normalMap e₀ N (φ₀ + torusCoe (t • ω)) (u t)).2) t

theorem isReducibleWith_def {m M : ℕ} (F₀ : Vec M → Vec M) (e₀ : Torus2Pi m → Vec M) (ω : Vec m)
    (N : Torus2Pi m → Vec (M - m) →L[ℝ] Vec M) (L : Vec (M - m) →L[ℝ] Vec (M - m)) :
    IsReducibleWith F₀ e₀ ω N L ↔
      m ≤ M ∧ IsEmbeddingOnTorus e₀ ∧ IsSemiConjugate e₀ ω F₀ ∧ IsSmoothOnTorus N ∧
      IsTransverseSplitting e₀ N ∧
      ∀ (φ₀ : Torus2Pi m) (u : ℝ → Vec (M - m)),
        (∀ t : ℝ, HasDerivAt u (L (u t)) t) →
        ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ normalMap e₀ N (φ₀ + torusCoe (s • ω)) (u s))
          (variationalField F₀ (normalMap e₀ N (φ₀ + torusCoe (t • ω)) (u t)).1
            (normalMap e₀ N (φ₀ + torusCoe (t • ω)) (u t)).2) t := Iff.rfl

/-- Every reducible embedded torus witness also witnesses reducibility of the immersion. -/
theorem IsReducibleWith.isReducibleImmersionWith {m M : ℕ} {F₀ : Vec M → Vec M}
    {e₀ : Torus2Pi m → Vec M} {ω : Vec m} {N : Torus2Pi m → (Vec (M - m) →L[ℝ] Vec M)}
    {L : Vec (M - m) →L[ℝ] Vec (M - m)} (h : IsReducibleWith F₀ e₀ ω N L) :
    IsReducibleImmersionWith F₀ e₀ ω N L :=
  ⟨h.1, h.2.1.isImmersionOnTorus, h.2.2⟩

/-- An embedded torus $e_0$ is reducible for ${\bf F}_0$ with frequency vector $\omega$ when
there exist a smooth normal framing `N` and a Floquet operator `L` satisfying `IsReducibleWith`. -/
@[expose]
def IsReducibleTorus {m M : ℕ} (F₀ : Vec M → Vec M) (e₀ : Torus2Pi m → Vec M)
    (ω : Vec m) : Prop := ∃ N L, IsReducibleWith F₀ e₀ ω N L

/-- A normally hyperbolic reducible immersed torus with normal framing `N` and hyperbolic Floquet
operator `L`. -/
@[expose]
def IsNormallyHyperbolicImmersionWith {m M : ℕ} (F₀ : Vec M → Vec M) (e₀ : Torus2Pi m → Vec M)
    (ω : Vec m) (N : Torus2Pi m → Vec (M - m) →L[ℝ] Vec M)
    (L : Vec (M - m) →L[ℝ] Vec (M - m)) : Prop :=
  IsReducibleImmersionWith F₀ e₀ ω N L ∧ IsHyperbolicLinearMap L

/-- A normally hyperbolic reducible embedded torus with normal framing `N` and hyperbolic Floquet
operator `L`. -/
@[expose]
def IsNormallyHyperbolicWith {m M : ℕ} (F₀ : Vec M → Vec M) (e₀ : Torus2Pi m → Vec M) (ω : Vec m)
    (N : Torus2Pi m → Vec (M - m) →L[ℝ] Vec M) (L : Vec (M - m) →L[ℝ] Vec (M - m)) : Prop :=
  IsReducibleWith F₀ e₀ ω N L ∧ IsHyperbolicLinearMap L

/-- Every normally hyperbolic reducible embedded torus is also a normally hyperbolic reducible
immersed torus. -/
theorem IsNormallyHyperbolicWith.isNormallyHyperbolicImmersionWith {m M : ℕ}
    {F₀ : Vec M → Vec M} {e₀ : Torus2Pi m → Vec M} {ω : Vec m}
    {N : Torus2Pi m → (Vec (M - m) →L[ℝ] Vec M)} {L : Vec (M - m) →L[ℝ] Vec (M - m)}
    (h : IsNormallyHyperbolicWith F₀ e₀ ω N L) :
    IsNormallyHyperbolicImmersionWith F₀ e₀ ω N L :=
  ⟨h.1.isReducibleImmersionWith, h.2⟩

/-- Equivalence between the integral-curve characterization of reducibility and the PDE
$\partial_\omega N + N \cdot L = ({\bf F}_0' \circ e_0) \cdot N$ on `Torus2Pi m`. -/
theorem variationalparametrisation {m M : ℕ} {F₀ : Vec M → Vec M} {e₀ : Torus2Pi m → Vec M}
    {ω : Vec m} {N : Torus2Pi m → (Vec (M - m) →L[ℝ] Vec M)}
    {L : Vec (M - m) →L[ℝ] Vec (M - m)}
    (he₀ : IsSmoothOnTorus e₀) (hconj : IsSemiConjugate e₀ ω F₀) (hN : IsSmoothOnTorus N) :
    (∀ (φ₀ : Torus2Pi m) (u : ℝ → Vec (M - m)),
      (∀ t : ℝ, HasDerivAt u (L (u t)) t) →
      ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ normalMap e₀ N (φ₀ + torusCoe (s • ω)) (u s))
        (variationalField F₀ (normalMap e₀ N (φ₀ + torusCoe (t • ω)) (u t)).1
          (normalMap e₀ N (φ₀ + torusCoe (t • ω)) (u t)).2) t) ↔
      ∀ φ : Torus2Pi m, torusDirDeriv ω N φ + (N φ).comp L = (fderiv ℝ F₀ (e₀ φ)).comp (N φ) := by
  have hcurve_e (φ₀ : Torus2Pi m) (t : ℝ) :
      HasDerivAt (fun s : ℝ ↦ e₀ (φ₀ + torusCoe (s • ω)))
        (F₀ (e₀ (φ₀ + torusCoe (t • ω)))) t := by
    rw [← hconj (φ₀ + torusCoe (t • ω))]
    exact hasDerivAt_torusFlow_of_smooth he₀ ω φ₀ t
  constructor
  · intro h φ; refine ContinuousLinearMap.ext fun u₀ ↦ ?_
    let u : ℝ → Vec (M - m) := fun s ↦ NormedSpace.exp (s • L) u₀
    have hu_ode (t : ℝ) : HasDerivAt u (L (u t)) t := by
      simpa [u] using (hasDerivAt_exp_smul_const' L t).clm_apply (hasDerivAt_const t u₀)
    have heq := ((hasDerivAt_torusFlow_of_smooth hN ω φ 0).clm_apply (hu_ode 0)).unique
      (h φ u hu_ode 0).snd
    simpa [u, NormedSpace.exp_zero] using heq
  · intro hpde φ₀ u hu t
    have h2 := (hasDerivAt_torusFlow_of_smooth hN ω φ₀ t).clm_apply (hu t)
    have hp := DFunLike.congr_fun (hpde (φ₀ + torusCoe (t • ω))) (u t)
    refine (hcurve_e φ₀ t).prodMk ?_
    simpa [ContinuousLinearMap.comp_apply] using hp ▸ h2

/-- Infinitesimal form of `variationalparametrisation`: evaluating the Fréchet derivative of the
lifted normal map `(x, u) ↦ normalMap e₀ N (torusCoe x) u` on `(ω, L u)` equals
`variationalField F₀ (normalMap e₀ N (torusCoe x) u)` for all `x, u` if and only if
$\partial_\omega N + N \cdot L = ({\bf F}_0' \circ e_0) \cdot N$. -/
theorem variationalparametrisation_infinitesimal {m M : ℕ} {F₀ : Vec M → Vec M}
    {e₀ : Torus2Pi m → Vec M} {ω : Vec m} {N : Torus2Pi m → (Vec (M - m) →L[ℝ] Vec M)}
    {L : Vec (M - m) →L[ℝ] Vec (M - m)}
    (he₀ : IsSmoothOnTorus e₀) (hconj : IsSemiConjugate e₀ ω F₀) (hN : IsSmoothOnTorus N) :
    (∀ (x : Vec m) (u : Vec (M - m)),
      fderiv ℝ (fun p : Vec m × Vec (M - m) ↦ normalMap e₀ N (torusCoe p.1) p.2) (x, u)
        (ω, L u) = variationalField F₀ (e₀ (torusCoe x)) (N (torusCoe x) u)) ↔
      ∀ φ : Torus2Pi m, torusDirDeriv ω N φ + (N φ).comp L = (fderiv ℝ F₀ (e₀ φ)).comp (N φ) := by
  have hder (x : Vec m) (u : Vec (M - m)) :
      fderiv ℝ (fun p : Vec m × Vec (M - m) ↦ normalMap e₀ N (torusCoe p.1) p.2) (x, u)
        (ω, L u) =
      (F₀ (e₀ (torusCoe x)),
        torusDirDeriv ω N (torusCoe x) u + N (torusCoe x) (L u)) := by
    have h1 := (he₀.differentiable (by simp) x).hasFDerivAt.comp (x, u)
      (ContinuousLinearMap.fst ℝ (Vec m) (Vec (M - m))).hasFDerivAt
    have hN' := (hN.differentiable (by simp) x).hasFDerivAt.comp (x, u)
      (ContinuousLinearMap.fst ℝ (Vec m) (Vec (M - m))).hasFDerivAt
    have hfull : HasFDerivAt
        (fun p : Vec m × Vec (M - m) ↦ normalMap e₀ N (torusCoe p.1) p.2) _ (x, u) :=
      h1.prodMk (hN'.clm_apply (ContinuousLinearMap.snd ℝ (Vec m) (Vec (M - m))).hasFDerivAt)
    rw [hfull.fderiv]
    have he1 : fderiv ℝ (torusLift e₀) x ω = F₀ (e₀ (torusCoe x)) := by
      rw [← torusDirDeriv_torusCoe ω (he₀.differentiable (by simp) x)]; exact hconj (torusCoe x)
    have hN1 : fderiv ℝ (torusLift N) x ω = torusDirDeriv ω N (torusCoe x) :=
      (torusDirDeriv_torusCoe ω (hN.differentiable (by simp) x)).symm
    simp [he1, hN1, add_comm]
  constructor
  · intro h φ; obtain ⟨x, rfl⟩ := surjective_torusCoe φ; refine ContinuousLinearMap.ext fun u ↦ ?_
    have hx := congrArg Prod.snd (h x u); rw [hder x u] at hx
    simpa [ContinuousLinearMap.comp_apply] using hx
  · intro hpde x u; rw [hder x u, variationalField_apply]; ext1
    · rfl
    · simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun (hpde (torusCoe x)) u

/-! ### 5. Planar limit-cycle witness for reducibility and normal hyperbolicity -/

/-- Planar Hopf-normal-form vector field $F_0(x_0, x_1) = (-x_1 + x_0(1 - r^2),
x_0 + x_1(1 - r^2))$ having the unit circle as a hyperbolic limit cycle. -/
@[expose]
noncomputable def circleField (x : Vec 2) : Vec 2 :=
  let r2 := x 0 ^ 2 + x 1 ^ 2
  ![-x 1 + x 0 * (1 - r2), x 0 + x 1 * (1 - r2)]

/-- Unit-circle periodic orbit $X(t) = (\cos t, \sin t)$ of `circleField`. -/
@[expose]
noncomputable def circleOrbit (t : ℝ) : Vec 2 := ![Real.cos t, Real.sin t]

/-- Radial normal-bundle framing $N(\phi)(u) = u_0 (\cos \phi_0, \sin \phi_0)$ for `circleOrbit`. -/
@[expose]
noncomputable def circleNormalFrame (φ : Torus2Pi 1) : Vec 1 →L[ℝ] Vec 2 :=
  let v : Vec 2 :=
    let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    AddCircle.liftIco (2 * Real.pi) 0 circleOrbit (φ 0)
  (ContinuousLinearMap.proj 0).smulRight v

/-- Normal Floquet operator $L = -2 I$ on $\mathbb{R}^1$ for `circleOrbit`. -/
@[expose]
noncomputable def circleFloquetOp : Vec 1 →L[ℝ] Vec 1 :=
  (-2 : ℝ) • ContinuousLinearMap.id ℝ (Vec 1)

private theorem circleOrbit_periodic : Function.Periodic circleOrbit (2 * Real.pi) := fun t ↦ by
  ext i; fin_cases i <;> simp [circleOrbit, Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem circleOrbit_hasDerivAt_vec (t : ℝ) :
    HasDerivAt circleOrbit ![-Real.sin t, Real.cos t] t :=
  hasDerivAt_pi.2 fun i ↦ by
    fin_cases i <;> [exact Real.hasDerivAt_cos t; exact Real.hasDerivAt_sin t]

private theorem circleOrbit_hasDerivAt (t : ℝ) :
    HasDerivAt circleOrbit (circleField (circleOrbit t)) t := by
  have heq : circleField (circleOrbit t) = ![-Real.sin t, Real.cos t] := by
    ext i; fin_cases i <;> simp [circleOrbit, circleField]
  exact heq ▸ circleOrbit_hasDerivAt_vec t

private theorem circleOrbit_contDiff : ContDiff ℝ (⊤ : ℕ∞) circleOrbit :=
  contDiff_pi.2 fun i ↦ by
    fin_cases i <;> [exact Real.contDiff_cos.of_le le_top; exact Real.contDiff_sin.of_le le_top]

private theorem circleField_fderiv (x v : Vec 2) :
    fderiv ℝ circleField x v =
      ![-v 1 + v 0 * (1 - (x 0 ^ 2 + x 1 ^ 2)) - 2 * x 0 * (x 0 * v 0 + x 1 * v 1),
        v 0 + v 1 * (1 - (x 0 ^ 2 + x 1 ^ 2)) - 2 * x 1 * (x 0 * v 0 + x 1 * v 1)] := by
  have h0 : HasFDerivAt (fun y : Vec 2 ↦ y 0) (ContinuousLinearMap.proj 0) x :=
    (ContinuousLinearMap.proj 0 : Vec 2 →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun y : Vec 2 ↦ y 1) (ContinuousLinearMap.proj 1) x :=
    (ContinuousLinearMap.proj 1 : Vec 2 →L[ℝ] ℝ).hasFDerivAt
  have hr : HasFDerivAt (fun y : Vec 2 ↦ 1 - (y 0 ^ 2 + y 1 ^ 2)) _ x :=
    ((hasFDerivAt_const (1 : ℝ) x).fun_sub ((h0.fun_mul h0).fun_add
      (h1.fun_mul h1))).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by ring)
  have hf0 : HasFDerivAt (fun y : Vec 2 ↦ circleField y 0) _ x :=
    h1.fun_neg.fun_add (h0.fun_mul hr)
  have hf1 : HasFDerivAt (fun y : Vec 2 ↦ circleField y 1) _ x :=
    h0.fun_add (h1.fun_mul hr)
  have hd : ∀ i : Fin 2, DifferentiableAt ℝ (fun y : Vec 2 ↦ circleField y i) x :=
    Fin.forall_fin_two.2 ⟨hf0.differentiableAt, hf1.differentiableAt⟩
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · rw [fderiv_pi hd, ContinuousLinearMap.pi_apply, hf0.fderiv]
    simp only [add_apply, neg_apply, smul_apply, sub_apply, zero_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Matrix.cons_val_zero]
    ring
  · rw [fderiv_pi hd, ContinuousLinearMap.pi_apply, hf1.fderiv]
    simp only [add_apply, smul_apply, sub_apply, zero_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- Non-degenerate `[Nontrivial]` witness confirming that the unit circle of `circleField` in
$\mathbb{R}^2$ satisfies `IsHyperbolicLinearMap` and `IsNormallyHyperbolicWith` with $m = 1$,
$M = 2$, $\omega = (1)$, and Floquet exponent $-2$. -/
theorem circleOrbit_isNormallyHyperbolicWith :
    let e₀ : Torus2Pi 1 → Vec 2 := fun φ ↦
      let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      AddCircle.liftIco (2 * Real.pi) 0 circleOrbit (φ 0)
    IsNormallyHyperbolicWith circleField e₀ (fun _ ↦ 1) circleNormalFrame circleFloquetOp := by
  intro e₀
  let ω : Vec 1 := fun _ ↦ 1
  let p0 : Vec 1 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have he₀_lift : torusLift e₀ = fun x : Vec 1 ↦ circleOrbit (x 0) := funext fun x ↦
    liftIco_twoPi_coe_of_periodic circleOrbit_periodic (x 0)
  have he₀_cd : ContDiff ℝ (⊤ : ℕ∞) (torusLift e₀) := he₀_lift ▸
    circleOrbit_contDiff.comp (p0.contDiff.of_le le_top)
  have hN_lift : torusLift circleNormalFrame = fun x : Vec 1 ↦
      p0.smulRight (circleOrbit (x 0)) := funext fun x ↦ by
    ext u i; simp [torusLift_apply, circleNormalFrame, torusCoe_apply, p0,
      liftIco_twoPi_coe_of_periodic circleOrbit_periodic (x 0)]
  have hN_cd : ContDiff ℝ (⊤ : ℕ∞) (torusLift circleNormalFrame) := hN_lift ▸
    (ContinuousLinearMap.smulRightL ℝ (Vec 1) (Vec 2) p0).contDiff.comp
      (circleOrbit_contDiff.comp (p0.contDiff.of_le le_top))
  have he₀_deriv (x u : Vec 1) :
      torusDeriv e₀ (torusCoe x) u = u 0 • ![-Real.sin (x 0), Real.cos (x 0)] := by
    have hcomp := (circleOrbit_hasDerivAt_vec (x 0)).hasFDerivAt.comp x p0.hasFDerivAt
    rw [torusDeriv_torusCoe, he₀_lift, show (fun y : Vec 1 ↦ circleOrbit (y 0)) =
      circleOrbit ∘ p0 from rfl, hcomp.fderiv]
    simp [p0]
  have hconj : IsSemiConjugate e₀ ω circleField := fun φ ↦ by
    obtain ⟨x, rfl⟩ := surjective_torusCoe φ
    rw [torusDirDeriv_eq_torusDeriv_apply ω (he₀_cd.differentiable (by simp)), he₀_deriv]
    have hder : circleField (circleOrbit (x 0)) = ![-Real.sin (x 0), Real.cos (x 0)] :=
      ((circleOrbit_hasDerivAt_vec (x 0)).unique (circleOrbit_hasDerivAt (x 0))).symm
    rw [← hder]; change (1 : ℝ) • _ = _
    simp [e₀, torusCoe_apply, liftIco_twoPi_coe_of_periodic circleOrbit_periodic (x 0)]
  have hemb : IsEmbeddingOnTorus e₀ := by
    refine ⟨he₀_cd, ?_, ?_⟩
    · intro φ₁ φ₂ h; obtain ⟨x₁, rfl⟩ := surjective_torusCoe φ₁
      obtain ⟨x₂, rfl⟩ := surjective_torusCoe φ₂
      have heq : circleOrbit (x₁ 0) = circleOrbit (x₂ 0) := by
        simpa [e₀, torusCoe_apply, liftIco_twoPi_coe_of_periodic circleOrbit_periodic] using h
      have h0 : Real.cos (x₁ 0) = Real.cos (x₂ 0) := by simpa [circleOrbit] using congrFun heq 0
      have h1 : Real.sin (x₁ 0) = Real.sin (x₂ 0) := by simpa [circleOrbit] using congrFun heq 1
      have hexp : Complex.exp ((x₁ 0 : ℂ) * Complex.I) =
          Complex.exp ((x₂ 0 : ℂ) * Complex.I) := by
        simp only [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, h0, h1]
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
      have him : x₁ 0 = x₂ 0 + (k : ℝ) * (2 * Real.pi) := by
        simpa [Complex.mul_im, Complex.mul_re] using congrArg Complex.im hk
      ext i; fin_cases i; change (x₁ 0 : AddCircle (2 * Real.pi)) = x₂ 0
      rw [QuotientAddGroup.eq_iff_sub_mem, show x₁ 0 - x₂ 0 = (k : ℝ) * (2 * Real.pi) by linarith]
      exact AddSubgroup.mem_zmultiples_iff.2 ⟨k, zsmul_eq_mul _ _⟩
    · intro φ u₁ u₂ h; obtain ⟨x, rfl⟩ := surjective_torusCoe φ
      rw [he₀_deriv, he₀_deriv] at h
      have h0 := congrFun h 0; have h1 := congrFun h 1
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      have hsq := Real.cos_sq_add_sin_sq (x 0)
      have hu0 : u₁ 0 = u₂ 0 := by
        linear_combination -(u₁ 0 - u₂ 0) * hsq - Real.sin (x 0) * h0 + Real.cos (x 0) * h1
      ext i; fin_cases i; exact hu0
  have htrans : IsTransverseSplitting e₀ circleNormalFrame := by
    rw [isTransverseSplitting_iff_existsUnique (by decide : 1 ≤ 2)]
    intro φ v; obtain ⟨x, rfl⟩ := surjective_torusCoe φ
    have hcs : Real.cos (x 0) ^ 2 + Real.sin (x 0) ^ 2 = 1 := Real.cos_sq_add_sin_sq (x 0)
    refine ⟨(fun _ ↦ -Real.sin (x 0) * v 0 + Real.cos (x 0) * v 1,
        fun _ ↦ Real.cos (x 0) * v 0 + Real.sin (x 0) * v 1), ?_, ?_⟩
    · dsimp only; rw [he₀_deriv]
      have hn : circleNormalFrame (torusCoe x)
          (fun _ ↦ Real.cos (x 0) * v 0 + Real.sin (x 0) * v 1) =
          (Real.cos (x 0) * v 0 + Real.sin (x 0) * v 1) • ![Real.cos (x 0), Real.sin (x 0)] := by
        simp [circleNormalFrame, torusCoe_apply, liftIco_twoPi_coe_of_periodic circleOrbit_periodic,
          circleOrbit]
      rw [hn]; refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
        linear_combination v 0 * hcs
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        linear_combination v 1 * hcs
    · rintro ⟨u, w⟩ huw; dsimp only at huw; rw [he₀_deriv] at huw
      have h0 := congrFun huw 0; have h1 := congrFun huw 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, circleNormalFrame, torusCoe_apply,
        liftIco_twoPi_coe_of_periodic circleOrbit_periodic, circleOrbit,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      have hu0 : u 0 = -Real.sin (x 0) * v 0 + Real.cos (x 0) * v 1 := by
        linear_combination -u 0 * hcs - Real.sin (x 0) * h0 + Real.cos (x 0) * h1
      have hw0 : w 0 = Real.cos (x 0) * v 0 + Real.sin (x 0) * v 1 := by
        linear_combination -w 0 * hcs + Real.cos (x 0) * h0 + Real.sin (x 0) * h1
      ext1 <;> ext i <;> fin_cases i <;> first | exact hu0 | exact hw0
  have hpde : ∀ φ : Torus2Pi 1,
      torusDirDeriv ω circleNormalFrame φ + (circleNormalFrame φ).comp circleFloquetOp =
        (fderiv ℝ circleField (e₀ φ)).comp (circleNormalFrame φ) := by
    intro φ; obtain ⟨x, rfl⟩ := surjective_torusCoe φ; refine ContinuousLinearMap.ext fun u ↦ ?_
    have hdirN : torusDirDeriv ω circleNormalFrame (torusCoe x) u =
        u 0 • ![-Real.sin (x 0), Real.cos (x 0)] := by
      have hcomp := (ContinuousLinearMap.smulRightL ℝ (Vec 1) (Vec 2) p0).hasFDerivAt.comp x
        ((circleOrbit_hasDerivAt_vec (x 0)).hasFDerivAt.comp x p0.hasFDerivAt)
      rw [torusDirDeriv_torusCoe ω (hN_cd.differentiable (by simp) _),
        show torusLift circleNormalFrame =
          ⇑(ContinuousLinearMap.smulRightL ℝ (Vec 1) (Vec 2) p0) ∘ circleOrbit ∘ ⇑p0 from hN_lift,
        hcomp.fderiv]
      simp [ω, p0]
    have he0_eq : e₀ (torusCoe x) = circleOrbit (x 0) :=
      liftIco_twoPi_coe_of_periodic circleOrbit_periodic (x 0)
    have hN_eq : circleNormalFrame (torusCoe x) u = u 0 • circleOrbit (x 0) := by
      simp [circleNormalFrame, torusCoe_apply,
        liftIco_twoPi_coe_of_periodic circleOrbit_periodic (x 0)]
    have hL_eq : circleNormalFrame (torusCoe x) (circleFloquetOp u) =
        (-2 * u 0) • circleOrbit (x 0) := by
      simp [circleNormalFrame, circleFloquetOp, torusCoe_apply,
        liftIco_twoPi_coe_of_periodic circleOrbit_periodic (x 0)]
    rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hdirN, he0_eq,
      hN_eq, hL_eq, circleField_fderiv]
    have hsq : Real.cos (x 0) ^ 2 + Real.sin (x 0) ^ 2 = 1 := Real.cos_sq_add_sin_sq (x 0)
    refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · simp only [circleOrbit, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      linear_combination 3 * u 0 * Real.cos (x 0) * hsq
    · simp only [circleOrbit, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      linear_combination 3 * u 0 * Real.sin (x 0) * hsq
  have hflow := (variationalparametrisation he₀_cd hconj hN_cd).2 hpde
  have hhyp : IsHyperbolicLinearMap circleFloquetOp := by
    rw [isHyperbolicLinearMap_iff_det_ne_zero]; intro y
    rw [show complexifyMatrix circleFloquetOp = Matrix.diagonal (fun _ : Fin 1 ↦ (-2 : ℂ)) by
      ext i j; fin_cases i; fin_cases j; simp [complexifyMatrix, circleFloquetOp],
      Matrix.det_fin_one]
    intro h0; have hre := congrArg Complex.re h0; simp at hre
  exact ⟨⟨by decide, hemb, hconj, hN_cd, htrans, hflow⟩, hhyp⟩

end Papers.arxiv_2306_03320

end
