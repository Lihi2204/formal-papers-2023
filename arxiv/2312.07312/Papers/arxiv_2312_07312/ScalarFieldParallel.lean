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

public import PaperLib.Geometry.PseudoRiemannian.ContractedBianchi
public import Papers.arxiv_2312_07312.CosmologicalAnsatz

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Scalar-Field Cosmological Solutions: Vanishing, Parallel, and General Codazzi `S`

Formalization of Sections 3.2.1 (`sec:vanishing-S`), 3.2.2 (`sec:parallel-S`), and general
3.2.3 (`sec:codazzi-S`) together with the potential-shift discussion (`sec:discussion`) of
*Inflationary scenarios in an effective polynomial affine model of gravity* (`arXiv:2312.07312v1`),
under standard Lean axioms.

## Source correspondence

- `aff_inflation.tex`:
  - `eq:our-codazzi` (`aff_inflation.tex:243`), `eq:S-tensor-components` (`:302-304`).
  - `sec:vanishing-S` (`aff_inflation.tex:466-530`): `eq:vanishing-s` (`:472-477`),
    `eq:sol-phi-S0` (`:481`), `eq:sol-g-S0` (`:484`), `eq:sol-phi-g-S0-Ch` (`:500`),
    `eq:vanishing-s-a` (`:517-519`).
  - `sec:parallel-S` (`aff_inflation.tex:531-551`) and `sec:discussion` (`:715-722`):
    `eq:parallel-S-g` (`:535`), `eq:parallel-S-einstein` (`:540`), `eq:klein-gordon` (`:547`),
    cosmological potential shift `Λ = Σ V₀` (`:721`).
  - `sec:codazzi-S` (`aff_inflation.tex:552-566`): `eq:codazzi-S` (`:556-559`), FRW reduction
    (`:563`).

## Formalization Notes

- `eq:vanishing-s-a` (`aff_inflation.tex:519`) prints $\ddot{a} = -2(\dot{a}^2 + \kappa)/a^2$
  with $a^2$ instead of $a$ in the denominator. Disproved at $a(0) = 2$, $\dot{a}(0) = 0$,
  $\kappa = 1$ via $a(t) = 2 \exp(-t^2 / 4)$ (leaving residual $1 \ne 0$ in
  $\dot{g} + gh + 2\kappa$), and repaired to $\ddot{a} = -2(\dot{a}^2 + \kappa)/a$.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold TauCeti Topology

noncomputable section

namespace Papers.arxiv_2312_07312

/-! ### 1. Effective Cosmological Tensor `S` (`eq:our-codazzi`) -/

section EffectiveTensorS

/-- Time-time coefficient `α_S(t) = (-3 (h'(t) + h(t)²) - C φ'(t)²) / V(φ(t))` of the
effective cosmological tensor `S` (`eq:our-codazzi`, `aff_inflation.tex:243, 302`). -/
def scalarFieldAlpha (C : ℝ) (V φ h : ℝ → ℝ) (t : ℝ) : ℝ :=
  (-3 * (deriv h t + h t ^ 2) - C * deriv φ t ^ 2) / V (φ t)

theorem scalarFieldAlpha_def (C : ℝ) (V φ h : ℝ → ℝ) :
    scalarFieldAlpha C V φ h =
      fun t ↦ (-3 * (deriv h t + h t ^ 2) - C * deriv φ t ^ 2) / V (φ t) := by rfl

@[simp, grind =]
theorem scalarFieldAlpha_apply (C : ℝ) (V φ h : ℝ → ℝ) (t : ℝ) :
    scalarFieldAlpha C V φ h t =
      (-3 * (deriv h t + h t ^ 2) - C * deriv φ t ^ 2) / V (φ t) := by rfl

/-- Spatial coefficient `β_S(t) = (g'(t) + g(t) h(t) + 2 κ) / V(φ(t))` of the effective
cosmological tensor `S` (`eq:our-codazzi`, `aff_inflation.tex:243, 304`). -/
def scalarFieldBeta (V φ g h : ℝ → ℝ) (κ t : ℝ) : ℝ :=
  (deriv g t + g t * h t + 2 * κ) / V (φ t)

theorem scalarFieldBeta_def (V φ g h : ℝ → ℝ) (κ : ℝ) :
    scalarFieldBeta V φ g h κ = fun t ↦ (deriv g t + g t * h t + 2 * κ) / V (φ t) := by rfl

@[simp, grind =]
theorem scalarFieldBeta_apply (V φ g h : ℝ → ℝ) (κ t : ℝ) :
    scalarFieldBeta V φ g h κ t = (deriv g t + g t * h t + 2 * κ) / V (φ t) := by rfl

section BilinOnProduct

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [RiemannianBundle (fun y : S ↦ TangentSpace I y)]

/-- Global isotropic homogeneous bilinear form `scalarFieldBilin` on `ℝ × S` representing
`S = (Ric - C dφ ⊗ dφ) / V(φ)` in the `f = 0` cosmological gauge. -/
def scalarFieldBilin (C : ℝ) (V φ g h : ℝ → ℝ) (κ : ℝ) (p : ℝ × S) :
    TangentSpace (𝓘(ℝ).prod I) p →L[ℝ] TangentSpace (𝓘(ℝ).prod I) p →L[ℝ] ℝ :=
  isoHomogBilin (I := I) (scalarFieldAlpha C V φ h) (scalarFieldBeta V φ g h κ) p

theorem scalarFieldBilin_def (C : ℝ) (V φ g h : ℝ → ℝ) (κ : ℝ) :
    scalarFieldBilin (I := I) (S := S) C V φ g h κ =
      isoHomogBilin (I := I) (scalarFieldAlpha C V φ h) (scalarFieldBeta V φ g h κ) := by rfl

@[simp, grind =]
theorem scalarFieldBilin_apply (C : ℝ) (V φ g h : ℝ → ℝ) (κ : ℝ) (p : ℝ × S)
    (v w : TangentSpace (𝓘(ℝ).prod I) p) :
    scalarFieldBilin (I := I) C V φ g h κ p v w =
      scalarFieldAlpha C V φ h p.1 *
        (tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p v).1 *
          tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p w).1) +
      scalarFieldBeta V φ g h κ p.1 *
        inner ℝ (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2 := by
  rw [scalarFieldBilin_def, isoHomogBilin_apply]

theorem scalarFieldBilin_comm (C : ℝ) (V φ g h : ℝ → ℝ) (κ : ℝ) (p : ℝ × S)
    (v w : TangentSpace (𝓘(ℝ).prod I) p) :
    scalarFieldBilin (I := I) C V φ g h κ p v w =
      scalarFieldBilin (I := I) C V φ g h κ p w v :=
  isoHomogBilin_comm (I := I) _ _ p v w

end BilinOnProduct

section MatchCosmologicalRicci

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  [RiemannianBundle (fun y : S ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : S ↦ TangentSpace I y)]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S]
  [RiemannianBundle (fun y : S ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : S ↦ TangentSpace I y)] in
private lemma mvfderiv_comp_fst_scalar {φ : ℝ → ℝ} {p : ℝ × S}
    (hφ : DifferentiableAt ℝ φ p.1) (u : TangentSpace (𝓘(ℝ).prod I) p) :
    mvfderiv (𝓘(ℝ).prod I) (fun q : ℝ × S ↦ φ q.1) p u =
      deriv φ p.1 * tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p u).1 := by
  have hd : HasDerivAt φ (deriv φ p.1) p.1 := hφ.hasDerivAt
  have hfst := HasDerivAt.mvfderiv_comp_fst_apply (J := I) (p := p) hd u
  change mvfderiv (𝓘(ℝ).prod I) (φ ∘ Prod.fst) p u = _
  rw [hfst, smul_eq_mul, mul_comm, tangentSpaceProdEquiv_apply]; rfl

/-- Evaluation of `scalarFieldBilin` as `(Ric_p(u, v) - C dφ_p(u) dφ_p(v)) / V(φ(t))` on
`ℝ × S` for `cosmologicalConn 0 g h`. -/
theorem scalarFieldBilin_eq_ricciTensor_sub {g h φ : ℝ → ℝ} (C : ℝ) (V : ℝ → ℝ)
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) {κ : ℝ} (hdim : Module.finrank ℝ E = 3)
    (hRic : ∀ (y : S) (u v : TangentSpace I y),
      (leviCivitaConnection I S).ricciTensor y u v = 2 * κ * inner ℝ u v)
    {p : ℝ × S} (hφ : DifferentiableAt ℝ φ p.1) (u v : TangentSpace (𝓘(ℝ).prod I) p) :
    let _ := contMDiffCovariantDerivative_cosmologicalConn (I := I) (S := S)
      (f := 0) contDiff_const hg hh
    scalarFieldBilin (I := I) C V φ g h κ p u v =
      ((cosmologicalConn (I := I) (S := S) 0 g h).ricciTensor p u v -
        C * mvfderiv (𝓘(ℝ).prod I) (fun q : ℝ × S ↦ φ q.1) p u *
          mvfderiv (𝓘(ℝ).prod I) (fun q : ℝ × S ↦ φ q.1) p v) / V (φ p.1) := by
  intro _
  rw [scalarFieldBilin_apply, scalarFieldAlpha_apply, scalarFieldBeta_apply,
    ricciTensor_cosmologicalConn_apply hg hh hdim hRic p u v,
    mvfderiv_comp_fst_scalar hφ u, mvfderiv_comp_fst_scalar hφ v]; ring

/-- When `V(φ(t)) ≠ 0`, `V(φ(t)) * scalarFieldBilin` equals `Ric_p - C dφ_p ⊗ dφ_p`. -/
theorem mul_scalarFieldBilin_eq_ricciTensor_sub {g h φ : ℝ → ℝ} (C : ℝ) (V : ℝ → ℝ)
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) {κ : ℝ} (hdim : Module.finrank ℝ E = 3)
    (hRic : ∀ (y : S) (u v : TangentSpace I y),
      (leviCivitaConnection I S).ricciTensor y u v = 2 * κ * inner ℝ u v)
    {p : ℝ × S} (hφ : DifferentiableAt ℝ φ p.1) (hV : V (φ p.1) ≠ 0)
    (u v : TangentSpace (𝓘(ℝ).prod I) p) :
    let _ := contMDiffCovariantDerivative_cosmologicalConn (I := I) (S := S)
      (f := 0) contDiff_const hg hh
    V (φ p.1) * scalarFieldBilin (I := I) C V φ g h κ p u v =
      (cosmologicalConn (I := I) (S := S) 0 g h).ricciTensor p u v -
        C * mvfderiv (𝓘(ℝ).prod I) (fun q : ℝ × S ↦ φ q.1) p u *
          mvfderiv (𝓘(ℝ).prod I) (fun q : ℝ × S ↦ φ q.1) p v := by
  intro _; rw [scalarFieldBilin_eq_ricciTensor_sub C V hg hh hdim hRic hφ u v]
  exact mul_div_cancel₀ _ hV

/-- Matching `scalarFieldBilin` against `codazziTensorS` (`Setup.lean`) on any 4-frame `e`
when `V(φ(t)) ≠ 0`. -/
theorem scalarFieldBilin_eq_codazziTensorS {g h φ : ℝ → ℝ} (C : ℝ) (V : ℝ → ℝ)
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) {κ : ℝ} (hdim : Module.finrank ℝ E = 3)
    (hRic : ∀ (y : S) (u v : TangentSpace I y),
      (leviCivitaConnection I S).ricciTensor y u v = 2 * κ * inner ℝ u v)
    {p : ℝ × S} (hφ : DifferentiableAt ℝ φ p.1) (hV : V (φ p.1) ≠ 0)
    (e : Fin 4 → TangentSpace (𝓘(ℝ).prod I) p) (μ ν : Fin 4) :
    let _ := contMDiffCovariantDerivative_cosmologicalConn (I := I) (S := S)
      (f := 0) contDiff_const hg hh
    scalarFieldBilin (I := I) C V φ g h κ p (e μ) (e ν) =
      codazziTensorS
        (fun a b ↦ (cosmologicalConn (I := I) (S := S) 0 g h).ricciTensor p (e a) (e b))
        (fun a ↦ mvfderiv (𝓘(ℝ).prod I) (fun q : ℝ × S ↦ φ q.1) p (e a))
        C (V (φ p.1)) μ ν := by
  intro _
  rw [codazziTensorS_apply, ← mul_scalarFieldBilin_eq_ricciTensor_sub C V hg hh hdim hRic hφ hV]
  exact (mul_div_cancel_left₀ _ hV).symm

/-- Orthonormal-frame match with `codazziTensorS` (`dphi = ![φ'(t), 0, 0, 0]`) when
`V(φ(t)) ≠ 0`. -/
theorem scalarFieldBilin_eq_codazziTensorS_on_frame {g h φ : ℝ → ℝ} (C : ℝ) (V : ℝ → ℝ)
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) {κ : ℝ} (hdim : Module.finrank ℝ E = 3)
    (hRic : ∀ (y : S) (u v : TangentSpace I y),
      (leviCivitaConnection I S).ricciTensor y u v = 2 * κ * inner ℝ u v)
    {p : ℝ × S} (hφ : DifferentiableAt ℝ φ p.1) (hV : V (φ p.1) ≠ 0)
    (b : OrthonormalBasis (Fin 3) ℝ (TangentSpace I p.2)) (μ ν : Fin 4) :
    let _ := contMDiffCovariantDerivative_cosmologicalConn (I := I) (S := S)
      (f := 0) contDiff_const hg hh
    let e : Fin 4 → TangentSpace (𝓘(ℝ).prod I) p := Fin.cases
      ((tangentSpaceProdEquiv p).symm ((tangentSpaceCastModel 𝓘(ℝ) p.1).symm 1, 0))
      (fun i ↦ (tangentSpaceProdEquiv p).symm (0, b i));
    scalarFieldBilin (I := I) C V φ g h κ p (e μ) (e ν) =
      codazziTensorS
        (fun a b ↦ (cosmologicalConn (I := I) (S := S) 0 g h).ricciTensor p (e a) (e b))
        (Fin.cases (deriv φ p.1) (fun _ ↦ 0)) C (V (φ p.1)) μ ν := by
  intro _ e
  rw [scalarFieldBilin_eq_codazziTensorS C V hg hh hdim hRic hφ hV e μ ν,
    codazziTensorS_apply, codazziTensorS_apply]
  have hd (a : Fin 4) : mvfderiv (𝓘(ℝ).prod I) (fun q : ℝ × S ↦ φ q.1) p (e a) =
      Fin.cases (deriv φ p.1) (fun _ ↦ 0) a := by
    cases a using Fin.cases with
    | zero =>
      have he0 : e 0 = (tangentSpaceProdEquiv p).symm
          ((tangentSpaceCastModel 𝓘(ℝ) p.1).symm 1, 0) := by
        dsimp only [e]; exact Fin.cases_zero
      rw [he0, mvfderiv_comp_fst_scalar hφ, ContinuousLinearEquiv.apply_symm_apply]
      simp only [ContinuousLinearEquiv.apply_symm_apply, Fin.cases_zero, mul_one]
    | succ i =>
      have hei : e i.succ = (tangentSpaceProdEquiv p).symm (0, b i) := by
        dsimp only [e]; exact Fin.cases_succ i
      rw [hei, mvfderiv_comp_fst_scalar hφ, ContinuousLinearEquiv.apply_symm_apply]
      simp only [map_zero, mul_zero, Fin.cases_succ]
  rw [hd μ, hd ν]

end MatchCosmologicalRicci

end EffectiveTensorS

/-! ### 2. Vanishing `S` (`sec:vanishing-S`, `aff_inflation.tex:466-530`) -/

section VanishingS

/-- Field equations (`eq:vanishing-s`, `aff_inflation.tex:472-477`) for `S = 0`:
`-3(h' + h²) - C φ'² = 0` and `g' + g h + 2 κ = 0`. -/
def vanishingSODEs (C κ : ℝ) (φ g h : ℝ → ℝ) (t : ℝ) : Prop :=
  -3 * (deriv h t + h t ^ 2) - C * deriv φ t ^ 2 = 0 ∧ deriv g t + g t * h t + 2 * κ = 0

theorem vanishingSODEs_def (C κ : ℝ) (φ g h : ℝ → ℝ) (t : ℝ) :
    vanishingSODEs C κ φ g h t ↔
      -3 * (deriv h t + h t ^ 2) - C * deriv φ t ^ 2 = 0 ∧
        deriv g t + g t * h t + 2 * κ = 0 := Iff.rfl

@[simp, grind =]
theorem vanishingSODEs_iff (C κ : ℝ) (φ g h : ℝ → ℝ) (t : ℝ) :
    vanishingSODEs C κ φ g h t ↔
      -3 * (deriv h t + h t ^ 2) - C * deriv φ t ^ 2 = 0 ∧
        deriv g t + g t * h t + 2 * κ = 0 := Iff.rfl

section VanishingEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [RiemannianBundle (fun y : S ↦ TangentSpace I y)]

private lemma exists_spatial_nonzero_inner [Nonempty S] (hdim : 1 ≤ Module.finrank ℝ E) :
    ∃ (y : S) (e₂ : TangentSpace I y), inner ℝ e₂ e₂ ≠ 0 := by
  obtain ⟨y⟩ := ‹Nonempty S›
  have hpos : 0 < Module.finrank ℝ (TangentSpace I y) := by
    rw [(tangentSpaceCastModel I y).toLinearEquiv.finrank_eq]; omega
  have _ : Nontrivial (TangentSpace I y) :=
    (Module.finrank_pos_iff (R := ℝ) (M := TangentSpace I y)).mp hpos
  obtain ⟨e₂, he₂⟩ := exists_ne (0 : TangentSpace I y)
  exact ⟨y, e₂, inner_self_ne_zero.mpr he₂⟩

/-- Equivalence between vanishing `scalarFieldBilin` and `vanishingSODEs` (`eq:vanishing-s`)
when `V(φ(t)) ≠ 0` everywhere. -/
theorem scalarFieldBilin_eq_zero_iff_vanishingSODEs [Nonempty S]
    (hdim : 1 ≤ Module.finrank ℝ E) {C κ : ℝ} {V φ g h : ℝ → ℝ}
    (hV : ∀ t, V (φ t) ≠ 0) :
    scalarFieldBilin (I := I) (S := S) C V φ g h κ = 0 ↔
      ∀ t, vanishingSODEs C κ φ g h t := by
  constructor
  · intro hS t
    obtain ⟨y, e₂, he₂⟩ := exists_spatial_nonzero_inner (I := I) (S := S) hdim
    let e₀ : TangentSpace (𝓘(ℝ).prod I) (t, y) :=
      (tangentSpaceProdEquiv (t, y)).symm ((tangentSpaceCastModel 𝓘(ℝ) t).symm 1, 0)
    let s₀ : TangentSpace (𝓘(ℝ).prod I) (t, y) := (tangentSpaceProdEquiv (t, y)).symm (0, e₂)
    have h00 := congrArg (fun B ↦ B e₀ e₀) (congrFun hS (t, y))
    have hii := congrArg (fun B ↦ B s₀ s₀) (congrFun hS (t, y))
    simp only [Pi.zero_apply, zero_apply, scalarFieldBilin_apply, e₀, s₀,
      ContinuousLinearEquiv.apply_symm_apply, map_zero, inner_zero_right, mul_zero, add_zero,
      zero_add, mul_one] at h00 hii
    have hα : scalarFieldAlpha C V φ h t = 0 := h00
    have hβ : scalarFieldBeta V φ g h κ t = 0 := eq_zero_of_ne_zero_of_mul_right_eq_zero he₂ hii
    rw [scalarFieldAlpha_apply, div_eq_zero_iff] at hα
    rw [scalarFieldBeta_apply, div_eq_zero_iff] at hβ
    exact ⟨hα.resolve_right (hV t), hβ.resolve_right (hV t)⟩
  · intro heq; funext p; ext u v; obtain ⟨h1, h2⟩ := heq p.1
    rw [Pi.zero_apply, zero_apply, zero_apply, scalarFieldBilin_apply, scalarFieldAlpha_apply,
      scalarFieldBeta_apply, h1, h2, zero_div, zero_mul, zero_mul, add_zero]

end VanishingEquivalence

section VanishingDegeneracy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  [RiemannianBundle (fun y : S ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : S ↦ TangentSpace I y)]

/-- When `vanishingSODEs` holds (`aff_inflation.tex:468`), all spatial components of the Ricci
tensor vanish: `Ric((0, u₂), w) = 0`. -/
theorem ricciTensor_cosmologicalConn_space_eq_zero_of_vanishingSODEs
    {C κ : ℝ} {φ g h : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hdim : Module.finrank ℝ E = 3)
    (hRic : ∀ (y : S) (u v : TangentSpace I y),
      (leviCivitaConnection I S).ricciTensor y u v = 2 * κ * inner ℝ u v)
    {p : ℝ × S} (hS : vanishingSODEs C κ φ g h p.1)
    (u₂ : TangentSpace I p.2) (w : TangentSpace (𝓘(ℝ).prod I) p) :
    let _ := contMDiffCovariantDerivative_cosmologicalConn (I := I) (S := S)
      (f := 0) contDiff_const hg hh
    (cosmologicalConn (I := I) (S := S) 0 g h).ricciTensor p
      ((tangentSpaceProdEquiv p).symm (0, u₂)) w = 0 := by
  intro _
  rw [ricciTensor_cosmologicalConn_apply hg hh hdim hRic]
  simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero, zero_mul, mul_zero, zero_add]
  rw [hS.2, zero_mul]

/-- Because all spatial components vanish, the Ricci tensor of a vanishing-`S` solution is
degenerate (`aff_inflation.tex:468`) and defines no emergent metric. -/
theorem ricciTensor_cosmologicalConn_not_nondegenerate_of_vanishingSODEs
    {C κ : ℝ} {φ g h : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hdim : Module.finrank ℝ E = 3)
    (hRic : ∀ (y : S) (u v : TangentSpace I y),
      (leviCivitaConnection I S).ricciTensor y u v = 2 * κ * inner ℝ u v)
    {p : ℝ × S} (hS : vanishingSODEs C κ φ g h p.1) :
    let _ := contMDiffCovariantDerivative_cosmologicalConn (I := I) (S := S)
      (f := 0) contDiff_const hg hh
    ¬ ((cosmologicalConn (I := I) (S := S) 0 g h).ricciTensor p).Nondegenerate := by
  intro _ hnd
  have hpos : 0 < Module.finrank ℝ (TangentSpace I p.2) := by
    rw [(tangentSpaceCastModel I p.2).toLinearEquiv.finrank_eq, hdim]; norm_num
  have _ : Nontrivial (TangentSpace I p.2) :=
    (Module.finrank_pos_iff (R := ℝ) (M := TangentSpace I p.2)).mp hpos
  obtain ⟨u₂, hu₂⟩ := exists_ne (0 : TangentSpace I p.2)
  have hu0 : (tangentSpaceProdEquiv p).symm (0, u₂) = 0 := hnd.1 _ fun w ↦
    ricciTensor_cosmologicalConn_space_eq_zero_of_vanishingSODEs hg hh hdim hRic hS u₂ w
  have hu2_0 : u₂ = 0 := by
    have h1 := congrArg (fun z ↦ (tangentSpaceProdEquiv p z).2) hu0
    simpa only [ContinuousLinearEquiv.apply_symm_apply, map_zero, Prod.snd_zero] using h1
  exact hu₂ hu2_0

/-- When `C φ'(t)² ≠ 0`, the Ricci tensor of a vanishing-`S` solution is nevertheless nonzero
at `(t, y)` (`aff_inflation.tex:468`). -/
theorem ricciTensor_cosmologicalConn_ne_zero_of_vanishingSODEs
    {C κ : ℝ} {φ g h : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hdim : Module.finrank ℝ E = 3)
    (hRic : ∀ (y : S) (u v : TangentSpace I y),
      (leviCivitaConnection I S).ricciTensor y u v = 2 * κ * inner ℝ u v)
    {p : ℝ × S} (hS : vanishingSODEs C κ φ g h p.1) (hphi : C * deriv φ p.1 ^ 2 ≠ 0) :
    let _ := contMDiffCovariantDerivative_cosmologicalConn (I := I) (S := S)
      (f := 0) contDiff_const hg hh
    (cosmologicalConn (I := I) (S := S) 0 g h).ricciTensor p ≠ 0 := by
  intro _ hzero
  let e₀ : TangentSpace (𝓘(ℝ).prod I) p :=
    (tangentSpaceProdEquiv p).symm ((tangentSpaceCastModel 𝓘(ℝ) p.1).symm 1, 0)
  have hval := congrArg (fun B ↦ B e₀ e₀) hzero
  rw [ricciTensor_cosmologicalConn_time_time hg hh hdim hRic p 1 1] at hval
  simp only [LinearMap.zero_apply, mul_one] at hval
  exact hphi (by linarith [hS.1])

end VanishingDegeneracy

section ExactSolutionsVanishingS

/-- Verification of `eq:sol-phi-S0` (`aff_inflation.tex:481`) for any antiderivative `Φ` of
`√(h' + h²)` when `C < 0` and `h' + h² ≥ 0`. -/
theorem vanishingSODEs_phi_of_integral {C φ₀ s : ℝ} (hC : C < 0) (hs : s = 1 ∨ s = -1)
    {h Φ : ℝ → ℝ} {t : ℝ} (hh_nonneg : 0 ≤ deriv h t + h t ^ 2)
    (hΦ : HasDerivAt Φ (Real.sqrt (deriv h t + h t ^ 2)) t) :
    let φ : ℝ → ℝ := fun τ ↦ φ₀ + s * Real.sqrt (-3 / C) * Φ τ;
    -3 * (deriv h t + h t ^ 2) - C * deriv φ t ^ 2 = 0 := by
  intro φ
  have hd : HasDerivAt φ (s * Real.sqrt (-3 / C) * Real.sqrt (deriv h t + h t ^ 2)) t := by
    simpa [φ] using (hΦ.const_mul (s * Real.sqrt (-3 / C))).const_add φ₀
  rw [hd.deriv]
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hCneg : 0 ≤ -3 / C := (div_pos_of_neg_of_neg (by norm_num) hC).le
  rw [mul_pow, mul_pow, hs2, one_mul, Real.sq_sqrt hCneg, Real.sq_sqrt hh_nonneg]
  field_simp [hC.ne]; ring

/-- Verification of `eq:sol-g-S0` (`aff_inflation.tex:484`) for any antiderivatives `H_int` of
`h` and `G` of `exp(H_int)`. -/
theorem vanishingSODEs_g_of_integral {κ g₀ : ℝ} {h H_int G : ℝ → ℝ} {t : ℝ}
    (hH : HasDerivAt H_int (h t) t) (hG : HasDerivAt G (Real.exp (H_int t)) t) :
    let g : ℝ → ℝ := fun τ ↦ Real.exp (-H_int τ) * (g₀ - 2 * κ * G τ);
    deriv g t + g t * h t + 2 * κ = 0 := by
  intro g
  have h1 : HasDerivAt (fun τ ↦ Real.exp (-H_int τ)) (-h t * Real.exp (-H_int t)) t := by
    simpa [mul_comm] using hH.neg.exp
  have h2 : HasDerivAt (fun τ ↦ g₀ - 2 * κ * G τ) (-(2 * κ * Real.exp (H_int t))) t := by
    simpa using (hG.const_mul (2 * κ)).const_sub g₀
  rw [(h1.fun_mul h2).deriv]
  dsimp only [g]
  have hexp : Real.exp (-H_int t) * Real.exp (H_int t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination -(2 * κ) * hexp

/-- Combined general integral solution (`eq:sol-phi-S0`, `eq:sol-g-S0`) to `vanishingSODEs`. -/
theorem vanishingSODEs_of_integral {C κ φ₀ g₀ s : ℝ} (hC : C < 0) (hs : s = 1 ∨ s = -1)
    {h H_int Φ G : ℝ → ℝ} (hh_nonneg : ∀ t, 0 ≤ deriv h t + h t ^ 2)
    (hΦ : ∀ t, HasDerivAt Φ (Real.sqrt (deriv h t + h t ^ 2)) t)
    (hH : ∀ t, HasDerivAt H_int (h t) t)
    (hG : ∀ t, HasDerivAt G (Real.exp (H_int t)) t) :
    let φ : ℝ → ℝ := fun τ ↦ φ₀ + s * Real.sqrt (-3 / C) * Φ τ;
    let g : ℝ → ℝ := fun τ ↦ Real.exp (-H_int τ) * (g₀ - 2 * κ * G τ);
    ∀ t, vanishingSODEs C κ φ g h t :=
  fun t ↦ ⟨vanishingSODEs_phi_of_integral hC hs (hh_nonneg t) (hΦ t),
    vanishingSODEs_g_of_integral (hH t) (hG t)⟩

/-- Constant-`h` exact solution `eq:sol-phi-g-S0-Ch` (`aff_inflation.tex:500`):
for `C < 0` and `h₀ ≠ 0`, `φ(t) = φ₀ ± √(-3/C) h₀ t` and `g(t) = g₀ exp(-h₀ t) - 2 κ / h₀`
globally solve `vanishingSODEs`. -/
theorem vanishingSODEs_const_h {C κ φ₀ g₀ h₀ s : ℝ} (hC : C < 0) (hh₀ : h₀ ≠ 0)
    (hs : s = 1 ∨ s = -1) :
    let φ : ℝ → ℝ := fun t ↦ φ₀ + s * Real.sqrt (-3 / C) * h₀ * t;
    let g : ℝ → ℝ := fun t ↦ g₀ * Real.exp (-h₀ * t) - 2 * κ / h₀;
    let h : ℝ → ℝ := fun _ ↦ h₀;
    ∀ t, vanishingSODEs C κ φ g h t := by
  intro φ g h t
  have hdφ : HasDerivAt φ (s * Real.sqrt (-3 / C) * h₀) t := by
    simpa [φ] using ((hasDerivAt_id t).const_mul (s * Real.sqrt (-3 / C) * h₀)).const_add φ₀
  have hhexp : HasDerivAt (fun τ ↦ -h₀ * τ) (-h₀) t := by
    simpa using (hasDerivAt_id t).const_mul (-h₀)
  have hdg : HasDerivAt g (g₀ * (Real.exp (-h₀ * t) * -h₀)) t := by
    simpa [g] using ((hhexp.exp).const_mul g₀).sub_const (2 * κ / h₀)
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hCneg : 0 ≤ -3 / C := (div_pos_of_neg_of_neg (by norm_num) hC).le
  refine ⟨?_, ?_⟩
  · rw [hdφ.deriv, show deriv h t = 0 from deriv_const t h₀, zero_add]
    dsimp only [h]; rw [mul_pow, mul_pow, hs2, one_mul, Real.sq_sqrt hCneg]
    field_simp [hC.ne]; ring
  · rw [hdg.deriv]; dsimp only [g, h]; field_simp [hh₀]; ring

/-- The constant-`h` solution `eq:sol-phi-g-S0-Ch` makes `scalarFieldBilin` vanish identically. -/
theorem scalarFieldBilin_const_h_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
    [RiemannianBundle (fun y : S ↦ TangentSpace I y)] [Nonempty S]
    (hdim : 1 ≤ Module.finrank ℝ E) {C κ φ₀ g₀ h₀ s : ℝ}
    (hC : C < 0) (hh₀ : h₀ ≠ 0) (hs : s = 1 ∨ s = -1)
    {V : ℝ → ℝ} (hV : ∀ t, V (φ₀ + s * Real.sqrt (-3 / C) * h₀ * t) ≠ 0) :
    let φ : ℝ → ℝ := fun t ↦ φ₀ + s * Real.sqrt (-3 / C) * h₀ * t;
    let g : ℝ → ℝ := fun t ↦ g₀ * Real.exp (-h₀ * t) - 2 * κ / h₀;
    let h : ℝ → ℝ := fun _ ↦ h₀;
    scalarFieldBilin (I := I) (S := S) C V φ g h κ = 0 :=
  (scalarFieldBilin_eq_zero_iff_vanishingSODEs hdim hV).2 (vanishingSODEs_const_h hC hh₀ hs)

end ExactSolutionsVanishingS

section FRWVanishingAndErratum

private lemma deriv_frw_h {a : ℝ → ℝ} {t : ℝ} (ha1 : HasDerivAt a (deriv a t) t)
    (ha2 : HasDerivAt (deriv a) (deriv (deriv a) t) t) (ha_ne : a t ≠ 0) :
    deriv (fun τ ↦ deriv a τ / a τ) t + (deriv a t / a t) ^ 2 =
      deriv (deriv a) t / a t := by
  have hd : HasDerivAt (fun τ ↦ deriv a τ / a τ)
      ((deriv (deriv a) t * a t - deriv a t * deriv a t) / a t ^ 2) t :=
    ha2.div ha1 ha_ne
  rw [hd.deriv]; field_simp [ha_ne]; ring

private lemma deriv_frw_g {a : ℝ → ℝ} {t : ℝ} (ha1 : HasDerivAt a (deriv a t) t)
    (ha2 : HasDerivAt (deriv a) (deriv (deriv a) t) t) (ha_ne : a t ≠ 0) :
    deriv (fun τ ↦ a τ * deriv a τ) t + (a t * deriv a t) * (deriv a t / a t) =
      a t * deriv (deriv a) t + 2 * deriv a t ^ 2 := by
  have hd : HasDerivAt (fun τ ↦ a τ * deriv a τ)
      (deriv a t * deriv a t + a t * deriv (deriv a) t) t := ha1.mul ha2
  rw [hd.deriv]; field_simp [ha_ne]; ring

/-- **Sharp FRW repair for `eq:vanishing-s-a` (`aff_inflation.tex:517-519`)**:
under `g = a a'` and `h = a' / a` (`a t ≠ 0`), `vanishingSODEs` holds at `t` iff
`a''(t) = -2 (a'(t)² + κ) / a(t)` (with `a(t)` in the denominator, not `a(t)²`) and
`C φ'(t)² = 6 (a'(t)² + κ) / a(t)²`. -/
theorem vanishingSODEs_frw_iff {C κ : ℝ} {φ a : ℝ → ℝ} {t : ℝ}
    (ha1 : HasDerivAt a (deriv a t) t)
    (ha2 : HasDerivAt (deriv a) (deriv (deriv a) t) t) (ha_ne : a t ≠ 0) :
    vanishingSODEs C κ φ (fun τ ↦ a τ * deriv a τ) (fun τ ↦ deriv a τ / a τ) t ↔
      deriv (deriv a) t = -2 * (deriv a t ^ 2 + κ) / a t ∧
        C * deriv φ t ^ 2 = 6 * (deriv a t ^ 2 + κ) / a t ^ 2 := by
  rw [vanishingSODEs_iff, deriv_frw_h ha1 ha2 ha_ne, deriv_frw_g ha1 ha2 ha_ne]
  constructor
  · rintro ⟨h1, h2⟩
    have ha'' : deriv (deriv a) t = -2 * (deriv a t ^ 2 + κ) / a t := by
      rw [eq_div_iff ha_ne]; linarith
    have hphi : C * deriv φ t ^ 2 = 6 * (deriv a t ^ 2 + κ) / a t ^ 2 := by
      rw [ha''] at h1; field_simp [ha_ne] at h1 ⊢; linarith
    exact ⟨ha'', hphi⟩
  · rintro ⟨ha'', hphi⟩
    refine ⟨?_, ?_⟩
    · rw [ha'', hphi]; field_simp [ha_ne]; ring
    · rw [ha'']; field_simp [ha_ne]; ring

/-- Geometric `frwMetric` characterization of `scalarFieldBilin = 0` (`eq:vanishing-s-a`). -/
theorem scalarFieldBilin_eq_zero_frw_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
    [RiemannianBundle (fun y : S ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : S ↦ TangentSpace I y)] [Nonempty S]
    (hdim : 1 ≤ Module.finrank ℝ E) {C κ : ℝ} {V φ a g h : ℝ → ℝ}
    (hV : ∀ t, V (φ t) ≠ 0) (ha : ContDiff ℝ ∞ a) (ha_ne : ∀ t, a t ≠ 0)
    (hLC : (frwMetric (I := I) (S := S) a ha ha_ne).IsLeviCivitaConnection
      (cosmologicalConn (I := I) (S := S) 0 g h)) :
    scalarFieldBilin (I := I) (S := S) C V φ g h κ = 0 ↔
      ∀ t, deriv (deriv a) t = -2 * (deriv a t ^ 2 + κ) / a t ∧
        C * deriv φ t ^ 2 = 6 * (deriv a t ^ 2 + κ) / a t ^ 2 := by
  have hgh := (frwMetric_isLeviCivitaConnection hdim ha ha_ne).1 hLC
  have hg_eq : g = fun τ ↦ a τ * deriv a τ := funext fun τ ↦ (hgh τ).1
  have hh_eq : h = fun τ ↦ deriv a τ / a τ := funext fun τ ↦ (hgh τ).2
  rw [scalarFieldBilin_eq_zero_iff_vanishingSODEs hdim hV, hg_eq, hh_eq]
  refine forall_congr' fun t ↦ ?_
  have ha' : ContDiff ℝ ∞ (deriv a) := ha.deriv'
  exact vanishingSODEs_frw_iff (ha.contDiffAt.differentiableAt (by simp)).hasDerivAt
    (ha'.contDiffAt.differentiableAt (by simp)).hasDerivAt (ha_ne t)

/-- Whenever `a'(t)² + κ > 0` and `φ'(t) ≠ 0`, any FRW vanishing-`S` solution requires `C > 0`
(`aff_inflation.tex:523`), and when `φ'(t) ≥ 0` it satisfies `eq:vanishing-s-a` (`:517`). -/
theorem pos_C_and_deriv_phi_of_vanishingSODEs_frw {C κ : ℝ} {φ a : ℝ → ℝ} {t : ℝ}
    (ha1 : HasDerivAt a (deriv a t) t)
    (ha2 : HasDerivAt (deriv a) (deriv (deriv a) t) t) (ha_ne : a t ≠ 0)
    (hS : vanishingSODEs C κ φ (fun τ ↦ a τ * deriv a τ) (fun τ ↦ deriv a τ / a τ) t)
    (hpos : 0 < deriv a t ^ 2 + κ) (hphi : deriv φ t ≠ 0) :
    0 < C ∧ (0 ≤ deriv φ t →
      deriv φ t = Real.sqrt (6 / C * ((deriv a t ^ 2 + κ) / a t ^ 2))) := by
  have hfrw := ((vanishingSODEs_frw_iff ha1 ha2 ha_ne).1 hS).2
  have hsq_pos : 0 < deriv φ t ^ 2 := sq_pos_of_ne_zero hphi
  have hrhs_pos : 0 < 6 * (deriv a t ^ 2 + κ) / a t ^ 2 :=
    div_pos (by linarith) (sq_pos_of_ne_zero ha_ne)
  have hC : 0 < C := by
    by_contra hCle; push Not at hCle
    linarith [mul_nonpos_of_nonpos_of_nonneg hCle hsq_pos.le]
  refine ⟨hC, fun hphi_nonneg ↦ ?_⟩
  have hsq : deriv φ t ^ 2 = 6 / C * ((deriv a t ^ 2 + κ) / a t ^ 2) := by
    have hdiv := eq_div_of_mul_eq hC.ne' (by linarith : deriv φ t ^ 2 * C = _)
    rw [hdiv]; ring
  rw [← Real.sqrt_sq hphi_nonneg, hsq]

/-- **Erratum disproof for `eq:vanishing-s-a` (`aff_inflation.tex:519`)**:
for `a(t) = 2 exp(-t² / 4)`, `φ(t) = t / 2`, `C = 6`, `κ = 1`, FRW compatibility and
`vanishingSODEs` hold at `t = 0` with `a(0) = 2, a'(0) = 0`, yet
`a''(0) = -1 ≠ -1 / 2 = -2(a'(0)² + κ) / a(0)²`. -/
theorem erratum_vanishing_s_a_printed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
    [RiemannianBundle (fun y : S ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : S ↦ TangentSpace I y)] [Nonempty S]
    (hdim : 1 ≤ Module.finrank ℝ E) :
    ∃ (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (ha_ne : ∀ t, a t ≠ 0)
      (g h φ : ℝ → ℝ) (C κ : ℝ),
      (frwMetric (I := I) (S := S) a ha ha_ne).IsLeviCivitaConnection
        (cosmologicalConn (I := I) (S := S) 0 g h) ∧
      vanishingSODEs C κ φ g h 0 ∧
      a 0 = 2 ∧ deriv a 0 = 0 ∧ κ = 1 ∧
      deriv (deriv a) 0 ≠ -2 * (deriv a 0 ^ 2 + κ) / a 0 ^ 2 := by
  let a : ℝ → ℝ := fun t ↦ 2 * Real.exp (-t ^ 2 / 4)
  have ha : ContDiff ℝ ∞ a := contDiff_const.mul (contDiff_id.pow 2 |>.neg.div_const 4).exp
  have ha_ne : ∀ t, a t ≠ 0 := fun t ↦ mul_ne_zero two_ne_zero (Real.exp_ne_zero _)
  let g : ℝ → ℝ := fun t ↦ a t * deriv a t
  let h : ℝ → ℝ := fun t ↦ deriv a t / a t
  let φ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t
  have ha_deriv (t : ℝ) : deriv a t = -t * Real.exp (-t ^ 2 / 4) := by
    have hpow : HasDerivAt (fun τ : ℝ ↦ -τ ^ 2 / 4) (-t / 2) t := by
      simpa using (hasDerivAt_pow 2 t).neg.div_const 4 |>.congr_deriv (by ring)
    exact ((hpow.exp).const_mul 2).congr_deriv (by ring) |>.deriv
  have ha_deriv_fun : deriv a = fun t ↦ -t * Real.exp (-t ^ 2 / 4) := funext ha_deriv
  have ha0 : a 0 = 2 := by simp [a]
  have hda0 : deriv a 0 = 0 := by simp [ha_deriv 0]
  have hdda0 : deriv (deriv a) 0 = -1 := by
    rw [ha_deriv_fun]
    have hpow : HasDerivAt (fun τ : ℝ ↦ -τ ^ 2 / 4) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).neg.div_const 4
    have hd2 : HasDerivAt (fun τ : ℝ ↦ -τ * Real.exp (-τ ^ 2 / 4)) (-1) 0 := by
      have hneg : HasDerivAt (fun τ : ℝ ↦ -τ) (-1) 0 := (hasDerivAt_id (0 : ℝ)).fun_neg
      simpa using hneg.fun_mul hpow.exp
    exact hd2.deriv
  have hdphi0 : deriv φ 0 = 1 / 2 := by
    have hd : HasDerivAt φ (1 / 2) 0 := by
      simpa [φ] using (hasDerivAt_id (0 : ℝ)).const_mul (1 / 2 : ℝ)
    exact hd.deriv
  have ha' : ContDiff ℝ ∞ (deriv a) := ha.deriv'
  have hS0 : vanishingSODEs 6 1 φ g h 0 := by
    rw [vanishingSODEs_frw_iff (ha.contDiffAt.differentiableAt (by simp)).hasDerivAt
      (ha'.contDiffAt.differentiableAt (by simp)).hasDerivAt (ha_ne 0),
      ha0, hda0, hdda0, hdphi0]; norm_num
  have hLC :=
    (frwMetric_isLeviCivitaConnection (I := I) (S := S) (g := g) (h := h) hdim ha ha_ne).2
      fun _ ↦ ⟨rfl, rfl⟩
  refine ⟨a, ha, ha_ne, g, h, φ, 6, 1, hLC, hS0, ha0, hda0, rfl, ?_⟩
  rw [ha0, hda0, hdda0]; norm_num

/-- Evaluating the printed equation (`aff_inflation.tex:519`) at `a(0) = 2`, `a'(0) = 0`, `κ = 1`
leaves residual `1 ≠ 0` in `g'(0) + g(0) h(0) + 2 κ`. -/
theorem erratum_vanishing_s_a_residual {a : ℝ → ℝ}
    (ha1 : HasDerivAt a (deriv a 0) 0) (ha2 : HasDerivAt (deriv a) (deriv (deriv a) 0) 0)
    (ha0 : a 0 = 2) (hda0 : deriv a 0 = 0)
    (hprinted : deriv (deriv a) 0 = -2 * (deriv a 0 ^ 2 + 1) / a 0 ^ 2) :
    let g : ℝ → ℝ := fun t ↦ a t * deriv a t;
    let h : ℝ → ℝ := fun t ↦ deriv a t / a t;
    deriv g 0 + g 0 * h 0 + 2 * 1 = 1 := by
  intro g h; rw [deriv_frw_g ha1 ha2 (by rw [ha0]; norm_num), hprinted, ha0, hda0]; norm_num

end FRWVanishingAndErratum

end VanishingS

/-! ### 3. Parallel `S` (`sec:parallel-S`, `aff_inflation.tex:531-551`, `715-722`) -/

section ParallelS

section ManifoldSDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Effective `(0,2)`-tensor `S_x(u, v) = (Ric_x(u, v) - C dφ_x(u) dφ_x(v)) / V(φ(x))`
(`eq:our-codazzi`, `aff_inflation.tex:243`) on any smooth pseudo-Riemannian manifold `(M, g)`. -/
def manifoldS (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (C : ℝ) (V : ℝ → ℝ) (φ : M → ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (1 / V (φ x)) •
    ((g.leviCivitaConnection.ricciTensor x).toContinuousBilinearMap -
      C • (mvfderiv I φ x).smulRight (mvfderiv I φ x))

theorem manifoldS_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (C : ℝ) (V : ℝ → ℝ) (φ : M → ℝ) (x : M) :
    manifoldS g C V φ x =
      (1 / V (φ x)) •
        ((g.leviCivitaConnection.ricciTensor x).toContinuousBilinearMap -
          C • (mvfderiv I φ x).smulRight (mvfderiv I φ x)) := by rfl

@[simp, grind =]
theorem manifoldS_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (C : ℝ) (V : ℝ → ℝ) (φ : M → ℝ) (x : M) (u v : TangentSpace I x) :
    manifoldS g C V φ x u v =
      (g.leviCivitaConnection.ricciTensor x u v - C * mvfderiv I φ x u * mvfderiv I φ x v) /
        V (φ x) := by
  simp only [manifoldS, smul_apply, sub_apply, LinearMap.toContinuousBilinearMap_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]; ring

theorem manifoldS_comm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (C : ℝ) (V : ℝ → ℝ) (φ : M → ℝ) (x : M) (u v : TangentSpace I x) :
    manifoldS g C V φ x u v = manifoldS g C V φ x v u := by
  simp only [manifoldS_apply, g.isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm x u v,
    mul_assoc, mul_comm (mvfderiv I φ x u)]

/-- When `V(φ(x)) ≠ 0`, `S_x = sigma₀ g_x` (`eq:parallel-S-g`, `aff_inflation.tex:535`) iff
`Ric_x(u, v) - C dφ_x(u) dφ_x(v) = (sigma₀ V(φ(x))) g_x(u, v)`. -/
theorem manifoldS_eq_smul_metric_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {C sigma₀ : ℝ} {V : ℝ → ℝ} {φ : M → ℝ} {x : M} (hV : V (φ x) ≠ 0) :
    (∀ u v : TangentSpace I x, manifoldS g C V φ x u v = sigma₀ * g x u v) ↔
      ∀ u v : TangentSpace I x,
        g.leviCivitaConnection.ricciTensor x u v - C * mvfderiv I φ x u * mvfderiv I φ x v =
          (sigma₀ * V (φ x)) * g x u v := by
  refine forall₂_congr fun u v ↦ ?_
  rw [manifoldS_apply, div_eq_iff hV]
  constructor <;> intro h <;> linarith

omit [T2Space M] in
/-- Any bilinear tensor field proportional to `g` by a constant `sigma₀` is parallel for
`g.leviCivitaConnection`. -/
theorem isParallelBilin_of_eq_smul_metric (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {S : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {sigma₀ : ℝ}
    (hS : ∀ (x : M) (u v : TangentSpace I x), S x u v = sigma₀ * g x u v) :
    IsParallelBilin g.leviCivitaConnection S := by
  rw [isParallelBilin_iff]
  have hSeq : S = fun x ↦ sigma₀ • g x := by
    funext x; ext u v; simpa [smul_eq_mul] using hS x u v
  subst hSeq; intro x u v w
  have hdiff : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ (sigma₀ • g y) (σ y) (τ y)) x := fun σ τ hσ hτ ↦
    mdifferentiableAt_const.mul (g.mdifferentiableAt_apply hσ hτ)
  rw [g.leviCivitaConnection.derivBilinearTensor_apply_eq_extend hdiff]
  have hfun : (fun y ↦ (sigma₀ • g y) (extend E v y) (extend E w y)) =
      fun y ↦ sigma₀ * g y (extend E v y) (extend E w y) := by funext y; simp [smul_eq_mul]
  rw [hfun]
  have hgdiff : MDiffAt (fun y ↦ g y (extend E v y) (extend E w y)) x :=
    g.mdifferentiableAt_apply (mdifferentiableAt_extend I E v) (mdifferentiableAt_extend I E w)
  have hd : mvfderiv I (fun y ↦ sigma₀ * g y (extend E v y) (extend E w y)) x u =
      sigma₀ * mvfderiv I (fun y ↦ g y (extend E v y) (extend E w y)) x u := by
    rw [show (fun y ↦ sigma₀ * g y (extend E v y) (extend E w y)) =
        sigma₀ • fun y ↦ g y (extend E v y) (extend E w y) from
      funext fun y ↦ (smul_eq_mul _ _).symm,
      TauCeti.mvfderiv_const_smul_field, smul_apply, smul_eq_mul]
  rw [hd, g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
    (mdifferentiableAt_extend I E v) (mdifferentiableAt_extend I E w) u]
  simp only [extend_apply_self, smul_apply, smul_eq_mul]; ring

/-- `manifoldS` is parallel whenever `manifoldS = sigma₀ g` (`eq:parallel-S-g`). -/
theorem isParallelBilin_manifoldS_of_eq (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {C sigma₀ : ℝ} {V : ℝ → ℝ} {φ : M → ℝ}
    (hS : ∀ (x : M) (u v : TangentSpace I x), manifoldS g C V φ x u v = sigma₀ * g x u v) :
    IsParallelBilin g.leviCivitaConnection (manifoldS g C V φ) :=
  isParallelBilin_of_eq_smul_metric g hS

end ManifoldSDefs

section EinsteinAndKleinGordon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

omit [T2Space M] in
private lemma metricTrace_dphi_smulRight (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (φ : M → ℝ) (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x)
        ((mvfderiv I φ x).toLinearMap.smulRight (mvfderiv I φ x).toLinearMap) =
      g x (lorentzGrad g φ x) (lorentzGrad g φ x) := by
  rw [LinearMap.BilinForm.metricTrace_smulRight, ← g.sharp_eq_metricSharp x]
  change mvfderiv I φ x (g.sharp x (mvfderiv I φ x)) = _
  rw [← lorentzGrad_def, apply_lorentzGrad_apply]

/-- Trace of `Ric_x = C dφ_x ⊗ dφ_x + sigma₀ V(φ(x)) g_x` gives scalar curvature
`R(x) = C g_x(grad φ, grad φ) + (dim E) sigma₀ V(φ(x))`. -/
theorem scalarCurvature_eq_of_ricciTensor_eq (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {C sigma₀ : ℝ} {V : ℝ → ℝ} {φ : M → ℝ} {x : M}
    (hRic : ∀ u v : TangentSpace I x,
      g.leviCivitaConnection.ricciTensor x u v - C * mvfderiv I φ x u * mvfderiv I φ x v =
        (sigma₀ * V (φ x)) * g x u v) :
    g.scalarCurvature g.leviCivitaConnection x =
      C * g x (lorentzGrad g φ x) (lorentzGrad g φ x) +
        (Module.finrank ℝ E : ℝ) * sigma₀ * V (φ x) := by
  let α : Module.Dual ℝ (TangentSpace I x) := (mvfderiv I φ x).toLinearMap
  have hbilin : g.leviCivitaConnection.ricciTensor x =
      C • α.smulRight α + (sigma₀ * V (φ x)) • (g x).toBilinForm := by
    ext u v
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
      ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.coe_coe, smul_eq_mul, α]
    linarith [hRic u v]
  have htr := congrArg ((g x).toBilinForm.metricTrace (g.nondegenerate x)) hbilin
  rw [← g.scalarCurvature_def, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_self, metricTrace_dphi_smulRight g φ x,
    (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq] at htr
  linarith

/-- In 4D (`Module.finrank ℝ E = 4`), `eq:parallel-S-g` (`Ric - C dφ ⊗ dφ = sigma₀ V(φ) g`) is
equivalent to the 4D Einstein equation `eq:parallel-S-einstein` (`aff_inflation.tex:540`). -/
theorem einstein_eq_iff_ricciTensor_eq (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 4) {C sigma₀ : ℝ} {V : ℝ → ℝ} {φ : M → ℝ} {x : M} :
    (∀ u v : TangentSpace I x,
      g.leviCivitaConnection.ricciTensor x u v - C * mvfderiv I φ x u * mvfderiv I φ x v =
        (sigma₀ * V (φ x)) * g x u v) ↔
      ∀ u v : TangentSpace I x,
        g.leviCivitaConnection.ricciTensor x u v -
            (1 / 2 : ℝ) * g.scalarCurvature g.leviCivitaConnection x * g x u v =
          C * (mvfderiv I φ x u * mvfderiv I φ x v -
            (1 / 2 : ℝ) * g x u v * g x (lorentzGrad g φ x) (lorentzGrad g φ x)) -
          sigma₀ * V (φ x) * g x u v := by
  constructor
  · intro hRic u v
    have hsc := scalarCurvature_eq_of_ricciTensor_eq g hRic
    rw [show (Module.finrank ℝ E : ℝ) = 4 by exact_mod_cast hdim] at hsc
    linear_combination hRic u v - ((1 / 2 : ℝ) * g x u v) * hsc
  · intro hEin
    let α : Module.Dual ℝ (TangentSpace I x) := (mvfderiv I φ x).toLinearMap
    have hbilin :
        g.leviCivitaConnection.ricciTensor x -
            ((1 / 2 : ℝ) * g.scalarCurvature g.leviCivitaConnection x) • (g x).toBilinForm =
          C • α.smulRight α -
            ((1 / 2 : ℝ) * C * g x (lorentzGrad g φ x) (lorentzGrad g φ x) +
              sigma₀ * V (φ x)) • (g x).toBilinForm := by
      ext u v
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
        ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.coe_coe, smul_eq_mul, α]
      linarith [hEin u v]
    have htr := congrArg ((g x).toBilinForm.metricTrace (g.nondegenerate x)) hbilin
    rw [LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_sub,
      ← g.scalarCurvature_def, LinearMap.BilinForm.metricTrace_smul,
      LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
      LinearMap.BilinForm.metricTrace_self, metricTrace_dphi_smulRight g φ x,
      (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq] at htr
    rw [show (Module.finrank ℝ E : ℝ) = 4 by exact_mod_cast hdim] at htr
    have hsc : g.scalarCurvature g.leviCivitaConnection x =
        C * g x (lorentzGrad g φ x) (lorentzGrad g φ x) + 4 * sigma₀ * V (φ x) := by linarith
    intro u v; linear_combination hEin u v + ((1 / 2 : ℝ) * g x u v) * hsc

/-- 4D Einstein form `eq:parallel-S-einstein` (`aff_inflation.tex:540`) from
`manifoldS = sigma₀ g` when `V(φ(x)) ≠ 0`. -/
theorem einstein_eq_iff_manifoldS_eq (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 4) {C sigma₀ : ℝ} {V : ℝ → ℝ} {φ : M → ℝ} {x : M}
    (hV : V (φ x) ≠ 0) :
    (∀ u v : TangentSpace I x, manifoldS g C V φ x u v = sigma₀ * g x u v) ↔
      ∀ u v : TangentSpace I x,
        g.leviCivitaConnection.ricciTensor x u v -
            (1 / 2 : ℝ) * g.scalarCurvature g.leviCivitaConnection x * g x u v =
          C * (mvfderiv I φ x u * mvfderiv I φ x v -
            (1 / 2 : ℝ) * g x u v * g x (lorentzGrad g φ x) (lorentzGrad g φ x)) -
          sigma₀ * V (φ x) * g x u v :=
  (manifoldS_eq_smul_metric_iff g hV).trans (einstein_eq_iff_ricciTensor_eq g hdim)

/-- **4D Klein–Gordon identity (`eq:klein-gordon`, `aff_inflation.tex:547`)** via contracted
second Bianchi (`two_mul_divBilin_ricciTensor_eq_mvfderiv_scalarCurvature` /
`trace_hom_sub_swap_ricciOpCLM`): `(C □_g φ(x) - sigma₀ V'(φ(x))) * dφ_x(v) = 0` for all `x, v`.
-/
theorem kleinGordon_mul_mvfderiv_eq_zero_of_ricciTensor_eq
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 4) {C sigma₀ : ℝ} {V : ℝ → ℝ} {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hV : ContDiff ℝ ∞ V)
    (hRic : ∀ (y : M) (u v : TangentSpace I y),
      g.leviCivitaConnection.ricciTensor y u v - C * mvfderiv I φ y u * mvfderiv I φ y v =
        (sigma₀ * V (φ y)) * g y u v)
    (x : M) (v : TangentSpace I x) :
    (C * g.dalembertian φ x - sigma₀ * deriv V (φ x)) * mvfderiv I φ x v = 0 := by
  let ρ : Π y : M, TangentSpace I y := lorentzGrad g φ
  have hρ : CMDiff ∞ (T% ρ) := contMDiff_lorentzGrad g hφ
  let α₁ : M → ℝ := fun _ ↦ C
  let α₂ : M → ℝ := fun y ↦ sigma₀ * V (φ y)
  have hα₂ : ContMDiff I 𝓘(ℝ) ∞ α₂ := contMDiff_const.mul (hV.contMDiff.comp hφ)
  have hQ : ∀ (y : M) (u : TangentSpace I y),
      g.ricciOpCLM y u = (α₁ y * g y u (ρ y)) • ρ y + α₂ y • u := fun y u ↦ by
    refine ((g.eq_ricciOpCLM_iff y u _).2 fun w ↦ ?_).symm
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, α₁, α₂, ρ,
      apply_apply_lorentzGrad, apply_lorentzGrad_apply]
    linarith [hRic y u w]
  have htr1 := g.trace_hom_sub_swap_ricciOpCLM x v
  have htr2 := g.trace_hom_sub_swap_of_rankOne_add_smul contMDiff_const hα₂ hρ hQ x v
  have hsc_fun : g.scalarCurvature g.leviCivitaConnection =
      C • (fun y ↦ g y (ρ y) (ρ y)) + (4 : ℝ) • α₂ := by
    funext y
    rw [scalarCurvature_eq_of_ricciTensor_eq g (hRic y),
      show (Module.finrank ℝ E : ℝ) = 4 by exact_mod_cast hdim]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, α₂, ρ]; ring
  have hρd : MDiffAt (T% ρ) x := (hρ x).mdifferentiableAt (by simp)
  have hφd : MDiffAt φ x := (hφ x).mdifferentiableAt (by simp)
  have hVd : DifferentiableAt ℝ V (φ x) := hV.contDiffAt.differentiableAt (by simp)
  have hgnorm : MDiffAt (fun y ↦ g y (ρ y) (ρ y)) x := g.mdifferentiableAt_apply hρd hρd
  have hα₂d : MDiffAt α₂ x := (hα₂ x).mdifferentiableAt (by simp)
  have hd_gnorm : mvfderiv I (fun y ↦ g y (ρ y) (ρ y)) x v =
      2 * g x (ρ x) (g.leviCivitaConnection ρ x v) := by
    rw [g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq hρd hρd v,
      g.apply_comm x (g.leviCivitaConnection ρ x v) (ρ x)]; ring
  have hd_α₂ : mvfderiv I α₂ x v = sigma₀ * deriv V (φ x) * mvfderiv I φ x v := by
    have hcomp := TauCeti.mvfderiv_comp_apply_of_differentiableAt (hVd.const_mul sigma₀) hφd v
    have hmul : deriv (fun s ↦ sigma₀ * V s) (φ x) = sigma₀ * deriv V (φ x) :=
      (hVd.hasDerivAt.const_mul sigma₀).deriv
    change mvfderiv I ((fun s ↦ sigma₀ * V s) ∘ φ) x v = _
    rw [hcomp, (hVd.const_mul sigma₀).hasDerivAt.hasFDerivAt.fderiv,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, hmul]; ring
  have hdR : mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x v =
      2 * C * g x (ρ x) (g.leviCivitaConnection ρ x v) + 4 * mvfderiv I α₂ x v := by
    rw [hsc_fun, mvfderiv_add (hgnorm.const_smul C) (hα₂d.const_smul (4 : ℝ)), add_apply,
      TauCeti.mvfderiv_const_smul_field, TauCeti.mvfderiv_const_smul_field,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hd_gnorm]; ring
  have hhess : g x v (g.leviCivitaConnection ρ x (ρ x)) =
      g x (ρ x) (g.leviCivitaConnection ρ x v) := by
    have hc := g.apply_leviCivitaConnection_lorentzGrad_comm hφ x v (ρ x)
    dsimp only [ρ] at hc ⊢
    rw [← hc, g.apply_comm x (g.leviCivitaConnection (lorentzGrad g φ) x v) (lorentzGrad g φ x)]
  rw [htr1, hdR, show (Module.finrank ℝ E : ℝ) = 4 by exact_mod_cast hdim] at htr2
  simp only [mvfderiv_const, zero_apply, zero_mul, sub_zero] at htr2
  rw [hhess, show divVec g.leviCivitaConnection ρ x = g.dalembertian φ x from
    (g.dalembertian_def φ x).symm, apply_apply_lorentzGrad g φ x v, hd_α₂] at htr2
  linarith

/-- **4D Klein–Gordon equation from `manifoldS = sigma₀ g`**. -/
theorem kleinGordon_mul_mvfderiv_eq_zero (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 4) {C sigma₀ : ℝ} {V : ℝ → ℝ} {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hV : ContDiff ℝ ∞ V) (hV_ne : ∀ y, V (φ y) ≠ 0)
    (hS : ∀ (y : M) (u v : TangentSpace I y), manifoldS g C V φ y u v = sigma₀ * g y u v)
    (x : M) (v : TangentSpace I x) :
    (C * g.dalembertian φ x - sigma₀ * deriv V (φ x)) * mvfderiv I φ x v = 0 :=
  kleinGordon_mul_mvfderiv_eq_zero_of_ricciTensor_eq g hdim hφ hV
    (fun y ↦ (manifoldS_eq_smul_metric_iff g (hV_ne y)).1 (hS y)) x v

/-- Wherever `mfderiv I 𝓘(ℝ) φ x ≠ 0`, `C □_g φ(x) - sigma₀ V'(φ(x)) = 0` (`eq:klein-gordon`). -/
theorem kleinGordon_eq_zero_of_mfderiv_ne_zero (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 4) {C sigma₀ : ℝ} {V : ℝ → ℝ} {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hV : ContDiff ℝ ∞ V)
    (hRic : ∀ (y : M) (u v : TangentSpace I y),
      g.leviCivitaConnection.ricciTensor y u v - C * mvfderiv I φ y u * mvfderiv I φ y v =
        (sigma₀ * V (φ y)) * g y u v)
    {x : M} (hnd : mfderiv I 𝓘(ℝ) φ x ≠ 0) :
    C * g.dalembertian φ x - sigma₀ * deriv V (φ x) = 0 := by
  have hv : ∃ v : TangentSpace I x, mvfderiv I φ x v ≠ 0 := by
    by_contra h; push Not at h; apply hnd; ext v
    have hv0 := h v; rwa [mvfderiv_apply_eq_mfderiv_apply] at hv0
  obtain ⟨v, hv⟩ := hv
  exact (mul_eq_zero.mp
    (kleinGordon_mul_mvfderiv_eq_zero_of_ricciTensor_eq g hdim hφ hV hRic x v)).resolve_right hv

/-- Potential-shift invariance (`aff_inflation.tex:721`): shifting `V ↦ V + V₀` shifts the
cosmological constant term in `eq:parallel-S-einstein` by `Λ = sigma₀ V₀` while leaving
Klein–Gordon unchanged. -/
theorem kleinGordon_and_einstein_potential_shift
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (C sigma₀ V₀ : ℝ) (V : ℝ → ℝ) (φ : M → ℝ) (x : M) (u v : TangentSpace I x) :
    (C * g.dalembertian φ x - sigma₀ * deriv (fun s ↦ V s + V₀) (φ x) =
      C * g.dalembertian φ x - sigma₀ * deriv V (φ x)) ∧
    ((g.leviCivitaConnection.ricciTensor x u v -
        (1 / 2 : ℝ) * g.scalarCurvature g.leviCivitaConnection x * g x u v =
      C * (mvfderiv I φ x u * mvfderiv I φ x v -
        (1 / 2 : ℝ) * g x u v * g x (lorentzGrad g φ x) (lorentzGrad g φ x)) -
      sigma₀ * (V (φ x) + V₀) * g x u v) ↔
      (g.leviCivitaConnection.ricciTensor x u v -
        (1 / 2 : ℝ) * g.scalarCurvature g.leviCivitaConnection x * g x u v +
        (sigma₀ * V₀) * g x u v =
      C * (mvfderiv I φ x u * mvfderiv I φ x v -
        (1 / 2 : ℝ) * g x u v * g x (lorentzGrad g φ x) (lorentzGrad g φ x)) -
      sigma₀ * V (φ x) * g x u v)) :=
  ⟨by rw [deriv_add_const], ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩

end EinsteinAndKleinGordon

section ProductParallelConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  [RiemannianBundle (fun y : S ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : S ↦ TangentSpace I y)]

/-- Smoothness of `scalarFieldAlpha C V φ h` from smooth `V, φ, h` with `V ∘ φ` nonvanishing. -/
theorem contDiff_scalarFieldAlpha {C : ℝ} {V φ h : ℝ → ℝ}
    (hV : ContDiff ℝ ∞ V) (hφ : ContDiff ℝ ∞ φ) (hh : ContDiff ℝ ∞ h)
    (hV_ne : ∀ t, V (φ t) ≠ 0) :
    ContDiff ℝ ∞ (scalarFieldAlpha C V φ h) := by
  rw [scalarFieldAlpha_def]
  exact ((contDiff_const.mul ((hh.deriv' (n := ∞)).add (hh.pow 2))).sub
    (contDiff_const.mul ((hφ.deriv' (n := ∞)).pow 2))).div (hV.comp hφ) hV_ne

/-- Smoothness of `scalarFieldBeta V φ g h κ` from smooth `V, φ, g, h` with `V ∘ φ`
nonvanishing. -/
theorem contDiff_scalarFieldBeta {κ : ℝ} {V φ g h : ℝ → ℝ}
    (hV : ContDiff ℝ ∞ V) (hφ : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hV_ne : ∀ t, V (φ t) ≠ 0) :
    ContDiff ℝ ∞ (scalarFieldBeta V φ g h κ) := by
  rw [scalarFieldBeta_def]
  exact (((hg.deriv' (n := ∞)).add (hg.mul hh)).add contDiff_const).div (hV.comp hφ) hV_ne

private lemma scalarFieldAlpha_const_of_isParallelBilin [Nonempty S]
    (hdim : 1 ≤ Module.finrank ℝ E) {C κ b₀ : ℝ} {V φ g h : ℝ → ℝ}
    (hV : ContDiff ℝ ∞ V) (hφ : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hV_ne : ∀ t, V (φ t) ≠ 0)
    (hpar : IsParallelBilin (cosmologicalConn (I := I) (S := S) 0 g h)
      (scalarFieldBilin (I := I) C V φ g h κ))
    (hα0 : scalarFieldAlpha C V φ h 0 = -b₀) :
    ∀ t, scalarFieldAlpha C V φ h t = -b₀ := by
  have hα := contDiff_scalarFieldAlpha (C := C) hV hφ hh hV_ne
  have hβ := contDiff_scalarFieldBeta (κ := κ) hV hφ hg hh hV_ne
  have hiff := (isParallelBilin_cosmologicalConn_isoHomogBilin_iff hdim hα hβ).1 hpar
  have hconst := is_const_of_deriv_eq_zero (hα.differentiable (by simp)) (fun t ↦ (hiff t).1)
  intro t; rw [hconst t 0, hα0]

omit [RiemannianBundle (fun y : S ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : S ↦ TangentSpace I y)] in
private lemma ricciTensor_eq_of_isLeviCivitaConnection
    (m : ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod I) (M := ℝ × S))
    (cov : CovariantDerivative (𝓘(ℝ).prod I) (ℝ × E)
      (fun p : ℝ × S ↦ TangentSpace (𝓘(ℝ).prod I) p))
    [ContMDiffCovariantDerivative cov ∞]
    (hLC : m.IsLeviCivitaConnection cov) (p : ℝ × S) :
    m.leviCivitaConnection.ricciTensor p = cov.ricciTensor p := by
  have hu {Y : Π y : ℝ × S, TangentSpace (𝓘(ℝ).prod I) y} {y : ℝ × S}
      (hY : MDiffAt (T% Y) y) (v₀ : TangentSpace (𝓘(ℝ).prod I) y) :
      cov Y y v₀ = m.leviCivitaConnection Y y v₀ :=
    hLC.uniqueness m.isLeviCivitaConnection_leviCivitaConnection hY v₀
  have hcurv (w u v : TangentSpace (𝓘(ℝ).prod I) p) :
      m.leviCivitaConnection.curvatureTensor p w u v = cov.curvatureTensor p w u v := by
    obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq (𝓘(ℝ).prod I) (ℝ × E) ∞ w
    obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq (𝓘(ℝ).prod I) (ℝ × E) ∞ u
    obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq (𝓘(ℝ).prod I) (ℝ × E) ∞ v
    rw [m.leviCivitaConnection.curvatureTensor_apply p hX hY hZ,
      cov.curvatureTensor_apply p hX hY hZ,
      m.leviCivitaConnection.curvatureOperator_apply, cov.curvatureOperator_apply]
    have hZY : (fun y ↦ m.leviCivitaConnection Z y (Y y)) = fun y ↦ cov Z y (Y y) :=
      funext fun y ↦ (hu (Y := Z) ((hZ y).mdifferentiableAt (by simp)) (Y y)).symm
    have hZX : (fun y ↦ m.leviCivitaConnection Z y (X y)) = fun y ↦ cov Z y (X y) :=
      funext fun y ↦ (hu (Y := Z) ((hZ y).mdifferentiableAt (by simp)) (X y)).symm
    have hmZY : MDiffAt (T% (fun y ↦ cov Z y (Y y))) p :=
      (cov.contMDiff_apply hY hZ).mdifferentiableAt (by simp)
    have hmZX : MDiffAt (T% (fun y ↦ cov Z y (X y))) p :=
      (cov.contMDiff_apply hX hZ).mdifferentiableAt (by simp)
    rw [hZY, hZX, ← hu (Y := fun y ↦ cov Z y (Y y)) hmZY (X p),
      ← hu (Y := fun y ↦ cov Z y (X y)) hmZX (Y p),
      ← hu (Y := Z) ((hZ p).mdifferentiableAt (by simp)) (mlieBracket (𝓘(ℝ).prod I) X Y p)]
  ext u v
  rw [m.leviCivitaConnection.ricciTensor_apply, cov.ricciTensor_apply]
  congr 1; ext w; exact hcurv w u v

/-- **Cosmological product reduction for nondegenerate parallel `S` (`aff_inflation.tex:533-549`,
Appendix A)**: if `scalarFieldBilin` is parallel for `cosmologicalConn 0 g h` with
`α_S(0) = -b₀` (`0 < b₀`) and `0 < β_S(t)`, then `a(t) = √(β_S(t) / b₀)` yields
Levi-Civita compatibility with `frwMetric a`, `eq:parallel-S-g` (`manifoldS = b₀ g`), the 4D
Einstein equation `eq:parallel-S-einstein`, and the 4D Klein–Gordon equation `eq:klein-gordon`. -/
theorem parallel_scalarFieldBilin_frw_einstein_and_kleinGordon [Nonempty S]
    (hdim : Module.finrank ℝ E = 3) {C κ b₀ : ℝ} (hb₀ : 0 < b₀)
    {V φ g h : ℝ → ℝ} (hV : ContDiff ℝ ∞ V) (hφ : ContDiff ℝ ∞ φ)
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (hV_ne : ∀ t, V (φ t) ≠ 0)
    (hRic : ∀ (y : S) (u v : TangentSpace I y),
      (leviCivitaConnection I S).ricciTensor y u v = 2 * κ * inner ℝ u v)
    (hpar : IsParallelBilin (cosmologicalConn (I := I) (S := S) 0 g h)
      (scalarFieldBilin (I := I) C V φ g h κ))
    (hα0 : scalarFieldAlpha C V φ h 0 = -b₀)
    (hβ_pos : ∀ t, 0 < scalarFieldBeta V φ g h κ t) :
    let β : ℝ → ℝ := scalarFieldBeta V φ g h κ;
    let a : ℝ → ℝ := fun t ↦ Real.sqrt (β t / b₀);
    have hβ : ContDiff ℝ ∞ β := contDiff_scalarFieldBeta hV hφ hg hh hV_ne;
    have ha : ContDiff ℝ ∞ a := (hβ.div_const b₀).sqrt fun t ↦ (div_pos (hβ_pos t) hb₀).ne';
    have ha_ne : ∀ t, a t ≠ 0 := fun t ↦ (Real.sqrt_pos.mpr (div_pos (hβ_pos t) hb₀)).ne';
    let m := frwMetric (I := I) (S := S) a ha ha_ne;
    let φM : ℝ × S → ℝ := fun q ↦ φ q.1;
    m.IsLeviCivitaConnection (cosmologicalConn (I := I) (S := S) 0 g h) ∧
      (∀ (p : ℝ × S) (u v : TangentSpace (𝓘(ℝ).prod I) p),
        manifoldS m C V φM p u v = b₀ * m p u v) ∧
      (∀ (p : ℝ × S) (u v : TangentSpace (𝓘(ℝ).prod I) p),
        m.leviCivitaConnection.ricciTensor p u v -
            (1 / 2 : ℝ) * m.scalarCurvature m.leviCivitaConnection p * m p u v =
          C * (mvfderiv (𝓘(ℝ).prod I) φM p u * mvfderiv (𝓘(ℝ).prod I) φM p v -
            (1 / 2 : ℝ) * m p u v * m p (lorentzGrad m φM p) (lorentzGrad m φM p)) -
          b₀ * V (φM p) * m p u v) ∧
      (∀ (p : ℝ × S) (v : TangentSpace (𝓘(ℝ).prod I) p),
        (C * m.dalembertian φM p - b₀ * deriv V (φM p)) *
          mvfderiv (𝓘(ℝ).prod I) φM p v = 0) := by
  intro β a hβ ha ha_ne m φM
  have hdim1 : 1 ≤ Module.finrank ℝ E := by rw [hdim]; norm_num
  have hα_const := scalarFieldAlpha_const_of_isParallelBilin hdim1 hV hφ hg hh hV_ne hpar hα0
  have hS_iso : scalarFieldBilin (I := I) (S := S) C V φ g h κ =
      isoHomogBilin (I := I) (fun _ ↦ -b₀) β := by
    funext p; ext u v; simp only [scalarFieldBilin_apply, isoHomogBilin_apply, hα_const p.1]; rfl
  rw [hS_iso] at hpar
  have hLC : m.IsLeviCivitaConnection (cosmologicalConn (I := I) (S := S) 0 g h) :=
    (isParallelBilin_const_pos_iff_frwMetric hdim1 hb₀ hβ hβ_pos).1 hpar
  have := contMDiffCovariantDerivative_cosmologicalConn (I := I) (S := S)
    (f := 0) contDiff_const hg hh
  have hRic_eq (p : ℝ × S) :
      m.leviCivitaConnection.ricciTensor p =
        (cosmologicalConn (I := I) (S := S) 0 g h).ricciTensor p :=
    ricciTensor_eq_of_isLeviCivitaConnection m _ hLC p
  have hmanS (p : ℝ × S) (u v : TangentSpace (𝓘(ℝ).prod I) p) :
      manifoldS m C V φM p u v = b₀ * m p u v := by
    rw [manifoldS_apply, hRic_eq p]
    have hsb := scalarFieldBilin_eq_ricciTensor_sub (I := I) (S := S) C V hg hh hdim hRic
      (hφ.contDiffAt.differentiableAt (by simp)) u v
    change scalarFieldBilin (I := I) C V φ g h κ p u v = _ at hsb
    rw [← hsb, scalarFieldBilin_apply, hα_const p.1, frwMetric_apply]
    have hβ_sq : β p.1 = b₀ * a p.1 ^ 2 := by
      dsimp only [a, β]; rw [Real.sq_sqrt (div_nonneg (hβ_pos p.1).le hb₀.le)]; field_simp [hb₀.ne']
    change (-b₀) * _ + β p.1 * _ = _; rw [hβ_sq]; ring
  have hdim4 : Module.finrank ℝ (ℝ × E) = 4 := by
    rw [Module.finrank_prod, Module.finrank_self, hdim]
  have hφM : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ φM := hφ.contMDiff.comp contMDiff_fst
  have hV_neM : ∀ p : ℝ × S, V (φM p) ≠ 0 := fun p ↦ hV_ne p.1
  exact ⟨hLC, hmanS, fun p ↦ (einstein_eq_iff_manifoldS_eq m hdim4 (hV_neM p)).1 (hmanS p),
    fun p v ↦ kleinGordon_mul_mvfderiv_eq_zero m hdim4 hφM hV hV_neM hmanS p v⟩

/-- General-signature product reduction for nondegenerate parallel `S` (`b₀ ≠ 0`, `β_S ≠ 0`):
yields Levi-Civita compatibility with `isoHomogMetric (-b₀) β_S`, `manifoldS = 1 * m`, and
the 4D Einstein and Klein–Gordon equations. -/
theorem parallel_scalarFieldBilin_isoHomogMetric_einstein_and_kleinGordon [Nonempty S]
    (hdim : Module.finrank ℝ E = 3) {C κ b₀ : ℝ} (hb₀ : b₀ ≠ 0)
    {V φ g h : ℝ → ℝ} (hV : ContDiff ℝ ∞ V) (hφ : ContDiff ℝ ∞ φ)
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (hV_ne : ∀ t, V (φ t) ≠ 0)
    (hRic : ∀ (y : S) (u v : TangentSpace I y),
      (leviCivitaConnection I S).ricciTensor y u v = 2 * κ * inner ℝ u v)
    (hpar : IsParallelBilin (cosmologicalConn (I := I) (S := S) 0 g h)
      (scalarFieldBilin (I := I) C V φ g h κ))
    (hα0 : scalarFieldAlpha C V φ h 0 = -b₀)
    (hβ_ne : ∀ t, scalarFieldBeta V φ g h κ t ≠ 0) :
    let β : ℝ → ℝ := scalarFieldBeta V φ g h κ;
    have hβ : ContDiff ℝ ∞ β := contDiff_scalarFieldBeta hV hφ hg hh hV_ne;
    let m := isoHomogMetric (I := I) (S := S) (fun _ ↦ -b₀) β contDiff_const hβ
      (fun _ ↦ neg_ne_zero.mpr hb₀) hβ_ne;
    let φM : ℝ × S → ℝ := fun q ↦ φ q.1;
    m.IsLeviCivitaConnection (cosmologicalConn (I := I) (S := S) 0 g h) ∧
      (∀ (p : ℝ × S) (u v : TangentSpace (𝓘(ℝ).prod I) p),
        manifoldS m C V φM p u v = 1 * m p u v) ∧
      (∀ (p : ℝ × S) (u v : TangentSpace (𝓘(ℝ).prod I) p),
        m.leviCivitaConnection.ricciTensor p u v -
            (1 / 2 : ℝ) * m.scalarCurvature m.leviCivitaConnection p * m p u v =
          C * (mvfderiv (𝓘(ℝ).prod I) φM p u * mvfderiv (𝓘(ℝ).prod I) φM p v -
            (1 / 2 : ℝ) * m p u v * m p (lorentzGrad m φM p) (lorentzGrad m φM p)) -
          1 * V (φM p) * m p u v) ∧
      (∀ (p : ℝ × S) (v : TangentSpace (𝓘(ℝ).prod I) p),
        (C * m.dalembertian φM p - 1 * deriv V (φM p)) *
          mvfderiv (𝓘(ℝ).prod I) φM p v = 0) := by
  intro β hβ m φM
  have hdim1 : 1 ≤ Module.finrank ℝ E := by rw [hdim]; norm_num
  have hα_const := scalarFieldAlpha_const_of_isParallelBilin hdim1 hV hφ hg hh hV_ne hpar hα0
  have hS_iso : scalarFieldBilin (I := I) (S := S) C V φ g h κ =
      isoHomogBilin (I := I) (fun _ ↦ -b₀) β := by
    funext p; ext u v; simp only [scalarFieldBilin_apply, isoHomogBilin_apply, hα_const p.1]; rfl
  rw [hS_iso] at hpar
  have hLC := (isParallelBilin_const_iff_isLeviCivitaConnection hb₀ hβ hβ_ne).1 hpar
  have := contMDiffCovariantDerivative_cosmologicalConn (I := I) (S := S)
    (f := 0) contDiff_const hg hh
  have hRic_eq (p : ℝ × S) :
      m.leviCivitaConnection.ricciTensor p =
        (cosmologicalConn (I := I) (S := S) 0 g h).ricciTensor p :=
    ricciTensor_eq_of_isLeviCivitaConnection m _ hLC p
  have hmanS (p : ℝ × S) (u v : TangentSpace (𝓘(ℝ).prod I) p) :
      manifoldS m C V φM p u v = 1 * m p u v := by
    rw [manifoldS_apply, hRic_eq p, one_mul]
    have hsb := scalarFieldBilin_eq_ricciTensor_sub (I := I) (S := S) C V hg hh hdim hRic
      (hφ.contDiffAt.differentiableAt (by simp)) u v
    change scalarFieldBilin (I := I) C V φ g h κ p u v = _ at hsb
    rw [← hsb, scalarFieldBilin_apply, hα_const p.1, isoHomogMetric_apply]
  have hdim4 : Module.finrank ℝ (ℝ × E) = 4 := by
    rw [Module.finrank_prod, Module.finrank_self, hdim]
  have hφM : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ φM := hφ.contMDiff.comp contMDiff_fst
  have hV_neM : ∀ p : ℝ × S, V (φM p) ≠ 0 := fun p ↦ hV_ne p.1
  exact ⟨hLC, hmanS, fun p ↦ (einstein_eq_iff_manifoldS_eq m hdim4 (hV_neM p)).1 (hmanS p),
    fun p v ↦ kleinGordon_mul_mvfderiv_eq_zero m hdim4 hφM hV hV_neM hmanS p v⟩

end ProductParallelConnection

section ParallelSWitness

/-- **Non-vacuity 4D witness for parallel `S` (`sec:parallel-S`)**:
on `ℝ × EuclideanSpace ℝ (Fin 3)` with `a(t) = exp(t² / 2)`, `C = -2`, `V(s) = 1 + 3 s²`,
`φ(t, y) = t`, `Σ₀ = 1`, `scalarFieldBilin` is parallel and solves `eq:parallel-S-g`,
`eq:parallel-S-einstein`, and `(-2) □_g φ - V'(φ) = 0`. -/
theorem parallel_scalarField_frw_witness :
    let a : ℝ → ℝ := fun t ↦ Real.exp (t ^ 2 / 2);
    have ha : ContDiff ℝ ∞ a := (contDiff_id.pow 2 |>.div_const 2).exp;
    have ha_ne : ∀ t, a t ≠ 0 := fun _ ↦ Real.exp_ne_zero _;
    let g : ℝ → ℝ := fun t ↦ a t * deriv a t;
    let h : ℝ → ℝ := fun t ↦ deriv a t / a t;
    let φ : ℝ → ℝ := fun t ↦ t;
    let V : ℝ → ℝ := fun s ↦ 1 + 3 * s ^ 2;
    let m := frwMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (S := EuclideanSpace ℝ (Fin 3)) a ha ha_ne;
    let φM : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ := fun q ↦ φ q.1;
    IsParallelBilin (cosmologicalConn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (S := EuclideanSpace ℝ (Fin 3)) 0 g h)
      (scalarFieldBilin (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (-2) V φ g h 0) ∧
    (∀ (p : ℝ × EuclideanSpace ℝ (Fin 3))
        (u v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) p),
      manifoldS m (-2) V φM p u v = 1 * m p u v) ∧
    (∀ (p : ℝ × EuclideanSpace ℝ (Fin 3)),
      (-2 : ℝ) * m.dalembertian φM p - 1 * deriv V (φM p) = 0) := by
  intro a ha ha_ne g h φ V m φM
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (EuclideanSpace ℝ (Fin 3)) (fun y : EuclideanSpace ℝ (Fin 3) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y) :=
    IsContMDiffRiemannianBundle.of_le le_top
  have ha_deriv (t : ℝ) : deriv a t = t * a t := by
    have hp : HasDerivAt (fun τ : ℝ ↦ τ ^ 2 / 2) t t := by
      simpa using (hasDerivAt_pow 2 t).div_const 2
    simpa [a, mul_comm] using hp.exp.deriv
  have hg_eq (t : ℝ) : g t = t * Real.exp (t ^ 2) := by
    simp only [g, ha_deriv, a]; rw [mul_left_comm, ← Real.exp_add]; ring_nf
  have hh_eq (t : ℝ) : h t = t := by
    simp only [h, ha_deriv]; exact mul_div_cancel_right₀ t (ha_ne t)
  have hdg (t : ℝ) : deriv g t = (1 + 2 * t ^ 2) * Real.exp (t ^ 2) := by
    rw [show g = fun τ ↦ τ * Real.exp (τ ^ 2) from funext hg_eq]
    have hp : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hm : HasDerivAt (fun τ : ℝ ↦ τ * Real.exp (τ ^ 2))
        (1 * Real.exp (t ^ 2) + t * (Real.exp (t ^ 2) * (2 * t))) t :=
      (hasDerivAt_id t).mul hp.exp
    exact (hm.congr_deriv (by ring)).deriv
  have hdh (t : ℝ) : deriv h t = 1 := by
    rw [show h = id from funext hh_eq]; exact (hasDerivAt_id t).deriv
  have hdφ (t : ℝ) : deriv φ t = 1 := (hasDerivAt_id t).deriv
  have hα_val (t : ℝ) : scalarFieldAlpha (-2) V φ h t = -1 := by
    rw [scalarFieldAlpha_apply, hdh t, hh_eq t, hdφ t]; dsimp only [V, φ]
    have hpos : 0 < 1 + 3 * t ^ 2 := by positivity
    field_simp [hpos.ne']; ring
  have hβ_val (t : ℝ) : scalarFieldBeta V φ g h 0 t = Real.exp (t ^ 2) := by
    rw [scalarFieldBeta_apply, hdg t, hg_eq t, hh_eq t]; dsimp only [V, φ]
    have hpos : 0 < 1 + 3 * t ^ 2 := by positivity
    field_simp [hpos.ne']; ring
  have hV : ContDiff ℝ ∞ V := contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))
  have hφ : ContDiff ℝ ∞ φ := contDiff_id
  have hg : ContDiff ℝ ∞ g := ha.mul (ha.deriv' (n := ∞))
  have hh : ContDiff ℝ ∞ h := (ha.deriv' (n := ∞)).div ha ha_ne
  have hV_ne : ∀ t, V (φ t) ≠ 0 := fun t ↦ by dsimp only [V, φ]; positivity
  have hpar : IsParallelBilin (cosmologicalConn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (S := EuclideanSpace ℝ (Fin 3)) 0 g h)
      (scalarFieldBilin (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (-2) V φ g h 0) := by
    have hα_fun : scalarFieldAlpha (-2) V φ h = fun _ ↦ -1 := funext hα_val
    have hβ_fun : scalarFieldBeta V φ g h 0 = fun t ↦ Real.exp (t ^ 2) := funext hβ_val
    have hβ_cd : ContDiff ℝ ∞ (fun t : ℝ ↦ Real.exp (t ^ 2)) := (contDiff_id.pow 2).exp
    rw [scalarFieldBilin_def, hα_fun, hβ_fun,
      isParallelBilin_cosmologicalConn_isoHomogBilin_iff
        (by rw [euclidean3_finrank]; norm_num) contDiff_const hβ_cd]
    intro t
    have hp : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    refine ⟨deriv_const t (-1), ?_, ?_⟩
    · rw [hp.exp.deriv, hh_eq t]; ring
    · rw [hh_eq t, hg_eq t]; ring
  have hmain := parallel_scalarFieldBilin_frw_einstein_and_kleinGordon
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (S := EuclideanSpace ℝ (Fin 3))
    euclidean3_finrank one_pos hV hφ hg hh hV_ne euclidean3_ricciTensor hpar
    (hα_val 0) (fun t ↦ by rw [hβ_val t]; exact Real.exp_pos _)
  have ha_eq : (fun t ↦ Real.sqrt (scalarFieldBeta V φ g h 0 t / 1)) = a := by
    funext t; rw [hβ_val t, div_one]; dsimp only [a]
    rw [show Real.exp (t ^ 2) = Real.exp (t ^ 2 / 2) * Real.exp (t ^ 2 / 2) by
      rw [← Real.exp_add]; ring_nf]
    exact Real.sqrt_mul_self (Real.exp_pos _).le
  have hfrw : ∀ {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf_ne : ∀ t, f t ≠ 0)
      (hg : ContDiff ℝ ∞ g) (hg_ne : ∀ t, g t ≠ 0), f = g →
      frwMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (S := EuclideanSpace ℝ (Fin 3))
        f hf hf_ne = frwMetric g hg hg_ne := by
    rintro f _ hf hf_ne hg hg_ne rfl; rfl
  have hm_eq : ∀ ha' ha_ne',
      frwMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (S := EuclideanSpace ℝ (Fin 3))
        (fun t ↦ Real.sqrt (scalarFieldBeta V φ g h 0 t / 1)) ha' ha_ne' = m :=
    fun ha' ha_ne' ↦ hfrw ha' ha_ne' ha ha_ne ha_eq
  refine ⟨hpar, fun p u v ↦ ?_, fun p ↦ ?_⟩
  · simpa only [hm_eq] using hmain.2.1 p u v
  · have hkg := hmain.2.2.2 p
      ((tangentSpaceProdEquiv p).symm ((tangentSpaceCastModel 𝓘(ℝ) p.1).symm 1, 0))
    have hnd : mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) φM p
        ((tangentSpaceProdEquiv p).symm ((tangentSpaceCastModel 𝓘(ℝ) p.1).symm 1, 0)) ≠ 0 := by
      rw [mvfderiv_comp_fst_scalar (hφ.contDiffAt.differentiableAt (by simp)),
        ContinuousLinearEquiv.apply_symm_apply]
      simp [hdφ p.1]
    simpa only [hm_eq] using (mul_eq_zero.mp hkg).resolve_right hnd

end ParallelSWitness

end ParallelS

/-! ### 4. General Codazzi `S` (`sec:codazzi-S`, `aff_inflation.tex:552-566`) -/

section CodazziS

/-- General Codazzi differential equation `eq:codazzi-S` (`aff_inflation.tex:556-559`):
`C V(φ) g φ'² + V(φ)(4 g h² + 2 κ h + 2 g h' - g'') + V'(φ) φ' (g h + 2 κ + g') = 0`. -/
def codazziSODE (C κ : ℝ) (V φ g h : ℝ → ℝ) (t : ℝ) : Prop :=
  C * V (φ t) * g t * deriv φ t ^ 2 +
    V (φ t) * (4 * g t * h t ^ 2 + 2 * κ * h t + 2 * g t * deriv h t - deriv (deriv g) t) +
    deriv V (φ t) * deriv φ t * (g t * h t + 2 * κ + deriv g t) = 0

theorem codazziSODE_def (C κ : ℝ) (V φ g h : ℝ → ℝ) (t : ℝ) :
    codazziSODE C κ V φ g h t ↔
      C * V (φ t) * g t * deriv φ t ^ 2 +
        V (φ t) * (4 * g t * h t ^ 2 + 2 * κ * h t + 2 * g t * deriv h t - deriv (deriv g) t) +
        deriv V (φ t) * deriv φ t * (g t * h t + 2 * κ + deriv g t) = 0 := Iff.rfl

@[simp, grind =]
theorem codazziSODE_iff (C κ : ℝ) (V φ g h : ℝ → ℝ) (t : ℝ) :
    codazziSODE C κ V φ g h t ↔
      C * V (φ t) * g t * deriv φ t ^ 2 +
        V (φ t) * (4 * g t * h t ^ 2 + 2 * κ * h t + 2 * g t * deriv h t - deriv (deriv g) t) +
        deriv V (φ t) * deriv φ t * (g t * h t + 2 * κ + deriv g t) = 0 := Iff.rfl

section CodazziEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  [RiemannianBundle (fun y : S ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : S ↦ TangentSpace I y)]

private lemma deriv_scalarFieldBeta {κ : ℝ} {V φ g h : ℝ → ℝ}
    (hV : ContDiff ℝ ∞ V) (hφ : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hV_ne : ∀ t, V (φ t) ≠ 0) (t : ℝ) :
    deriv (scalarFieldBeta V φ g h κ) t =
      ((deriv (deriv g) t + deriv g t * h t + g t * deriv h t) * V (φ t) -
        (deriv g t + g t * h t + 2 * κ) * (deriv V (φ t) * deriv φ t)) / V (φ t) ^ 2 := by
  have hg' : ContDiff ℝ ∞ (deriv g) := hg.deriv'
  have hg1 : HasDerivAt g (deriv g t) t := (hg.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have hg2 : HasDerivAt (deriv g) (deriv (deriv g) t) t :=
    (hg'.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have hh1 : HasDerivAt h (deriv h t) t := (hh.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have hφ1 : HasDerivAt φ (deriv φ t) t := (hφ.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have hV1 : HasDerivAt V (deriv V (φ t)) (φ t) :=
    (hV.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have hnum : HasDerivAt (fun τ ↦ deriv g τ + g τ * h τ + 2 * κ)
      (deriv (deriv g) t + (deriv g t * h t + g t * deriv h t)) t :=
    (hg2.fun_add (hg1.fun_mul hh1)).add_const (2 * κ)
  have hden : HasDerivAt (fun τ ↦ V (φ τ)) (deriv V (φ t) * deriv φ t) t := hV1.comp t hφ1
  rw [scalarFieldBeta_def]
  simpa only [add_assoc] using (hnum.fun_div hden (hV_ne t)).deriv

/-- **Codazzi equivalence (`sec:codazzi-S`, `eq:codazzi-S`)**: when `V(φ(t)) ≠ 0`,
`scalarFieldBilin` is a Codazzi tensor for `cosmologicalConn 0 g h` iff
`codazziSODE C κ V φ g h t` holds for all `t`. -/
theorem isCodazziBilin_scalarFieldBilin_iff [Nonempty S]
    (hdim : 1 ≤ Module.finrank ℝ E) {C κ : ℝ} {V φ g h : ℝ → ℝ}
    (hV : ContDiff ℝ ∞ V) (hφ : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hV_ne : ∀ t, V (φ t) ≠ 0) :
    IsCodazziBilin (cosmologicalConn (I := I) (S := S) 0 g h)
        (scalarFieldBilin (I := I) C V φ g h κ) ↔
      ∀ t, codazziSODE C κ V φ g h t := by
  have hα := contDiff_scalarFieldAlpha (C := C) hV hφ hh hV_ne
  have hβ := contDiff_scalarFieldBeta (κ := κ) hV hφ hg hh hV_ne
  rw [scalarFieldBilin_def, isCodazziBilin_cosmologicalConn_isoHomogBilin_iff hdim hα hβ]
  refine forall_congr' fun t ↦ ?_
  rw [deriv_scalarFieldBeta hV hφ hg hh hV_ne t, scalarFieldBeta_apply, scalarFieldAlpha_apply,
    codazziSODE_iff]
  have hV2 : V (φ t) ^ 2 ≠ 0 := pow_ne_zero 2 (hV_ne t)
  constructor
  · intro ht
    have hmul := congrArg (fun x ↦ -(V (φ t) ^ 2) * x) ht
    rw [mul_zero] at hmul; rw [← hmul]; field_simp [hV_ne t]; ring
  · intro hcod
    have hdiv : -(V (φ t) ^ 2) * (
        ((deriv (deriv g) t + deriv g t * h t + g t * deriv h t) * V (φ t) -
          (deriv g t + g t * h t + 2 * κ) * (deriv V (φ t) * deriv φ t)) / V (φ t) ^ 2 -
        h t * ((deriv g t + g t * h t + 2 * κ) / V (φ t)) +
        g t * ((-3 * (deriv h t + h t ^ 2) - C * deriv φ t ^ 2) / V (φ t))) = 0 := by
      rw [← hcod]; field_simp [hV_ne t]; ring
    exact (mul_eq_zero.mp hdiv).resolve_left (neg_ne_zero.mpr hV2)

end CodazziEquivalence

section FRWCodazzi

/-- FRW specialization of `codazziSODE` (`aff_inflation.tex:563`): under `g = a a'` and
`h = a' / a`, `codazziSODE` reduces to
`C V(φ) a a' φ'² + V(φ)(2 a' (a'² + κ) / a - a' a'' - a a''') + V'(φ) φ' (a a'' + 2 a'² + 2 κ) = 0`.
-/
theorem codazziSODE_frw_iff {C κ : ℝ} {V φ a : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (ha_ne : ∀ t, a t ≠ 0) (t : ℝ) :
    codazziSODE C κ V φ (fun τ ↦ a τ * deriv a τ) (fun τ ↦ deriv a τ / a τ) t ↔
      C * V (φ t) * a t * deriv a t * deriv φ t ^ 2 +
        V (φ t) * (2 * deriv a t * (deriv a t ^ 2 + κ) / a t -
          deriv a t * deriv (deriv a) t - a t * deriv (deriv (deriv a)) t) +
        deriv V (φ t) * deriv φ t * (a t * deriv (deriv a) t + 2 * deriv a t ^ 2 + 2 * κ) = 0 := by
  have ha' : ContDiff ℝ ∞ (deriv a) := ha.deriv'
  have ha'' : ContDiff ℝ ∞ (deriv (deriv a)) := ha'.deriv'
  have ha1 (τ : ℝ) : HasDerivAt a (deriv a τ) τ :=
    (ha.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have ha2 (τ : ℝ) : HasDerivAt (deriv a) (deriv (deriv a) τ) τ :=
    (ha'.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have ha3 : HasDerivAt (deriv (deriv a)) (deriv (deriv (deriv a)) t) t :=
    (ha''.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have hdg_fun : deriv (fun τ ↦ a τ * deriv a τ) =
      fun τ ↦ deriv a τ * deriv a τ + a τ * deriv (deriv a) τ :=
    funext fun τ ↦ ((ha1 τ).fun_mul (ha2 τ)).deriv
  have hdg2 : deriv (deriv (fun τ ↦ a τ * deriv a τ)) t =
      3 * deriv a t * deriv (deriv a) t + a t * deriv (deriv (deriv a)) t := by
    rw [hdg_fun]
    have hd : HasDerivAt (fun τ ↦ deriv a τ * deriv a τ + a τ * deriv (deriv a) τ)
        (deriv (deriv a) t * deriv a t + deriv a t * deriv (deriv a) t +
          (deriv a t * deriv (deriv a) t + a t * deriv (deriv (deriv a)) t)) t :=
      ((ha2 t).fun_mul (ha2 t)).fun_add ((ha1 t).fun_mul ha3)
    rw [hd.deriv]; ring
  have hdg1 : deriv (fun τ ↦ a τ * deriv a τ) t =
      deriv a t * deriv a t + a t * deriv (deriv a) t := congrFun hdg_fun t
  have hdh1 : deriv (fun τ ↦ deriv a τ / a τ) t =
      (deriv (deriv a) t * a t - deriv a t * deriv a t) / a t ^ 2 :=
    ((ha2 t).fun_div (ha1 t) (ha_ne t)).deriv
  rw [codazziSODE_iff, hdg2, hdg1, hdh1]
  have hident :
      C * V (φ t) * (a t * deriv a t) * deriv φ t ^ 2 +
        V (φ t) * (4 * (a t * deriv a t) * (deriv a t / a t) ^ 2 +
          2 * κ * (deriv a t / a t) +
          2 * (a t * deriv a t) *
            ((deriv (deriv a) t * a t - deriv a t * deriv a t) / a t ^ 2) -
          (3 * deriv a t * deriv (deriv a) t + a t * deriv (deriv (deriv a)) t)) +
        deriv V (φ t) * deriv φ t *
          ((a t * deriv a t) * (deriv a t / a t) + 2 * κ +
            (deriv a t * deriv a t + a t * deriv (deriv a) t)) =
      C * V (φ t) * a t * deriv a t * deriv φ t ^ 2 +
        V (φ t) * (2 * deriv a t * (deriv a t ^ 2 + κ) / a t -
          deriv a t * deriv (deriv a) t - a t * deriv (deriv (deriv a)) t) +
        deriv V (φ t) * deriv φ t * (a t * deriv (deriv a) t + 2 * deriv a t ^ 2 + 2 * κ) := by
    field_simp [ha_ne t]; ring
  rw [hident]

/-- Geometric FRW equivalence for Codazzi `scalarFieldBilin` (`aff_inflation.tex:563`). -/
theorem isCodazziBilin_scalarFieldBilin_frw_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
    [RiemannianBundle (fun y : S ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : S ↦ TangentSpace I y)] [Nonempty S]
    (hdim : 1 ≤ Module.finrank ℝ E) {C κ : ℝ} {V φ a g h : ℝ → ℝ}
    (hV : ContDiff ℝ ∞ V) (hφ : ContDiff ℝ ∞ φ) (ha : ContDiff ℝ ∞ a)
    (ha_ne : ∀ t, a t ≠ 0) (hV_ne : ∀ t, V (φ t) ≠ 0)
    (hLC : (frwMetric (I := I) (S := S) a ha ha_ne).IsLeviCivitaConnection
      (cosmologicalConn (I := I) (S := S) 0 g h)) :
    IsCodazziBilin (cosmologicalConn (I := I) (S := S) 0 g h)
        (scalarFieldBilin (I := I) C V φ g h κ) ↔
      ∀ t, C * V (φ t) * a t * deriv a t * deriv φ t ^ 2 +
        V (φ t) * (2 * deriv a t * (deriv a t ^ 2 + κ) / a t -
          deriv a t * deriv (deriv a) t - a t * deriv (deriv (deriv a)) t) +
        deriv V (φ t) * deriv φ t * (a t * deriv (deriv a) t + 2 * deriv a t ^ 2 + 2 * κ) = 0 := by
  have hgh := (frwMetric_isLeviCivitaConnection hdim ha ha_ne).1 hLC
  have hg_eq : g = fun τ ↦ a τ * deriv a τ := funext fun τ ↦ (hgh τ).1
  have hh_eq : h = fun τ ↦ deriv a τ / a τ := funext fun τ ↦ (hgh τ).2
  have hg : ContDiff ℝ ∞ g := by rw [hg_eq]; exact ha.mul (ha.deriv' (n := ∞))
  have hh : ContDiff ℝ ∞ h := by rw [hh_eq]; exact (ha.deriv' (n := ∞)).div ha ha_ne
  rw [isCodazziBilin_scalarFieldBilin_iff hdim hV hφ hg hh hV_ne, hg_eq, hh_eq]
  exact forall_congr' fun t ↦ codazziSODE_frw_iff ha ha_ne t

/-- **Non-vacuity witness for proper Codazzi `S`**:
for `a(t) = exp(t)`, `κ = 0`, `C = -3`, `V(s) = exp(s)`, `φ(t) = t`, `scalarFieldBilin` is
Codazzi (`codazziSODE` holds globally) while failing to be parallel. -/
theorem proper_codazzi_scalarFieldBilin_witness
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
    [RiemannianBundle (fun y : S ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : S ↦ TangentSpace I y)] [Nonempty S]
    (hdim : 1 ≤ Module.finrank ℝ E) :
    let a : ℝ → ℝ := Real.exp;
    let g : ℝ → ℝ := fun t ↦ a t * deriv a t;
    let h : ℝ → ℝ := fun t ↦ deriv a t / a t;
    let V : ℝ → ℝ := Real.exp;
    let φ : ℝ → ℝ := id;
    (∀ t, codazziSODE (-3) 0 V φ g h t) ∧
      IsCodazziBilin (cosmologicalConn (I := I) (S := S) 0 g h)
        (scalarFieldBilin (I := I) (-3) V φ g h 0) ∧
      ¬ IsParallelBilin (cosmologicalConn (I := I) (S := S) 0 g h)
        (scalarFieldBilin (I := I) (-3) V φ g h 0) := by
  intro a g h V φ
  have ha_deriv (t : ℝ) : deriv a t = Real.exp t := (Real.hasDerivAt_exp t).deriv
  have hg_eq (t : ℝ) : g t = Real.exp (2 * t) := by
    simp only [g, a, ha_deriv, ← Real.exp_add]; ring_nf
  have hh_eq (t : ℝ) : h t = 1 := by simp only [h, a, ha_deriv, div_self (Real.exp_ne_zero t)]
  have hdg1 (t : ℝ) : deriv g t = 2 * Real.exp (2 * t) := by
    rw [show g = fun τ ↦ Real.exp (2 * τ) from funext hg_eq]
    have hm : HasDerivAt (fun τ : ℝ ↦ 2 * τ) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    exact (hm.exp.congr_deriv (by ring)).deriv
  have hdg2 (t : ℝ) : deriv (deriv g) t = 4 * Real.exp (2 * t) := by
    rw [show deriv g = fun τ ↦ 2 * Real.exp (2 * τ) from funext hdg1]
    have hm : HasDerivAt (fun τ : ℝ ↦ 2 * τ) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    exact ((hm.exp).const_mul 2).congr_deriv (by ring) |>.deriv
  have hdh1 (t : ℝ) : deriv h t = 0 := by
    rw [show h = fun _ ↦ (1 : ℝ) from funext hh_eq]; exact deriv_const t 1
  have hdφ (t : ℝ) : deriv φ t = 1 := (hasDerivAt_id t).deriv
  have hV : ContDiff ℝ ∞ V := Real.contDiff_exp
  have hφ : ContDiff ℝ ∞ φ := contDiff_id
  have hg : ContDiff ℝ ∞ g := Real.contDiff_exp.mul (Real.contDiff_exp.deriv' (n := ∞))
  have hh : ContDiff ℝ ∞ h :=
    (Real.contDiff_exp.deriv' (n := ∞)).div Real.contDiff_exp Real.exp_ne_zero
  have hV_ne : ∀ t, V (φ t) ≠ 0 := fun t ↦ Real.exp_ne_zero t
  have hcodODE : ∀ t, codazziSODE (-3) 0 V φ g h t := fun t ↦ by
    rw [codazziSODE_iff, hg_eq t, hh_eq t, hdg1 t, hdg2 t, hdh1 t, hdφ t]
    dsimp only [V, φ, id_eq]; rw [Real.deriv_exp]; ring
  have hcod := (isCodazziBilin_scalarFieldBilin_iff (I := I) (S := S)
    hdim hV hφ hg hh hV_ne).2 hcodODE
  have hnpar : ¬ IsParallelBilin (cosmologicalConn (I := I) (S := S) 0 g h)
      (scalarFieldBilin (I := I) (-3) V φ g h 0) := by
    intro hpar
    have hα := contDiff_scalarFieldAlpha (C := -3) hV hφ hh hV_ne
    have hβ := contDiff_scalarFieldBeta (κ := 0) hV hφ hg hh hV_ne
    rw [scalarFieldBilin_def] at hpar
    have h0 := ((isParallelBilin_cosmologicalConn_isoHomogBilin_iff (I := I) (S := S)
      hdim hα hβ).1 hpar 0).2.1
    have hβ_eq : scalarFieldBeta V φ g h 0 = fun t ↦ 3 * Real.exp t := by
      funext t; rw [scalarFieldBeta_apply, hdg1 t, hg_eq t, hh_eq t]; dsimp only [V, φ, id_eq]
      rw [show Real.exp (2 * t) = Real.exp t * Real.exp t by rw [← Real.exp_add]; ring_nf]
      field_simp [Real.exp_ne_zero t]; ring
    rw [hβ_eq, hh_eq 0] at h0
    have hd3 : HasDerivAt (fun t : ℝ ↦ 3 * Real.exp t) 3 0 := by
      simpa using (Real.hasDerivAt_exp 0).const_mul 3
    rw [hd3.deriv] at h0; norm_num at h0
  exact ⟨hcodODE, hcod, hnpar⟩

end FRWCodazzi

end CodazziS

end Papers.arxiv_2312_07312
