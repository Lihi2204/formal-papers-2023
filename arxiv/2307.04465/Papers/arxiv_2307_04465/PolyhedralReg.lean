module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Comăneci, "Tropical convexity in
   location problems", arXiv:2307.04465, https://arxiv.org/abs/2307.04465, DOI:
   https://doi.org/10.1007/s00186-024-00869-w. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.PositivelyHomogeneousGauge
public import TauCeti.Analysis.Convex.Subdifferential

import PaperLib.Analysis.Convex.FenchelRockafellar
import PaperLib.Analysis.Convex.MaxAffineEnvelope
import PaperLib.Optimization.Minimax.CompactDanskinSubdiff
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Regularization of Polyhedral Tropical Location Problems (`arXiv:2307.04465v1`)

Formalization of Subsection 5.2 and Appendix A
(`Convex analysis on \mathbb{T}^n`, and `\label{rmk:quantLambda}`)
of Andrei Comăneci, *Tropical convexity in location problems* (`arXiv:2307.04465v1`,
`main.tex`), proved under standard Lean axioms:

1. **Polyhedral convex functions, gauge-linear growth, and exact regularization**:
   `Papers.arxiv_2307_04465.IsPolyhedralAffineMax`,
   `Papers.arxiv_2307_04465.IsPolyhedralConvexFun`,
   `Papers.arxiv_2307_04465.HasGaugeLinearGrowth` and global Lipschitz equivalence
   (`Papers.arxiv_2307_04465.hasGaugeLinearGrowth_iff_exists_lipschitzWith`), subdifferential
   optimality, and exact regularization
   (`Papers.arxiv_2307_04465.exists_pos_forall_isMinOn_of_isMinOn_add_smul`,
   `Papers.arxiv_2307_04465.exists_pos_forall_isMinOn_of_hasGaugeLinearGrowth`, and
   `Papers.arxiv_2307_04465.exists_pos_forall_isMinOn_of_isPolyhedralAffineMax`).
2. **Dual gauges and quantitative threshold**: `Papers.arxiv_2307_04465.dualGauge`,
   subgradient bounds (`Papers.arxiv_2307_04465.dualGauge_le_of_mem_subdifferential`), and
   `Papers.arxiv_2307_04465.isMinOn_of_lt_dualGauge_sInf`.

## Main declarations

* `Papers.arxiv_2307_04465.IsPolyhedralAffineMax` (`_def`, `_iff`, `.convexOn`, `.add`,
  `.const_mul`, `.finset_sum`, `.comp_linearMap`, `isPolyhedralAffineMax_comp_linearEquiv_iff`),
  `Papers.arxiv_2307_04465.IsPolyhedralConvexFun` (`_def`, `_iff`, `.isPolyhedralAffineMax`,
  `isPolyhedralAffineMax_iff_isPolyhedralConvexFun`, `.convexOn`, `.continuous`),
  `Papers.arxiv_2307_04465.HasGaugeLinearGrowth` (`_def`, `_iff`,
  `hasGaugeLinearGrowth_comp_linearEquiv_iff`, `hasGaugeLinearGrowth_of_lipschitzWith`,
  `exists_lipschitzWith_of_convexOn_of_hasGaugeLinearGrowth`,
  `hasGaugeLinearGrowth_iff_exists_lipschitzWith`).
* `Papers.arxiv_2307_04465.isMinOn_univ_iff_zero_mem_subdifferential`,
  `Papers.arxiv_2307_04465.norm_le_of_mem_subdifferential_of_lipschitzWith`,
  `Papers.arxiv_2307_04465.exists_pos_forall_isMinOn_of_isMinOn_add_smul`,
  `Papers.arxiv_2307_04465.exists_pos_forall_isMinOn_of_hasGaugeLinearGrowth`,
  `Papers.arxiv_2307_04465.exists_pos_forall_isMinOn_of_isPolyhedralAffineMax`,
  `Papers.arxiv_2307_04465.exists_pos_forall_isMinOn_of_isPolyhedralAffineMax_growth`.
* `Papers.arxiv_2307_04465.dualGauge` (`_def`, `_nonneg`, `_smul`,
  `isGauge_dualGauge_of_isBounded`, `dualGauge_pos_of_ne_zero`,
  `dualGauge_le_of_mem_subdifferential`, `isMinOn_of_lt_dualGauge_sInf`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.04465v1`):
* Subsection 5.2 (`\label{prop:exactRegSol}`, lines 1060–1069):
  `Papers.arxiv_2307_04465.HasGaugeLinearGrowth`,
  `Papers.arxiv_2307_04465.hasGaugeLinearGrowth_iff_exists_lipschitzWith`,
  `Papers.arxiv_2307_04465.exists_pos_forall_isMinOn_of_hasGaugeLinearGrowth`,
  `Papers.arxiv_2307_04465.exists_pos_forall_isMinOn_of_isPolyhedralAffineMax_growth`.
* Appendix A (`\label{prop:minimaRegLips}`, lines 1410–1479):
  `Papers.arxiv_2307_04465.IsPolyhedralConvexFun`,
  `Papers.arxiv_2307_04465.isMinOn_univ_iff_zero_mem_subdifferential`,
  `Papers.arxiv_2307_04465.norm_le_of_mem_subdifferential_of_lipschitzWith`,
  `Papers.arxiv_2307_04465.exists_pos_forall_isMinOn_of_isMinOn_add_smul`;
  (`\label{rmk:quantLambda}`, lines 1480–1490): `Papers.arxiv_2307_04465.dualGauge`,
  `Papers.arxiv_2307_04465.dualGauge_le_of_mem_subdifferential`,
  `Papers.arxiv_2307_04465.isMinOn_of_lt_dualGauge_sInf`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_04465

open Filter Set Topology Convex
open scoped BigOperators NNReal Pointwise RealInnerProductSpace

/-! ### 1. Polyhedral Convex Functions, Sub-Linear Growth, and Exact Regularization -/

section PolyhedralAffineMax

variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']

/-- A function `h : E → ℝ` is a polyhedral affine maximum if it is the pointwise maximum of a
finite nonempty family of affine functions `x ↦ ℓ i x + b i`. -/
def IsPolyhedralAffineMax (h : E → ℝ) : Prop :=
  ∃ (m : ℕ) (ℓ : Fin (m + 1) → (E →ₗ[ℝ] ℝ)) (b : Fin (m + 1) → ℝ),
    ∀ x, h x = Finset.univ.sup' Finset.univ_nonempty fun i ↦ ℓ i x + b i

/-- Definitional expansion of `Papers.arxiv_2307_04465.IsPolyhedralAffineMax`. -/
theorem isPolyhedralAffineMax_def (h : E → ℝ) : IsPolyhedralAffineMax h =
    (∃ (m : ℕ) (ℓ : Fin (m + 1) → (E →ₗ[ℝ] ℝ)) (b : Fin (m + 1) → ℝ),
      ∀ x, h x = Finset.univ.sup' Finset.univ_nonempty fun i ↦ ℓ i x + b i) := by rfl

@[simp, grind =]
theorem isPolyhedralAffineMax_iff {h : E → ℝ} : IsPolyhedralAffineMax h ↔
    ∃ (m : ℕ) (ℓ : Fin (m + 1) → (E →ₗ[ℝ] ℝ)) (b : Fin (m + 1) → ℝ),
      ∀ x, h x = Finset.univ.sup' Finset.univ_nonempty fun i ↦ ℓ i x + b i := Iff.rfl

/-- Every polyhedral affine maximum is globally convex on `E`. -/
theorem IsPolyhedralAffineMax.convexOn {h : E → ℝ} (hh : IsPolyhedralAffineMax h) :
    ConvexOn ℝ Set.univ h := by
  obtain ⟨m, ℓ, b, hrepr⟩ := hh; refine ⟨convex_univ, fun x _ y _ a b₀ ha hb₀ hab ↦ ?_⟩
  rw [hrepr (a • x + b₀ • y), Finset.sup'_le_iff]; intro i _
  have hxi : ℓ i x + b i ≤ h x := hrepr x ▸ Finset.le_sup' (fun j ↦ ℓ j x + b j) (Finset.mem_univ i)
  have hyi : ℓ i y + b i ≤ h y := hrepr y ▸ Finset.le_sup' (fun j ↦ ℓ j y + b j) (Finset.mem_univ i)
  have hb_eq : a * b i + b₀ * b i = b i := by rw [← add_mul, hab, one_mul]
  simp only [map_add, map_smul, smul_eq_mul]; nlinarith

private lemma sup'_add_sup' {α β : Type*} (s : Finset α) (hs : s.Nonempty)
    (t : Finset β) (ht : t.Nonempty) (f : α → ℝ) (g : β → ℝ) :
    s.sup' hs f + t.sup' ht g = (s ×ˢ t).sup' (hs.product ht) fun p ↦ f p.1 + g p.2 := by
  refine le_antisymm ?_ (Finset.sup'_le (hs.product ht) _ fun p hp ↦
    add_le_add (Finset.le_sup' f (Finset.mem_product.mp hp).1)
      (Finset.le_sup' g (Finset.mem_product.mp hp).2))
  obtain ⟨a, ha, hfa⟩ := Finset.exists_mem_eq_sup' hs f
  obtain ⟨b, hb, hgb⟩ := Finset.exists_mem_eq_sup' ht g; rw [hfa, hgb]
  have hab : (a, b) ∈ s ×ˢ t := Finset.mem_product.mpr ⟨ha, hb⟩
  exact Finset.le_sup' (fun p : α × β ↦ f p.1 + g p.2) hab

/-- The pointwise sum of two polyhedral affine maxima is a polyhedral affine maximum. -/
theorem IsPolyhedralAffineMax.add {h₁ h₂ : E → ℝ}
    (hh₁ : IsPolyhedralAffineMax h₁) (hh₂ : IsPolyhedralAffineMax h₂) :
    IsPolyhedralAffineMax (fun x ↦ h₁ x + h₂ x) := by
  obtain ⟨m₁, ℓ₁, b₁, hr₁⟩ := hh₁; obtain ⟨m₂, ℓ₂, b₂, hr₂⟩ := hh₂
  let e : Fin (m₁ + 1) × Fin (m₂ + 1) ≃ Fin ((m₁ * m₂ + m₁ + m₂) + 1) :=
    finProdFinEquiv.trans (finCongr (by ring))
  refine ⟨m₁ * m₂ + m₁ + m₂, fun k ↦ ℓ₁ (e.symm k).1 + ℓ₂ (e.symm k).2,
    fun k ↦ b₁ (e.symm k).1 + b₂ (e.symm k).2, fun x ↦ ?_⟩
  dsimp only; rw [hr₁ x, hr₂ x, sup'_add_sup']
  refine le_antisymm (Finset.sup'_le _ _ fun p _ ↦ ?_) (Finset.sup'_le _ _ fun k _ ↦ ?_)
  · exact (le_of_eq (by simp only [Equiv.symm_apply_apply, LinearMap.add_apply]; ring)).trans
      (Finset.le_sup' (fun k ↦ (ℓ₁ (e.symm k).1 + ℓ₂ (e.symm k).2) x +
        (b₁ (e.symm k).1 + b₂ (e.symm k).2)) (Finset.mem_univ (e p)))
  · have hmem : e.symm k ∈ (Finset.univ ×ˢ Finset.univ :
        Finset (Fin (m₁ + 1) × Fin (m₂ + 1))) :=
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    exact (le_of_eq (by simp only [LinearMap.add_apply]; ring)).trans
      (Finset.le_sup' (fun p : Fin (m₁ + 1) × Fin (m₂ + 1) ↦
        (ℓ₁ p.1 x + b₁ p.1) + (ℓ₂ p.2 x + b₂ p.2)) hmem)

/-- Scaling a polyhedral affine maximum by a nonnegative scalar preserves
`IsPolyhedralAffineMax`. -/
theorem IsPolyhedralAffineMax.const_mul {c : ℝ} (hc : 0 ≤ c) {h : E → ℝ}
    (hh : IsPolyhedralAffineMax h) : IsPolyhedralAffineMax (fun x ↦ c * h x) := by
  obtain ⟨m, ℓ, b, hrepr⟩ := hh; refine ⟨m, fun i ↦ c • ℓ i, fun i ↦ c * b i, fun x ↦ ?_⟩
  dsimp only; rw [hrepr x]
  refine le_antisymm ?_ (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i ↦ ℓ i x + b i
    rw [hi₀]; exact (le_of_eq (by simp only [LinearMap.smul_apply, smul_eq_mul]; ring)).trans
      (Finset.le_sup' (fun i ↦ (c • ℓ i) x + c * b i) (Finset.mem_univ i₀))
  · simp only [LinearMap.smul_apply, smul_eq_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ ℓ j x + b j) (Finset.mem_univ i)) hc

/-- A finite sum of polyhedral affine maxima is a polyhedral affine maximum. -/
theorem IsPolyhedralAffineMax.finset_sum {κ : Type*} (s : Finset κ) {h : κ → E → ℝ}
    (hh : ∀ k ∈ s, IsPolyhedralAffineMax (h k)) :
    IsPolyhedralAffineMax (fun x ↦ ∑ k ∈ s, h k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, 0, fun x ↦ by simp⟩
  | insert a t hat ih =>
    rw [show (fun x ↦ ∑ k ∈ insert a t, h k x) = fun x ↦ h a x + ∑ k ∈ t, h k x from
      funext fun x ↦ Finset.sum_insert hat]
    exact (hh a (Finset.mem_insert_self a t)).add (ih fun k hk ↦ hh k (Finset.mem_insert_of_mem hk))

/-- Precomposing a polyhedral affine maximum with a linear map preserves `IsPolyhedralAffineMax`. -/
theorem IsPolyhedralAffineMax.comp_linearMap (T : E' →ₗ[ℝ] E) {h : E → ℝ}
    (hh : IsPolyhedralAffineMax h) : IsPolyhedralAffineMax (h ∘ T) := by
  obtain ⟨m, ℓ, b, hrepr⟩ := hh; exact ⟨m, fun i ↦ ℓ i ∘ₗ T, b, fun x ↦ by simp [hrepr (T x)]⟩

/-- Invariance of `Papers.arxiv_2307_04465.IsPolyhedralAffineMax` under a linear equivalence. -/
theorem isPolyhedralAffineMax_comp_linearEquiv_iff (e : E' ≃ₗ[ℝ] E) {h : E → ℝ} :
    IsPolyhedralAffineMax (h ∘ e) ↔ IsPolyhedralAffineMax h :=
  ⟨fun hc ↦ by simpa [Function.comp_def] using hc.comp_linearMap e.symm.toLinearMap,
   fun hh ↦ hh.comp_linearMap e.toLinearMap⟩

end PolyhedralAffineMax

section PolyhedralConvexFun

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- A function `h : X → ℝ` on a real inner product space is polyhedral convex if it is the
pointwise maximum of finitely many affine functions `x ↦ inner ℝ (a i) x + b i`. -/
def IsPolyhedralConvexFun (h : X → ℝ) : Prop :=
  ∃ (m : ℕ) (a : Fin (m + 1) → X) (b : Fin (m + 1) → ℝ),
    ∀ x, h x = Finset.univ.sup' Finset.univ_nonempty fun i ↦ inner ℝ (a i) x + b i

/-- Definitional expansion of `Papers.arxiv_2307_04465.IsPolyhedralConvexFun`. -/
theorem isPolyhedralConvexFun_def (h : X → ℝ) : IsPolyhedralConvexFun h =
    (∃ (m : ℕ) (a : Fin (m + 1) → X) (b : Fin (m + 1) → ℝ),
      ∀ x, h x = Finset.univ.sup' Finset.univ_nonempty fun i ↦ inner ℝ (a i) x + b i) := by rfl

@[simp, grind =]
theorem isPolyhedralConvexFun_iff {h : X → ℝ} : IsPolyhedralConvexFun h ↔
    ∃ (m : ℕ) (a : Fin (m + 1) → X) (b : Fin (m + 1) → ℝ),
      ∀ x, h x = Finset.univ.sup' Finset.univ_nonempty fun i ↦ inner ℝ (a i) x + b i := Iff.rfl

/-- Every inner-product polyhedral convex function is a polyhedral affine maximum. -/
theorem IsPolyhedralConvexFun.isPolyhedralAffineMax {h : X → ℝ} (hh : IsPolyhedralConvexFun h) :
    IsPolyhedralAffineMax h := by
  obtain ⟨m, a, b, hrepr⟩ := hh
  exact ⟨m, fun i ↦ innerₗ X (a i), b, fun x ↦ by simpa using hrepr x⟩

/-- On a finite-dimensional real inner product space, `IsPolyhedralAffineMax` and
`IsPolyhedralConvexFun` coincide via Riesz representation. -/
theorem isPolyhedralAffineMax_iff_isPolyhedralConvexFun [FiniteDimensional ℝ X] {h : X → ℝ} :
    IsPolyhedralAffineMax h ↔ IsPolyhedralConvexFun h := by
  refine ⟨fun hh ↦ ?_, IsPolyhedralConvexFun.isPolyhedralAffineMax⟩
  obtain ⟨m, ℓ, b, hrepr⟩ := hh
  refine ⟨m, fun i ↦ (InnerProductSpace.toDual ℝ X).symm
      ⟨ℓ i, (ℓ i).continuous_of_finiteDimensional⟩, b, fun x ↦ ?_⟩
  rw [hrepr x]; refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
  rw [show inner ℝ ((InnerProductSpace.toDual ℝ X).symm
      ⟨ℓ i, (ℓ i).continuous_of_finiteDimensional⟩) x = ℓ i x by
    rw [← InnerProductSpace.toDual_apply_apply]
    exact congrArg (fun f : StrongDual ℝ X ↦ f x) ((InnerProductSpace.toDual ℝ X).apply_symm_apply
      ⟨ℓ i, (ℓ i).continuous_of_finiteDimensional⟩)]

/-- Every polyhedral convex function is globally convex on `X`. -/
theorem IsPolyhedralConvexFun.convexOn {h : X → ℝ} (hh : IsPolyhedralConvexFun h) :
    ConvexOn ℝ Set.univ h := hh.isPolyhedralAffineMax.convexOn

private lemma maxAffineFun_of_polyhedral {h : X → ℝ} (hh : IsPolyhedralConvexFun h) :
    ∃ (m : ℕ) (a : Fin (m + 1) → X) (b : Fin (m + 1) → ℝ),
      h = TauCeti.maxAffineFun Finset.univ Finset.univ_nonempty b a 0 := by
  obtain ⟨m, a, b, hrepr⟩ := hh; refine ⟨m, a, b, funext fun x ↦ ?_⟩
  rw [hrepr x, TauCeti.maxAffineFun_def, TauCeti.finsetSupFun_def]
  exact Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ by simp [add_comm]

/-- Every polyhedral convex function is continuous on `X`. -/
theorem IsPolyhedralConvexFun.continuous {h : X → ℝ} (hh : IsPolyhedralConvexFun h) :
    Continuous h := by
  obtain ⟨_, a, b, rfl⟩ := maxAffineFun_of_polyhedral hh
  exact TauCeti.continuous_maxAffineFun Finset.univ_nonempty b a 0

end PolyhedralConvexFun

section GaugeLinearGrowth

/-- A function `f : E → ℝ` has sub-linear growth (`HasGaugeLinearGrowth`) if there exist a gauge
`γ` on `E` and a constant `M : ℝ` such that `f x ≤ γ x + M` for all `x : E`. -/
def HasGaugeLinearGrowth {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → ℝ) : Prop :=
  ∃ γ : E → ℝ, IsGauge γ ∧ ∃ M : ℝ, ∀ x, f x ≤ γ x + M

/-- Definitional expansion of `Papers.arxiv_2307_04465.HasGaugeLinearGrowth`. -/
theorem hasGaugeLinearGrowth_def {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → ℝ) :
    HasGaugeLinearGrowth f = (∃ γ : E → ℝ, IsGauge γ ∧ ∃ M : ℝ, ∀ x, f x ≤ γ x + M) := by rfl

@[simp, grind =]
theorem hasGaugeLinearGrowth_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ} :
    HasGaugeLinearGrowth f ↔ ∃ γ : E → ℝ, IsGauge γ ∧ ∃ M : ℝ, ∀ x, f x ≤ γ x + M := Iff.rfl

/-- Invariance of `Papers.arxiv_2307_04465.HasGaugeLinearGrowth` under a linear equivalence. -/
theorem hasGaugeLinearGrowth_comp_linearEquiv_iff {E E' : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup E'] [Module ℝ E'] (e : E' ≃ₗ[ℝ] E) {f : E → ℝ} :
    HasGaugeLinearGrowth (f ∘ e) ↔ HasGaugeLinearGrowth f :=
  ⟨fun ⟨γ, hγ, M, hle⟩ ↦ ⟨γ ∘ e.symm, (isGauge_comp_linearEquiv_iff e.symm).mpr hγ, M,
      fun x ↦ by simpa using hle (e.symm x)⟩,
   fun ⟨γ, hγ, M, hle⟩ ↦ ⟨γ ∘ e, hγ.comp_linearMap e.toLinearMap, M, fun x ↦ hle (e x)⟩⟩

/-- Every globally Lipschitz function on a real normed space has sub-linear growth. -/
theorem hasGaugeLinearGrowth_of_lipschitzWith {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    HasGaugeLinearGrowth f := by
  have hnorm : IsGauge (norm : E → ℝ) :=
    ⟨convexOn_univ_norm, norm_nonneg, fun x t ht ↦ by rw [norm_smul, Real.norm_of_nonneg ht]⟩
  refine ⟨fun x ↦ (L : ℝ) * ‖x‖, hnorm.smul L.coe_nonneg, f 0, fun x ↦ ?_⟩
  have hdist := hf.dist_le_mul x 0
  rw [Real.dist_eq, dist_zero_right] at hdist; linarith [(abs_le.mp hdist).2]

/-- On a finite-dimensional real normed space, every convex function with sub-linear growth is
globally Lipschitz continuous. -/
theorem exists_lipschitzWith_of_convexOn_of_hasGaugeLinearGrowth {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hg : HasGaugeLinearGrowth f) : ∃ L : ℝ≥0, LipschitzWith L f := by
  obtain ⟨γ, hγ, M, hle⟩ := hg; obtain ⟨L, hL⟩ := hγ.exists_le_mul_norm_of_finiteDimensional
  have hbound : ∀ z : E, f z ≤ (L : ℝ) * ‖z‖ + M := fun z ↦ (hle z).trans (by linarith [hL z])
  have hdiff : ∀ x y : E, f x - f y ≤ (L : ℝ) * ‖x - y‖ := fun x y ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set C : ℝ := |(L : ℝ) * ‖x‖ + M - f x| + 1; have hC : 0 < C := by positivity
    set s : ℝ := C / ε; have hs : 0 < s := div_pos hC hε; have hs1 : 0 < 1 + s := by linarith
    have hcomb : (s / (1 + s)) • y + (1 / (1 + s)) • (x + s • (x - y)) = x := by
      rw [show (s / (1 + s)) • y + (1 / (1 + s)) • (x + s • (x - y)) =
          (1 / (1 + s) + s / (1 + s)) • x from by module,
        show (1 / (1 + s) + s / (1 + s) : ℝ) = 1 by field_simp [hs1.ne'], one_smul]
    have hconv := hf.2 (Set.mem_univ y) (Set.mem_univ (x + s • (x - y)))
      (div_nonneg hs.le hs1.le) (div_nonneg zero_le_one hs1.le) (by field_simp [hs1.ne']; ring)
    rw [hcomb] at hconv; simp only [smul_eq_mul] at hconv
    have hmul : (1 + s) * f x ≤ s * f y + f (x + s • (x - y)) := by
      have h := mul_le_mul_of_nonneg_left hconv hs1.le
      rw [show (1 + s) * (s / (1 + s) * f y + 1 / (1 + s) * f (x + s • (x - y))) =
        s * f y + f (x + s • (x - y)) from by field_simp [hs1.ne']] at h; linarith
    have hnorm : ‖x + s • (x - y)‖ ≤ ‖x‖ + s * ‖x - y‖ :=
      (norm_add_le x _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hs.le])
    have hfz : f (x + s • (x - y)) ≤ (L : ℝ) * ‖x‖ + s * ((L : ℝ) * ‖x - y‖) + M :=
      (hbound (x + s • (x - y))).trans (by nlinarith [L.coe_nonneg, hnorm])
    have hdiv : f x - f y ≤ (L : ℝ) * ‖x - y‖ + ((L : ℝ) * ‖x‖ + M - f x) / s := by
      rw [← mul_le_mul_iff_right₀ hs]
      exact (by linarith : s * (f x - f y) ≤ s * ((L : ℝ) * ‖x - y‖) +
        ((L : ℝ) * ‖x‖ + M - f x)).trans_eq (by field_simp [hs.ne'])
    have herr : ((L : ℝ) * ‖x‖ + M - f x) / s ≤ ε := by
      have hleC : (L : ℝ) * ‖x‖ + M - f x ≤ C := (le_abs_self _).trans (by linarith)
      exact (div_le_div_of_nonneg_right hleC hs.le).trans_eq
        (by simp only [s]; field_simp [hC.ne', hε.ne'])
    linarith
  refine ⟨L, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩; rw [Real.dist_eq, dist_eq_norm, abs_le]
  exact ⟨by have hxy := hdiff y x; rw [norm_sub_rev] at hxy; linarith, hdiff x y⟩

/-- On a finite-dimensional real normed space, a globally convex function has sub-linear growth if
and only if it is globally Lipschitz continuous. -/
theorem hasGaugeLinearGrowth_iff_exists_lipschitzWith {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    HasGaugeLinearGrowth f ↔ ∃ L : ℝ≥0, LipschitzWith L f :=
  ⟨exists_lipschitzWith_of_convexOn_of_hasGaugeLinearGrowth hf,
   fun ⟨_, hL⟩ ↦ hasGaugeLinearGrowth_of_lipschitzWith hL⟩

end GaugeLinearGrowth

section ExactRegularization

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- First-order global minimality condition on a real inner product space: `x` minimizes
`f : X → ℝ` on `Set.univ` if and only if `0 ∈ ∂f(x)`. -/
theorem isMinOn_univ_iff_zero_mem_subdifferential {f : X → ℝ} {x : X} : IsMinOn f Set.univ x ↔
    (0 : X) ∈ TauCeti.subdifferential (innerₗ X) (fun z ↦ (f z : EReal)) x := by
  rw [isMinOn_iff, TauCeti.mem_subdifferential_coe_iff]; simp

/-- Every subgradient of an `L`-Lipschitz function on a real inner product space has norm at most
`L`. -/
theorem norm_le_of_mem_subdifferential_of_lipschitzWith {f : X → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) {x c : X}
    (hc : c ∈ TauCeti.subdifferential (innerₗ X) (fun z ↦ (f z : EReal)) x) :
    ‖c‖ ≤ L := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  have hnc : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ X) f).mp hc (x + c)
  rw [add_sub_cancel_left, innerₗ_apply_apply, real_inner_self_eq_norm_sq] at hsub
  have hdist := hf.dist_le_mul (x + c) x
  rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at hdist
  exact le_of_mul_le_mul_right (by have := (abs_le.mp hdist).2; nlinarith [sq ‖c‖]) hnc

private lemma subdifferential_add_smul_eq [CompleteSpace X] {h f : X → ℝ}
    (hh : ConvexOn ℝ Set.univ h) (hf : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f)
    {lam : ℝ} (hlam : 0 < lam) (x : X) :
    TauCeti.subdifferential (innerₗ X) (fun z ↦ ((h z + lam * f z : ℝ) : EReal)) x =
      TauCeti.subdifferential (innerₗ X) (fun z ↦ (h z : EReal)) x +
        lam • TauCeti.subdifferential (innerₗ X) (fun z ↦ (f z : EReal)) x := by
  classical
  have hepi_h : Convex ℝ {p : X × ℝ | (h p.1 : EReal) ≤ p.2} := by
    simpa using (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := Set.univ) (u := h)).mp hh
  have hepi_f : Convex ℝ {p : X × ℝ | ((lam * f p.1 : ℝ) : EReal) ≤ p.2} := by
    simpa using (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := Set.univ)
      (u := fun z ↦ lam * f z)).mp (by simpa only [smul_eq_mul] using hf.smul hlam.le)
  have hqual : ∃ z₀ : X, (h z₀ : EReal) ≠ ⊤ ∧ ((lam * f z₀ : ℝ) : EReal) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 z₀, ((lam * f w : ℝ) : EReal) ≤ M :=
    ⟨x, EReal.coe_ne_top _, EReal.coe_ne_top _, lam * f x + 1,
      ((continuous_const.mul hf_cont).continuousAt.eventually
        (isOpen_Iio.mem_nhds (lt_add_one (lam * f x)))).mono
        fun _ hw ↦ EReal.coe_le_coe_iff.mpr hw.le⟩
  rw [show (fun z ↦ ((h z + lam * f z : ℝ) : EReal)) = (fun z ↦ (h z : EReal)) +
      (fun z ↦ ((lam * f z : ℝ) : EReal)) from funext fun z ↦ EReal.coe_add (h z) (lam * f z),
    TauCeti.subdifferential_innerₗ_add_eq hepi_h hepi_f (fun _ ↦ EReal.coe_ne_bot _)
      (fun _ ↦ EReal.coe_ne_bot _) hqual x,
    Optimization.subdifferential_innerₗ_const_mul_pos hlam f x]

/-- **Exact regularization for polyhedral convex functions and Lipschitz convex regularizers**
on a finite-dimensional real inner product space: there exists `λ₀ > 0` such that for every
`λ ∈ (0, λ₀)`, every global minimizer of `h + λ f` is also a global minimizer of `h`. -/
theorem exists_pos_forall_isMinOn_of_isMinOn_add_smul [FiniteDimensional ℝ X] {h f : X → ℝ}
    (hh : IsPolyhedralConvexFun h) (hf_conv : ConvexOn ℝ Set.univ f)
    {L : ℝ≥0} (hf_lip : LipschitzWith L f) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ ⦃lam : ℝ⦄, 0 < lam → lam < lam₀ → ∀ ⦃x : X⦄,
      IsMinOn (fun z ↦ h z + lam * f z) Set.univ x → IsMinOn h Set.univ x := by
  classical
  obtain ⟨m, a, b, hEq⟩ := maxAffineFun_of_polyhedral hh
  let K : Finset (Fin (m + 1)) → Set X := fun I ↦ convexHull ℝ (a '' (I : Set (Fin (m + 1))))
  let ℱ : Finset (Finset (Fin (m + 1))) :=
    Finset.univ.filter fun I ↦ I.Nonempty ∧ (0 : X) ∉ K I
  have hsub_eq (x : X) : TauCeti.subdifferential (innerₗ X) (fun z ↦ (h z : EReal)) x =
      K (TauCeti.activeMaxAffineSet Finset.univ Finset.univ_nonempty b a 0 x) :=
    hEq ▸ TauCeti.subdifferential_coe_maxAffineFun_eq_convexHull Finset.univ_nonempty b a 0 x
  have hnot_mem_ℱ {x : X} (hnot : (0 : X) ∉
      TauCeti.subdifferential (innerₗ X) (fun z ↦ (h z : EReal)) x) :
      TauCeti.activeMaxAffineSet Finset.univ Finset.univ_nonempty b a 0 x ∈ ℱ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      TauCeti.nonempty_activeMaxAffineSet Finset.univ_nonempty b a 0 x, hsub_eq x ▸ hnot⟩
  by_cases hℱ : ℱ.Nonempty
  · have hI_pos : ∀ I ∈ ℱ, 0 < Metric.infDist (0 : X) (K I) := fun I hI ↦ by
      obtain ⟨hIne, hnot⟩ := (Finset.mem_filter.mp hI).2
      exact (((I.finite_toSet.image a).isCompact_convexHull ℝ).isClosed.notMem_iff_infDist_pos
        (hIne.to_set.image a).convexHull).mp hnot
    set d₀ : ℝ := ℱ.inf' hℱ fun I ↦ Metric.infDist (0 : X) (K I)
    refine ⟨d₀ / ((L : ℝ) + 1), by
      have := (Finset.lt_inf'_iff hℱ).mpr hI_pos; positivity, fun lam hlam_pos hlam_lt x hx ↦ ?_⟩
    rw [isMinOn_univ_iff_zero_mem_subdifferential] at hx ⊢
    rw [subdifferential_add_smul_eq hh.convexOn hf_conv hf_lip.continuous hlam_pos x] at hx
    obtain ⟨p, hp, q, hq, hpq⟩ := Set.mem_add.mp hx; obtain ⟨c, hc, rfl⟩ := Set.mem_smul_set.mp hq
    have hp_norm : ‖p‖ < d₀ := by
      rw [eq_neg_of_add_eq_zero_left hpq, norm_neg, norm_smul, Real.norm_of_nonneg hlam_pos.le]
      have hc_norm := norm_le_of_mem_subdifferential_of_lipschitzWith hf_lip hc
      calc lam * ‖c‖ ≤ lam * (L : ℝ) := mul_le_mul_of_nonneg_left hc_norm hlam_pos.le
        _ ≤ lam * ((L : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith) hlam_pos.le
        _ < (d₀ / ((L : ℝ) + 1)) * ((L : ℝ) + 1) := mul_lt_mul_of_pos_right hlam_lt (by positivity)
        _ = d₀ := div_mul_cancel₀ d₀ (by positivity)
    by_contra hnot
    have hd_le := Finset.inf'_le (fun J ↦ Metric.infDist (0 : X) (K J)) (hnot_mem_ℱ hnot)
    have hdist_le := (Metric.infDist_le_dist_of_mem (hsub_eq x ▸ hp)).trans_eq (dist_zero_left p)
    linarith
  · refine ⟨1, zero_lt_one, fun _ _ _ x _ ↦ ?_⟩
    rw [isMinOn_univ_iff_zero_mem_subdifferential]; by_contra hnot; exact hℱ ⟨_, hnot_mem_ℱ hnot⟩

/-- Sub-linear growth form of exact regularization on a finite-dimensional real inner product
space. -/
theorem exists_pos_forall_isMinOn_of_hasGaugeLinearGrowth [FiniteDimensional ℝ X] {h f : X → ℝ}
    (hh : IsPolyhedralConvexFun h) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_lin : HasGaugeLinearGrowth f) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ ⦃lam : ℝ⦄, 0 < lam → lam < lam₀ → ∀ ⦃x : X⦄,
      IsMinOn (fun z ↦ h z + lam * f z) Set.univ x → IsMinOn h Set.univ x :=
  let ⟨_, hL⟩ := exists_lipschitzWith_of_convexOn_of_hasGaugeLinearGrowth hf_conv hf_lin
  exists_pos_forall_isMinOn_of_isMinOn_add_smul hh hf_conv hL

end ExactRegularization

section CoordinateFreeExactRegularization

private noncomputable def finDimToEuclidean (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.trans
    (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm

/-- Coordinate-free exact regularization for a polyhedral affine maximum `h` and a globally
Lipschitz convex regularizer `f` on any finite-dimensional real normed space `E`. -/
theorem exists_pos_forall_isMinOn_of_isPolyhedralAffineMax {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {h f : E → ℝ}
    (hh : IsPolyhedralAffineMax h) (hf_conv : ConvexOn ℝ Set.univ f)
    {L : ℝ≥0} (hf_lip : LipschitzWith L f) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ ⦃lam : ℝ⦄, 0 < lam → lam < lam₀ → ∀ ⦃x : E⦄,
      IsMinOn (fun z ↦ h z + lam * f z) Set.univ x → IsMinOn h Set.univ x := by
  let e := finDimToEuclidean E
  obtain ⟨lam₀, hlam₀, hmain⟩ := exists_pos_forall_isMinOn_of_isMinOn_add_smul
    (isPolyhedralAffineMax_iff_isPolyhedralConvexFun.mp (hh.comp_linearMap e.symm.toLinearMap))
    (hf_conv.comp_linearMap e.symm.toLinearMap)
    (hf_lip.comp e.symm.toContinuousLinearMap.lipschitzWith)
  refine ⟨lam₀, hlam₀, fun lam hlam0 hlam_lt x hx ↦ ?_⟩
  have hmin' := hmain hlam0 hlam_lt (show IsMinOn (fun w ↦ (h ∘ e.symm) w +
      lam * (f ∘ e.symm) w) Set.univ (e x) by
    rw [isMinOn_iff] at hx ⊢; exact fun y _ ↦ by simpa using hx (e.symm y) (Set.mem_univ _))
  rw [isMinOn_iff] at hmin' ⊢; exact fun z _ ↦ by simpa using hmin' (e z) (Set.mem_univ _)

/-- Coordinate-free exact regularization for a polyhedral affine maximum `h` and a convex
regularizer `f` with sub-linear growth on any finite-dimensional real normed space `E`. -/
theorem exists_pos_forall_isMinOn_of_isPolyhedralAffineMax_growth {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {h f : E → ℝ}
    (hh : IsPolyhedralAffineMax h) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_lin : HasGaugeLinearGrowth f) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ ⦃lam : ℝ⦄, 0 < lam → lam < lam₀ → ∀ ⦃x : E⦄,
      IsMinOn (fun z ↦ h z + lam * f z) Set.univ x → IsMinOn h Set.univ x :=
  let ⟨_, hL⟩ := exists_lipschitzWith_of_convexOn_of_hasGaugeLinearGrowth hf_conv hf_lin
  exists_pos_forall_isMinOn_of_isPolyhedralAffineMax hh hf_conv hL

end CoordinateFreeExactRegularization

/-! ### 2. Dual Gauges and Quantitative Regularization Threshold -/

section DualGauge

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The dual (polar) gauge `γ° y = sSup {⟪x, y⟫ | γ x ≤ 1}` on a real inner product space. -/
noncomputable def dualGauge (γ : X → ℝ) (y : X) : ℝ :=
  sSup ((fun x ↦ inner ℝ x y) '' {x | γ x ≤ 1})

/-- Definitional expansion of `Papers.arxiv_2307_04465.dualGauge`. -/
theorem dualGauge_def (γ : X → ℝ) (y : X) :
    dualGauge γ y = sSup ((fun x ↦ inner ℝ x y) '' {x | γ x ≤ 1}) := by rfl

/-- Nonnegativity of `dualGauge γ y` whenever `γ 0 ≤ 1`. -/
theorem dualGauge_nonneg {γ : X → ℝ} (hγ0 : γ 0 ≤ 1) (y : X) : 0 ≤ dualGauge γ y := by
  rw [dualGauge_def]; by_cases hbdd : BddAbove ((fun x ↦ inner ℝ x y) '' {x | γ x ≤ 1})
  · exact (inner_zero_left y).ge.trans (le_csSup hbdd ⟨0, hγ0, rfl⟩)
  · simp [Real.sSup_of_not_bddAbove hbdd]

/-- Positive homogeneity of `dualGauge γ` whenever `γ 0 ≤ 1`. -/
theorem dualGauge_smul {γ : X → ℝ} (hγ0 : γ 0 ≤ 1) (y : X) {t : ℝ} (ht : 0 ≤ t) :
    dualGauge γ (t • y) = t * dualGauge γ y := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [zero_smul, zero_mul, dualGauge_def]
    have hset : ((fun x ↦ inner ℝ x (0 : X)) '' {x | γ x ≤ 1}) = {0} := by
      ext r; simp only [inner_zero_right, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨0, hγ0, hr.symm⟩⟩
    rw [hset, csSup_singleton]
  · rw [dualGauge_def, dualGauge_def]
    have himg : ((fun x ↦ inner ℝ x (t • y)) '' {x | γ x ≤ 1}) =
        (t * ·) '' ((fun x ↦ inner ℝ x y) '' {x | γ x ≤ 1}) := by
      ext r; simp only [Set.mem_image, Set.mem_ofPred_eq, real_inner_smul_right]
      exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨inner ℝ x y, ⟨x, hx, rfl⟩, h⟩,
        fun ⟨s, ⟨x, hx, hs⟩, hr⟩ ↦ ⟨x, hx, hs ▸ hr⟩⟩
    have hne : ((fun x ↦ inner ℝ x y) '' {x | γ x ≤ 1}).Nonempty := ⟨0, ⟨0, hγ0, inner_zero_left y⟩⟩
    by_cases hbdd : BddAbove ((fun x ↦ inner ℝ x y) '' {x | γ x ≤ 1})
    · rw [himg]; refine le_antisymm (csSup_le (hne.image _) fun _ ⟨s, hs, h⟩ ↦
        h ▸ mul_le_mul_of_nonneg_left (le_csSup hbdd hs) ht_pos.le) ?_
      rw [← le_div_iff₀' ht_pos]; refine csSup_le hne fun s hs ↦ (le_div_iff₀' ht_pos).mpr ?_
      obtain ⟨B, hB⟩ := hbdd
      exact le_csSup ⟨t * B, fun _ ⟨u, hu, hEq⟩ ↦
        hEq ▸ mul_le_mul_of_nonneg_left (hB hu) ht_pos.le⟩ ⟨s, hs, rfl⟩
    · have hbdd' : ¬ BddAbove ((fun x ↦ inner ℝ x (t • y)) '' {x | γ x ≤ 1}) := fun ⟨B, hB⟩ ↦
        hbdd ⟨B / t, fun s hs ↦ (le_div_iff₀ ht_pos).mpr (mul_comm t s ▸ hB (himg ▸ ⟨s, hs, rfl⟩))⟩
      rw [Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove hbdd', mul_zero]

private lemma bddAbove_dualGauge_of_isBounded {γ : X → ℝ}
    (hγ_bdd : Bornology.IsBounded {x | γ x ≤ 1}) (y : X) :
    BddAbove ((fun x ↦ inner ℝ x y) '' {x | γ x ≤ 1}) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : X)).mp hγ_bdd
  refine ⟨R * ‖y‖, fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ ?_⟩
  have hnx : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
  exact (real_inner_le_norm x y).trans (mul_le_mul_of_nonneg_right hnx (norm_nonneg y))

/-- If `γ` is a gauge with bounded unit sublevel set `{x | γ x ≤ 1}`, then `dualGauge γ` is a
gauge on `X`. -/
theorem isGauge_dualGauge_of_isBounded {γ : X → ℝ} (hγ : IsGauge γ)
    (hγ_bdd : Bornology.IsBounded {x | γ x ≤ 1}) : IsGauge (dualGauge γ) := by
  have hγ0 : γ 0 ≤ 1 := by simp [hγ.map_zero]
  refine ⟨⟨convex_univ, fun y₁ _ y₂ _ a b ha hb _ ↦ ?_⟩, dualGauge_nonneg hγ0,
    fun y t ht ↦ dualGauge_smul hγ0 y ht⟩
  rw [dualGauge_def]; refine csSup_le ⟨0, ⟨0, hγ0, inner_zero_left _⟩⟩ ?_
  rintro _ ⟨x, hx, rfl⟩; dsimp only
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, smul_eq_mul, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
      (le_csSup (bddAbove_dualGauge_of_isBounded hγ_bdd y₁) ⟨x, hx, rfl⟩) ha)
    (mul_le_mul_of_nonneg_left
      (le_csSup (bddAbove_dualGauge_of_isBounded hγ_bdd y₂) ⟨x, hx, rfl⟩) hb)

/-- On a finite-dimensional real inner product space, the dual gauge of any gauge with bounded
unit sublevel set is strictly positive away from `0`. -/
theorem dualGauge_pos_of_ne_zero [FiniteDimensional ℝ X] {γ : X → ℝ} (hγ : IsGauge γ)
    (hγ_bdd : Bornology.IsBounded {x | γ x ≤ 1}) {y : X} (hy : y ≠ 0) : 0 < dualGauge γ y := by
  obtain ⟨C₀, hC₀⟩ := hγ.exists_le_mul_norm_of_finiteDimensional
  set C : ℝ := max (C₀ : ℝ) 1; have hC_pos : 0 < C := by positivity
  have hny_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy; set x : X := (C * ‖y‖)⁻¹ • y
  have hx_mem : γ x ≤ 1 := calc γ x ≤ (C₀ : ℝ) * ‖x‖ := hC₀ x
    _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x)
    _ = C * ((C * ‖y‖)⁻¹ * ‖y‖) := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
    _ = 1 := by field_simp [hC_pos.ne', hny_pos.ne']
  exact (by rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; positivity :
    0 < inner ℝ x y).trans_le
    (le_csSup (bddAbove_dualGauge_of_isBounded hγ_bdd y) ⟨x, hx_mem, rfl⟩)

/-- If `f` satisfies `f y - f x ≤ r * γ (y - x)` with `0 ≤ r` and `γ 0 ≤ 1`, then every
subgradient `c ∈ ∂f(x)` satisfies `dualGauge γ c ≤ r`. -/
theorem dualGauge_le_of_mem_subdifferential {f γ : X → ℝ} (hγ0 : γ 0 ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (hf_lip : ∀ x y, f y - f x ≤ r * γ (y - x))
    {x c : X} (hc : c ∈ TauCeti.subdifferential (innerₗ X) (fun z ↦ (f z : EReal)) x) :
    dualGauge γ c ≤ r := by
  rw [dualGauge_def]; refine csSup_le ⟨0, ⟨0, hγ0, inner_zero_left c⟩⟩ ?_
  rintro _ ⟨z, hz, rfl⟩; dsimp only
  have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ X) f).mp hc (x + z)
  rw [add_sub_cancel_left, innerₗ_apply_apply] at hsub
  have hlip := hf_lip x (x + z); rw [add_sub_cancel_left] at hlip
  have hz' : γ z ≤ 1 := hz; linarith [mul_le_mul_of_nonneg_left hz' hr]

/-- **Quantitative regularization threshold** (`Remark 35` of `arXiv:2307.04465v1`):
for a polyhedral convex function `h`, a gauge `γ` with bounded unit sublevel set, and a convex
regularizer `f` satisfying `f y - f x ≤ r * γ (y - x)` (`r > 0`), letting `P_set` be the nonempty
collection of nonzero-avoiding subdifferentials `∂h(x)` (`0 ∉ ∂h(x)`), the threshold
`λ₀ = sInf ((fun P ↦ sInf ((fun p ↦ dualGauge γ (-p)) '' P)) '' P_set) / r` is strictly positive,
and every global minimizer of `h + λ f` for `0 < λ < λ₀` is a global minimizer of `h`. -/
theorem isMinOn_of_lt_dualGauge_sInf [FiniteDimensional ℝ X] {h f γ : X → ℝ}
    (hh : IsPolyhedralConvexFun h) (hf_conv : ConvexOn ℝ Set.univ f)
    (hγ : IsGauge γ) (hγ_bdd : Bornology.IsBounded {x | γ x ≤ 1})
    {r : ℝ} (hr : 0 < r) (hf_lip : ∀ x y, f y - f x ≤ r * γ (y - x))
    (hP_ne : ({TauCeti.subdifferential (innerₗ X) (fun z ↦ (h z : EReal)) x | (x : X)
      (_ : (0 : X) ∉ TauCeti.subdifferential (innerₗ X) (fun z ↦ (h z : EReal)) x)}).Nonempty) :
    let P_set : Set (Set X) :=
      {TauCeti.subdifferential (innerₗ X) (fun z ↦ (h z : EReal)) x | (x : X)
        (_ : (0 : X) ∉ TauCeti.subdifferential (innerₗ X) (fun z ↦ (h z : EReal)) x)}
    let lam₀ : ℝ := sInf ((fun P ↦ sInf ((fun p ↦ dualGauge γ (-p)) '' P)) '' P_set) / r
    0 < lam₀ ∧ ∀ ⦃lam : ℝ⦄, 0 < lam → lam < lam₀ → ∀ ⦃x : X⦄,
      IsMinOn (fun z ↦ h z + lam * f z) Set.univ x → IsMinOn h Set.univ x := by
  classical
  intro P_set lam₀; obtain ⟨m, a, b, hEq⟩ := maxAffineFun_of_polyhedral hh
  let K : Finset (Fin (m + 1)) → Set X := fun I ↦ convexHull ℝ (a '' (I : Set (Fin (m + 1))))
  have hP_fin : P_set.Finite := (Set.finite_range K).subset fun P ⟨x, _, hPx⟩ ↦
    ⟨TauCeti.activeMaxAffineSet Finset.univ Finset.univ_nonempty b a 0 x, hPx ▸ (hEq ▸
      TauCeti.subdifferential_coe_maxAffineFun_eq_convexHull Finset.univ_nonempty b a 0 x).symm⟩
  have hdg_cont := (isGauge_dualGauge_of_isBounded hγ hγ_bdd).continuous_of_finiteDimensional
  have hγ0 : γ 0 ≤ 1 := by simp [hγ.map_zero]
  have hP_pos : ∀ P ∈ P_set, 0 < sInf ((fun p ↦ dualGauge γ (-p)) '' P) := by
    rintro P ⟨x, hx0, rfl⟩
    let I := TauCeti.activeMaxAffineSet Finset.univ Finset.univ_nonempty b a 0 x
    have hPI : TauCeti.subdifferential (innerₗ X) (fun z ↦ (h z : EReal)) x = K I :=
      hEq ▸ TauCeti.subdifferential_coe_maxAffineFun_eq_convexHull Finset.univ_nonempty b a 0 x
    have hP_ne' : (K I).Nonempty :=
      ((TauCeti.nonempty_activeMaxAffineSet Finset.univ_nonempty b a 0 x).to_set.image a).convexHull
    obtain ⟨p₀, hp₀, hp₀_min⟩ := ((I.finite_toSet.image a).isCompact_convexHull ℝ).exists_isMinOn
      hP_ne' (hdg_cont.comp continuous_neg).continuousOn
    have hp₀_pos := dualGauge_pos_of_ne_zero hγ hγ_bdd
      (neg_ne_zero.mpr fun h0 ↦ hx0 (hPI ▸ h0 ▸ hp₀))
    rw [hPI]
    exact hp₀_pos.trans_le (le_csInf (hP_ne'.image _) fun _ ⟨q, hq, hq_eq⟩ ↦ hq_eq ▸ hp₀_min hq)
  have hval_fin := hP_fin.image (fun P ↦ sInf ((fun p ↦ dualGauge γ (-p)) '' P))
  have hval_ne := hP_ne.image (fun P ↦ sInf ((fun p ↦ dualGauge γ (-p)) '' P))
  set M₀ : ℝ := hval_fin.toFinset.inf' (hval_fin.toFinset_nonempty.mpr hval_ne) id
  have hM₀_pos : 0 < M₀ := (Finset.lt_inf'_iff _).mpr fun y hy ↦ by
    obtain ⟨P, hP, rfl⟩ := hval_fin.mem_toFinset.mp hy; exact hP_pos P hP
  have hM₀_le : M₀ ≤ sInf ((fun P ↦ sInf ((fun p ↦ dualGauge γ (-p)) '' P)) '' P_set) :=
    le_csInf hval_ne fun y hy ↦
      Finset.inf'_le (s := hval_fin.toFinset) id (hval_fin.mem_toFinset.mpr hy)
  refine ⟨div_pos (hM₀_pos.trans_le hM₀_le) hr, fun lam hlam_pos hlam_lt x hx ↦ ?_⟩
  rw [isMinOn_univ_iff_zero_mem_subdifferential] at hx ⊢
  rw [subdifferential_add_smul_eq hh.convexOn hf_conv hf_conv.locallyLipschitz.continuous
    hlam_pos x] at hx
  obtain ⟨p, hp, q, hq, hpq⟩ := Set.mem_add.mp hx; obtain ⟨c, hc, rfl⟩ := Set.mem_smul_set.mp hq
  by_contra hnot
  have hdg_ub : dualGauge γ (-p) ≤ lam * r := by
    rw [eq_neg_of_add_eq_zero_left hpq, neg_neg, dualGauge_smul hγ0 c hlam_pos.le]
    exact mul_le_mul_of_nonneg_left
      (dualGauge_le_of_mem_subdifferential hγ0 hr.le hf_lip hc) hlam_pos.le
  have hbdd_P : BddBelow ((fun q ↦ dualGauge γ (-q)) ''
      TauCeti.subdifferential (innerₗ X) (fun z ↦ (h z : EReal)) x) :=
    ⟨0, fun _ ⟨q, _, hEq'⟩ ↦ hEq' ▸ dualGauge_nonneg hγ0 (-q)⟩
  have hbdd_all : BddBelow ((fun P ↦ sInf ((fun p ↦ dualGauge γ (-p)) '' P)) '' P_set) :=
    ⟨0, fun _ ⟨P, hP, hEq'⟩ ↦ hEq' ▸ (hP_pos P hP).le⟩
  have hdg_lb : lam₀ * r ≤ dualGauge γ (-p) := by
    rw [show lam₀ * r = sInf ((fun P ↦ sInf ((fun p ↦ dualGauge γ (-p)) '' P)) '' P_set) from
      div_mul_cancel₀ _ hr.ne']
    exact (csInf_le hbdd_all ⟨_, ⟨x, hnot, rfl⟩, rfl⟩).trans (csInf_le hbdd_P ⟨p, hp, rfl⟩)
  linarith [mul_lt_mul_of_pos_right hlam_lt hr]

end DualGauge

end Papers.arxiv_2307_04465

