module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Kenis, Emanuel Laude, Panagiotis
   Patrinos, "Convex relaxations for large-scale graphically structured nonconvex problems with
   spherical constraints: An optimal transport approach", arXiv:2308.00079,
   https://arxiv.org/abs/2308.00079. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.SphereSobolev.Volume
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2308_00079.Basic
public import Papers.arxiv_2308_00079.Defs
public import Papers.arxiv_2308_00079.Duality
public import TauCeti.Analysis.Convex.Conjugate

import PaperLib.Optimization.Convex.FenchelRockafellar
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Degree-1 Convex Relaxations (Section 3.3, Theorem 3.7)

This file formalizes Section 3.3 (Theorem 3.7) of Kenis, Laude, and Patrinos (2023),
*Convex relaxations for large-scale graphically structured nonconvex problems with spherical
constraints: An optimal transport approach* (`arXiv:2308.00079`), using only standard Lean axioms:

* `extendToAmbient`, `extendPairwiseToAmbient`, `prodInnerBilin`, `ambientConj`, `biconj`,
  `ambientPairConj`, `biconjPair`: ambient extensions and Fenchel conjugates/biconjugates.
* `effectiveDomain_biconj_eq_convexHull`: `dom(f^{**}) = conv(Ω)` for compact nonempty `Ω` and
  lower semicontinuous `f : Ω → ℝ` (`content.tex:366`).
* `isPolyOfDegreeLe_one_iff`, `degree_one_relaxation_general` (Theorem 3.7, part 1,
  `eq:degree_1_relaxation_general`): equivalence of `(R-D^1)` with the ambient biconjugate
  minimization problem.
* `convexHull_unitSphere_eq_closedBall`, `isOneLipschitz_sphereDist_affine_iff`,
  `degree_one_relaxation_metric` (Theorem 3.7, part 2, `eq:degree_1_relaxation_metric`):
  equivalence of `(mR-D^1)` on `S^m` (`1 ≤ m`) with biconjugate unary costs plus Euclidean
  chordal edge penalties.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Topology RealInnerProductSpace
open MeasureTheory Set Filter

namespace Papers.arxiv_2308_00079

/-! ### Part 1: Ambient Extensions, Fenchel Conjugates, and Biconjugates -/

section AmbientConjugates

/-- Extension of a unary cost `f : Ω → ℝ` on `Ω ⊆ ℝ^M` to an extended-real function
`ℝ^M → EReal` taking value `⊤` outside `Ω` (`content.tex:366`). -/
def extendToAmbient {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))} (f : Ω → ℝ)
    (x : EuclideanSpace ℝ (Fin M)) : EReal :=
  @dite _ (x ∈ Ω) (Classical.propDecidable _) (fun h ↦ (f ⟨x, h⟩ : EReal)) (fun _ ↦ ⊤)

/-- Definitional unfolding of `extendToAmbient`. -/
theorem extendToAmbient_def {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))} (f : Ω → ℝ)
    (x : EuclideanSpace ℝ (Fin M)) :
    extendToAmbient f x =
      @dite _ (x ∈ Ω) (Classical.propDecidable _) (fun h ↦ (f ⟨x, h⟩ : EReal)) (fun _ ↦ ⊤) :=
  (rfl)

/-- Value of `extendToAmbient` inside `Ω`. -/
@[simp]
theorem extendToAmbient_of_mem {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))} (f : Ω → ℝ)
    {x : EuclideanSpace ℝ (Fin M)} (hx : x ∈ Ω) :
    extendToAmbient f x = (f ⟨x, hx⟩ : EReal) := by
  simp [extendToAmbient_def, hx]

/-- Value of `extendToAmbient` outside `Ω`. -/
@[simp]
theorem extendToAmbient_of_notMem {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))} (f : Ω → ℝ)
    {x : EuclideanSpace ℝ (Fin M)} (hx : x ∉ Ω) :
    extendToAmbient f x = ⊤ := by
  simp [extendToAmbient_def, hx]

/-- Extension of a pairwise cost `g : Ω × Ω → ℝ` on `Ω ⊆ ℝ^M` to an extended-real function
`ℝ^M × ℝ^M → EReal` taking value `⊤` outside `Ω × Ω` (`content.tex:366`). -/
def extendPairwiseToAmbient {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))} (g : Ω × Ω → ℝ)
    (p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) : EReal :=
  @dite _ (p.1 ∈ Ω ∧ p.2 ∈ Ω) (Classical.propDecidable _)
    (fun h ↦ (g (⟨p.1, h.1⟩, ⟨p.2, h.2⟩) : EReal)) (fun _ ↦ ⊤)

/-- Definitional unfolding of `extendPairwiseToAmbient`. -/
theorem extendPairwiseToAmbient_def {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))} (g : Ω × Ω → ℝ)
    (p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) :
    extendPairwiseToAmbient g p =
      @dite _ (p.1 ∈ Ω ∧ p.2 ∈ Ω) (Classical.propDecidable _)
        (fun h ↦ (g (⟨p.1, h.1⟩, ⟨p.2, h.2⟩) : EReal)) (fun _ ↦ ⊤) :=
  (rfl)

/-- Value of `extendPairwiseToAmbient` inside `Ω × Ω`. -/
@[simp]
theorem extendPairwiseToAmbient_of_mem {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))}
    (g : Ω × Ω → ℝ) {x y : EuclideanSpace ℝ (Fin M)} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    extendPairwiseToAmbient g (x, y) = (g (⟨x, hx⟩, ⟨y, hy⟩) : EReal) := by
  simp [extendPairwiseToAmbient_def, hx, hy]

/-- Value of `extendPairwiseToAmbient` outside `Ω × Ω`. -/
@[simp]
theorem extendPairwiseToAmbient_of_notMem {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))}
    (g : Ω × Ω → ℝ) {p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)}
    (hp : ¬(p.1 ∈ Ω ∧ p.2 ∈ Ω)) :
    extendPairwiseToAmbient g p = ⊤ := by
  simp [extendPairwiseToAmbient_def, hp]

/-- Standard Euclidean inner product pairing on `ℝ^M × ℝ^M`:
`((x₁, y₁), (x₂, y₂)) ↦ ⟪x₁, x₂⟫ + ⟪y₁, y₂⟫`. -/
def prodInnerBilin (M : ℕ) :
    (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun p q ↦ ⟪p.1, q.1⟫ + ⟪p.2, q.2⟫)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, inner_add_left]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left]; ring)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, inner_add_right]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_right]; ring)

/-- Evaluation of `prodInnerBilin`. -/
@[simp]
theorem prodInnerBilin_apply {M : ℕ}
    (p q : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) :
    prodInnerBilin M p q = ⟪p.1, q.1⟫ + ⟪p.2, q.2⟫ :=
  (rfl)

/-- Symmetry of `prodInnerBilin`. -/
theorem prodInnerBilin_flip (M : ℕ) : (prodInnerBilin M).flip = prodInnerBilin M := by
  refine LinearMap.ext fun p ↦ LinearMap.ext fun q ↦ ?_
  simp only [LinearMap.flip_apply, prodInnerBilin_apply, real_inner_comm]

/-- Fenchel conjugate `f^*` of the ambient extension of `f : Ω → ℝ`. -/
def ambientConj {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))} (f : Ω → ℝ) :
    EuclideanSpace ℝ (Fin M) → EReal :=
  TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin M))) (extendToAmbient f)

/-- Definitional unfolding of `ambientConj`. -/
theorem ambientConj_def {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))} (f : Ω → ℝ) :
    ambientConj f =
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin M))) (extendToAmbient f) :=
  (rfl)

/-- Fenchel biconjugate `f^{**}` of the ambient extension of `f : Ω → ℝ` (`content.tex:364`). -/
def biconj {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))} (f : Ω → ℝ) :
    EuclideanSpace ℝ (Fin M) → EReal :=
  TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin M))) (ambientConj f)

/-- Definitional unfolding of `biconj`. -/
theorem biconj_def {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))} (f : Ω → ℝ) :
    biconj f = TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin M))) (ambientConj f) :=
  (rfl)

/-- Fenchel conjugate `g^*` of the ambient extension of `g : Ω × Ω → ℝ`. -/
def ambientPairConj {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))} (g : Ω × Ω → ℝ) :
    EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EReal :=
  TauCeti.fenchelConjugate (prodInnerBilin M) (extendPairwiseToAmbient g)

/-- Definitional unfolding of `ambientPairConj`. -/
theorem ambientPairConj_def {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))} (g : Ω × Ω → ℝ) :
    ambientPairConj g =
      TauCeti.fenchelConjugate (prodInnerBilin M) (extendPairwiseToAmbient g) :=
  (rfl)

/-- Fenchel biconjugate `g^{**}` of the ambient extension of `g : Ω × Ω → ℝ` (`content.tex:364`). -/
def biconjPair {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))} (g : Ω × Ω → ℝ) :
    EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EReal :=
  TauCeti.fenchelConjugate (prodInnerBilin M) (ambientPairConj g)

/-- Definitional unfolding of `biconjPair`. -/
theorem biconjPair_def {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))} (g : Ω × Ω → ℝ) :
    biconjPair g = TauCeti.fenchelConjugate (prodInnerBilin M) (ambientPairConj g) :=
  (rfl)

private lemma innerₗ_flip_eq (M : ℕ) :
    (innerₗ (EuclideanSpace ℝ (Fin M))).flip = innerₗ (EuclideanSpace ℝ (Fin M)) := by
  ext x y; simp

/-- `ambientConj f w = ⨆ x : Ω, ((⟪x, w⟫ - f x : ℝ) : EReal)`. -/
theorem ambientConj_eq_iSup {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))} (f : Ω → ℝ)
    (w : EuclideanSpace ℝ (Fin M)) :
    ambientConj f w = ⨆ x : Ω, ((⟪(x : EuclideanSpace ℝ (Fin M)), w⟫ - f x : ℝ) : EReal) := by
  rw [ambientConj_def, TauCeti.fenchelConjugate_apply]
  refine le_antisymm (iSup_le fun x ↦ ?_) (iSup_le fun x ↦ ?_)
  · by_cases hx : x ∈ Ω
    · simp only [innerₗ_apply_apply, extendToAmbient_of_mem f hx, ← EReal.coe_sub]
      exact le_iSup (fun y : Ω ↦ ((⟪(y : EuclideanSpace ℝ (Fin M)), w⟫ - f y : ℝ) : EReal))
        ⟨x, hx⟩
    · simp only [extendToAmbient_of_notMem f hx]
      rw [EReal.sub_top]; exact bot_le
  · refine le_trans ?_ (le_iSup (fun y : EuclideanSpace ℝ (Fin M) ↦
      ((innerₗ (EuclideanSpace ℝ (Fin M)) y w : ℝ) : EReal) - extendToAmbient f y) x.1)
    simp [EReal.coe_sub]

/-- `ambientPairConj g q = ⨆ p : Ω × Ω, ((⟪p.1, q.1⟫ + ⟪p.2, q.2⟫ - g p : ℝ) : EReal)`. -/
theorem ambientPairConj_eq_iSup {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))} (g : Ω × Ω → ℝ)
    (q : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) :
    ambientPairConj g q =
      ⨆ p : Ω × Ω, ((⟪(p.1 : EuclideanSpace ℝ (Fin M)), q.1⟫ +
        ⟪(p.2 : EuclideanSpace ℝ (Fin M)), q.2⟫ - g p : ℝ) : EReal) := by
  rw [ambientPairConj_def, TauCeti.fenchelConjugate_apply]
  refine le_antisymm (iSup_le fun p ↦ ?_) (iSup_le fun p ↦ ?_)
  · by_cases hp : p.1 ∈ Ω ∧ p.2 ∈ Ω
    · simp only [prodInnerBilin_apply, extendPairwiseToAmbient_of_mem g hp.1 hp.2, ← EReal.coe_sub]
      exact le_iSup (fun r : Ω × Ω ↦ ((⟪(r.1 : EuclideanSpace ℝ (Fin M)), q.1⟫ +
        ⟪(r.2 : EuclideanSpace ℝ (Fin M)), q.2⟫ - g r : ℝ) : EReal)) (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
    · simp only [extendPairwiseToAmbient_of_notMem g hp]
      rw [EReal.sub_top]; exact bot_le
  · refine le_trans ?_ (le_iSup (fun r : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) ↦
      ((prodInnerBilin M r q : ℝ) : EReal) - extendPairwiseToAmbient g r) (p.1.1, p.2.1))
    simp [EReal.coe_sub]

private lemma ambientConj_eq_neg_iInf {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))}
    [CompactSpace Ω] [Nonempty Ω] {f : Ω → ℝ} (hf : LowerSemicontinuous f)
    (w : EuclideanSpace ℝ (Fin M)) :
    ambientConj f w =
      ((-(⨅ x : Ω, (f x - ⟪w, (x : EuclideanSpace ℝ (Fin M))⟫)) : ℝ) : EReal) := by
  have hlsc : LowerSemicontinuous fun x : Ω ↦ f x - ⟪w, (x : EuclideanSpace ℝ (Fin M))⟫ := by
    simpa [sub_eq_add_neg] using
      hf.add (continuous_const.inner continuous_subtype_val).neg.lowerSemicontinuous
  obtain ⟨x₀, hx₀⟩ := exists_isMinOn_of_lsc hlsc
  have hinf : (⨅ x : Ω, (f x - ⟪w, (x : EuclideanSpace ℝ (Fin M))⟫)) =
      f x₀ - ⟪w, (x₀ : EuclideanSpace ℝ (Fin M))⟫ :=
    le_antisymm (ciInf_le ⟨_, forall_mem_range.mpr hx₀⟩ x₀) (le_ciInf hx₀)
  rw [ambientConj_eq_iSup, hinf]
  refine le_antisymm (iSup_le fun x ↦ EReal.coe_le_coe_iff.mpr ?_) ?_
  · rw [real_inner_comm]; linarith [hx₀ x]
  · refine le_trans (le_of_eq ?_)
      (le_iSup (fun y : Ω ↦ ((⟪(y : EuclideanSpace ℝ (Fin M)), w⟫ - f y : ℝ) : EReal)) x₀)
    congr 1; rw [real_inner_comm]; ring

private lemma ambientPairConj_eq_neg_iInf {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))}
    [CompactSpace Ω] [Nonempty Ω] {g : Ω × Ω → ℝ} (hg : LowerSemicontinuous g)
    (q : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) :
    ambientPairConj g q =
      ((-(⨅ p : Ω × Ω, (g p - ⟪q.1, (p.1 : EuclideanSpace ℝ (Fin M))⟫ -
        ⟪q.2, (p.2 : EuclideanSpace ℝ (Fin M))⟫)) : ℝ) : EReal) := by
  have hc1 : Continuous fun p : Ω × Ω ↦ ⟪q.1, (p.1 : EuclideanSpace ℝ (Fin M))⟫ :=
    continuous_const.inner (continuous_subtype_val.comp continuous_fst)
  have hc2 : Continuous fun p : Ω × Ω ↦ ⟪q.2, (p.2 : EuclideanSpace ℝ (Fin M))⟫ :=
    continuous_const.inner (continuous_subtype_val.comp continuous_snd)
  have hlsc : LowerSemicontinuous fun p : Ω × Ω ↦
      g p - ⟪q.1, (p.1 : EuclideanSpace ℝ (Fin M))⟫ -
        ⟪q.2, (p.2 : EuclideanSpace ℝ (Fin M))⟫ := by
    simpa [sub_eq_add_neg, add_assoc] using hg.add (hc1.neg.add hc2.neg).lowerSemicontinuous
  obtain ⟨p₀, hp₀⟩ := exists_isMinOn_of_lsc hlsc
  have hinf : (⨅ p : Ω × Ω, (g p - ⟪q.1, (p.1 : EuclideanSpace ℝ (Fin M))⟫ -
      ⟪q.2, (p.2 : EuclideanSpace ℝ (Fin M))⟫)) =
      g p₀ - ⟪q.1, p₀.1.1⟫ - ⟪q.2, p₀.2.1⟫ :=
    le_antisymm (ciInf_le ⟨_, forall_mem_range.mpr hp₀⟩ p₀) (le_ciInf hp₀)
  rw [ambientPairConj_eq_iSup, hinf]
  refine le_antisymm (iSup_le fun p ↦ EReal.coe_le_coe_iff.mpr ?_) ?_
  · rw [real_inner_comm q.1 (p.1 : EuclideanSpace ℝ (Fin M)),
      real_inner_comm q.2 (p.2 : EuclideanSpace ℝ (Fin M))]
    linarith [hp₀ p]
  · refine le_trans (le_of_eq ?_)
      (le_iSup (fun r : Ω × Ω ↦ ((⟪(r.1 : EuclideanSpace ℝ (Fin M)), q.1⟫ +
        ⟪(r.2 : EuclideanSpace ℝ (Fin M)), q.2⟫ - g r : ℝ) : EReal)) p₀)
    congr 1
    rw [real_inner_comm q.1 (p₀.1 : EuclideanSpace ℝ (Fin M)),
      real_inner_comm q.2 (p₀.2 : EuclideanSpace ℝ (Fin M))]; ring

/-- **Effective domain of the biconjugate** (`content.tex:366`): for compact nonempty
`Ω ⊆ ℝ^M` and lower semicontinuous `f : Ω → ℝ`, `{x | biconj f x ≠ ⊤} = convexHull ℝ Ω`. -/
theorem effectiveDomain_biconj_eq_convexHull {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))}
    (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty) {f : Ω → ℝ} (hf : LowerSemicontinuous f) :
    {x : EuclideanSpace ℝ (Fin M) | biconj f x ≠ ⊤} = convexHull ℝ Ω := by
  have : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ_comp
  have : Nonempty Ω := hΩ_ne.to_subtype
  refine Set.Subset.antisymm ?_ ?_
  · intro x₀ hx₀
    by_contra hx₀_not
    obtain ⟨ℓ, u, hlu, hux₀⟩ :=
      geometric_hahn_banach_closed_point (convex_convexHull ℝ Ω) hΩ_comp.convexHull.isClosed hx₀_not
    let w : EuclideanSpace ℝ (Fin M) := (InnerProductSpace.toDual ℝ _).symm ℓ
    have hw : ∀ y : EuclideanSpace ℝ (Fin M), ⟪y, w⟫ = ℓ y := fun y ↦ by
      rw [real_inner_comm]; exact InnerProductSpace.toDual_symm_apply
    obtain ⟨m, hm⟩ := bddBelow_of_lsc hf
    have hδ : 0 < ⟪x₀, w⟫ - u := by rw [hw x₀]; linarith
    have hbiconj_ge : ∀ t : ℝ, 0 < t → ((t * (⟪x₀, w⟫ - u) + m : ℝ) : EReal) ≤ biconj f x₀ := by
      intro t ht
      have hconj_le : ambientConj f (t • w) ≤ ((t * u - m : ℝ) : EReal) := by
        rw [ambientConj_eq_iSup]
        refine iSup_le fun y ↦ EReal.coe_le_coe_iff.mpr ?_
        have hyu : ⟪(y : EuclideanSpace ℝ (Fin M)), w⟫ ≤ u := by
          rw [hw y.1]; exact (hlu y.1 (subset_convexHull ℝ Ω y.2)).le
        rw [real_inner_smul_right]; nlinarith [hm y]
      have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin M)))
        (ambientConj f) (t • w) x₀
      rw [← biconj_def, innerₗ_apply_apply, real_inner_smul_left, real_inner_comm x₀ w] at hsub
      refine le_trans ?_ hsub
      rw [ambientConj_eq_neg_iInf hf (t • w)] at hconj_le ⊢
      rw [EReal.coe_le_coe_iff] at hconj_le
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith
    apply hx₀
    cases hbx : biconj f x₀ with
    | top => rfl
    | bot =>
      have h1 := hbiconj_ge 1 zero_lt_one; rw [hbx] at h1
      exact absurd h1 (not_le.mpr (EReal.bot_lt_coe _))
    | coe r =>
      let t : ℝ := max 1 ((r - m + 1) / (⟪x₀, w⟫ - u))
      have h1 := hbiconj_ge t (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      rw [hbx, EReal.coe_le_coe_iff] at h1
      have h3 : r - m + 1 ≤ t * (⟪x₀, w⟫ - u) := (div_le_iff₀ hδ).mp (le_max_right _ _)
      linarith
  · refine convexHull_min ?_ ?_
    · intro x hx
      change biconj f x ≠ ⊤
      have hle : biconj f x ≤ extendToAmbient f x := by
        rw [biconj_def, ambientConj_def]
        conv_lhs => arg 1; rw [← innerₗ_flip_eq M]
        exact TauCeti.fenchelConjugate_flip_fenchelConjugate_le
          (innerₗ (EuclideanSpace ℝ (Fin M))) (extendToAmbient f) x
      rw [extendToAmbient_of_mem f hx] at hle
      exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
    · intro x₁ hx₁ x₂ hx₂ a b ha hb hab
      change biconj f (a • x₁ + b • x₂) ≠ ⊤
      have hne_bot : ∀ x, biconj f x ≠ ⊥ := fun x ↦ by
        rw [biconj_def]
        exact TauCeti.fenchelConjugate_ne_bot (B := innerₗ (EuclideanSpace ℝ (Fin M)))
          (x := 0) (by rw [ambientConj_eq_neg_iInf hf 0]; exact EReal.coe_ne_top _) x
      have h1_coe := EReal.coe_toReal hx₁ (hne_bot x₁)
      have h2_coe := EReal.coe_toReal hx₂ (hne_bot x₂)
      have hcomb := TauCeti.convex_epigraph_fenchelConjugate
        (innerₗ (EuclideanSpace ℝ (Fin M))) (ambientConj f)
        (x := (x₁, (biconj f x₁).toReal)) (by simp [← biconj_def, h1_coe])
        (y := (x₂, (biconj f x₂).toReal)) (by simp [← biconj_def, h2_coe]) ha hb hab
      change biconj f (a • x₁ + b • x₂) ≤
        ((a * (biconj f x₁).toReal + b * (biconj f x₂).toReal : ℝ) : EReal) at hcomb
      exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hcomb

end AmbientConjugates

/-! ### Part 2: Degree-1 Polynomial Characterization and General Theorem 3.7 -/

section DegreeOneGeneral

/-- A continuous function on `Ω ⊆ ℝ^M` is a polynomial of total degree at most `1` iff it is
affine: `x ↦ ⟪w, x⟫ + c`. -/
theorem isPolyOfDegreeLe_one_iff {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))} {φ : C(Ω, ℝ)} :
    IsPolyOfDegreeLe 1 φ ↔
      ∃ (w : EuclideanSpace ℝ (Fin M)) (c : ℝ),
        ∀ x : Ω, φ x = ⟪w, (x : EuclideanSpace ℝ (Fin M))⟫ + c := by
  rw [isPolyOfDegreeLe_iff]
  constructor
  · rintro ⟨p, hpdeg, hpeq⟩
    let c : ℝ := p.coeff 0
    let w : EuclideanSpace ℝ (Fin M) :=
      WithLp.toLp 2 (fun i : Fin M ↦ p.coeff (Finsupp.single i 1))
    refine ⟨w, c, fun x ↦ ?_⟩
    rw [hpeq x, MvPolynomial.eval_eq']
    have hsupp : ∀ d ∈ p.support, d = 0 ∨ ∃ i : Fin M, d = Finsupp.single i 1 := by
      intro d hd
      have hd_le : d.sum (fun _ e ↦ e) ≤ 1 :=
        (Finset.le_sup (f := fun s : Fin M →₀ ℕ ↦ s.sum (fun _ e ↦ e)) hd).trans hpdeg
      by_cases hd0 : d = 0
      · exact Or.inl hd0
      · right
        obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd0
        refine ⟨i, ?_⟩
        have hdi_pos : 1 ≤ d i :=
          Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
        have hdi_le : d i ≤ d.sum (fun _ e ↦ e) :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
        have hdi_eq : d i = 1 := le_antisymm (hdi_le.trans hd_le) hdi_pos
        ext j
        by_cases hji : j = i
        · subst hji; simp [hdi_eq]
        · rw [Finsupp.single_eq_of_ne hji]
          by_contra hdj
          have hpair : d i + d j ≤ d.sum (fun _ e ↦ e) := by
            have hsub : ({i, j} : Finset (Fin M)) ⊆ d.support := by
              intro k hk
              rcases Finset.mem_insert.mp hk with rfl | hk'
              · exact hi
              · rw [Finset.mem_singleton.mp hk']; exact Finsupp.mem_support_iff.mpr hdj
            calc d i + d j = ∑ k ∈ ({i, j} : Finset (Fin M)), d k := by
                    rw [Finset.sum_pair (Ne.symm hji)]
              _ ≤ d.sum (fun _ e ↦ e) :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.zero_le _)
          have hdj_pos : 1 ≤ d j := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hdj)
          omega
    let S : Finset (Fin M →₀ ℕ) :=
      insert (0 : Fin M →₀ ℕ) (Finset.univ.image fun i : Fin M ↦ Finsupp.single i 1)
    have hsub : p.support ⊆ S := fun d hd ↦ by
      rcases hsupp d hd with rfl | ⟨i, rfl⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    have hsum_eq :
        ∑ d ∈ p.support,
            p.coeff d * ∏ i : Fin M, (x : EuclideanSpace ℝ (Fin M)) i ^ d i =
          ∑ d ∈ S,
            p.coeff d * ∏ i : Fin M, (x : EuclideanSpace ℝ (Fin M)) i ^ d i :=
      Finset.sum_subset hsub fun d _ hd_not ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hd_not, zero_mul]
    rw [hsum_eq]
    have hzero_notMem :
        (0 : Fin M →₀ ℕ) ∉ Finset.univ.image (fun i : Fin M ↦ Finsupp.single i 1) := by
      intro hmem; rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
      have h1 := DFunLike.congr_fun hi i; simp at h1
    rw [Finset.sum_insert hzero_notMem]
    have hinj : Function.Injective (fun i : Fin M ↦ Finsupp.single i (1 : ℕ)) := fun i j hij ↦ by
      by_contra hne; have h1 := DFunLike.congr_fun hij i
      simp [Finsupp.single_eq_of_ne hne] at h1
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    have hinner : ⟪w, (x : EuclideanSpace ℝ (Fin M))⟫ =
        ∑ i : Fin M,
          p.coeff (Finsupp.single i 1) * (x : EuclideanSpace ℝ (Fin M)) i := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [w, mul_comm]
    rw [hinner]
    have hterm : ∀ i : Fin M,
        p.coeff (Finsupp.single i 1) *
          ∏ j : Fin M,
            (x : EuclideanSpace ℝ (Fin M)) j ^ (Finsupp.single i 1) j =
          p.coeff (Finsupp.single i 1) * (x : EuclideanSpace ℝ (Fin M)) i :=
      fun i ↦ by
        rw [Finset.prod_eq_single i
          (fun j _ hji ↦ by rw [Finsupp.single_eq_of_ne hji, pow_zero])
          (fun hi ↦ absurd (Finset.mem_univ i) hi),
          Finsupp.single_eq_same, pow_one]
    simp_rw [hterm]; simp [c, add_comm]
  · rintro ⟨w, c, hφ⟩
    let p : MvPolynomial (Fin M) ℝ :=
      MvPolynomial.C c + ∑ i : Fin M, MvPolynomial.C (w i) * MvPolynomial.X i
    refine ⟨p, ?_, fun x ↦ ?_⟩
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp [MvPolynomial.totalDegree_X]
    · rw [hφ x]
      simp only [p, map_add, MvPolynomial.eval_C, map_sum, map_mul, MvPolynomial.eval_X]
      rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]; rw [add_comm]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private def linearOnSet {M : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin M)))
    (w : EuclideanSpace ℝ (Fin M)) : C(Ω, ℝ) :=
  ⟨fun x ↦ ⟪w, (x : EuclideanSpace ℝ (Fin M))⟫, continuous_const.inner continuous_subtype_val⟩

private lemma linearOnSet_apply {M : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin M)))
    (w : EuclideanSpace ℝ (Fin M)) (x : Ω) :
    linearOnSet Ω w x = ⟪w, (x : EuclideanSpace ℝ (Fin M))⟫ :=
  rfl

private lemma isPolyOfDegreeLe_one_linearOnSet {M : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin M)))
    (w : EuclideanSpace ℝ (Fin M)) :
    IsPolyOfDegreeLe 1 (linearOnSet Ω w) :=
  isPolyOfDegreeLe_one_iff.mpr ⟨w, 0, fun x ↦ by simp [linearOnSet_apply]⟩

private lemma ereal_neg_iSup_aux {ι : Sort*} (f : ι → EReal) : -(⨆ i, f i) = ⨅ i, (-f i) := by
  refine le_antisymm (le_iInf fun i ↦ EReal.neg_le_neg_iff.mpr (le_iSup f i)) ?_
  rw [← neg_neg (⨅ i, (-f i))]
  refine EReal.neg_le_neg_iff.mpr (iSup_le fun i ↦ ?_)
  rw [← neg_neg (f i)]; exact EReal.neg_le_neg_iff.mpr (iInf_le (fun j ↦ -f j) i)

private lemma ereal_neg_iInf_aux {ι : Sort*} (f : ι → EReal) : -(⨅ i, f i) = ⨆ i, (-f i) := by
  rw [← neg_neg (⨆ i, (-f i)), ereal_neg_iSup_aux]; simp_rw [neg_neg]

private lemma ereal_iSup_add_iSup_le_aux {α β : Type*} [Nonempty α] [Nonempty β]
    (a : α → EReal) (b : β → EReal) (ha : ∀ x, a x ≠ ⊥) (hb : ∀ y, b y ≠ ⊥) :
    (⨆ x, a x) + (⨆ y, b y) ≤ ⨆ p : α × β, (a p.1 + b p.2) := by
  obtain ⟨x₀⟩ := ‹Nonempty α›; obtain ⟨y₀⟩ := ‹Nonempty β›
  cases hS : (⨆ p : α × β, (a p.1 + b p.2)) with
  | top => exact le_top
  | bot =>
    exfalso
    have h1 : a x₀ + b y₀ ≤ ⊥ := hS ▸ le_iSup (fun p : α × β ↦ a p.1 + b p.2) (x₀, y₀)
    rcases EReal.add_eq_bot_iff.mp (le_bot_iff.mp h1) with h | h
    · exact ha x₀ h
    · exact hb y₀ h
  | coe r =>
    have hpair : ∀ x y, a x + b y ≤ (r : EReal) := fun x y ↦
      hS ▸ le_iSup (fun p : α × β ↦ a p.1 + b p.2) (x, y)
    have ha_top : ∀ x, a x ≠ ⊤ := fun x ht ↦ by
      have h := hpair x y₀; rw [ht, EReal.top_add_of_ne_bot (hb y₀)] at h; simp at h
    have hb_top : ∀ y, b y ≠ ⊤ := fun y ht ↦ by
      have h := hpair x₀ y; rw [ht, EReal.add_top_of_ne_bot (ha x₀)] at h; simp at h
    have hsupA_le : ∀ y, (⨆ x, a x) ≤ ((r - (b y).toReal : ℝ) : EReal) := fun y ↦ iSup_le fun x ↦ by
      have hx := EReal.coe_toReal (ha_top x) (ha x); have hy := EReal.coe_toReal (hb_top y) (hb y)
      have h1 := hpair x y; rw [← hx, ← hy, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
      rw [← hx, EReal.coe_le_coe_iff]; linarith
    have hA_coe := EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) (hsupA_le y₀))
      (ne_bot_of_le_ne_bot (ha x₀) (le_iSup a x₀))
    have hsupB_le : (⨆ y, b y) ≤ ((r - (⨆ x, a x).toReal : ℝ) : EReal) := iSup_le fun y ↦ by
      have hy := EReal.coe_toReal (hb_top y) (hb y); have h1 := hsupA_le y
      rw [← hA_coe, EReal.coe_le_coe_iff] at h1; rw [← hy, EReal.coe_le_coe_iff]; linarith
    calc (⨆ x, a x) + (⨆ y, b y)
        ≤ (((⨆ x, a x).toReal : ℝ) : EReal) + ((r - (⨆ x, a x).toReal : ℝ) : EReal) := by
          rw [hA_coe]; exact add_le_add le_rfl hsupB_le
      _ = (r : EReal) := by rw [← EReal.coe_add]; congr 1; ring

private lemma sum_ne_bot_of_forall {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b u hb ih =>
    rw [Finset.sum_insert hb]
    exact EReal.add_ne_bot_iff.mpr
      ⟨hf b (Finset.mem_insert_self b u), ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)⟩

private lemma sum_iSup_eq_iSup_sum {ι α : Type*} [Nonempty α] (s : Finset ι)
    (F : ι → α → EReal) (hbot : ∀ i ∈ s, ∀ w : α, F i w ≠ ⊥) :
    ∑ i ∈ s, (⨆ w : α, F i w) = ⨆ y : ι → α, ∑ i ∈ s, F i (y i) := by
  classical
  refine le_antisymm ?_ (iSup_le fun y ↦ Finset.sum_le_sum fun i _ ↦ le_iSup (F i) (y i))
  obtain ⟨w₀⟩ := ‹Nonempty α›
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact le_iSup (fun _ : ι → α ↦ (0 : EReal)) (fun _ ↦ w₀)
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have hbot_a : ∀ w, F a w ≠ ⊥ := hbot a (Finset.mem_insert_self a t)
    have hbot_t : ∀ i ∈ t, ∀ w, F i w ≠ ⊥ := fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi)
    have hsum_t_ne_bot : ∀ y : ι → α, ∑ i ∈ t, F i (y i) ≠ ⊥ := fun y ↦
      sum_ne_bot_of_forall t (fun i ↦ F i (y i)) (fun i hi ↦ hbot_t i hi (y i))
    refine (add_le_add_right (ih hbot_t) _).trans ?_
    refine (ereal_iSup_add_iSup_le_aux (F a) (fun y : ι → α ↦ ∑ i ∈ t, F i (y i))
      hbot_a hsum_t_ne_bot).trans (iSup_le fun ⟨wa, y⟩ ↦ ?_)
    let y' : ι → α := Function.update y a wa
    refine le_trans (le_of_eq ?_) (le_iSup (fun z : ι → α ↦ ∑ i ∈ insert a t, F i (z i)) y')
    rw [Finset.sum_insert ha]
    congr 1
    · simp [y']
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [y', show i ≠ a from fun h ↦ ha (h ▸ hi)]

private lemma convex_epigraph_finset_sum_real {ι α : Type*} [Fintype ι] [AddCommMonoid α]
    [Module ℝ α] (F : ι → α → EReal)
    (hconv : ∀ i : ι, Convex ℝ {p : α × ℝ | F i p.1 ≤ (p.2 : EReal)})
    (hreal : ∀ i x, F i x = ((F i x).toReal : EReal)) :
    Convex ℝ {p : (ι → α) × ℝ | ∑ i : ι, F i (p.1 i) ≤ (p.2 : EReal)} := by
  intro ⟨y₁, r₁⟩ h₁ ⟨y₂, r₂⟩ h₂ a b ha hb hab
  change ∑ i : ι, F i ((a • y₁ + b • y₂) i) ≤ ((a * r₁ + b * r₂ : ℝ) : EReal)
  have h1' : ∑ i : ι, (F i (y₁ i)).toReal ≤ r₁ := by
    have hsum : ∑ i : ι, F i (y₁ i) = ((∑ i : ι, (F i (y₁ i)).toReal : ℝ) : EReal) := by
      rw [ereal_coe_finset_sum]; exact Finset.sum_congr rfl fun i _ ↦ hreal i (y₁ i)
    have h1'' : ∑ i : ι, F i (y₁ i) ≤ (r₁ : EReal) := h₁
    rwa [hsum, EReal.coe_le_coe_iff] at h1''
  have h2' : ∑ i : ι, (F i (y₂ i)).toReal ≤ r₂ := by
    have hsum : ∑ i : ι, F i (y₂ i) = ((∑ i : ι, (F i (y₂ i)).toReal : ℝ) : EReal) := by
      rw [ereal_coe_finset_sum]; exact Finset.sum_congr rfl fun i _ ↦ hreal i (y₂ i)
    have h2'' : ∑ i : ι, F i (y₂ i) ≤ (r₂ : EReal) := h₂
    rwa [hsum, EReal.coe_le_coe_iff] at h2''
  calc ∑ i : ι, F i ((a • y₁ + b • y₂) i)
      ≤ ∑ i : ι, ((a * (F i (y₁ i)).toReal + b * (F i (y₂ i)).toReal : ℝ) : EReal) :=
        Finset.sum_le_sum fun i _ ↦ hconv i (x := (y₁ i, (F i (y₁ i)).toReal))
          (by simp [← hreal i (y₁ i)]) (y := (y₂ i, (F i (y₂ i)).toReal))
          (by simp [← hreal i (y₂ i)]) ha hb hab
    _ = ((∑ i : ι, (a * (F i (y₁ i)).toReal + b * (F i (y₂ i)).toReal) : ℝ) : EReal) :=
        (ereal_coe_finset_sum _ _).symm
    _ ≤ ((a * r₁ + b * r₂ : ℝ) : EReal) := by
        rw [EReal.coe_le_coe_iff, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left h1' ha) (mul_le_mul_of_nonneg_left h2' hb)

private lemma sum_filter_attach_dite {α : Type*} (E : Finset α) (P : α → Prop)
    [DecidablePred P] [DecidablePred (· ∈ E)] (h : E → ℝ) :
    ∑ e ∈ E.filter P, (if hE : e ∈ E then h ⟨e, hE⟩ else 0) =
      ∑ e ∈ E.attach.filter (fun e ↦ P e.1), h e := by
  rw [← Finset.sum_attach (E.filter P)]
  refine Finset.sum_bij (fun e _ ↦ ⟨e.1, (Finset.mem_filter.mp e.2).1⟩)
    (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp e.2).2⟩)
    (fun _ _ _ _ h' ↦ Subtype.ext (Subtype.mk.inj h'))
    (fun e he ↦ ⟨⟨e.1, Finset.mem_filter.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩⟩,
      Finset.mem_attach _ _, rfl⟩)
    (fun e _ ↦ by have heE := (Finset.mem_filter.mp e.2).1; simp [heE])

private def piSingleVecCLM {V : Type*} [DecidableEq V] {M : ℕ} (u : V) :
    EuclideanSpace ℝ (Fin M) →L[ℝ] (V → EuclideanSpace ℝ (Fin M)) :=
  ContinuousLinearMap.pi fun v ↦
    if v = u then ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin M)) else 0

private lemma sum_piSingleVecCLM {V : Type*} [Fintype V] [DecidableEq V] {M : ℕ}
    (y : V → EuclideanSpace ℝ (Fin M)) :
    ∑ u : V, piSingleVecCLM u (y u) = y := by
  ext v
  have hterm : ∀ u : V, piSingleVecCLM u (y u) v = if v = u then y u else 0 := fun u ↦ by
    simp only [piSingleVecCLM, ContinuousLinearMap.pi_apply]
    split_ifs <;> simp
  simp [Finset.sum_apply, hterm]

private def toStrongDualPi {V : Type*} [Fintype V] {M : ℕ}
    (x : V → EuclideanSpace ℝ (Fin M)) :
    StrongDual ℝ (V → EuclideanSpace ℝ (Fin M)) :=
  ∑ u : V, ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin M))) (x u)).comp
    (ContinuousLinearMap.proj u)

private lemma toStrongDualPi_apply {V : Type*} [Fintype V] {M : ℕ}
    (x y : V → EuclideanSpace ℝ (Fin M)) :
    toStrongDualPi x y = ∑ u : V, ⟪x u, y u⟫ := by
  simp [toStrongDualPi]

private lemma toStrongDualPi_surjective {V : Type*} [Fintype V] {M : ℕ} :
    Function.Surjective (toStrongDualPi (V := V) (M := M)) := by
  classical
  intro ℓ
  refine ⟨fun u ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin M))).symm
    (ℓ.comp (piSingleVecCLM u)), ?_⟩
  ext y; rw [toStrongDualPi_apply]
  conv_rhs => rw [← sum_piSingleVecCLM y]
  rw [map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [InnerProductSpace.toDual_symm_apply]; rfl

private lemma fenchelConjugate_sum_ambientConj {V : Type*} [Fintype V] {M : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin M))} [CompactSpace Ω] [Nonempty Ω]
    {fV : V → Ω → ℝ} (hfV : ∀ u, LowerSemicontinuous (fV u))
    (x : V → EuclideanSpace ℝ (Fin M)) :
    TauCeti.fenchelConjugate TauCeti.strongDualPairing
      (fun y : V → EuclideanSpace ℝ (Fin M) ↦ ∑ u : V, ambientConj (fV u) (y u))
      (toStrongDualPi x) =
      ∑ u : V, biconj (fV u) (x u) := by
  rw [TauCeti.fenchelConjugate_apply]
  have hrew : ∀ y : V → EuclideanSpace ℝ (Fin M),
      ((TauCeti.strongDualPairing y (toStrongDualPi x) : ℝ) : EReal) -
        ∑ u : V, ambientConj (fV u) (y u) =
        ∑ u : V, (((⟪y u, x u⟫ : ℝ) : EReal) - ambientConj (fV u) (y u)) := by
    intro y
    rw [TauCeti.strongDualPairing_apply, toStrongDualPi_apply]
    have hcr : ∀ u, ambientConj (fV u) (y u) = ((ambientConj (fV u) (y u)).toReal : EReal) :=
      fun u ↦ by rw [ambientConj_eq_neg_iInf (hfV u) (y u)]; simp
    have hsum : ∑ u : V, ambientConj (fV u) (y u) =
        ((∑ u : V, (ambientConj (fV u) (y u)).toReal : ℝ) : EReal) := by
      rw [ereal_coe_finset_sum]; exact Finset.sum_congr rfl fun u _ ↦ hcr u
    rw [hsum, ← EReal.coe_sub, ← Finset.sum_sub_distrib, ereal_coe_finset_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [EReal.coe_sub, ← hcr u, real_inner_comm]
  simp_rw [hrew]
  rw [← sum_iSup_eq_iSup_sum Finset.univ
    (fun u w ↦ ((⟪w, x u⟫ : ℝ) : EReal) - ambientConj (fV u) w)
    (fun u _ w ↦ by
      rw [ambientConj_eq_neg_iInf (hfV u) w, ← EReal.coe_sub]; exact EReal.coe_ne_bot _)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [biconj_def, TauCeti.fenchelConjugate_apply]; simp [innerₗ_apply_apply]

private lemma sum_ambientConj_bddAbove_ball {V : Type*} [Fintype V] {M : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin M))} [CompactSpace Ω]
    {fV : V → Ω → ℝ} (hfV : ∀ u, LowerSemicontinuous (fV u)) :
    ∃ K : ℝ, ∀ y ∈ Metric.ball (0 : V → EuclideanSpace ℝ (Fin M)) 1,
      ∑ u : V, ambientConj (fV u) (y u) ≤ (K : EReal) := by
  obtain ⟨R, hR⟩ := isCompact_univ.bddAbove_image
    (continuous_norm.comp (continuous_subtype_val (p := (· ∈ Ω)))).continuousOn
  choose mV hmV using fun u : V ↦ bddBelow_of_lsc (hfV u)
  refine ⟨∑ u : V, (max R 0 - mV u), fun y hy ↦ ?_⟩
  rw [ereal_coe_finset_sum]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  rw [ambientConj_eq_iSup]
  refine iSup_le fun x ↦ EReal.coe_le_coe_iff.mpr ?_
  have hyu : ‖y u‖ ≤ 1 := (norm_le_pi_norm y u).trans
    (by simpa [Metric.mem_ball, dist_zero_right] using hy : ‖y‖ < 1).le
  have hxR : ‖(x : EuclideanSpace ℝ (Fin M))‖ ≤ max R 0 :=
    (hR ⟨x, mem_univ x, rfl⟩).trans (le_max_left R 0)
  have hinner : ⟪(x : EuclideanSpace ℝ (Fin M)), y u⟫ ≤ max R 0 :=
    (real_inner_le_norm _ _).trans
      ((mul_le_mul hxR hyu (norm_nonneg _) (le_max_right R 0)).trans (by rw [mul_one]))
  linarith [hmV u x]

private def edgeToVertexCLM {V : Type*} [DecidableEq V] {M : ℕ} (E : Finset (V × V)) :
    (E → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) →L[ℝ]
      (V → EuclideanSpace ℝ (Fin M)) :=
  ContinuousLinearMap.pi fun u ↦
    -(∑ e ∈ E.attach.filter (fun e ↦ e.1.1 = u),
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin M)) (EuclideanSpace ℝ (Fin M))).comp
          (ContinuousLinearMap.proj e)) -
      ∑ e ∈ E.attach.filter (fun e ↦ e.1.2 = u),
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin M)) (EuclideanSpace ℝ (Fin M))).comp
          (ContinuousLinearMap.proj e)

private lemma edgeToVertexCLM_apply {V : Type*} [DecidableEq V] {M : ℕ} (E : Finset (V × V))
    (p : E → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) (u : V) :
    edgeToVertexCLM E p u =
      -(∑ e ∈ E.attach.filter (fun e ↦ e.1.1 = u), (p e).1) -
        ∑ e ∈ E.attach.filter (fun e ↦ e.1.2 = u), (p e).2 := by
  simp only [edgeToVertexCLM, ContinuousLinearMap.pi_apply, sub_apply, neg_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']

private lemma neg_toStrongDualPi_comp_edgeToVertexCLM {V : Type*} [Fintype V] [DecidableEq V]
    {M : ℕ} (E : Finset (V × V)) (x : V → EuclideanSpace ℝ (Fin M))
    (p : E → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) :
    (-(toStrongDualPi x).comp (edgeToVertexCLM E)) p =
      ∑ e : E, prodInnerBilin M (p e) (x e.1.1, x e.1.2) := by
  simp only [neg_apply, ContinuousLinearMap.comp_apply, toStrongDualPi_apply,
    edgeToVertexCLM_apply, inner_sub_right, inner_neg_right, inner_sum]
  have h1 : ∑ u : V, ∑ e ∈ E.attach.filter (fun e ↦ e.1.1 = u), ⟪x u, (p e).1⟫ =
      ∑ e : E, ⟪(p e).1, x e.1.1⟫ := by
    rw [Finset.attach_eq_univ,
      ← Finset.sum_fiberwise_of_maps_to (g := fun e : E ↦ e.1.1) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun e he ↦ ?_
    rw [(Finset.mem_filter.mp he).2, real_inner_comm]
  have h2 : ∑ u : V, ∑ e ∈ E.attach.filter (fun e ↦ e.1.2 = u), ⟪x u, (p e).2⟫ =
      ∑ e : E, ⟪(p e).2, x e.1.2⟫ := by
    rw [Finset.attach_eq_univ,
      ← Finset.sum_fiberwise_of_maps_to (g := fun e : E ↦ e.1.2) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun e he ↦ ?_
    rw [(Finset.mem_filter.mp he).2, real_inner_comm]
  have hsum : -(∑ u : V, (-(∑ e ∈ E.attach.filter (fun e ↦ e.1.1 = u), ⟪x u, (p e).1⟫) -
        ∑ e ∈ E.attach.filter (fun e ↦ e.1.2 = u), ⟪x u, (p e).2⟫)) =
      ∑ e : E, (⟪(p e).1, x e.1.1⟫ + ⟪(p e).2, x e.1.2⟫) := by
    rw [← Finset.sum_neg_distrib]
    have hpoint : ∀ u : V,
        -(-(∑ e ∈ E.attach.filter (fun e ↦ e.1.1 = u), ⟪x u, (p e).1⟫) -
            ∑ e ∈ E.attach.filter (fun e ↦ e.1.2 = u), ⟪x u, (p e).2⟫) =
          (∑ e ∈ E.attach.filter (fun e ↦ e.1.1 = u), ⟪x u, (p e).1⟫) +
            ∑ e ∈ E.attach.filter (fun e ↦ e.1.2 = u), ⟪x u, (p e).2⟫ := fun u ↦ by ring
    simp_rw [hpoint]
    rw [Finset.sum_add_distrib, h1, h2, ← Finset.sum_add_distrib]
  simpa [prodInnerBilin_apply] using hsum

private lemma real_iInf_add_const_deg1 {ι : Type*} [Nonempty ι] {f : ι → ℝ}
    (hbd : BddBelow (range f)) (c : ℝ) : (⨅ i, (f i + c)) = (⨅ i, f i) + c := by
  refine le_antisymm ?_ (le_ciInf fun i ↦ add_le_add_left (ciInf_le hbd i) c)
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun i ↦ sub_le_iff_le_add.mpr (ciInf_le ?_ i)
  obtain ⟨m, hm⟩ := hbd
  exact ⟨m + c, forall_mem_range.mpr fun j ↦ add_le_add_left (hm ⟨j, rfl⟩) c⟩

private lemma unconstrainedDualObjective_affine_shift {V : Type*} [Fintype V] [DecidableEq V]
    {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))} [CompactSpace Ω] [Nonempty Ω]
    (E : Finset (V × V)) {fV : V → Ω → ℝ} {fE : V × V → Ω × Ω → ℝ}
    (hfV : ∀ u, LowerSemicontinuous (fV u)) (hfE : ∀ e ∈ E, LowerSemicontinuous (fE e))
    (γ ψ : V × V → C(Ω, ℝ)) (g h : V × V → EuclideanSpace ℝ (Fin M)) (cγ cψ : V × V → ℝ)
    (hγ : ∀ e ∈ E, ∀ x : Ω, γ e x = ⟪g e, (x : EuclideanSpace ℝ (Fin M))⟫ + cγ e)
    (hψ : ∀ e ∈ E, ∀ y : Ω, ψ e y = ⟪h e, (y : EuclideanSpace ℝ (Fin M))⟫ + cψ e) :
    unconstrainedDualObjective E fV fE γ ψ =
      unconstrainedDualObjective E fV fE (fun e ↦ linearOnSet Ω (g e))
        (fun e ↦ linearOnSet Ω (h e)) := by
  rw [unconstrainedDualObjective_def, unconstrainedDualObjective_def]
  have hV : ∀ u : V,
      (⨅ x : Ω, (fV u x - dualLinearOp E γ ψ u x)) =
        (⨅ x : Ω, (fV u x - dualLinearOp E (fun e ↦ linearOnSet Ω (g e))
          (fun e ↦ linearOnSet Ω (h e)) u x)) +
        (∑ e ∈ E.filter (fun e ↦ e.1 = u), cγ e + ∑ e ∈ E.filter (fun e ↦ e.2 = u), cψ e) := by
    intro u
    have hfun : (fun x : Ω ↦ fV u x - dualLinearOp E γ ψ u x) =
        fun x ↦ (fV u x - dualLinearOp E (fun e ↦ linearOnSet Ω (g e))
          (fun e ↦ linearOnSet Ω (h e)) u x) +
          (∑ e ∈ E.filter (fun e ↦ e.1 = u), cγ e + ∑ e ∈ E.filter (fun e ↦ e.2 = u), cψ e) := by
      ext x; rw [dualLinearOp_apply, dualLinearOp_apply]
      have s1 : ∑ e ∈ E.filter (fun e ↦ e.1 = u), γ e x =
          (∑ e ∈ E.filter (fun e ↦ e.1 = u), linearOnSet Ω (g e) x) +
            ∑ e ∈ E.filter (fun e ↦ e.1 = u), cγ e := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun e he ↦ hγ e (Finset.mem_filter.mp he).1 x
      have s2 : ∑ e ∈ E.filter (fun e ↦ e.2 = u), ψ e x =
          (∑ e ∈ E.filter (fun e ↦ e.2 = u), linearOnSet Ω (h e) x) +
            ∑ e ∈ E.filter (fun e ↦ e.2 = u), cψ e := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun e he ↦ hψ e (Finset.mem_filter.mp he).1 x
      rw [s1, s2]; ring
    rw [hfun]
    have hlsc : LowerSemicontinuous (fun x : Ω ↦ fV u x -
        dualLinearOp E (fun e ↦ linearOnSet Ω (g e)) (fun e ↦ linearOnSet Ω (h e)) u x) := by
      simpa [sub_eq_add_neg] using
        (hfV u).add (dualLinearOp E (fun e ↦ linearOnSet Ω (g e))
          (fun e ↦ linearOnSet Ω (h e)) u).continuous.neg.lowerSemicontinuous
    obtain ⟨x₀, hx₀⟩ := exists_isMinOn_of_lsc hlsc
    exact real_iInf_add_const_deg1 ⟨_, forall_mem_range.mpr hx₀⟩ _
  have hE : ∀ e ∈ E,
      (⨅ p : Ω × Ω, (fE e p - γ e p.1 - ψ e p.2)) =
        (⨅ p : Ω × Ω, (fE e p - linearOnSet Ω (g e) p.1 - linearOnSet Ω (h e) p.2)) +
          (-(cγ e + cψ e)) := by
    intro e he
    have hfun : (fun p : Ω × Ω ↦ fE e p - γ e p.1 - ψ e p.2) =
        fun p ↦ (fE e p - linearOnSet Ω (g e) p.1 - linearOnSet Ω (h e) p.2) +
          (-(cγ e + cψ e)) := by
      ext p; rw [hγ e he p.1, hψ e he p.2, linearOnSet_apply, linearOnSet_apply]; ring
    rw [hfun]
    have hlsc : LowerSemicontinuous (fun p : Ω × Ω ↦
        fE e p - linearOnSet Ω (g e) p.1 - linearOnSet Ω (h e) p.2) := by
      simpa [sub_eq_add_neg, add_assoc] using (hfE e he).add
        (((linearOnSet Ω (g e)).continuous.comp continuous_fst).neg.add
          ((linearOnSet Ω (h e)).continuous.comp continuous_snd).neg).lowerSemicontinuous
    obtain ⟨p₀, hp₀⟩ := exists_isMinOn_of_lsc hlsc
    exact real_iInf_add_const_deg1 ⟨_, forall_mem_range.mpr hp₀⟩ _
  simp_rw [hV, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl hE, Finset.sum_add_distrib]
  have hsum1 : ∑ u : V, ∑ e ∈ E.filter (fun e ↦ e.1 = u), cγ e = ∑ e ∈ E, cγ e := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  have hsum2 : ∑ u : V, ∑ e ∈ E.filter (fun e ↦ e.2 = u), cψ e = ∑ e ∈ E, cψ e := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  rw [hsum1, hsum2, Finset.sum_neg_distrib, Finset.sum_add_distrib]; ring

/-- **General degree-1 relaxation** (Theorem 3.7, part 1, `eq:degree_1_relaxation_general`,
`content.tex:361-366`): for finite `V`, compact nonempty `Ω ⊆ ℝ^M`, lower semicontinuous unary
costs `fV` and pairwise costs `fE`, `(R-D^1)` equals the ambient biconjugate minimization
`inf_{x : V → ℝ^M} (∑ u, f_u^{**}(x_u) + ∑_{(u,v) ∈ E} f_{(u,v)}^{**}(x_u, x_v))`. -/
theorem degree_one_relaxation_general {V : Type*} [Fintype V] [DecidableEq V]
    {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))} [CompactSpace Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (E : Finset (V × V))
    {fV : V → Ω → ℝ} {fE : V × V → Ω × Ω → ℝ}
    (hfV : ∀ u, LowerSemicontinuous (fV u)) (hfE : ∀ e ∈ E, LowerSemicontinuous (fE e)) :
    polyDualVal E fV fE 1 =
      ⨅ x : V → EuclideanSpace ℝ (Fin M),
        (∑ u : V, biconj (fV u) (x u) + ∑ e ∈ E, biconjPair (fE e) (x e.1, x e.2)) := by
  classical
  let X := E → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)
  let Y := V → EuclideanSpace ℝ (Fin M)
  let A : X →L[ℝ] Y := edgeToVertexCLM E
  let f : X → EReal := fun p ↦ ∑ e : E, ambientPairConj (fE e.1) (p e)
  let g : Y → EReal := fun y ↦ ∑ u : V, ambientConj (fV u) (y u)
  have hf_real : ∀ (e : E) q,
      ambientPairConj (fE e.1) q = ((ambientPairConj (fE e.1) q).toReal : EReal) :=
    fun e q ↦ by rw [ambientPairConj_eq_neg_iInf (hfE e.1 e.2) q]; simp
  have hg_real : ∀ u w,
      ambientConj (fV u) w = ((ambientConj (fV u) w).toReal : EReal) :=
    fun u w ↦ by rw [ambientConj_eq_neg_iInf (hfV u) w]; simp
  have hf_sum_coe : ∀ p, f p = ((∑ e : E, (ambientPairConj (fE e.1) (p e)).toReal : ℝ) : EReal) :=
    fun p ↦ by rw [ereal_coe_finset_sum]; exact Finset.sum_congr rfl fun e _ ↦ hf_real e (p e)
  have hg_sum_coe : ∀ y, g y = ((∑ u : V, (ambientConj (fV u) (y u)).toReal : ℝ) : EReal) :=
    fun y ↦ by rw [ereal_coe_finset_sum]; exact Finset.sum_congr rfl fun u _ ↦ hg_real u (y u)
  have hobj_eq : ∀ p : X,
      (unconstrainedDualObjective E fV fE
        (fun e ↦ if h : e ∈ E then linearOnSet Ω (p ⟨e, h⟩).1 else 0)
        (fun e ↦ if h : e ∈ E then linearOnSet Ω (p ⟨e, h⟩).2 else 0) : EReal) =
        -(f p + g (A p)) := by
    intro p
    rw [unconstrainedDualObjective_def, EReal.coe_add, ereal_coe_finset_sum, ereal_coe_finset_sum]
    have hV_term : ∀ u : V,
        ((⨅ x : Ω, (fV u x - dualLinearOp E
          (fun e ↦ if h : e ∈ E then linearOnSet Ω (p ⟨e, h⟩).1 else 0)
          (fun e ↦ if h : e ∈ E then linearOnSet Ω (p ⟨e, h⟩).2 else 0) u x) : ℝ) : EReal) =
          -ambientConj (fV u) (A p u) := by
      intro u
      rw [ambientConj_eq_neg_iInf (hfV u) (A p u), ← EReal.coe_neg, neg_neg]
      congr 1; congr 1; ext x; congr 1
      rw [dualLinearOp_apply]
      have hAp : A p u = -(∑ e ∈ E.attach.filter (fun e ↦ e.1.1 = u), (p e).1) -
          ∑ e ∈ E.attach.filter (fun e ↦ e.1.2 = u), (p e).2 :=
        edgeToVertexCLM_apply E p u
      rw [hAp, inner_sub_left, inner_neg_left, sum_inner, sum_inner]
      have s1 := sum_filter_attach_dite E (fun e ↦ e.1 = u)
        (fun e : E ↦ ⟪(p e).1, (x : EuclideanSpace ℝ (Fin M))⟫)
      have s2 := sum_filter_attach_dite E (fun e ↦ e.2 = u)
        (fun e : E ↦ ⟪(p e).2, (x : EuclideanSpace ℝ (Fin M))⟫)
      have s1' : ∑ e ∈ E.filter (fun e ↦ e.1 = u),
          (if h : e ∈ E then linearOnSet Ω (p ⟨e, h⟩).1 else 0) x =
          ∑ e ∈ E.filter (fun e ↦ e.1 = u),
            (if h : e ∈ E then ⟪(p ⟨e, h⟩).1, (x : EuclideanSpace ℝ (Fin M))⟫ else 0) :=
        Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> rfl
      have s2' : ∑ e ∈ E.filter (fun e ↦ e.2 = u),
          (if h : e ∈ E then linearOnSet Ω (p ⟨e, h⟩).2 else 0) x =
          ∑ e ∈ E.filter (fun e ↦ e.2 = u),
            (if h : e ∈ E then ⟪(p ⟨e, h⟩).2, (x : EuclideanSpace ℝ (Fin M))⟫ else 0) :=
        Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> rfl
      rw [s1', s1, s2', s2]
    have hE_term : ∑ e ∈ E,
        ((⨅ r : Ω × Ω, (fE e r -
          (if h : e ∈ E then linearOnSet Ω (p ⟨e, h⟩).1 else 0) r.1 -
          (if h : e ∈ E then linearOnSet Ω (p ⟨e, h⟩).2 else 0) r.2) : ℝ) : EReal) =
        ∑ e : E, -ambientPairConj (fE e.1) (p e) := by
      rw [← Finset.sum_attach E]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [ambientPairConj_eq_neg_iInf (hfE e.1 e.2) (p e), ← EReal.coe_neg, neg_neg]
      simp [e.2, linearOnSet_apply]
    simp_rw [hV_term]
    rw [hE_term]
    have hnegV : ∑ u : V, -ambientConj (fV u) (A p u) = -g (A p) := by
      rw [hg_sum_coe, ← EReal.coe_neg, ← Finset.sum_neg_distrib, ereal_coe_finset_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [EReal.coe_neg, ← hg_real u (A p u)]
    have hnegE : ∑ e : E, -ambientPairConj (fE e.1) (p e) = -f p := by
      rw [hf_sum_coe, ← EReal.coe_neg, ← Finset.sum_neg_distrib, ereal_coe_finset_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by rw [EReal.coe_neg, ← hf_real e (p e)]
    rw [hnegV, hnegE, hf_sum_coe, hg_sum_coe, ← EReal.coe_add, ← EReal.coe_neg,
      ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add]
    congr 1; ring
  have hpoly_eq_primal : polyDualVal E fV fE 1 = -TauCeti.fenchelPrimalVal f g A := by
    rw [polyDualVal_eq_unconstrainedPolyDualVal E hfV hfE 1, unconstrainedPolyDualVal_def,
      TauCeti.fenchelPrimalVal_def, ereal_neg_iInf_aux]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun γ ↦ iSup_le fun ψ ↦ iSup_le fun hpoly ↦ ?_
      choose gVec cγ hgVec using fun e : E ↦ isPolyOfDegreeLe_one_iff.mp (hpoly e.1 e.2).1
      choose hVec cψ hhVec using fun e : E ↦ isPolyOfDegreeLe_one_iff.mp (hpoly e.1 e.2).2
      let p : X := fun e ↦ (gVec e, hVec e)
      refine le_trans (le_of_eq ?_) (le_iSup (fun q : X ↦ -(f q + g (A q))) p)
      rw [← hobj_eq p]; congr 1
      rw [unconstrainedDualObjective_affine_shift E hfV hfE γ ψ
        (fun e ↦ if h : e ∈ E then gVec ⟨e, h⟩ else 0)
        (fun e ↦ if h : e ∈ E then hVec ⟨e, h⟩ else 0)
        (fun e ↦ if h : e ∈ E then cγ ⟨e, h⟩ else 0)
        (fun e ↦ if h : e ∈ E then cψ ⟨e, h⟩ else 0)
        (fun e he x ↦ by simp [he, hgVec ⟨e, he⟩ x])
        (fun e he y ↦ by simp [he, hhVec ⟨e, he⟩ y])]
      rw [unconstrainedDualObjective_def, unconstrainedDualObjective_def]
      congr 1
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        congr 1; ext x; congr 1; rw [dualLinearOp_apply, dualLinearOp_apply]
        congr 1
        · congr 1; exact Finset.sum_congr rfl fun e he ↦ by
            simp [p, (Finset.mem_filter.mp he).1]
        · exact Finset.sum_congr rfl fun e he ↦ by simp [p, (Finset.mem_filter.mp he).1]
      · refine Finset.sum_congr rfl fun e he ↦ ?_; congr 1; ext r; simp [p, he]
    · refine iSup_le fun p ↦ ?_
      rw [← hobj_eq p]
      refine le_iSup_of_le (fun e ↦ if h : e ∈ E then linearOnSet Ω (p ⟨e, h⟩).1 else 0)
        (le_iSup_of_le (fun e ↦ if h : e ∈ E then linearOnSet Ω (p ⟨e, h⟩).2 else 0)
          (le_iSup_of_le (fun e he ↦ ?_) le_rfl))
      simp only [he, ↓reduceDIte]
      exact ⟨isPolyOfDegreeLe_one_linearOnSet Ω _, isPolyOfDegreeLe_one_linearOnSet Ω _⟩
  have hq : TauCeti.HasFenchelQualification f g A := by
    rw [TauCeti.hasFenchelQualification_iff]
    obtain ⟨K, hK⟩ := sum_ambientConj_bddAbove_ball hfV
    refine ⟨fun p ↦ by rw [hf_sum_coe]; exact EReal.coe_ne_bot _,
      fun y ↦ by rw [hg_sum_coe]; exact EReal.coe_ne_bot _,
      0, Metric.ball (A 0) 1, K, Metric.ball_mem_nhds (A 0) zero_lt_one,
      by rw [hf_sum_coe]; exact EReal.coe_ne_top _, fun y hy ↦ hK y (by rwa [map_zero] at hy)⟩
  have hf_conv : Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} :=
    convex_epigraph_finset_sum_real (fun e : E ↦ ambientPairConj (fE e.1))
      (fun e ↦ TauCeti.convex_epigraph_fenchelConjugate _ _) hf_real
  have hg_conv : Convex ℝ {p : Y × ℝ | g p.1 ≤ (p.2 : EReal)} :=
    convex_epigraph_finset_sum_real (fun u : V ↦ ambientConj (fV u))
      (fun u ↦ TauCeti.convex_epigraph_fenchelConjugate _ _) hg_real
  rw [hpoly_eq_primal, TauCeti.fenchelPrimalVal_eq_fenchelDualVal hf_conv hg_conv hq,
    TauCeti.fenchelDualVal_def, ereal_neg_iSup_aux]
  simp_rw [neg_neg]
  have hf_conj : ∀ x : Y,
      TauCeti.fenchelConjugate TauCeti.strongDualPairing f (-(toStrongDualPi x).comp A) =
        ∑ e ∈ E, biconjPair (fE e) (x e.1, x e.2) := by
    intro x
    rw [TauCeti.fenchelConjugate_apply]
    have hrew : ∀ p : X,
        ((TauCeti.strongDualPairing p (-(toStrongDualPi x).comp A) : ℝ) : EReal) - f p =
          ∑ e : E, (((prodInnerBilin M (p e) (x e.1.1, x e.1.2) : ℝ) : EReal) -
            ambientPairConj (fE e.1) (p e)) := by
      intro p
      rw [TauCeti.strongDualPairing_apply, neg_toStrongDualPi_comp_edgeToVertexCLM, hf_sum_coe,
        ← EReal.coe_sub, ← Finset.sum_sub_distrib, ereal_coe_finset_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by rw [EReal.coe_sub, ← hf_real e (p e)]
    simp_rw [hrew]
    rw [← sum_iSup_eq_iSup_sum Finset.univ
      (fun (e : E) q ↦ ((prodInnerBilin M q (x e.1.1, x e.1.2) : ℝ) : EReal) -
        ambientPairConj (fE e.1) q)
      (fun e _ q ↦ by
        rw [ambientPairConj_eq_neg_iInf (hfE e.1 e.2) q, ← EReal.coe_sub]
        exact EReal.coe_ne_bot _)]
    rw [← Finset.sum_attach E (fun e ↦ biconjPair (fE e) (x e.1, x e.2))]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [biconjPair_def, TauCeti.fenchelConjugate_apply]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun x ↦ (iInf_le _ (toStrongDualPi x)).trans ?_
    rw [hf_conj x, fenchelConjugate_sum_ambientConj hfV x, add_comm]
  · refine le_iInf fun yStar ↦ ?_
    obtain ⟨x, rfl⟩ := toStrongDualPi_surjective yStar
    refine (iInf_le _ x).trans ?_
    rw [hf_conj x, fenchelConjugate_sum_ambientConj hfV x, add_comm]

end DegreeOneGeneral

/-! ### Part 3: Spherical Degree-1 Metric Relaxation (Theorem 3.7, Part 2) -/

section DegreeOneMetric

/-- The convex hull of the unit sphere `S^m` in `ℝ^{m+1}` is the closed unit ball
(`content.tex:371`). -/
theorem convexHull_unitSphere_eq_closedBall (m : ℕ) :
    convexHull ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
  refine Set.Subset.antisymm
    (convexHull_min Metric.sphere_subset_closedBall (convex_closedBall 0 1)) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  by_cases hx0 : x = 0
  · subst hx0
    let e : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
    have he_mem : e ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
      simp [e]
    have hneg_mem : -e ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
      simp [e]
    have hcomb := convex_convexHull ℝ
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
      (subset_convexHull ℝ _ he_mem) (subset_convexHull ℝ _ hneg_mem)
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    simpa [smul_neg] using hcomb
  · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let u : EuclideanSpace ℝ (Fin (m + 1)) := ‖x‖⁻¹ • x
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
        inv_mul_cancel₀ hnorm_pos.ne']
    have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hu_norm
    have hnegu_mem : -u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
      simpa [Metric.mem_sphere, dist_zero_right, norm_neg] using hu_norm
    have hcomb := convex_convexHull ℝ
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
      (subset_convexHull ℝ _ hu_mem) (subset_convexHull ℝ _ hnegu_mem)
      (a := (1 + ‖x‖) / 2) (b := (1 - ‖x‖) / 2) (by linarith) (by linarith) (by ring)
    have hx_eq : ((1 + ‖x‖) / 2) • u + ((1 - ‖x‖) / 2) • (-u) = x := by
      rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]
      have hcoeff : (1 + ‖x‖) / 2 - (1 - ‖x‖) / 2 = ‖x‖ := by ring
      rw [hcoeff, smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
    rwa [hx_eq] at hcomb

/-- For `1 ≤ m`, an affine function `x ↦ ⟪w, x⟫ + c` on `S^m` is `1`-Lipschitz with respect to
the spherical geodesic distance `TauCeti.sphereDist` iff `‖w‖ ≤ 1` (`content.tex:437`). -/
theorem isOneLipschitz_sphereDist_affine_iff {m : ℕ} (hm : 1 ≤ m)
    (w : EuclideanSpace ℝ (Fin (m + 1))) (c : ℝ) :
    IsOneLipschitz
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦ TauCeti.sphereDist p.1 p.2)
      (fun x ↦ ⟪w, (x : EuclideanSpace ℝ (Fin (m + 1)))⟫ + c) ↔ ‖w‖ ≤ 1 := by
  constructor
  · intro hlip
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let u : EuclideanSpace ℝ (Fin (m + 1)) := ‖w‖⁻¹ • w
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwnorm),
          inv_mul_cancel₀ hwnorm.ne']
      have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
      let S : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1))) := Submodule.span ℝ {u}
      have horth_pos : 0 < Module.finrank ℝ Sᗮ := by
        have hdim := Submodule.finrank_add_finrank_orthogonal S
        have hspan : Module.finrank ℝ S = 1 := finrank_span_singleton hu_ne
        rw [finrank_euclideanSpace_fin] at hdim; omega
      have : Nontrivial Sᗮ := Module.nontrivial_of_finrank_pos horth_pos
      obtain ⟨⟨v₀, hv₀_mem⟩, hv₀_ne⟩ := exists_ne (0 : Sᗮ)
      have hv₀_ne0 : v₀ ≠ 0 := fun h0 ↦ hv₀_ne (Subtype.ext h0)
      have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne0
      let v : EuclideanSpace ℝ (Fin (m + 1)) := ‖v₀‖⁻¹ • v₀
      have hv_norm : ‖v‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv₀_pos),
          inv_mul_cancel₀ hv₀_pos.ne']
      have huv0 : ⟪u, v₀⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv₀_mem
      have huv : ⟪u, v⟫ = 0 := by
        rw [show v = ‖v₀‖⁻¹ • v₀ from rfl, real_inner_smul_right, huv0, mul_zero]
      have hwv : ⟪w, v⟫ = 0 := by
        have : w = ‖w‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hwnorm.ne']
        rw [this, real_inner_smul_left, huv, mul_zero]
      have hwu : ⟪w, u⟫ = ‖w‖ := by
        simp only [u, real_inner_smul_right, real_inner_self_eq_norm_sq, sq]
        field_simp [hwnorm.ne']
      let vS : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
        ⟨v, by simpa [Metric.mem_sphere, dist_zero_right] using hv_norm⟩
      have hbound : ∀ t : ℝ, 0 < t → t < Real.pi / 2 → Real.sin t * ‖w‖ ≤ t := by
        intro t ht0 htpi
        let xt : EuclideanSpace ℝ (Fin (m + 1)) := Real.cos t • v + Real.sin t • u
        have hxt_norm : ‖xt‖ = 1 := by
          have hsq : ‖xt‖ ^ 2 = 1 := by
            have hv_smul : ‖Real.cos t • v‖ = |Real.cos t| := by
              rw [norm_smul, Real.norm_eq_abs, hv_norm, mul_one]
            have hu_smul : ‖Real.sin t • u‖ = |Real.sin t| := by
              rw [norm_smul, Real.norm_eq_abs, hu_norm, mul_one]
            rw [show xt = Real.cos t • v + Real.sin t • u from rfl, norm_add_sq_real,
              hv_smul, hu_smul, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
              real_inner_comm u v, huv]
            nlinarith [Real.cos_sq_add_sin_sq t]
          nlinarith [norm_nonneg xt]
        let xS : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
          ⟨xt, by simpa [Metric.mem_sphere, dist_zero_right] using hxt_norm⟩
        have hdist : TauCeti.sphereDist xS vS = t := by
          rw [TauCeti.sphereDist_def]
          have hinner :
              ⟪(xS : EuclideanSpace ℝ (Fin (m + 1))), (vS : EuclideanSpace ℝ (Fin (m + 1)))⟫ =
                Real.cos t := by
            simp only [xS, vS, xt, inner_add_left, real_inner_smul_left,
              real_inner_self_eq_norm_sq, hv_norm, huv]
            ring
          rw [hinner, Real.arccos_cos ht0.le (by linarith [Real.pi_pos])]
        have h1 := isOneLipschitz_iff.mp hlip xS vS
        rw [hdist] at h1
        have hdiff : (⟪w, (xS : EuclideanSpace ℝ (Fin (m + 1)))⟫ + c) -
            (⟪w, (vS : EuclideanSpace ℝ (Fin (m + 1)))⟫ + c) = Real.sin t * ‖w‖ := by
          simp only [xS, vS, xt, inner_add_right, real_inner_smul_right, hwv, hwu]; ring
        rw [hdiff, abs_of_nonneg (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht0.le
          (by linarith [Real.pi_pos])) hwnorm.le)] at h1
        exact h1
      by_contra hgt
      push Not at hgt
      have htend : Filter.Tendsto (fun t : ℝ ↦ Real.sin t / t) (𝓝[>] 0) (𝓝 1) := by
        have hderiv : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
        simpa [slope_def_field, Real.sin_zero, div_eq_inv_mul] using
          hderiv.tendsto_slope_zero_right
      obtain ⟨t, ht1, ht2⟩ :=
        ((htend.eventually (Ioi_mem_nhds ((div_lt_one hwnorm).mpr hgt))).and
          (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 2))).exists
      have h1 := hbound t ht2.1 ht2.2
      have h2 : t / ‖w‖ < Real.sin t := by
        have := (lt_div_iff₀ ht2.1).mp ht1
        rwa [div_mul_eq_mul_div, one_mul] at this
      have h3 : t < Real.sin t * ‖w‖ := (div_lt_iff₀ hwnorm).mp h2
      linarith
  · intro hw
    rw [isOneLipschitz_iff]; intro x y
    have hdiff : (⟪w, (x : EuclideanSpace ℝ (Fin (m + 1)))⟫ + c) -
        (⟪w, (y : EuclideanSpace ℝ (Fin (m + 1)))⟫ + c) =
        ⟪w, (x : EuclideanSpace ℝ (Fin (m + 1))) - (y : EuclideanSpace ℝ (Fin (m + 1)))⟫ := by
      rw [inner_sub_right]; ring
    rw [hdiff]
    calc |⟪w, (x : EuclideanSpace ℝ (Fin (m + 1))) - (y : EuclideanSpace ℝ (Fin (m + 1)))⟫|
        ≤ ‖w‖ * ‖(x : EuclideanSpace ℝ (Fin (m + 1))) - (y : EuclideanSpace ℝ (Fin (m + 1)))‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ 1 * ‖(x : EuclideanSpace ℝ (Fin (m + 1))) - (y : EuclideanSpace ℝ (Fin (m + 1)))‖ :=
          mul_le_mul_of_nonneg_right hw (norm_nonneg _)
      _ = ‖(x : EuclideanSpace ℝ (Fin (m + 1))) - (y : EuclideanSpace ℝ (Fin (m + 1)))‖ := one_mul _
      _ ≤ TauCeti.sphereDist x y := TauCeti.norm_sub_le_sphereDist x y

private def graphDivVecCLM {V : Type*} [DecidableEq V] {M : ℕ} (E : Finset (V × V)) :
    (E → EuclideanSpace ℝ (Fin M)) →L[ℝ] (V → EuclideanSpace ℝ (Fin M)) :=
  ContinuousLinearMap.pi fun u ↦
    -(∑ e ∈ E.attach.filter (fun e ↦ e.1.1 = u), ContinuousLinearMap.proj e) +
      ∑ e ∈ E.attach.filter (fun e ↦ e.1.2 = u), ContinuousLinearMap.proj e

private lemma graphDivVecCLM_apply {V : Type*} [DecidableEq V] {M : ℕ} (E : Finset (V × V))
    (w : E → EuclideanSpace ℝ (Fin M)) (u : V) :
    graphDivVecCLM E w u =
      -(∑ e ∈ E.attach.filter (fun e ↦ e.1.1 = u), w e) +
        ∑ e ∈ E.attach.filter (fun e ↦ e.1.2 = u), w e := by
  simp only [graphDivVecCLM, ContinuousLinearMap.pi_apply, add_apply, neg_apply, sum_apply,
    ContinuousLinearMap.proj_apply]

private lemma neg_toStrongDualPi_comp_graphDivVecCLM {V : Type*} [Fintype V] [DecidableEq V]
    {M : ℕ} (E : Finset (V × V)) (x : V → EuclideanSpace ℝ (Fin M))
    (w : E → EuclideanSpace ℝ (Fin M)) :
    (-(toStrongDualPi x).comp (graphDivVecCLM E)) w =
      ∑ e : E, ⟪x e.1.1 - x e.1.2, w e⟫ := by
  simp only [neg_apply, ContinuousLinearMap.comp_apply, toStrongDualPi_apply,
    graphDivVecCLM_apply, inner_add_right, inner_neg_right, inner_sum]
  have h1 : ∑ u : V, ∑ e ∈ E.attach.filter (fun e ↦ e.1.1 = u), ⟪x u, w e⟫ =
      ∑ e : E, ⟪x e.1.1, w e⟫ := by
    rw [Finset.attach_eq_univ,
      ← Finset.sum_fiberwise_of_maps_to (g := fun e : E ↦ e.1.1) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun e he ↦ ?_
    rw [(Finset.mem_filter.mp he).2]
  have h2 : ∑ u : V, ∑ e ∈ E.attach.filter (fun e ↦ e.1.2 = u), ⟪x u, w e⟫ =
      ∑ e : E, ⟪x e.1.2, w e⟫ := by
    rw [Finset.attach_eq_univ,
      ← Finset.sum_fiberwise_of_maps_to (g := fun e : E ↦ e.1.2) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun e he ↦ ?_
    rw [(Finset.mem_filter.mp he).2]
  have hsum : -(∑ u : V, (-(∑ e ∈ E.attach.filter (fun e ↦ e.1.1 = u), ⟪x u, w e⟫) +
        ∑ e ∈ E.attach.filter (fun e ↦ e.1.2 = u), ⟪x u, w e⟫)) =
      ∑ e : E, ⟪x e.1.1, w e⟫ - ∑ e : E, ⟪x e.1.2, w e⟫ := by
    rw [← Finset.sum_neg_distrib]
    have hpoint : ∀ u : V,
        -(-(∑ e ∈ E.attach.filter (fun e ↦ e.1.1 = u), ⟪x u, w e⟫) +
            ∑ e ∈ E.attach.filter (fun e ↦ e.1.2 = u), ⟪x u, w e⟫) =
          (∑ e ∈ E.attach.filter (fun e ↦ e.1.1 = u), ⟪x u, w e⟫) -
            ∑ e ∈ E.attach.filter (fun e ↦ e.1.2 = u), ⟪x u, w e⟫ := fun u ↦ by ring
    simp_rw [hpoint]
    rw [Finset.sum_sub_distrib, h1, h2]
  rw [hsum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [inner_sub_left]

private lemma metricDualObjective_affine_shift {V : Type*} [Fintype V] [DecidableEq V]
    {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))} [CompactSpace Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (E : Finset (V × V))
    {fV : V → Ω → ℝ} (hfV : ∀ u, LowerSemicontinuous (fV u))
    (φ : V × V → C(Ω, ℝ)) (w : V × V → EuclideanSpace ℝ (Fin M)) (c : V × V → ℝ)
    (hφ : ∀ e ∈ E, ∀ x : Ω, φ e x = ⟪w e, (x : EuclideanSpace ℝ (Fin M))⟫ + c e) :
    metricDualObjective E fV φ =
      metricDualObjective E fV (fun e ↦ linearOnSet Ω (w e)) := by
  rw [metricDualObjective_def, metricDualObjective_def]
  simp_rw [fun u ↦ neg_probSupportFun_eq_negSupportReal (graphDivOp E φ u) (hfV u),
    fun u ↦ neg_probSupportFun_eq_negSupportReal
      (graphDivOp E (fun e ↦ linearOnSet Ω (w e)) u) (hfV u)]
  rw [← ereal_coe_finset_sum, ← ereal_coe_finset_sum]; congr 1
  have hV : ∀ u : V,
      negSupportReal (graphDivOp E φ u) (fV u) =
        negSupportReal (graphDivOp E (fun e ↦ linearOnSet Ω (w e)) u) (fV u) +
          (∑ e ∈ E.filter (fun e ↦ e.1 = u), c e - ∑ e ∈ E.filter (fun e ↦ e.2 = u), c e) := by
    intro u; rw [negSupportReal_def, negSupportReal_def]
    have hfun : (fun x : Ω ↦ fV u x - graphDivOp E φ u x) =
        fun x ↦ (fV u x - graphDivOp E (fun e ↦ linearOnSet Ω (w e)) u x) +
          (∑ e ∈ E.filter (fun e ↦ e.1 = u), c e - ∑ e ∈ E.filter (fun e ↦ e.2 = u), c e) := by
      ext x; rw [graphDivOp_apply, graphDivOp_apply]
      have s1 : ∑ e ∈ E.filter (fun e ↦ e.1 = u), φ e x =
          (∑ e ∈ E.filter (fun e ↦ e.1 = u), linearOnSet Ω (w e) x) +
            ∑ e ∈ E.filter (fun e ↦ e.1 = u), c e := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun e he ↦ hφ e (Finset.mem_filter.mp he).1 x
      have s2 : ∑ e ∈ E.filter (fun e ↦ e.2 = u), φ e x =
          (∑ e ∈ E.filter (fun e ↦ e.2 = u), linearOnSet Ω (w e) x) +
            ∑ e ∈ E.filter (fun e ↦ e.2 = u), c e := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun e he ↦ hφ e (Finset.mem_filter.mp he).1 x
      rw [s1, s2]; ring
    rw [hfun]
    have hlsc : LowerSemicontinuous (fun x : Ω ↦
        fV u x - graphDivOp E (fun e ↦ linearOnSet Ω (w e)) u x) := by
      simpa [sub_eq_add_neg] using (hfV u).add
        (graphDivOp E (fun e ↦ linearOnSet Ω (w e)) u).continuous.neg.lowerSemicontinuous
    obtain ⟨x₀, hx₀⟩ := exists_isMinOn_of_lsc hlsc
    exact real_iInf_add_const_deg1 ⟨_, forall_mem_range.mpr hx₀⟩ _
  simp_rw [hV, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hsum1 : ∑ u : V, ∑ e ∈ E.filter (fun e ↦ e.1 = u), c e = ∑ e ∈ E, c e := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  have hsum2 : ∑ u : V, ∑ e ∈ E.filter (fun e ↦ e.2 = u), c e = ∑ e ∈ E, c e := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  rw [hsum1, hsum2, sub_self, add_zero]

/-- **Metric degree-1 relaxation on `S^m`** (Theorem 3.7, part 2, `eq:degree_1_relaxation_metric`,
`content.tex:367-372`): for `1 ≤ m`, `Ω = S^m ⊆ ℝ^{m+1}`, and lower semicontinuous unary costs
`fV`, `(mR-D^1)` with spherical geodesic distance equals
`inf_{x : V → ℝ^{m+1}} (∑ u, f_u^{**}(x_u) + ∑_{(u,v) ∈ E} ‖x_u - x_v‖)`. -/
theorem degree_one_relaxation_metric {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} (hm : 1 ≤ m) (E : Finset (V × V))
    {fV : V → Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hfV : ∀ u, LowerSemicontinuous (fV u)) :
    metricPolyDualVal E fV (fun p ↦ TauCeti.sphereDist p.1 p.2) 1 =
      ⨅ x : V → EuclideanSpace ℝ (Fin (m + 1)),
        (∑ u : V, biconj (fV u) (x u) + ∑ e ∈ E, (‖x e.1 - x e.2‖ : EReal)) := by
  classical
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    ⟨⟨EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ), by simp⟩⟩
  let X := E → EuclideanSpace ℝ (Fin (m + 1))
  let Y := V → EuclideanSpace ℝ (Fin (m + 1))
  let A : X →L[ℝ] Y := graphDivVecCLM E
  let K : Set X := {w : X | ∀ e : E, ‖w e‖ ≤ 1}
  let f : X → EReal := fun w ↦ if w ∈ K then 0 else ⊤
  let g : Y → EReal := fun y ↦ ∑ u : V, ambientConj (fV u) (y u)
  have hg_real : ∀ u w, ambientConj (fV u) w = ((ambientConj (fV u) w).toReal : EReal) :=
    fun u w ↦ by rw [ambientConj_eq_neg_iInf (hfV u) w]; simp
  have hg_sum_coe : ∀ y, g y = ((∑ u : V, (ambientConj (fV u) (y u)).toReal : ℝ) : EReal) :=
    fun y ↦ by rw [ereal_coe_finset_sum]; exact Finset.sum_congr rfl fun u _ ↦ hg_real u (y u)
  have hobj_eq : ∀ w : X,
      metricDualObjective E fV
        (fun e ↦ if h : e ∈ E then
          linearOnSet (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) (w ⟨e, h⟩) else 0) =
        -g (A w) := by
    intro w
    rw [metricDualObjective_def]
    simp_rw [fun u ↦ neg_probSupportFun_eq_negSupportReal
      (graphDivOp E (fun e ↦ if h : e ∈ E then
        linearOnSet (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) (w ⟨e, h⟩) else 0) u)
      (hfV u)]
    have hV_term : ∀ u : V,
        (negSupportReal
          (graphDivOp E (fun e ↦ if h : e ∈ E then
            linearOnSet (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) (w ⟨e, h⟩) else 0)
            u)
          (fV u) : EReal) = -ambientConj (fV u) (A w u) := by
      intro u
      rw [negSupportReal_def, ambientConj_eq_neg_iInf (hfV u) (A w u), ← EReal.coe_neg, neg_neg]
      congr 1; congr 1; ext x; congr 1
      rw [graphDivOp_apply]
      have hAw : A w u = -(∑ e ∈ E.attach.filter (fun e ↦ e.1.1 = u), w e) +
          ∑ e ∈ E.attach.filter (fun e ↦ e.1.2 = u), w e :=
        graphDivVecCLM_apply E w u
      rw [hAw, inner_add_left, inner_neg_left, sum_inner, sum_inner]
      have s1 := sum_filter_attach_dite E (fun e ↦ e.1 = u)
        (fun e : E ↦ ⟪w e, (x : EuclideanSpace ℝ (Fin (m + 1)))⟫)
      have s2 := sum_filter_attach_dite E (fun e ↦ e.2 = u)
        (fun e : E ↦ ⟪w e, (x : EuclideanSpace ℝ (Fin (m + 1)))⟫)
      have s1' : ∑ e ∈ E.filter (fun e ↦ e.1 = u),
          (if h : e ∈ E then
            linearOnSet (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) (w ⟨e, h⟩)
            else 0) x =
          ∑ e ∈ E.filter (fun e ↦ e.1 = u),
            (if h : e ∈ E then ⟪w ⟨e, h⟩, (x : EuclideanSpace ℝ (Fin (m + 1)))⟫ else 0) :=
        Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> rfl
      have s2' : ∑ e ∈ E.filter (fun e ↦ e.2 = u),
          (if h : e ∈ E then
            linearOnSet (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) (w ⟨e, h⟩)
            else 0) x =
          ∑ e ∈ E.filter (fun e ↦ e.2 = u),
            (if h : e ∈ E then ⟪w ⟨e, h⟩, (x : EuclideanSpace ℝ (Fin (m + 1)))⟫ else 0) :=
        Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> rfl
      rw [s1', s1, s2', s2]
    simp_rw [hV_term]
    rw [hg_sum_coe, ← EReal.coe_neg, ← Finset.sum_neg_distrib, ereal_coe_finset_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [EReal.coe_neg, ← hg_real u (A w u)]
  have hmetric_eq_primal : metricPolyDualVal E fV (fun p ↦ TauCeti.sphereDist p.1 p.2) 1 =
      -TauCeti.fenchelPrimalVal f g A := by
    rw [metricPolyDualVal_def, TauCeti.fenchelPrimalVal_def, ereal_neg_iInf_aux]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun φ ↦ iSup_le fun hpoly ↦ iSup_le fun hlip ↦ ?_
      choose wVec cVec hwVec using fun e : E ↦ isPolyOfDegreeLe_one_iff.mp (hpoly e.1 e.2)
      have hwK : wVec ∈ K := fun e ↦
        (isOneLipschitz_sphereDist_affine_iff hm (wVec e) (cVec e)).mp (by
          rw [isOneLipschitz_iff]; intro x y; rw [← hwVec e x, ← hwVec e y]
          exact isOneLipschitz_iff.mp (hlip e.1 e.2) x y)
      refine le_trans (le_of_eq ?_) (le_iSup (fun w : X ↦ -(f w + g (A w))) wVec)
      simp only [f, hwK, ↓reduceIte, zero_add, ← hobj_eq wVec]
      rw [metricDualObjective_affine_shift E hfV φ
        (fun e ↦ if h : e ∈ E then wVec ⟨e, h⟩ else 0)
        (fun e ↦ if h : e ∈ E then cVec ⟨e, h⟩ else 0)
        (fun e he x ↦ by simp [he, hwVec ⟨e, he⟩ x]),
        metricDualObjective_def, metricDualObjective_def]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      congr 1; congr 1; ext x; congr 1; rw [graphDivOp_apply, graphDivOp_apply]
      congr 1
      · congr 1; exact Finset.sum_congr rfl fun e he ↦ by simp [(Finset.mem_filter.mp he).1]
      · exact Finset.sum_congr rfl fun e he ↦ by simp [(Finset.mem_filter.mp he).1]
    · refine iSup_le fun w ↦ ?_
      by_cases hwK : w ∈ K
      · simp only [f, hwK, ↓reduceIte, zero_add, ← hobj_eq w]
        refine le_iSup_of_le
          (fun e ↦ if h : e ∈ E then
            linearOnSet (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) (w ⟨e, h⟩) else 0)
          (le_iSup_of_le (fun e he ↦ by
              simp only [he, ↓reduceDIte]
              exact isPolyOfDegreeLe_one_linearOnSet _ _)
            (le_iSup_of_le (fun e he ↦ ?_) le_rfl))
        simp only [he, ↓reduceDIte]
        simpa [linearOnSet_apply] using
          (isOneLipschitz_sphereDist_affine_iff hm (w ⟨e, he⟩) 0).mpr (hwK ⟨e, he⟩)
      · simp only [f, hwK, ↓reduceIte]
        rw [EReal.top_add_of_ne_bot (by rw [hg_sum_coe]; exact EReal.coe_ne_bot _)]
        exact bot_le
  have hf_conv : Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    intro ⟨w₁, r₁⟩ h₁ ⟨w₂, r₂⟩ h₂ a b ha hb hab
    have hparse : ∀ (w : X) (r : ℝ), f w ≤ (r : EReal) → w ∈ K ∧ 0 ≤ r := fun w r hwr ↦ by
      by_cases hw : w ∈ K
      · exact ⟨hw, by simpa [f, hw] using hwr⟩
      · simp [f, hw] at hwr
    obtain ⟨hw₁, hr₁⟩ := hparse w₁ r₁ h₁; obtain ⟨hw₂, hr₂⟩ := hparse w₂ r₂ h₂
    have hcomb : a • w₁ + b • w₂ ∈ K := fun e ↦ by
      calc ‖(a • w₁ + b • w₂) e‖ ≤ ‖a • w₁ e‖ + ‖b • w₂ e‖ := norm_add_le _ _
        _ = a * ‖w₁ e‖ + b * ‖w₂ e‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (hw₁ e) ha) (mul_le_mul_of_nonneg_left (hw₂ e) hb)
        _ = 1 := by linarith
    change f (a • w₁ + b • w₂) ≤ ((a * r₁ + b * r₂ : ℝ) : EReal)
    simp only [f, hcomb, ↓reduceIte]
    exact EReal.coe_le_coe_iff.mpr (add_nonneg (mul_nonneg ha hr₁) (mul_nonneg hb hr₂))
  have hg_conv : Convex ℝ {p : Y × ℝ | g p.1 ≤ (p.2 : EReal)} :=
    convex_epigraph_finset_sum_real (fun u : V ↦ ambientConj (fV u))
      (fun u ↦ TauCeti.convex_epigraph_fenchelConjugate _ _) hg_real
  have hq : TauCeti.HasFenchelQualification f g A := by
    rw [TauCeti.hasFenchelQualification_iff]
    obtain ⟨C, hC⟩ := sum_ambientConj_bddAbove_ball hfV
    have h0K : (0 : X) ∈ K := by
      change ∀ e : E, ‖(0 : EuclideanSpace ℝ (Fin (m + 1)))‖ ≤ 1
      intro _; simp
    refine ⟨fun w ↦ by by_cases hw : w ∈ K <;> simp [f, hw],
      fun y ↦ by rw [hg_sum_coe]; exact EReal.coe_ne_bot _,
      0, Metric.ball (A 0) 1, C, Metric.ball_mem_nhds (A 0) zero_lt_one,
      by simp [f, h0K], fun y hy ↦ hC y (by rwa [map_zero] at hy)⟩
  rw [hmetric_eq_primal, TauCeti.fenchelPrimalVal_eq_fenchelDualVal hf_conv hg_conv hq,
    TauCeti.fenchelDualVal_def, ereal_neg_iSup_aux]
  simp_rw [neg_neg]
  have hf_conj : ∀ x : Y,
      TauCeti.fenchelConjugate TauCeti.strongDualPairing f (-(toStrongDualPi x).comp A) =
        ∑ e ∈ E, (‖x e.1 - x e.2‖ : EReal) := by
    intro x
    rw [TauCeti.fenchelConjugate_apply]
    have hpair : ∀ w : X,
        TauCeti.strongDualPairing w (-(toStrongDualPi x).comp A) =
          ∑ e : E, ⟪x e.1.1 - x e.1.2, w e⟫ := fun w ↦ by
      rw [TauCeti.strongDualPairing_apply]; exact neg_toStrongDualPi_comp_graphDivVecCLM E x w
    refine le_antisymm ?_ ?_
    · refine iSup_le fun w ↦ ?_
      by_cases hwK : w ∈ K
      · simp only [f, hwK, ↓reduceIte, sub_zero, hpair w]
        rw [← Finset.sum_attach E (fun e ↦ (‖x e.1 - x e.2‖ : EReal)), ← ereal_coe_finset_sum,
          EReal.coe_le_coe_iff, Finset.attach_eq_univ]
        refine Finset.sum_le_sum fun e _ ↦ (real_inner_le_norm _ _).trans ?_
        simpa using mul_le_mul_of_nonneg_left (hwK e) (norm_nonneg (x e.1.1 - x e.1.2))
      · simp only [f, hwK, ↓reduceIte]; rw [EReal.sub_top]; exact bot_le
    · let wOpt : X := fun e ↦
        if x e.1.1 - x e.1.2 = 0 then 0 else ‖x e.1.1 - x e.1.2‖⁻¹ • (x e.1.1 - x e.1.2)
      have hwOptK : wOpt ∈ K := fun e ↦ by
        dsimp only [wOpt]; split_ifs with h0
        · simp
        · have hpos : 0 < ‖x e.1.1 - x e.1.2‖ := norm_pos_iff.mpr h0
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
            inv_mul_cancel₀ hpos.ne']
      refine le_trans (le_of_eq ?_) (le_iSup (fun w : X ↦
        ((TauCeti.strongDualPairing w (-(toStrongDualPi x).comp A) : ℝ) : EReal) - f w) wOpt)
      simp only [f, hwOptK, ↓reduceIte, sub_zero, hpair wOpt]
      rw [← Finset.sum_attach E (fun e ↦ (‖x e.1 - x e.2‖ : EReal)), ← ereal_coe_finset_sum,
        Finset.attach_eq_univ]
      congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_
      dsimp only [wOpt]; split_ifs with h0
      · simp [h0]
      · have hpos : 0 < ‖x e.1.1 - x e.1.2‖ := norm_pos_iff.mpr h0
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq]; field_simp [hpos.ne']
  refine le_antisymm ?_ ?_
  · refine le_iInf fun x ↦ (iInf_le _ (toStrongDualPi x)).trans ?_
    rw [hf_conj x, fenchelConjugate_sum_ambientConj hfV x, add_comm]
  · refine le_iInf fun yStar ↦ ?_
    obtain ⟨x, rfl⟩ := toStrongDualPi_surjective yStar
    refine (iInf_le _ x).trans ?_
    rw [hf_conj x, fenchelConjugate_sum_ambientConj hfV x, add_comm]

end DegreeOneMetric

end Papers.arxiv_2308_00079

end
