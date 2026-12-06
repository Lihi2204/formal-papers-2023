module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Hrbacek, Mikhail G. Katz,
   "Constructing nonstandard hulls and Loeb measures in internal set theories",
   arXiv:2301.00367, https://arxiv.org/abs/2301.00367, DOI: https://doi.org/10.1017/bsl.2022.43.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Saturation.GoodUltraproduct
public import PaperLib.ModelTheory.Saturation.SIntegrability
public import PaperLib.Order.Filter.GoodUltrafilter.Basic
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.UniformEmbedding

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.UniformSpace.Separation

/-!
# Nonstandard Hulls of Uniform Spaces (Subsection 4.3, Theorem 4.8)

This module formalizes Subsection 4.3 and Theorem 4.8
of Hrbacek and Katz (`arXiv:2301.00367`):

1. **Separating families of pseudometrics**: Given a family `Δ : ι → PseudoMetricSpace X` that
   separates points (`uniformSpaceOfFamily Δ := ⨅ d : ι, (Δ d).toUniformSpace`), `(X, Δ)` is
   Hausdorff (`t2Space_of_separating`).
2. **Uniform nonstandard hull**: `UniformFiniteSeq U Δ` ($B$), `uniformHullPreDist U Δ d`,
   `uniformHullRel U Δ` ($E$), `uniformHullSetoid U Δ`, `UniformNonstandardHull U Δ`
   ($\widehat{M} = B / E$), the induced family of pseudometrics `uniformHullPseudoMetric U Δ d`
   ($\widehat{\Delta}$), the induced uniform structure `instUniformSpaceUniformNonstandardHull`,
   and the canonical embedding `uniformHullEmbed U Δ` ($c$).
3. **Theorem 4.8 (`nshulls2`)**:
   - `t2Space_uniformNonstandardHull`: `UniformNonstandardHull U Δ` is Hausdorff.
   - `isUniformEmbedding_uniformHullEmbed`: `uniformHullEmbed U Δ` is a uniform embedding of
     `(X, uniformSpaceOfFamily Δ)` into `UniformNonstandardHull U Δ`.
   - `completeSpace_uniformNonstandardHull`: If `U` is countably incomplete and
     `Order.succ (max #ι ℵ₀)`-good, then `UniformNonstandardHull U Δ` is a complete uniform space
     (proved via `Filter.exists_actualization_of_isSeqCountablyIncomplete_isGood` over `ι × ℕ`).

## Source correspondence

- `main.tex` (`arXiv:2301.00367`):
  - Subsection 4.3 (, lines 869–935), Theorem 4.8:
    `uniformSpaceOfFamily`, `t2Space_of_separating`, `UniformFiniteSeq`, `uniformHullPreDist`,
    `uniformHullRel`, `uniformHullSetoid`, `UniformNonstandardHull`, `uniformHullPseudoMetric`,
    `uniformHullEmbed`, `t2Space_uniformNonstandardHull`, `isUniformEmbedding_uniformHullEmbed`,
    `completeSpace_uniformNonstandardHull`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_00367

open Cardinal Filter Metric Set Topology
open scoped Cardinal Uniformity

universe u v w

section UniformNonstandardHull

variable {I : Type u} {X : Type v} {ι : Type w}

/-- Uniform space structure on `X` induced by a family `Δ : ι → PseudoMetricSpace X` of
pseudometrics (as the infimum of the individual pseudometric uniformities). -/
@[instance_reducible]
def uniformSpaceOfFamily (Δ : ι → PseudoMetricSpace X) : UniformSpace X :=
  ⨅ d : ι, (Δ d).toUniformSpace

/-- If `Δ : ι → PseudoMetricSpace X` separates points of `X`, then `uniformSpaceOfFamily Δ` is
Hausdorff (`T2Space`). -/
theorem t2Space_of_separating (Δ : ι → PseudoMetricSpace X)
    (hsep : ∀ x y : X, (∀ d : ι, @dist X (Δ d).toDist x y = 0) → x = y) :
    @T2Space X (uniformSpaceOfFamily Δ).toTopologicalSpace := by
  let : UniformSpace X := uniformSpaceOfFamily Δ
  rw [R1Space.t2Space_iff_t0Space, t0Space_iff_uniformity]
  intro x y hxy
  refine hsep x y fun d ↦ le_antisymm ?_ (@dist_nonneg X (Δ d) x y)
  by_contra! hpos
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
  have hr : { p : X × X | @dist X (Δ d).toDist p.1 p.2 < 1 / (n + 1 : ℝ) } ∈
      𝓤[(Δ d).toUniformSpace] :=
    @Metric.dist_mem_uniformity X (Δ d) (1 / (n + 1 : ℝ)) (by positivity)
  have hr' : { p : X × X | @dist X (Δ d).toDist p.1 p.2 < 1 / (n + 1 : ℝ) } ∈
      𝓤[uniformSpaceOfFamily Δ] := by
    change { p : X × X | @dist X (Δ d).toDist p.1 p.2 < 1 / (n + 1 : ℝ) } ∈
      𝓤[⨅ d' : ι, (Δ d').toUniformSpace]
    rw [iInf_uniformity]
    exact Filter.mem_iInf_of_mem d hr
  have hlt := hxy _ hr'
  dsimp only [Set.mem_ofPred_eq] at hlt
  linarith

variable (U : Ultrafilter I) (Δ : ι → PseudoMetricSpace X)

/-- A sequence `f : I → X` is finite with respect to a family `Δ` of pseudometrics modulo `U` if
for every `d : ι`, `dist_d (f i) p` is eventually bounded by a natural number for some `p : X`. -/
def IsUniformFinitePoint (f : I → X) : Prop :=
  ∀ d : ι, ∃ p : X, ∃ n : ℕ, ∀ᶠ i in (U : Filter I), @dist X (Δ d).toDist (f i) p < (n : ℝ)

lemma isUniformFinitePoint_iff (f : I → X) :
    IsUniformFinitePoint U Δ f ↔
      ∀ d : ι, ∃ p : X, ∃ n : ℕ,
        ∀ᶠ i in (U : Filter I), @dist X (Δ d).toDist (f i) p < (n : ℝ) := by
  rfl

lemma isUniformFinitePoint_const (x : X) : IsUniformFinitePoint U Δ (fun _ ↦ x) :=
  fun d ↦ ⟨x, 1, Eventually.of_forall fun _ ↦ by
    simp only [@dist_self X (Δ d) x]
    norm_num⟩

/-- The subtype `B` of sequences `f : I → X` that are finite for all pseudometrics in `Δ`. -/
abbrev UniformFiniteSeq (U : Ultrafilter I) (Δ : ι → PseudoMetricSpace X) : Type (max u v) :=
  { f : I → X // IsUniformFinitePoint U Δ f }

/-- Constant finite sequence at `x : X` in `UniformFiniteSeq U Δ`. -/
def UniformFiniteSeq.const (x : X) : UniformFiniteSeq U Δ :=
  ⟨fun _ ↦ x, isUniformFinitePoint_const U Δ x⟩

private lemma uniform_dist_germ_mem_nearstandard (d : ι) (f g : UniformFiniteSeq U Δ) :
    ((fun i ↦ @dist X (Δ d).toDist (f.1 i) (g.1 i)) : Filter.Germ (U : Filter I) ℝ) ∈
      U.nearstandard ℝ := by
  obtain ⟨p, n, hf⟩ := f.2 d
  obtain ⟨q, m, hg⟩ := g.2 d
  refine PaperLib.Ultrafilter.mem_nearstandard_real_of_abs_le U
    (C := (n : ℝ) + @dist X (Δ d).toDist p q + (m : ℝ)) ?_
  rw [Germ.abs_def, Germ.map_coe]
  refine Germ.coe_le.mpr ((hf.and hg).mono fun i ⟨hfi, hgi⟩ ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [abs_of_nonneg (@dist_nonneg X (Δ d) _ _)]
  have h1 := @dist_triangle X (Δ d) (f.1 i) p (g.1 i)
  have h2 := @dist_triangle X (Δ d) p q (g.1 i)
  rw [@dist_comm X (Δ d) q (g.1 i)] at h2
  linarith

/-- Standard-part pre-pseudometric `D_d(f, g) = st(d(f(w), g(w)))` for `d : ι`. -/
noncomputable def uniformHullPreDist (d : ι) (f g : UniformFiniteSeq U Δ) : ℝ :=
  U.st ((fun i ↦ @dist X (Δ d).toDist (f.1 i) (g.1 i)) : Filter.Germ (U : Filter I) ℝ)

lemma uniformHullPreDist_def (d : ι) (f g : UniformFiniteSeq U Δ) :
    uniformHullPreDist U Δ d f g =
      U.st ((fun i ↦ @dist X (Δ d).toDist (f.1 i) (g.1 i)) : Filter.Germ (U : Filter I) ℝ) := by
  rfl

lemma uniformHullPreDist_nonneg (d : ι) (f g : UniformFiniteSeq U Δ) :
    0 ≤ uniformHullPreDist U Δ d f g :=
  PaperLib.Ultrafilter.st_nonneg U
    (Germ.coe_le.mpr (Eventually.of_forall fun _ ↦ @dist_nonneg X (Δ d) _ _))
    (uniform_dist_germ_mem_nearstandard U Δ d f g)

@[simp]
lemma uniformHullPreDist_self (d : ι) (f : UniformFiniteSeq U Δ) :
    uniformHullPreDist U Δ d f f = 0 := by
  rw [uniformHullPreDist_def]
  have h0 : ((fun i ↦ @dist X (Δ d).toDist (f.1 i) (f.1 i)) : Filter.Germ (U : Filter I) ℝ) =
      ((0 : ℝ) : Filter.Germ (U : Filter I) ℝ) :=
    Germ.coe_eq.mpr (Eventually.of_forall fun i ↦ @dist_self X (Δ d) (f.1 i))
  rw [h0, U.st_const]

lemma uniformHullPreDist_comm (d : ι) (f g : UniformFiniteSeq U Δ) :
    uniformHullPreDist U Δ d f g = uniformHullPreDist U Δ d g f := by
  simp only [uniformHullPreDist_def]
  congr 1
  exact Germ.coe_eq.mpr (Eventually.of_forall fun i ↦ @dist_comm X (Δ d) (f.1 i) (g.1 i))

lemma uniformHullPreDist_triangle (d : ι) (f g h : UniformFiniteSeq U Δ) :
    uniformHullPreDist U Δ d f h ≤
      uniformHullPreDist U Δ d f g + uniformHullPreDist U Δ d g h := by
  let dfh : Filter.Germ (U : Filter I) ℝ := (fun i ↦ @dist X (Δ d).toDist (f.1 i) (h.1 i))
  let dfg : Filter.Germ (U : Filter I) ℝ := (fun i ↦ @dist X (Δ d).toDist (f.1 i) (g.1 i))
  let dgh : Filter.Germ (U : Filter I) ℝ := (fun i ↦ @dist X (Δ d).toDist (g.1 i) (h.1 i))
  have hle : dfh ≤ dfg + dgh :=
    Germ.coe_le.mpr (Eventually.of_forall fun i ↦
      @dist_triangle X (Δ d) (f.1 i) (g.1 i) (h.1 i))
  have hns_fg := uniform_dist_germ_mem_nearstandard U Δ d f g
  have hns_gh := uniform_dist_germ_mem_nearstandard U Δ d g h
  have hmono := PaperLib.Ultrafilter.st_mono U hle (uniform_dist_germ_mem_nearstandard U Δ d f h)
    (AddSubgroup.add_mem (U.nearstandardSubgroup ℝ) hns_fg hns_gh)
  rwa [U.st_add hns_fg hns_gh] at hmono

lemma uniformHullPreDist_lt_eventually {d : ι} {f g : UniformFiniteSeq U Δ} {ε : ℝ}
    (h : uniformHullPreDist U Δ d f g < ε) :
    ∀ᶠ i in (U : Filter I), @dist X (Δ d).toDist (f.1 i) (g.1 i) < ε := by
  have hmon := U.st_mem_monadSet (uniform_dist_germ_mem_nearstandard U Δ d f g)
  exact (U.coe_mem_starSet _).mp (isOpen_Iio.monadSet_subset_starSet U (u := Set.Iio ε) h hmon)

lemma uniformHullPreDist_le_of_eventually {d : ι} {f g : UniformFiniteSeq U Δ} {c : ℝ}
    (h : ∀ᶠ i in (U : Filter I), @dist X (Δ d).toDist (f.1 i) (g.1 i) ≤ c) :
    uniformHullPreDist U Δ d f g ≤ c :=
  PaperLib.Ultrafilter.st_le_of_le_const U (Germ.coe_le.mpr h)
    (uniform_dist_germ_mem_nearstandard U Δ d f g)

/-- Infinitesimal equivalence relation `E` on `UniformFiniteSeq U Δ`: `dist_d (f i) (g i) ≃ 0`
for every `d : ι`. -/
def uniformHullRel (f g : UniformFiniteSeq U Δ) : Prop :=
  ∀ d : ι, ∀ n : ℕ, 0 < n →
    ∀ᶠ i in (U : Filter I), @dist X (Δ d).toDist (f.1 i) (g.1 i) < 1 / (n : ℝ)

lemma uniformHullRel_def (f g : UniformFiniteSeq U Δ) :
    uniformHullRel U Δ f g =
      ∀ d : ι, ∀ n : ℕ, 0 < n →
        ∀ᶠ i in (U : Filter I), @dist X (Δ d).toDist (f.1 i) (g.1 i) < 1 / (n : ℝ) := by
  rfl

lemma uniformHullRel_iff_forall_preDist_eq_zero {f g : UniformFiniteSeq U Δ} :
    uniformHullRel U Δ f g ↔ ∀ d : ι, uniformHullPreDist U Δ d f g = 0 := by
  refine ⟨fun h d ↦ le_antisymm ?_ (uniformHullPreDist_nonneg U Δ d f g), fun h d n hn ↦ ?_⟩
  · by_contra! hpos
    obtain ⟨n, hn_lt⟩ := exists_nat_one_div_lt hpos
    have hle := uniformHullPreDist_le_of_eventually U Δ
      ((h d (n + 1) (Nat.succ_pos n)).mono fun _ hi ↦ hi.le)
    push_cast at hn_lt hle
    linarith
  · exact uniformHullPreDist_lt_eventually U Δ (h d ▸ one_div_pos.mpr (Nat.cast_pos.mpr hn))

lemma equivalence_uniformHullRel : Equivalence (uniformHullRel U Δ) where
  refl f := (uniformHullRel_iff_forall_preDist_eq_zero U Δ).mpr fun d ↦
    uniformHullPreDist_self U Δ d f
  symm h := (uniformHullRel_iff_forall_preDist_eq_zero U Δ).mpr fun d ↦
    (uniformHullPreDist_comm U Δ d _ _).trans
      ((uniformHullRel_iff_forall_preDist_eq_zero U Δ).mp h d)
  trans {f g h} hfg hgh := by
    rw [uniformHullRel_iff_forall_preDist_eq_zero] at hfg hgh ⊢
    intro d
    have htri := uniformHullPreDist_triangle U Δ d f g h
    rw [hfg d, hgh d, add_zero] at htri
    exact le_antisymm htri (uniformHullPreDist_nonneg U Δ d f h)

/-- Setoid `(B, E)` defining the uniform nonstandard hull of `(X, Δ)` along `U`. -/
def uniformHullSetoid (U : Ultrafilter I) (Δ : ι → PseudoMetricSpace X) :
    Setoid (UniformFiniteSeq U Δ) :=
  ⟨uniformHullRel U Δ, equivalence_uniformHullRel U Δ⟩

lemma uniformHullSetoid_iff {f g : UniformFiniteSeq U Δ} :
    (uniformHullSetoid U Δ).r f g ↔ uniformHullRel U Δ f g := by
  rfl

/-- Uniform nonstandard hull `\widehat{M} = B / E` of `(X, Δ)` along `U`. -/
@[expose] def UniformNonstandardHull (U : Ultrafilter I) (Δ : ι → PseudoMetricSpace X) :
    Type (max u v) :=
  Quotient (uniformHullSetoid U Δ)

lemma uniformHullPreDist_respects (d : ι) {f₁ f₂ g₁ g₂ : UniformFiniteSeq U Δ}
    (hf : uniformHullSetoid U Δ f₁ f₂) (hg : uniformHullSetoid U Δ g₁ g₂) :
    uniformHullPreDist U Δ d f₁ g₁ = uniformHullPreDist U Δ d f₂ g₂ := by
  have hf0 : uniformHullPreDist U Δ d f₁ f₂ = 0 :=
    (uniformHullRel_iff_forall_preDist_eq_zero U Δ).mp hf d
  have hg0 : uniformHullPreDist U Δ d g₁ g₂ = 0 :=
    (uniformHullRel_iff_forall_preDist_eq_zero U Δ).mp hg d
  have h1 : uniformHullPreDist U Δ d f₁ g₁ ≤ uniformHullPreDist U Δ d f₂ g₂ :=
    calc uniformHullPreDist U Δ d f₁ g₁
        ≤ uniformHullPreDist U Δ d f₁ f₂ + uniformHullPreDist U Δ d f₂ g₁ :=
          uniformHullPreDist_triangle U Δ d _ _ _
      _ ≤ 0 + (uniformHullPreDist U Δ d f₂ g₂ + uniformHullPreDist U Δ d g₂ g₁) := by
          gcongr
          · exact hf0.le
          · exact uniformHullPreDist_triangle U Δ d _ _ _
      _ = uniformHullPreDist U Δ d f₂ g₂ := by
          rw [uniformHullPreDist_comm U Δ d g₂ g₁, hg0, add_zero, zero_add]
  have h2 : uniformHullPreDist U Δ d f₂ g₂ ≤ uniformHullPreDist U Δ d f₁ g₁ :=
    calc uniformHullPreDist U Δ d f₂ g₂
        ≤ uniformHullPreDist U Δ d f₂ f₁ + uniformHullPreDist U Δ d f₁ g₂ :=
          uniformHullPreDist_triangle U Δ d _ _ _
      _ ≤ 0 + (uniformHullPreDist U Δ d f₁ g₁ + uniformHullPreDist U Δ d g₁ g₂) := by
          gcongr
          · rw [uniformHullPreDist_comm, hf0]
          · exact uniformHullPreDist_triangle U Δ d _ _ _
      _ = uniformHullPreDist U Δ d f₁ g₁ := by rw [hg0, add_zero, zero_add]
  exact le_antisymm h1 h2

/-- Induced pseudometric `\widehat{D}` on `UniformNonstandardHull U Δ` for each `d : ι`. -/
@[instance_reducible]
noncomputable def uniformHullPseudoMetric (d : ι) :
    PseudoMetricSpace (UniformNonstandardHull U Δ) where
  dist := Quotient.lift₂ (uniformHullPreDist U Δ d) fun _ _ _ _ hf hg ↦
    uniformHullPreDist_respects U Δ d hf hg
  dist_self x := Quotient.inductionOn x fun f ↦ uniformHullPreDist_self U Δ d f
  dist_comm x y := Quotient.inductionOn₂ x y fun f g ↦ uniformHullPreDist_comm U Δ d f g
  dist_triangle x y z := Quotient.inductionOn₃ x y z fun f g h ↦
    uniformHullPreDist_triangle U Δ d f g h

@[simp]
lemma dist_uniformHullPseudoMetric_mk (d : ι) (f g : UniformFiniteSeq U Δ) :
    @dist (UniformNonstandardHull U Δ) (uniformHullPseudoMetric U Δ d).toDist
      (Quotient.mk (uniformHullSetoid U Δ) f : UniformNonstandardHull U Δ)
      (Quotient.mk (uniformHullSetoid U Δ) g : UniformNonstandardHull U Δ) =
      uniformHullPreDist U Δ d f g := by rfl

/-- Uniform space structure on `UniformNonstandardHull U Δ` generated by the family
`uniformHullPseudoMetric U Δ`. -/
noncomputable instance instUniformSpaceUniformNonstandardHull :
    UniformSpace (UniformNonstandardHull U Δ) :=
  ⨅ d : ι, (uniformHullPseudoMetric U Δ d).toUniformSpace

/-- Canonical embedding `c : X → UniformNonstandardHull U Δ` via constant sequences. -/
def uniformHullEmbed (x : X) : UniformNonstandardHull U Δ :=
  Quotient.mk (uniformHullSetoid U Δ) (UniformFiniteSeq.const U Δ x)

lemma uniformHullEmbed_apply (x : X) :
    uniformHullEmbed U Δ x =
      Quotient.mk (uniformHullSetoid U Δ) (UniformFiniteSeq.const U Δ x) := by rfl

/-! ### Theorem 4.8 (`nshulls2`): Hausdorffness, Uniform Embedding, and Completeness -/

/-- **Theorem 4.8 (Part 1, `nshulls2`)**: The uniform space `UniformNonstandardHull U Δ` is
Hausdorff (`T2Space`). -/
theorem t2Space_uniformNonstandardHull : T2Space (UniformNonstandardHull U Δ) := by
  rw [R1Space.t2Space_iff_t0Space, t0Space_iff_uniformity]
  intro x y hxy
  induction x using Quotient.inductionOn with | h f =>
  induction y using Quotient.inductionOn with | h g =>
  refine Quotient.sound ((uniformHullRel_iff_forall_preDist_eq_zero U Δ).mpr fun d ↦ ?_)
  refine le_antisymm ?_ (uniformHullPreDist_nonneg U Δ d f g)
  by_contra! hpos
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
  have hr : { p : UniformNonstandardHull U Δ × UniformNonstandardHull U Δ |
      @dist _ (uniformHullPseudoMetric U Δ d).toDist p.1 p.2 < 1 / (n + 1 : ℝ) } ∈
      𝓤[(uniformHullPseudoMetric U Δ d).toUniformSpace] :=
    @Metric.dist_mem_uniformity _ (uniformHullPseudoMetric U Δ d) (1 / (n + 1 : ℝ)) (by positivity)
  have hr' : { p : UniformNonstandardHull U Δ × UniformNonstandardHull U Δ |
      @dist _ (uniformHullPseudoMetric U Δ d).toDist p.1 p.2 < 1 / (n + 1 : ℝ) } ∈
      𝓤[instUniformSpaceUniformNonstandardHull U Δ] := by
    change _ ∈ 𝓤[⨅ d' : ι, (uniformHullPseudoMetric U Δ d').toUniformSpace]
    rw [iInf_uniformity]
    exact Filter.mem_iInf_of_mem d hr
  have hlt := hxy _ hr'
  change uniformHullPreDist U Δ d f g < 1 / (n + 1 : ℝ) at hlt
  linarith

/-- **Theorem 4.8 (Part 2, `nshulls2`)**: If `Δ` separates points of `X`, then
`uniformHullEmbed U Δ` is a uniform embedding of `(X, uniformSpaceOfFamily Δ)` into
`UniformNonstandardHull U Δ`. -/
theorem isUniformEmbedding_uniformHullEmbed
    (hsep : ∀ x y : X, (∀ d : ι, @dist X (Δ d).toDist x y = 0) → x = y) :
    @IsUniformEmbedding X (UniformNonstandardHull U Δ) (uniformSpaceOfFamily Δ) _
      (uniformHullEmbed U Δ) := by
  have hcomap : Filter.comap (Prod.map (uniformHullEmbed U Δ) (uniformHullEmbed U Δ))
      𝓤[⨅ d : ι, (uniformHullPseudoMetric U Δ d).toUniformSpace] =
      𝓤[⨅ d : ι, (Δ d).toUniformSpace] := by
    rw [iInf_uniformity, iInf_uniformity, Filter.comap_iInf]
    refine iInf_congr fun d ↦ ?_
    have hiso : @Isometry X (UniformNonstandardHull U Δ) (Δ d).toPseudoEMetricSpace
        (uniformHullPseudoMetric U Δ d).toPseudoEMetricSpace (uniformHullEmbed U Δ) := by
      refine @Isometry.of_dist_eq X (UniformNonstandardHull U Δ) (Δ d)
        (uniformHullPseudoMetric U Δ d) (uniformHullEmbed U Δ) fun x y ↦ ?_
      change uniformHullPreDist U Δ d (UniformFiniteSeq.const U Δ x)
        (UniformFiniteSeq.const U Δ y) = @dist X (Δ d).toDist x y
      rw [uniformHullPreDist_def]
      exact U.st_const (@dist X (Δ d).toDist x y)
    have h_ui : @IsUniformInducing X (UniformNonstandardHull U Δ) (Δ d).toUniformSpace
        (uniformHullPseudoMetric U Δ d).toUniformSpace (uniformHullEmbed U Δ) :=
      @Isometry.isUniformInducing X (UniformNonstandardHull U Δ) (Δ d).toPseudoEMetricSpace
        (uniformHullPseudoMetric U Δ d).toPseudoEMetricSpace (uniformHullEmbed U Δ) hiso
    exact @IsUniformInducing.comap_uniformity X (UniformNonstandardHull U Δ)
      (Δ d).toUniformSpace (uniformHullPseudoMetric U Δ d).toUniformSpace
      (uniformHullEmbed U Δ) h_ui
  let : UniformSpace X := uniformSpaceOfFamily Δ
  have : T2Space X := t2Space_of_separating Δ hsep
  have : T0Space X := R1Space.t2Space_iff_t0Space.mp ‹T2Space X›
  exact IsUniformInducing.isUniformEmbedding ⟨hcomap⟩

/-- **Theorem 4.8 (Part 3, `nshulls2`)**: If `U` is countably incomplete and
`Order.succ (max #ι ℵ₀)`-good, then `UniformNonstandardHull U Δ` is a complete uniform space. -/
theorem completeSpace_uniformNonstandardHull
    (hU_inc : PaperLib.Filter.IsSeqCountablyIncomplete (U : Filter I))
    (hU_good : PaperLib.Filter.IsKappaGood (U : Filter I)
      (Order.succ (max #ι (ℵ₀ : Cardinal.{w})))) :
    CompleteSpace (UniformNonstandardHull U Δ) := by
  classical
  refine ⟨fun {ℱ} hℱ ↦ ?_⟩
  have hne : ℱ.NeBot := hℱ.1
  have hU_good_cof : PaperLib.Filter.IsGood (U : Filter I)
      (PaperLib.Filter.toSublattice (Filter.cofinite : Filter (ι × ℕ))) := by
    refine hU_good (ι × ℕ) (Order.lt_succ_iff.mpr ?_)
    rw [Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.lift_aleph0]
    simpa [Cardinal.lift_uzero] using Cardinal.mul_le_max_of_aleph0_le_right (a := #ι) le_rfl
  have hS_ex : ∀ q : ι × ℕ, ∃ S ∈ ℱ, ∀ x ∈ S, ∀ y ∈ S,
      @dist (UniformNonstandardHull U Δ) (uniformHullPseudoMetric U Δ q.1).toDist x y <
        1 / (q.2 + 1 : ℝ) := by
    intro q
    have hℱ_q : @Cauchy (UniformNonstandardHull U Δ)
        (uniformHullPseudoMetric U Δ q.1).toUniformSpace ℱ :=
      (cauchy_iInf_uniformSpace' (β := UniformNonstandardHull U Δ)
        (u := fun d ↦ (uniformHullPseudoMetric U Δ d).toUniformSpace) (l := ℱ)).mp hℱ q.1
    obtain ⟨S, hS_mem, hS_sub⟩ := (@cauchy_iff (UniformNonstandardHull U Δ)
      (uniformHullPseudoMetric U Δ q.1).toUniformSpace ℱ).mp hℱ_q |>.2
      { p | @dist _ (uniformHullPseudoMetric U Δ q.1).toDist p.1 p.2 < 1 / (q.2 + 1 : ℝ) }
      (@Metric.dist_mem_uniformity _ (uniformHullPseudoMetric U Δ q.1)
        (1 / (q.2 + 1 : ℝ)) (by positivity))
    exact ⟨S, hS_mem, fun x hx y hy ↦ hS_sub (Set.mk_mem_prod hx hy)⟩
  choose S hS_mem hS_diam using hS_ex
  have hF_ex : ∀ s : Finset (ι × ℕ), ∃ F : UniformNonstandardHull U Δ, F ∈ ⋂ q ∈ s, S q :=
    fun s ↦ hne.nonempty_of_mem ((Filter.biInter_mem s.finite_toSet).mpr fun q _ ↦ hS_mem q)
  choose F hF_mem using hF_ex
  let f : Finset (ι × ℕ) → UniformFiniteSeq U Δ := fun s ↦ Quotient.out (F s)
  have hf_mk : ∀ s,
      (Quotient.mk (uniformHullSetoid U Δ) (f s) : UniformNonstandardHull U Δ) = F s :=
    fun s ↦ Quotient.out_eq (F s)
  let p : Finset (ι × ℕ) → Set I := fun s ↦
    { i : I | ∃ x : X, ∀ q ∈ s,
      @dist X (Δ q.1).toDist ((f {q}).1 i) x < 1 / (q.2 + 1 : ℝ) }
  have hp_poss : Filter.IsPossibility U p := by
    refine ⟨fun s ↦ ?_, fun s₁ s₂ hsub i ⟨x, hx⟩ ↦ ⟨x, fun q hq ↦ hx q (hsub hq)⟩⟩
    have hq_ev : ∀ q ∈ s, ∀ᶠ i in (U : Filter I),
        @dist X (Δ q.1).toDist ((f {q}).1 i) ((f s).1 i) < 1 / (q.2 + 1 : ℝ) := by
      intro q hqs
      have hdist : uniformHullPreDist U Δ q.1 (f {q}) (f s) < 1 / (q.2 + 1 : ℝ) := by
        rw [← dist_uniformHullPseudoMetric_mk, hf_mk, hf_mk]
        exact hS_diam q (F {q}) (Set.mem_iInter₂.mp (hF_mem {q}) q (Finset.mem_singleton_self q))
          (F s) (Set.mem_iInter₂.mp (hF_mem s) q hqs)
      exact uniformHullPreDist_lt_eventually U Δ hdist
    exact ((Filter.eventually_all_finset s).mpr hq_ev).mono fun i hi ↦ ⟨(f s).1 i, hi⟩
  obtain ⟨Φ, hΦ_mem, hΦ_cov⟩ :=
    Filter.exists_actualization_of_isSeqCountablyIncomplete_isGood hU_inc hU_good_cof hp_poss
  let gFun : I → X := fun i ↦
    if hi : i ∈ p (Φ i) then Classical.choose hi else (f ∅).1 i
  have hg_fin : IsUniformFinitePoint U Δ gFun := by
    intro d
    obtain ⟨pt, n, hpt⟩ := (f {(d, 0)}).2 d
    refine ⟨pt, n + 1, ((hΦ_mem.and (hΦ_cov (d, 0))).and hpt).mono fun i ⟨⟨hip, hid⟩, hipt⟩ ↦ ?_⟩
    have hdg : @dist X (Δ d).toDist ((f {(d, 0)}).1 i) (gFun i) < 1 := by
      have hspec : ∀ q ∈ Φ i,
          @dist X (Δ q.1).toDist ((f {q}).1 i) (Classical.choose hip) < 1 / (q.2 + 1 : ℝ) :=
        Classical.choose_spec hip
      have hg_eq : gFun i = Classical.choose hip := by
        dsimp only [gFun]
        exact dite_eq_left hip
      rw [hg_eq]
      simpa using hspec (d, 0) hid
    have htri := @dist_triangle X (Δ d) (gFun i) ((f {(d, 0)}).1 i) pt
    rw [@dist_comm X (Δ d) (gFun i) ((f {(d, 0)}).1 i)] at htri
    push_cast
    linarith
  let g : UniformFiniteSeq U Δ := ⟨gFun, hg_fin⟩
  let G : UniformNonstandardHull U Δ := Quotient.mk (uniformHullSetoid U Δ) g
  refine ⟨G, ?_⟩
  rw [show (instUniformSpaceUniformNonstandardHull U Δ).toTopologicalSpace =
      ⨅ d : ι, (uniformHullPseudoMetric U Δ d).toUniformSpace.toTopologicalSpace
      from UniformSpace.toTopologicalSpace_iInf,
    nhds_iInf, le_iInf_iff]
  intro d
  refine (@Metric.nhds_basis_ball (UniformNonstandardHull U Δ)
    (uniformHullPseudoMetric U Δ d) G).ge_iff.mpr fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  refine Filter.mem_of_superset (hS_mem (d, k)) fun y hy ↦ ?_
  have hyF : @dist (UniformNonstandardHull U Δ) (uniformHullPseudoMetric U Δ d).toDist
      y (F {(d, k)}) < 1 / (k + 1 : ℝ) :=
    hS_diam (d, k) y hy (F {(d, k)})
      (Set.mem_iInter₂.mp (hF_mem {(d, k)}) (d, k) (Finset.mem_singleton_self (d, k)))
  have hFG : @dist (UniformNonstandardHull U Δ) (uniformHullPseudoMetric U Δ d).toDist
      (F {(d, k)}) G ≤ 1 / (k + 1 : ℝ) := by
    rw [← hf_mk {(d, k)}, dist_uniformHullPseudoMetric_mk]
    refine uniformHullPreDist_le_of_eventually U Δ
      ((hΦ_mem.and (hΦ_cov (d, k))).mono fun i ⟨hip, hidk⟩ ↦ ?_)
    have hspec : ∀ q ∈ Φ i,
        @dist X (Δ q.1).toDist ((f {q}).1 i) (Classical.choose hip) < 1 / (q.2 + 1 : ℝ) :=
      Classical.choose_spec hip
    have hg_eq : g.1 i = Classical.choose hip := by
      change gFun i = _
      dsimp only [gFun]
      exact dite_eq_left hip
    rw [hg_eq]
    exact (hspec (d, k) hidk).le
  rw [@Metric.mem_ball (UniformNonstandardHull U Δ) (uniformHullPseudoMetric U Δ d)]
  have htri := @dist_triangle (UniformNonstandardHull U Δ)
    (uniformHullPseudoMetric U Δ d) y (F {(d, k)}) G
  linarith

end UniformNonstandardHull

end Papers.arxiv_2301_00367
