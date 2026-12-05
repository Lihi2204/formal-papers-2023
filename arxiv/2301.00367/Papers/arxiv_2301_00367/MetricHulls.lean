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

public import PaperLib.ModelTheory.Saturation.CountablyIncomplete
public import PaperLib.ModelTheory.Saturation.SIntegrability
public import PaperLib.Order.Filter.FubiniSum
public import PaperLib.Topology.BMetricSpace.Lipschitz
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.MetricSpace.Isometry

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Nonstandard Hulls of Metric Spaces, Internal Normed Spaces, and Neutrices

This module formalizes Subsections 4.1, 4.2, 4.4, and 4.7 of Hrbacek and Katz (`arXiv:2301.00367`):

1. **Nonstandard hulls of metric spaces (Subsection 4.1)**: `IsFinitePoint`, `FiniteSeq`,
   `metricHullPreDist`, `metricHullRel`, `metricHullSetoid`, `MetricNonstandardHull`, its
   `MetricSpace` instance, and the canonical isometric embedding `metricHullEmbed`.
2. **Examples and coding invariance (Examples 4.1–4.3, Proposition 4.5, Remark 4.6)**:
   isometric identification of `MetricNonstandardHull U ℚ` with `ℝ` (`ratNonstandardHullEquiv`),
   ultrapower identification of discrete hulls (`discreteHullEquiv`, `natDiscreteHullEquiv`),
   approachable points and closure characterization (`IsApproachable`,
   `isApproachable_iff_mem_closure_range`), equivalence with the germ-coded construction
   (`TildeMetricNonstandardHull`, `tildeMetricHullEquiv`), and functorial embeddings along
   pushforward/Fubini-product ultrafilters (`metricHullComap`, `metricHullFubiniLeft`,
   `metricHullFubiniRight`).
3. **Completeness (Subsection 4.2, Theorem 4.7)**: completeness of `MetricNonstandardHull U X`
   for any countably incomplete ultrafilter `U` (`completeSpace_metricNonstandardHull`).
4. **Internal normed vector spaces (Subsection 4.4)**: `limitedSubmodule`, `infinitesimalSubmodule`,
   the quotient `InternalNormedHull U E` equipped with `NormedAddCommGroup` and `NormedSpace ℝ`,
   and completeness (`completeSpace_internalNormedHull`).
5. **Neutrices and external numbers (Subsection 4.7)**: `IsNeutrix` (convex additive subgroups of
   `Filter.Germ (U : Filter I) ℝ`), monad and galaxy examples (`isNeutrix_monad_zero`,
   `isNeutrix_galaxy_zero`), inclusion totality, and `ExternalNumber U` under Minkowski addition.

## Source correspondence

- `main.tex` (`arXiv:2301.00367`):
  - Subsection 4.1 (, lines 649–814): `MetricNonstandardHull`,
    `ratNonstandardHullEquiv`, `discreteHullEquiv`,
    `IsApproachable`, `TildeMetricNonstandardHull` (Prop. 4.5), `metricHullComap`
    and `metricHullFubiniLeft`/`metricHullFubiniRight`.
  - Subsection 4.2 (, lines 820–864): Theorem 4.7 (,
    `completeSpace_metricNonstandardHull`).
  - Subsection 4.4 (, lines 950–989): `InternalNormedHull` and
    `completeSpace_internalNormedHull`.
  - Subsection 4.7 (lines 1186–1225): `IsNeutrix`, `ExternalNumber`.
-/

public section

namespace Papers.arxiv_2301_00367

open Filter Metric Set Topology

universe u v w

/-! ### Subsection 4.1: Nonstandard Hulls of Metric Spaces -/

section MetricNonstandardHull

variable {I : Type u} (U : Ultrafilter I)

section
variable {X : Type v} [MetricSpace X]

/-- A sequence `f : I → X` represents a finite (limited-distance) point modulo `U` if `dist (f i) p`
is eventually bounded by a natural number along `U` for some standard point `p : X`. -/
def IsFinitePoint (f : I → X) : Prop :=
  ∃ p : X, ∃ n : ℕ, ∀ᶠ i in (U : Filter I), dist (f i) p < (n : ℝ)

lemma isFinitePoint_def (f : I → X) :
    IsFinitePoint U f = (∃ p : X, ∃ n : ℕ, ∀ᶠ i in (U : Filter I), dist (f i) p < (n : ℝ)) := by
  rfl

lemma isFinitePoint_iff (f : I → X) :
    IsFinitePoint U f ↔ ∃ p : X, ∃ n : ℕ, ∀ᶠ i in (U : Filter I), dist (f i) p < (n : ℝ) := by
  rfl

/-- When `X` is nonempty, `IsFinitePoint U f` holds iff `dist (f i) p` is eventually bounded by
a natural number for every standard point `p : X`. -/
theorem isFinitePoint_iff_forall [Nonempty X] (f : I → X) :
    IsFinitePoint U f ↔ ∀ p : X, ∃ n : ℕ, ∀ᶠ i in (U : Filter I), dist (f i) p < (n : ℝ) := by
  refine ⟨fun ⟨q, n, hq⟩ p ↦ ?_, fun h ↦ let p₀ := Classical.arbitrary X; ⟨p₀, h p₀⟩⟩
  obtain ⟨m, hm⟩ := exists_nat_ge (dist q p)
  refine ⟨n + m, hq.mono fun i hi ↦ ?_⟩
  have htri : dist (f i) p ≤ dist (f i) q + dist q p := dist_triangle _ _ _
  push_cast
  linarith

/-- Every constant sequence is a finite point modulo `U`. -/
lemma isFinitePoint_const (x : X) : IsFinitePoint U (fun _ ↦ x) :=
  ⟨x, 1, Eventually.of_forall fun _ ↦ by simp⟩

end

/-- The subtype `B_w` of sequences `f : I → X` representing finite points modulo `U`. -/
abbrev FiniteSeq (U : Ultrafilter I) (X : Type v) [MetricSpace X] : Type (max u v) :=
  { f : I → X // IsFinitePoint U f }

section
variable {X : Type v} [MetricSpace X]

/-- Constant finite sequence at a standard point `x : X`. -/
def FiniteSeq.const (x : X) : FiniteSeq U X :=
  ⟨fun _ ↦ x, isFinitePoint_const U x⟩

@[simp]
lemma FiniteSeq.const_coe (x : X) (i : I) : (FiniteSeq.const U x).1 i = x := by rfl

private lemma dist_germ_mem_nearstandard (f g : FiniteSeq U X) :
    ((fun i ↦ dist (f.1 i) (g.1 i)) : Filter.Germ (U : Filter I) ℝ) ∈ U.nearstandard ℝ := by
  obtain ⟨p, n, hf⟩ := f.2
  obtain ⟨q, m, hg⟩ := g.2
  refine PaperLib.Ultrafilter.mem_nearstandard_real_of_abs_le U
    (C := (n : ℝ) + dist p q + (m : ℝ)) ?_
  rw [Germ.abs_def, Germ.map_coe]
  refine Germ.coe_le.mpr ((hf.and hg).mono fun i ⟨hfi, hgi⟩ ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [abs_of_nonneg dist_nonneg]
  have h1 := dist_triangle (f.1 i) p (g.1 i)
  have h2 := dist_triangle p q (g.1 i)
  rw [dist_comm q (g.1 i)] at h2
  linarith

/-- Standard-part pre-distance `D_w(f, g) = st(d(f(w), g(w)))` on `FiniteSeq U X`. -/
noncomputable def metricHullPreDist (f g : FiniteSeq U X) : ℝ :=
  U.st ((fun i ↦ dist (f.1 i) (g.1 i)) : Filter.Germ (U : Filter I) ℝ)

lemma metricHullPreDist_def (f g : FiniteSeq U X) :
    metricHullPreDist U f g =
      U.st ((fun i ↦ dist (f.1 i) (g.1 i)) : Filter.Germ (U : Filter I) ℝ) := by rfl

lemma metricHullPreDist_nonneg (f g : FiniteSeq U X) : 0 ≤ metricHullPreDist U f g :=
  PaperLib.Ultrafilter.st_nonneg U (Germ.coe_le.mpr (Eventually.of_forall fun _ ↦ dist_nonneg))
    (dist_germ_mem_nearstandard U f g)

@[simp]
lemma metricHullPreDist_self (f : FiniteSeq U X) : metricHullPreDist U f f = 0 := by
  rw [metricHullPreDist_def]
  have h0 : ((fun i ↦ dist (f.1 i) (f.1 i)) : Filter.Germ (U : Filter I) ℝ) =
      ((0 : ℝ) : Filter.Germ (U : Filter I) ℝ) :=
    Germ.coe_eq.mpr (Eventually.of_forall fun i ↦ dist_self (f.1 i))
  rw [h0, U.st_const]

lemma metricHullPreDist_comm (f g : FiniteSeq U X) :
    metricHullPreDist U f g = metricHullPreDist U g f := by
  simp only [metricHullPreDist_def]
  congr 1
  exact Germ.coe_eq.mpr (Eventually.of_forall fun i ↦ dist_comm (f.1 i) (g.1 i))

lemma metricHullPreDist_triangle (f g h : FiniteSeq U X) :
    metricHullPreDist U f h ≤ metricHullPreDist U f g + metricHullPreDist U g h := by
  let dfh : Filter.Germ (U : Filter I) ℝ := (fun i ↦ dist (f.1 i) (h.1 i))
  let dfg : Filter.Germ (U : Filter I) ℝ := (fun i ↦ dist (f.1 i) (g.1 i))
  let dgh : Filter.Germ (U : Filter I) ℝ := (fun i ↦ dist (g.1 i) (h.1 i))
  have hle : dfh ≤ dfg + dgh :=
    Germ.coe_le.mpr (Eventually.of_forall fun i ↦ dist_triangle (f.1 i) (g.1 i) (h.1 i))
  have hns_fg := dist_germ_mem_nearstandard U f g
  have hns_gh := dist_germ_mem_nearstandard U g h
  have hmono := PaperLib.Ultrafilter.st_mono U hle (dist_germ_mem_nearstandard U f h)
    (AddSubgroup.add_mem (U.nearstandardSubgroup ℝ) hns_fg hns_gh)
  rwa [U.st_add hns_fg hns_gh] at hmono

lemma metricHullPreDist_lt_eventually {f g : FiniteSeq U X} {ε : ℝ}
    (h : metricHullPreDist U f g < ε) :
    ∀ᶠ i in (U : Filter I), dist (f.1 i) (g.1 i) < ε := by
  have hmon := U.st_mem_monadSet (dist_germ_mem_nearstandard U f g)
  exact (U.coe_mem_starSet _).mp (isOpen_Iio.monadSet_subset_starSet U (u := Set.Iio ε) h hmon)

lemma metricHullPreDist_le_of_eventually {f g : FiniteSeq U X} {c : ℝ}
    (h : ∀ᶠ i in (U : Filter I), dist (f.1 i) (g.1 i) ≤ c) :
    metricHullPreDist U f g ≤ c :=
  PaperLib.Ultrafilter.st_le_of_le_const U (Germ.coe_le.mpr h) (dist_germ_mem_nearstandard U f g)

/-- Infinitesimal equivalence relation `E_w` on `FiniteSeq U X`: `d(f(w), g(w)) < 1 / n` for all
positive `n : ℕ`. -/
def metricHullRel (f g : FiniteSeq U X) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ᶠ i in (U : Filter I), dist (f.1 i) (g.1 i) < 1 / (n : ℝ)

lemma metricHullRel_def (f g : FiniteSeq U X) :
    metricHullRel U f g =
      ∀ n : ℕ, 0 < n → ∀ᶠ i in (U : Filter I), dist (f.1 i) (g.1 i) < 1 / (n : ℝ) := by rfl

/-- `metricHullRel U f g` holds iff `metricHullPreDist U f g = 0`. -/
theorem metricHullRel_iff_preDist_eq_zero {f g : FiniteSeq U X} :
    metricHullRel U f g ↔ metricHullPreDist U f g = 0 := by
  refine ⟨fun h ↦ le_antisymm ?_ (metricHullPreDist_nonneg U f g), fun h n hn ↦ ?_⟩
  · by_contra! hpos
    obtain ⟨n, hn_lt⟩ := exists_nat_one_div_lt hpos
    have hle := metricHullPreDist_le_of_eventually U
      ((h (n + 1) (Nat.succ_pos n)).mono fun _ hi ↦ hi.le)
    push_cast at hn_lt hle
    linarith
  · exact metricHullPreDist_lt_eventually U (h ▸ one_div_pos.mpr (Nat.cast_pos.mpr hn))

/-- `metricHullRel U f g` holds iff the germ of `i ↦ dist (f.1 i) (g.1 i)` is infinitesimally
close to `0`. -/
theorem metricHullRel_iff_infinitesimallyClose {f g : FiniteSeq U X} :
    metricHullRel U f g ↔
      U.InfinitesimallyClose ((fun i ↦ dist (f.1 i) (g.1 i)) : Filter.Germ (U : Filter I) ℝ) 0 := by
  rw [metricHullRel_iff_preDist_eq_zero, metricHullPreDist_def]
  have hns := dist_germ_mem_nearstandard U f g
  have h0 : ((0 : ℝ) : Filter.Germ (U : Filter I) ℝ) = 0 := rfl
  rw [← h0, U.infinitesimallyClose_const_iff_mem_monadSet,
    U.mem_monadSet_iff_mem_nearstandard_and_st_eq]
  exact ⟨fun h ↦ ⟨hns, h⟩, fun h ↦ h.2⟩

lemma equivalence_metricHullRel : Equivalence (metricHullRel U (X := X)) where
  refl f := (metricHullRel_iff_preDist_eq_zero U).mpr (metricHullPreDist_self U f)
  symm h := (metricHullRel_iff_preDist_eq_zero U).mpr
    ((metricHullPreDist_comm U _ _).trans ((metricHullRel_iff_preDist_eq_zero U).mp h))
  trans {f g h} hfg hgh := by
    rw [metricHullRel_iff_preDist_eq_zero] at hfg hgh ⊢
    have htri := metricHullPreDist_triangle U f g h
    rw [hfg, hgh, add_zero] at htri
    exact le_antisymm htri (metricHullPreDist_nonneg U f h)

end

/-- Setoid `(B_w, E_w)` defining the nonstandard hull of `X` along `U`. -/
def metricHullSetoid (U : Ultrafilter I) (X : Type v) [MetricSpace X] : Setoid (FiniteSeq U X) :=
  ⟨metricHullRel U, equivalence_metricHullRel U⟩

/-- Nonstandard hull `\widehat{M}_w = B_w / E_w` of a metric space `X` along an ultrafilter `U`. -/
@[expose] def MetricNonstandardHull (U : Ultrafilter I) (X : Type v) [MetricSpace X] :
    Type (max u v) :=
  Quotient (metricHullSetoid U X)

section
variable {X : Type v} [MetricSpace X]

/-- Quotient projection `FiniteSeq U X → MetricNonstandardHull U X`. -/
def metricHullMk (f : FiniteSeq U X) : MetricNonstandardHull U X :=
  Quotient.mk (metricHullSetoid U X) f

lemma metricHullMk_def (f : FiniteSeq U X) :
    metricHullMk U f = Quotient.mk (metricHullSetoid U X) f := by rfl

lemma metricHullPreDist_respects {f₁ f₂ g₁ g₂ : FiniteSeq U X}
    (hf : metricHullSetoid U X f₁ f₂) (hg : metricHullSetoid U X g₁ g₂) :
    metricHullPreDist U f₁ g₁ = metricHullPreDist U f₂ g₂ := by
  have hle : ∀ a₁ a₂ b₁ b₂ : FiniteSeq U X, metricHullSetoid U X a₁ a₂ →
      metricHullSetoid U X b₁ b₂ → metricHullPreDist U a₁ b₁ ≤ metricHullPreDist U a₂ b₂ := by
    intro a₁ a₂ b₁ b₂ ha hb
    have ha0 : metricHullPreDist U a₁ a₂ = 0 := (metricHullRel_iff_preDist_eq_zero U).mp ha
    have hb0 : metricHullPreDist U b₁ b₂ = 0 := (metricHullRel_iff_preDist_eq_zero U).mp hb
    calc metricHullPreDist U a₁ b₁
        ≤ metricHullPreDist U a₁ a₂ + metricHullPreDist U a₂ b₁ :=
          metricHullPreDist_triangle U _ _ _
      _ ≤ 0 + (metricHullPreDist U a₂ b₂ + metricHullPreDist U b₂ b₁) := by
          gcongr <;> [exact ha0.le; exact metricHullPreDist_triangle U _ _ _]
      _ = metricHullPreDist U a₂ b₂ := by
          rw [metricHullPreDist_comm U b₂ b₁, hb0, add_zero, zero_add]
  exact le_antisymm (hle f₁ f₂ g₁ g₂ hf hg) (hle f₂ f₁ g₂ g₁
    ((equivalence_metricHullRel U).symm hf) ((equivalence_metricHullRel U).symm hg))

/-- Canonical metric space structure on `MetricNonstandardHull U X`. -/
noncomputable instance instMetricSpaceMetricNonstandardHull :
    MetricSpace (MetricNonstandardHull U X) where
  dist := Quotient.lift₂ (metricHullPreDist U) fun _ _ _ _ hf hg ↦
    metricHullPreDist_respects U hf hg
  dist_self x := Quotient.inductionOn x fun f ↦ metricHullPreDist_self U f
  dist_comm x y := Quotient.inductionOn₂ x y fun f g ↦ metricHullPreDist_comm U f g
  dist_triangle x y z := Quotient.inductionOn₃ x y z fun f g h ↦
    metricHullPreDist_triangle U f g h
  eq_of_dist_eq_zero {x y} h := Quotient.inductionOn₂ x y (fun f g hfg ↦
    Quotient.sound (by
      unfold metricHullSetoid
      exact (metricHullRel_iff_preDist_eq_zero U).mpr hfg)) h

@[simp]
lemma dist_metricNonstandardHull_mk (f g : FiniteSeq U X) :
    dist (metricHullMk U f) (metricHullMk U g) = metricHullPreDist U f g := by rfl

end

/-- Canonical embedding `c : X → MetricNonstandardHull U X` sending `x` to the equivalence class of
the constant sequence `fun _ ↦ x`. -/
def metricHullEmbed (U : Ultrafilter I) (X : Type v) [MetricSpace X] (x : X) :
    MetricNonstandardHull U X :=
  metricHullMk U (FiniteSeq.const U x)

section
variable {X : Type v} [MetricSpace X]

lemma metricHullEmbed_apply (x : X) :
    metricHullEmbed U X x = metricHullMk U (FiniteSeq.const U x) := by rfl

/-- The canonical embedding `metricHullEmbed U X` is an isometry. -/
theorem isometry_metricHullEmbed : Isometry (metricHullEmbed U X) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  change metricHullPreDist U (FiniteSeq.const U x) (FiniteSeq.const U y) = dist x y
  rw [metricHullPreDist_def]
  exact U.st_const (dist x y)

/-! ### Example 4.1 (`exx1`): Nonstandard Hull of `ℚ` -/

private lemma ratSeq_mem_nearstandard (f : FiniteSeq U ℚ) :
    ((fun i ↦ (f.1 i : ℝ)) : Filter.Germ (U : Filter I) ℝ) ∈ U.nearstandard ℝ := by
  obtain ⟨p, n, hf⟩ := f.2
  refine PaperLib.Ultrafilter.mem_nearstandard_real_of_abs_le U (C := |(p : ℝ)| + (n : ℝ)) ?_
  rw [Germ.abs_def, Germ.map_coe]
  refine Germ.coe_le.mpr (hf.mono fun i hfi ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [Rat.dist_eq] at hfi
  have htri : |(f.1 i : ℝ)| ≤ |(f.1 i : ℝ) - (p : ℝ)| + |(p : ℝ)| := by
    have := abs_add_le ((f.1 i : ℝ) - (p : ℝ)) (p : ℝ)
    simpa [sub_add_cancel] using this
  linarith

private noncomputable def ratHullToRealFun (f : FiniteSeq U ℚ) : ℝ :=
  U.st ((fun i ↦ (f.1 i : ℝ)) : Filter.Germ (U : Filter I) ℝ)

private lemma ratHullToRealFun_dist (f g : FiniteSeq U ℚ) :
    |ratHullToRealFun U f - ratHullToRealFun U g| = metricHullPreDist U f g := by
  have hnf := ratSeq_mem_nearstandard U f
  have hng := ratSeq_mem_nearstandard U g
  rw [ratHullToRealFun, ratHullToRealFun, ← U.st_sub hnf hng,
    ← PaperLib.Ultrafilter.st_abs U (AddSubgroup.sub_mem (U.nearstandardSubgroup ℝ) hnf hng),
    metricHullPreDist_def, ← Germ.coe_sub, Germ.abs_def, Germ.map_coe]
  congr 1

private noncomputable def ratHullToReal : MetricNonstandardHull U ℚ → ℝ :=
  Quotient.lift (ratHullToRealFun U) fun f g h ↦ by
    have h0 := (metricHullRel_iff_preDist_eq_zero U).mp h
    rw [← ratHullToRealFun_dist, abs_eq_zero, sub_eq_zero] at h0
    exact h0

private lemma isometry_ratHullToReal : Isometry (ratHullToReal U) := by
  refine Isometry.of_dist_eq fun x y ↦ Quotient.inductionOn₂ x y fun f g ↦ ?_
  change |ratHullToRealFun U f - ratHullToRealFun U g| = metricHullPreDist U f g
  exact ratHullToRealFun_dist U f g

/-- **Example 4.1 (`exx1`)**: For any countably incomplete ultrafilter `U`, the standard-part map
induces an isometric bijection `MetricNonstandardHull U ℚ ≃ᵢ ℝ` fixing `ℚ`. -/
noncomputable def ratNonstandardHullEquiv (hU : (U : Filter I).IsCountablyIncomplete) :
    MetricNonstandardHull U ℚ ≃ᵢ ℝ := by
  classical
  have hsurj : ∀ r : ℝ, ∃ x : MetricNonstandardHull U ℚ, ratHullToReal U x = r := by
    intro r
    have hq : ∀ n : ℕ, ∃ q : ℚ, |(q : ℝ) - r| < 1 / (n + 1 : ℝ) := fun n ↦ by
      have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      have hlt : r - 1 / (n + 1 : ℝ) < r + 1 / (n + 1 : ℝ) := by linarith
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      exact ⟨q, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
    choose q hq using hq
    obtain ⟨S, hSanti, hSmem, hSinter⟩ :=
      Ultrafilter.isCountablyIncomplete_iff_exists_antitone_seq.mp hU
    have hnot : ∀ i : I, ∃ n : ℕ, i ∉ S n := fun i ↦ by
      by_contra! hall
      have hi : i ∈ ⋂ n, S n := Set.mem_iInter.mpr hall
      rw [hSinter] at hi
      exact hi
    let ν : I → ℕ := fun i ↦ Nat.find (hnot i)
    let f : I → ℚ := fun i ↦ q (ν i)
    have hf_fin : IsFinitePoint U f := by
      refine ⟨q 0, 2, Eventually.of_forall fun i ↦ ?_⟩
      rw [Rat.dist_eq]
      have h1 := hq (ν i)
      have h2 := hq 0
      have hle1 : 1 / ((ν i : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) (ν i)]
      have htri : |(f i : ℝ) - (q 0 : ℝ)| ≤ |(f i : ℝ) - r| + |r - (q 0 : ℝ)| :=
        abs_sub_le _ _ _
      rw [abs_sub_comm r (q 0 : ℝ)] at htri
      norm_num at h2 ⊢
      linarith
    refine ⟨metricHullMk U ⟨f, hf_fin⟩, ?_⟩
    change ratHullToRealFun U ⟨f, hf_fin⟩ = r
    rw [ratHullToRealFun]
    refine U.st_of_mem_monadSet ?_
    rw [U.coe_mem_monadSet_iff_tendsto_nhds, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine Filter.mem_of_superset (hSmem k) fun i hi ↦ ?_
    have hk_lt : k < ν i := by
      by_contra! hle
      exact Nat.find_spec (hnot i) (hSanti hle hi)
    have hden : (k : ℝ) + 1 ≤ (ν i : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk_lt.le
    have hdiv : 1 / ((ν i : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hden
    dsimp only [Set.mem_ofPred_eq]
    rw [Real.dist_eq]
    exact (hq (ν i)).trans_le (hdiv.trans hk.le)
  choose inv hinv using hsurj
  exact IsometryEquiv.mk' (ratHullToReal U) inv hinv (isometry_ratHullToReal U)

/-- `ratNonstandardHullEquiv` restricts to the canonical embedding `ℚ → ℝ` on `metricHullEmbed`. -/
theorem ratNonstandardHullEquiv_embed (hU : (U : Filter I).IsCountablyIncomplete) (q : ℚ) :
    ratNonstandardHullEquiv U hU (metricHullEmbed U ℚ q) = (q : ℝ) := by
  change ratHullToRealFun U (FiniteSeq.const U q) = (q : ℝ)
  exact U.st_const (q : ℝ)

/-! ### Example 4.2 (`exx2`): Nonstandard Hull of Discrete Spaces -/

private lemma isFinitePoint_discrete {α : Type v} (f : I → BMetric.DiscreteMetric α) :
    IsFinitePoint U f := by
  obtain ⟨i₀, -⟩ := U.nonempty_of_mem Filter.univ_mem
  refine ⟨f i₀, 2, Eventually.of_forall fun i ↦ ?_⟩
  rw [BMetric.dist_discreteMetric]
  by_cases h : BMetric.DiscreteMetric.toDiscrete.symm (f i) =
      BMetric.DiscreteMetric.toDiscrete.symm (f i₀)
  · rw [h, BMetric.discreteDist_self]; norm_num
  · rw [BMetric.discreteDist_of_ne h]; norm_num

private lemma discreteHull_preDist_eq {α : Type v}
    (f g : FiniteSeq U (BMetric.DiscreteMetric α)) :
    metricHullPreDist U f g =
      BMetric.discreteDist
        ((fun i ↦ BMetric.DiscreteMetric.toDiscrete.symm (f.1 i)) : Filter.Germ (U : Filter I) α)
        ((fun i ↦ BMetric.DiscreteMetric.toDiscrete.symm (g.1 i)) :
          Filter.Germ (U : Filter I) α) := by
  by_cases hfg :
      ((fun i ↦ BMetric.DiscreteMetric.toDiscrete.symm (f.1 i)) : Filter.Germ (U : Filter I) α) =
        ((fun i ↦ BMetric.DiscreteMetric.toDiscrete.symm (g.1 i)) :
          Filter.Germ (U : Filter I) α)
  · rw [hfg, BMetric.discreteDist_self, metricHullPreDist_def]
    have heq : ∀ᶠ i in (U : Filter I), dist (f.1 i) (g.1 i) = 0 :=
      (Germ.coe_eq.mp hfg).mono fun i hi ↦ by
        dsimp only at hi
        rw [BMetric.dist_discreteMetric, hi, BMetric.discreteDist_self]
    have hgerm : ((fun i ↦ dist (f.1 i) (g.1 i)) : Filter.Germ (U : Filter I) ℝ) =
        ((0 : ℝ) : Filter.Germ (U : Filter I) ℝ) := Germ.coe_eq.mpr heq
    rw [hgerm, U.st_const]
  · rw [BMetric.discreteDist_of_ne hfg, metricHullPreDist_def]
    have hne : ∀ᶠ i in (U : Filter I),
        BMetric.DiscreteMetric.toDiscrete.symm (f.1 i) ≠
          BMetric.DiscreteMetric.toDiscrete.symm (g.1 i) :=
      U.compl_mem_iff_notMem.mpr fun heq ↦ hfg (Germ.coe_eq.mpr heq)
    have heq1 : ((fun i ↦ dist (f.1 i) (g.1 i)) : Filter.Germ (U : Filter I) ℝ) =
        ((1 : ℝ) : Filter.Germ (U : Filter I) ℝ) :=
      Germ.coe_eq.mpr (hne.mono fun i hi ↦ by
        dsimp only
        rw [BMetric.dist_discreteMetric, BMetric.discreteDist_of_ne hi])
    rw [heq1, U.st_const]

/-- **Example 4.2 (`exx2`, general discrete space)**: The nonstandard hull of `DiscreteMetric α`
along `U` is isometrically equivalent to `DiscreteMetric (Filter.Germ (U : Filter I) α)`. -/
noncomputable def discreteHullEquiv (α : Type v) :
    MetricNonstandardHull U (BMetric.DiscreteMetric α) ≃ᵢ
      BMetric.DiscreteMetric (Filter.Germ (U : Filter I) α) := by
  let toFun : MetricNonstandardHull U (BMetric.DiscreteMetric α) →
      BMetric.DiscreteMetric (Filter.Germ (U : Filter I) α) :=
    Quotient.lift
      (fun f ↦ BMetric.DiscreteMetric.toDiscrete
        ((fun i ↦ BMetric.DiscreteMetric.toDiscrete.symm (f.1 i)) :
          Filter.Germ (U : Filter I) α))
      fun f g h ↦ by
        have h0 := (metricHullRel_iff_preDist_eq_zero U).mp h
        rw [discreteHull_preDist_eq, BMetric.discreteDist_eq_zero_iff] at h0
        exact congrArg BMetric.DiscreteMetric.toDiscrete h0
  let lift : Filter.Germ (U : Filter I) α →
      MetricNonstandardHull U (BMetric.DiscreteMetric α) :=
    Quotient.lift
      (fun f ↦ metricHullMk U
        ⟨fun i ↦ BMetric.DiscreteMetric.toDiscrete (f i), isFinitePoint_discrete U _⟩)
      fun f g hfg ↦ Quotient.sound ((metricHullRel_iff_preDist_eq_zero U).mpr (by
        rw [discreteHull_preDist_eq, BMetric.discreteDist_eq_zero_iff]
        exact Germ.coe_eq.mpr (hfg.mono fun i hi ↦ by simp [hi])))
  let invFun : BMetric.DiscreteMetric (Filter.Germ (U : Filter I) α) →
      MetricNonstandardHull U (BMetric.DiscreteMetric α) :=
    fun x ↦ lift (BMetric.DiscreteMetric.toDiscrete.symm x)
  have hright : ∀ x, toFun (invFun x) = x := fun x ↦ by
    induction hx : BMetric.DiscreteMetric.toDiscrete.symm x using Germ.inductionOn with
    | h f =>
      have hx' : x = BMetric.DiscreteMetric.toDiscrete (f : Filter.Germ (U : Filter I) α) :=
        BMetric.DiscreteMetric.toDiscrete.symm.injective (by simpa using hx)
      rw [hx']
      dsimp only [invFun]
      rw [Equiv.symm_apply_apply]
      dsimp only [lift, toFun]
      change BMetric.DiscreteMetric.toDiscrete
        ((fun i ↦ BMetric.DiscreteMetric.toDiscrete.symm
          (BMetric.DiscreteMetric.toDiscrete (f i))) : Filter.Germ (U : Filter I) α) = _
      simp
  have hiso : Isometry toFun := Isometry.of_dist_eq fun x y ↦
    Quotient.inductionOn₂ x y fun f g ↦ by
      change dist (BMetric.DiscreteMetric.toDiscrete _) (BMetric.DiscreteMetric.toDiscrete _) =
        metricHullPreDist U f g
      rw [BMetric.dist_discreteMetric, discreteHull_preDist_eq]
      simp
  exact IsometryEquiv.mk' toFun invFun hright hiso

/-- **Example 4.2 (`exx2`, on `ℕ`)**: The nonstandard hull of `DiscreteMetric ℕ` along `U` is
isometrically equivalent to the ultrapower `DiscreteMetric (Filter.Germ (U : Filter I) ℕ)`. -/
noncomputable def natDiscreteHullEquiv :
    MetricNonstandardHull U (BMetric.DiscreteMetric ℕ) ≃ᵢ
      BMetric.DiscreteMetric (Filter.Germ (U : Filter I) ℕ) :=
  discreteHullEquiv U ℕ

@[simp]
theorem discreteHullEquiv_embed (α : Type v) (x : BMetric.DiscreteMetric α) :
    discreteHullEquiv U α (metricHullEmbed U (BMetric.DiscreteMetric α) x) =
      BMetric.DiscreteMetric.toDiscrete
        ((BMetric.DiscreteMetric.toDiscrete.symm x : α) : Filter.Germ (U : Filter I) α) := by
  rfl

/-! ### Example 4.3 (`exx3`): Approachable Points and Closure -/

/-- **Example 4.3 (`exx3`)**: A finite point `f : FiniteSeq U X` is *approachable* if for every
standard `ε > 0` there is a standard `a : X` with `dist (f i) a ≤ ε` eventually along `U`. -/
def IsApproachable (f : FiniteSeq U X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : X, ∀ᶠ i in (U : Filter I), dist (f.1 i) a ≤ ε

lemma isApproachable_def (f : FiniteSeq U X) :
    IsApproachable U f =
      (∀ ε : ℝ, 0 < ε → ∃ a : X, ∀ᶠ i in (U : Filter I), dist (f.1 i) a ≤ ε) := by rfl

/-- **Example 4.3 (`exx3`)**: A finite point `f` is approachable iff its equivalence class lies in
the closure of the standard image `Set.range (metricHullEmbed U X)` in `MetricNonstandardHull U X`.
-/
theorem isApproachable_iff_mem_closure_range (f : FiniteSeq U X) :
    IsApproachable U f ↔ metricHullMk U f ∈ closure (Set.range (metricHullEmbed U X)) := by
  rw [Metric.mem_closure_iff]
  constructor
  · intro hf ε hε
    obtain ⟨a, ha⟩ := hf (ε / 2) (half_pos hε)
    refine ⟨metricHullEmbed U X a, ⟨a, rfl⟩, ?_⟩
    rw [metricHullEmbed_apply, dist_metricNonstandardHull_mk]
    exact (metricHullPreDist_le_of_eventually U ha).trans_lt (half_lt_self hε)
  · intro hcl ε hε
    obtain ⟨_, ⟨a, rfl⟩, hdist⟩ := hcl ε hε
    rw [metricHullEmbed_apply, dist_metricNonstandardHull_mk] at hdist
    exact ⟨a, (metricHullPreDist_lt_eventually U hdist).mono fun _ hi ↦ hi.le⟩

/-- In `ℚ`, every finite point is approachable. -/
theorem isApproachable_rat (f : FiniteSeq U ℚ) : IsApproachable U f := by
  intro ε hε
  let r : ℝ := ratHullToRealFun U f
  have hlt : r - ε / 2 < r + ε / 2 := by linarith
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hlt
  have ha_abs : |(a : ℝ) - r| < ε / 2 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have hmon : ((fun i ↦ (f.1 i : ℝ)) : Filter.Germ (U : Filter I) ℝ) ∈ U.monadSet r :=
    U.st_mem_monadSet (ratSeq_mem_nearstandard U f)
  have hf_ev : ∀ᶠ i in (U : Filter I), |(f.1 i : ℝ) - r| < ε / 2 :=
    (Metric.tendsto_nhds.mp ((U.coe_mem_monadSet_iff_tendsto_nhds _).mp hmon)) (ε / 2)
      (half_pos hε)
  refine ⟨a, hf_ev.mono fun i hi ↦ ?_⟩
  rw [Rat.dist_eq]
  have htri : |(f.1 i : ℝ) - (a : ℝ)| ≤ |(f.1 i : ℝ) - r| + |r - (a : ℝ)| := abs_sub_le _ _ _
  rw [abs_sub_comm r (a : ℝ)] at htri
  linarith

/-- Consequently, `ℚ` is dense in `MetricNonstandardHull U ℚ`. -/
theorem denseRange_metricHullEmbed_rat : DenseRange (metricHullEmbed U ℚ) := by
  intro x
  induction x using Quotient.inductionOn with
  | h f => exact (isApproachable_iff_mem_closure_range U f).mp (isApproachable_rat U f)

/-- In `DiscreteMetric α`, the image of `metricHullEmbed` is closed in `MetricNonstandardHull`. -/
theorem isClosed_range_metricHullEmbed_discrete (α : Type v) :
    IsClosed (Set.range (metricHullEmbed U (BMetric.DiscreteMetric α))) := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  induction x using Quotient.inductionOn with
  | h f =>
    obtain ⟨a, ha⟩ := (isApproachable_iff_mem_closure_range U f).mpr hx (1 / 2) (by norm_num)
    refine ⟨a, Quotient.sound ((metricHullRel_iff_preDist_eq_zero U).mpr ?_)⟩
    refine le_antisymm (metricHullPreDist_le_of_eventually U (ha.mono fun i hi ↦ ?_))
      (metricHullPreDist_nonneg U _ _)
    simp only [FiniteSeq.const_coe, BMetric.dist_discreteMetric] at hi ⊢
    by_cases h : BMetric.DiscreteMetric.toDiscrete.symm (f.1 i) =
        BMetric.DiscreteMetric.toDiscrete.symm a
    · rw [h, BMetric.discreteDist_self]
    · rw [BMetric.discreteDist_of_ne h] at hi
      norm_num at hi

/-- Non-approachability witness for Example 4.3: for countably incomplete `U`, nonstandard points
of `DiscreteMetric ℕ` are not approachable. -/
theorem exists_not_isApproachable_nat_discrete (hU : (U : Filter I).IsCountablyIncomplete) :
    ∃ f : FiniteSeq U (BMetric.DiscreteMetric ℕ), ¬ IsApproachable U f := by
  classical
  obtain ⟨S, hSanti, hSmem, hSinter⟩ :=
    Ultrafilter.isCountablyIncomplete_iff_exists_antitone_seq.mp hU
  have hnot : ∀ i : I, ∃ n : ℕ, i ∉ S n := fun i ↦ by
    by_contra! hall
    have hi : i ∈ ⋂ n, S n := Set.mem_iInter.mpr hall
    rw [hSinter] at hi
    exact hi
  let ν : I → ℕ := fun i ↦ Nat.find (hnot i)
  let f : FiniteSeq U (BMetric.DiscreteMetric ℕ) :=
    ⟨fun i ↦ BMetric.DiscreteMetric.toDiscrete (ν i), isFinitePoint_discrete U _⟩
  refine ⟨f, fun happr ↦ ?_⟩
  obtain ⟨a, ha⟩ := happr (1 / 2) (by norm_num)
  have hlt : ∀ᶠ i in (U : Filter I), BMetric.DiscreteMetric.toDiscrete.symm a < ν i :=
    Filter.mem_of_superset (hSmem (BMetric.DiscreteMetric.toDiscrete.symm a)) fun i hi ↦ by
      dsimp only [Set.mem_ofPred_eq]
      by_contra! hle
      exact Nat.find_spec (hnot i) (hSanti (show Nat.find (hnot i) ≤ _ from hle) hi)
  obtain ⟨i, hi_dist, hi_lt⟩ := (ha.and hlt).exists
  have hne : BMetric.DiscreteMetric.toDiscrete.symm (f.1 i) ≠
      BMetric.DiscreteMetric.toDiscrete.symm a := by
    change ν i ≠ BMetric.DiscreteMetric.toDiscrete.symm a
    exact Nat.ne_of_gt hi_lt
  rw [BMetric.dist_discreteMetric, BMetric.discreteDist_of_ne hne] at hi_dist
  norm_num at hi_dist

/-! ### Proposition 4.5 (Remark 4.4): Coding via Equivalence Classes (`\widetilde{\Psi}`) -/

/-- Finite germs in `Filter.Germ (U : Filter I) X`. -/
def IsFiniteGerm (x : Filter.Germ (U : Filter I) X) : Prop :=
  ∃ p : X, ∃ n : ℕ,
    Filter.Germ.map₂ (dist : X → X → ℝ) x (p : Filter.Germ (U : Filter I) X) <
      ((n : ℝ) : Filter.Germ (U : Filter I) ℝ)

lemma isFiniteGerm_coe_iff {f : I → X} :
    IsFiniteGerm U (f : Filter.Germ (U : Filter I) X) ↔ IsFinitePoint U f := by
  change (∃ p : X, ∃ n : ℕ, Filter.Germ.map₂ dist (f : Filter.Germ (U : Filter I) X)
      ((fun _ ↦ p : I → X) : Filter.Germ (U : Filter I) X) <
      ((fun _ ↦ (n : ℝ) : I → ℝ) : Filter.Germ (U : Filter I) ℝ)) ↔
    ∃ p : X, ∃ n : ℕ, ∀ᶠ i in (U : Filter I), dist (f i) p < (n : ℝ)
  simp only [Germ.map₂_coe, Germ.coe_lt]

end

/-- Subtype `\widetilde{B}_w` of finite germs in `Filter.Germ (U : Filter I) X`. -/
abbrev TildeFiniteSeq (U : Ultrafilter I) (X : Type v) [MetricSpace X] : Type (max u v) :=
  { x : Filter.Germ (U : Filter I) X // IsFiniteGerm U x }

section
variable {X : Type v} [MetricSpace X]

/-- Pre-distance `\widetilde{D}_w` on `TildeFiniteSeq U X`. -/
noncomputable def tildeMetricHullPreDist (x y : TildeFiniteSeq U X) : ℝ :=
  U.st (Filter.Germ.map₂ (dist : X → X → ℝ) x.1 y.1)

/-- Equivalence relation `\widetilde{E}_w` on `TildeFiniteSeq U X`. -/
def tildeMetricHullRel (x y : TildeFiniteSeq U X) : Prop :=
  ∀ n : ℕ, 0 < n → Filter.Germ.map₂ (dist : X → X → ℝ) x.1 y.1 <
    ((1 / (n : ℝ) : ℝ) : Filter.Germ (U : Filter I) ℝ)

private def finiteSeqToTilde (f : FiniteSeq U X) : TildeFiniteSeq U X :=
  ⟨(f.1 : Filter.Germ (U : Filter I) X), (isFiniteGerm_coe_iff U).mpr f.2⟩

private lemma tilde_exists_rep (x : TildeFiniteSeq U X) :
    ∃ f : FiniteSeq U X, x = finiteSeqToTilde U f := by
  induction hx : x.1 using Germ.inductionOn with
  | h f => exact ⟨⟨f, (isFiniteGerm_coe_iff U).mp (hx ▸ x.2)⟩, Subtype.ext hx⟩

private lemma tildeMetricHullPreDist_mk (f g : FiniteSeq U X) :
    tildeMetricHullPreDist U (finiteSeqToTilde U f) (finiteSeqToTilde U g) =
      metricHullPreDist U f g := by rfl

private lemma tildeMetricHullRel_mk_iff (f g : FiniteSeq U X) :
    tildeMetricHullRel U (finiteSeqToTilde U f) (finiteSeqToTilde U g) ↔
      metricHullRel U f g := by
  change (∀ n : ℕ, 0 < n → Filter.Germ.map₂ dist (f.1 : Filter.Germ (U : Filter I) X)
      (g.1 : Filter.Germ (U : Filter I) X) <
      ((fun _ ↦ 1 / (n : ℝ) : I → ℝ) : Filter.Germ (U : Filter I) ℝ)) ↔
    ∀ n : ℕ, 0 < n → ∀ᶠ i in (U : Filter I), dist (f.1 i) (g.1 i) < 1 / (n : ℝ)
  simp only [Germ.map₂_coe, Germ.coe_lt]

lemma tildeMetricHullRel_iff_preDist_eq_zero {x y : TildeFiniteSeq U X} :
    tildeMetricHullRel U x y ↔ tildeMetricHullPreDist U x y = 0 := by
  obtain ⟨f, rfl⟩ := tilde_exists_rep U x
  obtain ⟨g, rfl⟩ := tilde_exists_rep U y
  rw [tildeMetricHullRel_mk_iff, tildeMetricHullPreDist_mk, metricHullRel_iff_preDist_eq_zero]

lemma equivalence_tildeMetricHullRel : Equivalence (tildeMetricHullRel U (X := X)) where
  refl x := by
    obtain ⟨f, rfl⟩ := tilde_exists_rep U x
    exact (tildeMetricHullRel_mk_iff U f f).mpr ((equivalence_metricHullRel U).refl f)
  symm {x y} h := by
    obtain ⟨f, rfl⟩ := tilde_exists_rep U x
    obtain ⟨g, rfl⟩ := tilde_exists_rep U y
    exact (tildeMetricHullRel_mk_iff U g f).mpr
      ((equivalence_metricHullRel U).symm ((tildeMetricHullRel_mk_iff U f g).mp h))
  trans {x y z} hxy hyz := by
    obtain ⟨f, rfl⟩ := tilde_exists_rep U x
    obtain ⟨g, rfl⟩ := tilde_exists_rep U y
    obtain ⟨h, rfl⟩ := tilde_exists_rep U z
    exact (tildeMetricHullRel_mk_iff U f h).mpr ((equivalence_metricHullRel U).trans
      ((tildeMetricHullRel_mk_iff U f g).mp hxy) ((tildeMetricHullRel_mk_iff U g h).mp hyz))

end

/-- Setoid `(\widetilde{B}_w, \widetilde{E}_w)` for the germ-coded nonstandard hull. -/
def tildeMetricHullSetoid (U : Ultrafilter I) (X : Type v) [MetricSpace X] :
    Setoid (TildeFiniteSeq U X) :=
  ⟨tildeMetricHullRel U, equivalence_tildeMetricHullRel U⟩

/-- Germ-coded nonstandard hull `\widetilde{B}_w / \widetilde{E}_w`. -/
@[expose] def TildeMetricNonstandardHull (U : Ultrafilter I) (X : Type v) [MetricSpace X] :
    Type (max u v) :=
  Quotient (tildeMetricHullSetoid U X)

section
variable {X : Type v} [MetricSpace X]

lemma tildeMetricHullPreDist_respects {x₁ x₂ y₁ y₂ : TildeFiniteSeq U X}
    (hx : tildeMetricHullSetoid U X x₁ x₂) (hy : tildeMetricHullSetoid U X y₁ y₂) :
    tildeMetricHullPreDist U x₁ y₁ = tildeMetricHullPreDist U x₂ y₂ := by
  obtain ⟨f₁, rfl⟩ := tilde_exists_rep U x₁
  obtain ⟨f₂, rfl⟩ := tilde_exists_rep U x₂
  obtain ⟨g₁, rfl⟩ := tilde_exists_rep U y₁
  obtain ⟨g₂, rfl⟩ := tilde_exists_rep U y₂
  exact metricHullPreDist_respects U ((tildeMetricHullRel_mk_iff U f₁ f₂).mp hx)
    ((tildeMetricHullRel_mk_iff U g₁ g₂).mp hy)

/-- Metric space structure on `TildeMetricNonstandardHull U X`. -/
noncomputable instance instMetricSpaceTildeMetricNonstandardHull :
    MetricSpace (TildeMetricNonstandardHull U X) where
  dist := Quotient.lift₂ (tildeMetricHullPreDist U) fun _ _ _ _ hx hy ↦
    tildeMetricHullPreDist_respects U hx hy
  dist_self x := Quotient.inductionOn x fun a ↦ by
    obtain ⟨f, rfl⟩ := tilde_exists_rep U a
    exact metricHullPreDist_self U f
  dist_comm x y := Quotient.inductionOn₂ x y fun a b ↦ by
    obtain ⟨f, rfl⟩ := tilde_exists_rep U a
    obtain ⟨g, rfl⟩ := tilde_exists_rep U b
    exact metricHullPreDist_comm U f g
  dist_triangle x y z := Quotient.inductionOn₃ x y z fun a b c ↦ by
    obtain ⟨f, rfl⟩ := tilde_exists_rep U a
    obtain ⟨g, rfl⟩ := tilde_exists_rep U b
    obtain ⟨h, rfl⟩ := tilde_exists_rep U c
    exact metricHullPreDist_triangle U f g h
  eq_of_dist_eq_zero {x y} h := Quotient.inductionOn₂ x y (fun a b hab ↦
    Quotient.sound (by
      unfold tildeMetricHullSetoid
      exact (tildeMetricHullRel_iff_preDist_eq_zero U).mpr hab)) h

/-- **Proposition 4.5 (Remark 4.4)**: `TildeMetricNonstandardHull U X` and
`MetricNonstandardHull U X` are canonically isometrically isomorphic. -/
noncomputable def tildeMetricHullEquiv :
    TildeMetricNonstandardHull U X ≃ᵢ MetricNonstandardHull U X := by
  let g : MetricNonstandardHull U X → TildeMetricNonstandardHull U X :=
    Quotient.lift (fun f ↦ Quotient.mk (tildeMetricHullSetoid U X) (finiteSeqToTilde U f))
      fun f₁ f₂ hf ↦ Quotient.sound ((tildeMetricHullRel_mk_iff U f₁ f₂).mpr hf)
  let pick : TildeFiniteSeq U X → FiniteSeq U X :=
    fun x ↦ Classical.choose (tilde_exists_rep U x)
  have hpick : ∀ x, x = finiteSeqToTilde U (pick x) :=
    fun x ↦ Classical.choose_spec (tilde_exists_rep U x)
  let f : TildeMetricNonstandardHull U X → MetricNonstandardHull U X :=
    Quotient.lift (fun x ↦ metricHullMk U (pick x)) fun x y hxy ↦ Quotient.sound (by
      change metricHullRel U (pick x) (pick y)
      rw [← tildeMetricHullRel_mk_iff U, ← hpick x, ← hpick y]
      exact hxy)
  have hfg : ∀ y, f (g y) = y := fun y ↦ Quotient.inductionOn y fun q ↦ Quotient.sound (by
    change metricHullRel U (pick (finiteSeqToTilde U q)) q
    rw [← tildeMetricHullRel_mk_iff U, ← hpick (finiteSeqToTilde U q)]
    exact (equivalence_tildeMetricHullRel U).refl _)
  have hiso : Isometry f := Isometry.of_dist_eq fun x y ↦ Quotient.inductionOn₂ x y fun a b ↦ by
    change metricHullPreDist U (pick a) (pick b) = tildeMetricHullPreDist U a b
    rw [← tildeMetricHullPreDist_mk, ← hpick a, ← hpick b]
  exact IsometryEquiv.mk' f g hfg hiso

end

/-! ### Remark 4.6 (`remark6`): Embeddings Across Ultrafilters and Fubini Products -/

section Remark6

variable {J : Type w} {U₁ : Ultrafilter I} {U₂ : Ultrafilter J}

section
variable {X : Type v} [MetricSpace X]

private lemma eventually_of_eq_map {h : J → I} (hmap : U₁ = U₂.map h) {p : I → Prop} :
    (∀ᶠ i in (U₁ : Filter I), p i) ↔ ∀ᶠ j in (U₂ : Filter J), p (h j) := by
  subst hmap
  rfl

private def FiniteSeq.comap (h : J → I) (hmap : U₁ = U₂.map h) (f : FiniteSeq U₁ X) :
    FiniteSeq U₂ X :=
  ⟨f.1 ∘ h, let ⟨p, n, hf⟩ := f.2; ⟨p, n, (eventually_of_eq_map hmap).mp hf⟩⟩

private lemma metricHullPreDist_comap (h : J → I) (hmap : U₁ = U₂.map h)
    (f g : FiniteSeq U₁ X) :
    metricHullPreDist U₂ (FiniteSeq.comap h hmap f) (FiniteSeq.comap h hmap g) =
      metricHullPreDist U₁ f g := by
  rw [metricHullPreDist_def, metricHullPreDist_def]
  have h1 := U₁.st_mem_monadSet (dist_germ_mem_nearstandard U₁ f g)
  refine U₂.st_of_mem_monadSet ((U₂.coe_mem_monadSet_iff _).mpr fun u hu hmem ↦ ?_)
  exact (eventually_of_eq_map hmap).mp ((U₁.coe_mem_monadSet_iff _).mp h1 u hu hmem)

/-- **Remark 4.6 (`remark6`)**: If `h : J → I` pushes `U₂` forward to `U₁`, composition with `h`
factors to an isometric embedding `MetricNonstandardHull U₁ X → MetricNonstandardHull U₂ X`. -/
noncomputable def metricHullComap (h : J → I) (hmap : U₁ = U₂.map h) :
    MetricNonstandardHull U₁ X → MetricNonstandardHull U₂ X :=
  Quotient.lift (fun f ↦ metricHullMk U₂ (FiniteSeq.comap h hmap f)) fun f g hfg ↦
    Quotient.sound (by
      change metricHullRel U₂ _ _
      rw [metricHullRel_iff_preDist_eq_zero, metricHullPreDist_comap]
      exact (metricHullRel_iff_preDist_eq_zero U₁).mp hfg)

/-- The map `metricHullComap` is an isometry. -/
theorem isometry_metricHullComap (h : J → I) (hmap : U₁ = U₂.map h) :
    Isometry (metricHullComap (X := X) h hmap) :=
  Isometry.of_dist_eq fun x y ↦ Quotient.inductionOn₂ x y fun f g ↦
    metricHullPreDist_comap h hmap f g

end

/-- Isometric embedding of `MetricNonstandardHull U₁ X` into the hull along `U₁.fubiniProd U₂`. -/
noncomputable def metricHullFubiniLeft (U₁ : Ultrafilter I) (U₂ : Ultrafilter J) (X : Type v)
    [MetricSpace X] :
    MetricNonstandardHull U₁ X → MetricNonstandardHull (U₁.fubiniProd U₂) X :=
  metricHullComap Prod.fst (U₁.map_fst_fubiniProd U₂).symm

/-- Isometric embedding of `MetricNonstandardHull U₂ X` into the hull along `U₁.fubiniProd U₂`. -/
noncomputable def metricHullFubiniRight (U₁ : Ultrafilter I) (U₂ : Ultrafilter J) (X : Type v)
    [MetricSpace X] :
    MetricNonstandardHull U₂ X → MetricNonstandardHull (U₁.fubiniProd U₂) X :=
  metricHullComap Prod.snd (U₁.map_snd_fubiniProd U₂).symm

theorem isometry_metricHullFubiniLeft (U₁ : Ultrafilter I) (U₂ : Ultrafilter J) {X : Type v}
    [MetricSpace X] :
    Isometry (metricHullFubiniLeft U₁ U₂ X) :=
  isometry_metricHullComap Prod.fst (U₁.map_fst_fubiniProd U₂).symm

theorem isometry_metricHullFubiniRight (U₁ : Ultrafilter I) (U₂ : Ultrafilter J) {X : Type v}
    [MetricSpace X] :
    Isometry (metricHullFubiniRight U₁ U₂ X) :=
  isometry_metricHullComap Prod.snd (U₁.map_snd_fubiniProd U₂).symm

end Remark6

end MetricNonstandardHull

/-! ### Subsection 4.2: Completeness of the Nonstandard Hull (Theorem 4.7) -/

section Completeness

variable {I : Type u} {U : Ultrafilter I} {X : Type v} [MetricSpace X]

/-- **Theorem 4.7 (`nshull`)**: For any countably incomplete ultrafilter `U` and metric space `X`,
`MetricNonstandardHull U X` is complete. -/
theorem completeSpace_metricNonstandardHull (hU : (U : Filter I).IsCountablyIncomplete) :
    CompleteSpace (MetricNonstandardHull U X) := by
  classical
  refine Metric.complete_of_cauchySeq_tendsto fun F hF ↦ ?_
  let f : ℕ → FiniteSeq U X := fun n ↦ Quotient.out (F n)
  have hf_mk : ∀ n, metricHullMk U (f n) = F n := fun n ↦ Quotient.out_eq (F n)
  have hmod : ∀ k : ℕ, ∃ N : ℕ, k ≤ N ∧
      ∀ m n : ℕ, N ≤ n → n ≤ m → dist (F n) (F m) < 1 / (k + 1 : ℝ) := by
    intro k
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hF (1 / (k + 1 : ℝ)) (by positivity)
    exact ⟨max k N₀, le_max_left k N₀, fun m n hn hnm ↦
      hN₀ n ((le_max_right k N₀).trans hn) m ((le_max_right k N₀).trans (hn.trans hnm))⟩
  choose N hN_ge hN_cauchy using hmod
  let R : ℕ → I → Set ℕ := fun k i ↦
    { m : ℕ | N k ≤ m ∧ ∀ n : ℕ, N k ≤ n → n ≤ m →
      dist ((f n).1 i) ((f m).1 i) < 1 / (k + 1 : ℝ) }
  have hR : ∀ k : ℕ, ∀ᶠ i in (U : Filter I), ∃ m : ℕ, ∀ l ≤ k, m ∈ R l i := by
    intro k
    let m : ℕ := (Finset.range (k + 1)).sup N
    have hm_ge : ∀ l ≤ k, N l ≤ m := fun l hl ↦
      Finset.le_sup (f := N) (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
    let pairs : Finset (ℕ × ℕ) := (Finset.range (k + 1)) ×ˢ (Finset.range (m + 1))
    have hev : ∀ᶠ i in (U : Filter I), ∀ p ∈ pairs,
        N p.1 ≤ p.2 → p.2 ≤ m → dist ((f p.2).1 i) ((f m).1 i) < 1 / (p.1 + 1 : ℝ) :=
      (Filter.eventually_all_finset pairs).mpr fun p _ ↦ by
        by_cases hcond : N p.1 ≤ p.2 ∧ p.2 ≤ m
        · have hdist : metricHullPreDist U (f p.2) (f m) < 1 / (p.1 + 1 : ℝ) := by
            rw [← dist_metricNonstandardHull_mk, hf_mk, hf_mk]
            exact hN_cauchy p.1 m p.2 hcond.1 hcond.2
          exact (metricHullPreDist_lt_eventually U hdist).mono fun _ hi _ _ ↦ hi
        · exact Eventually.of_forall fun _ h1 h2 ↦ (hcond ⟨h1, h2⟩).elim
    refine hev.mono fun i hi ↦ ⟨m, fun l hl ↦ ⟨hm_ge l hl, fun n hn1 hn2 ↦ ?_⟩⟩
    exact hi (l, n) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hl),
      Finset.mem_range.mpr (Nat.lt_succ_of_le hn2)⟩) hn1 hn2
  obtain ⟨m, hm⟩ := Ultrafilter.IsCountablyIncomplete.exists_forall_eventually_mem hU R hR
  let g : I → X := fun i ↦ (f (m i)).1 i
  have hg_fin : IsFinitePoint U g := by
    obtain ⟨p, C, hC⟩ := (f (N 0)).2
    refine ⟨p, C + 1, ((hm 0).and hC).mono fun i ⟨hi0, hiC⟩ ↦ ?_⟩
    have h1 : dist ((f (N 0)).1 i) (g i) < 1 := by
      have := hi0.2 (N 0) le_rfl hi0.1
      simpa using this
    have htri := dist_triangle (g i) ((f (N 0)).1 i) p
    rw [dist_comm (g i) ((f (N 0)).1 i)] at htri
    push_cast
    linarith
  let G : MetricNonstandardHull U X := metricHullMk U ⟨g, hg_fin⟩
  refine ⟨G, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  refine ⟨N k, fun n hn ↦ ?_⟩
  have hle_dist : dist (F n) G ≤ 1 / (k + 1 : ℝ) := by
    rw [← hf_mk n]
    refine metricHullPreDist_le_of_eventually U (((hm k).and (hm n)).mono fun i ⟨hik, hin⟩ ↦ ?_)
    exact (hik.2 n hn ((hN_ge n).trans hin.1)).le
  exact hle_dist.trans_lt hk

end Completeness

/-! ### Subsection 4.4: Internal Normed Vector Spaces -/

section InternalNormedHull

variable {I : Type u} (U : Ultrafilter I) (E : I → Type v)
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- Submodule `B_w` of sequences in `∀ i, E i` with limited norm modulo `U`. -/
def limitedSubmodule : Submodule ℝ (∀ i, E i) where
  carrier := { f : ∀ i, E i | ∃ n : ℕ, ∀ᶠ i in (U : Filter I), ‖f i‖ < (n : ℝ) }
  zero_mem' := ⟨1, Eventually.of_forall fun _ ↦ by simp⟩
  add_mem' := by
    rintro f g ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, (hn.and hm).mono fun i ⟨hfi, hgi⟩ ↦ ?_⟩
    push_cast
    exact (norm_add_le (f i) (g i)).trans_lt (add_lt_add hfi hgi)
  smul_mem' := by
    rintro c f ⟨n, hn⟩
    obtain ⟨K, hK⟩ := exists_nat_ge |c|
    refine ⟨K * n + 1, hn.mono fun i hfi ↦ ?_⟩
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    have h2 : |c| * ‖f i‖ ≤ (K : ℝ) * (n : ℝ) :=
      mul_le_mul hK hfi.le (norm_nonneg _) (Nat.cast_nonneg _)
    push_cast
    linarith

lemma mem_limitedSubmodule_iff {f : ∀ i, E i} :
    f ∈ limitedSubmodule U E ↔ ∃ n : ℕ, ∀ᶠ i in (U : Filter I), ‖f i‖ < (n : ℝ) := by rfl

/-- Submodule `E_w` of sequences in `limitedSubmodule U E` with infinitesimal norm modulo `U`. -/
def infinitesimalSubmodule : Submodule ℝ (limitedSubmodule U E) where
  carrier := { f | ∀ n : ℕ, 0 < n → ∀ᶠ i in (U : Filter I), ‖f.1 i‖ < 1 / (n : ℝ) }
  zero_mem' := fun n hn ↦ Eventually.of_forall fun _ ↦ by
    simpa using one_div_pos.mpr ((Nat.cast_pos (α := ℝ)).mpr hn)
  add_mem' := by
    intro f g hf hg n hn
    have h2n : 0 < 2 * n := Nat.mul_pos (by decide) hn
    refine ((hf (2 * n) h2n).and (hg (2 * n) h2n)).mono fun i ⟨hfi, hgi⟩ ↦ ?_
    have hhalf : (1 / ((2 * n : ℕ) : ℝ)) + (1 / ((2 * n : ℕ) : ℝ)) = 1 / (n : ℝ) := by
      push_cast; ring
    exact (norm_add_le (f.1 i) (g.1 i)).trans_lt (hhalf ▸ add_lt_add hfi hgi)
  smul_mem' := by
    intro c f hf n hn
    obtain ⟨K, hK⟩ := exists_nat_ge |c|
    have hm_pos : 0 < (K + 1) * n := Nat.mul_pos (Nat.succ_pos K) hn
    refine (hf ((K + 1) * n) hm_pos).mono fun i hfi ↦ ?_
    have h1 : ‖(c • f).1 i‖ = |c| * ‖f.1 i‖ := by
      rw [SetLike.val_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    have h2 : |c| * ‖f.1 i‖ ≤ (K : ℝ) * (1 / (((K + 1) * n : ℕ) : ℝ)) := by
      rcases eq_or_ne c 0 with rfl | hc
      · simp only [abs_zero, zero_mul]; positivity
      · exact mul_le_mul hK hfi.le (norm_nonneg _) (Nat.cast_nonneg _)
    have h3 : (K : ℝ) * (1 / (((K + 1) * n : ℕ) : ℝ)) < 1 / (n : ℝ) := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hK_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      push_cast
      rw [mul_one_div, div_lt_div_iff₀ (mul_pos hK_pos hn_pos) hn_pos]
      nlinarith
    exact (h1.trans_le h2).trans_lt h3

lemma mem_infinitesimalSubmodule_iff {f : limitedSubmodule U E} :
    f ∈ infinitesimalSubmodule U E ↔
      ∀ n : ℕ, 0 < n → ∀ᶠ i in (U : Filter I), ‖f.1 i‖ < 1 / (n : ℝ) := by rfl

private lemma norm_germ_mem_nearstandard (f : limitedSubmodule U E) :
    ((fun i ↦ ‖f.1 i‖) : Filter.Germ (U : Filter I) ℝ) ∈ U.nearstandard ℝ := by
  obtain ⟨n, hn⟩ := (mem_limitedSubmodule_iff U E).mp f.2
  refine PaperLib.Ultrafilter.mem_nearstandard_real_of_abs_le U (C := n) ?_
  rw [Germ.abs_def, Germ.map_coe]
  refine Germ.coe_le.mpr (hn.mono fun i hi ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [abs_of_nonneg (norm_nonneg _)]
  exact hi.le

/-- Standard-part pre-norm on `limitedSubmodule U E`. -/
noncomputable def internalNormedPreNorm (f : limitedSubmodule U E) : ℝ :=
  U.st ((fun i ↦ ‖f.1 i‖) : Filter.Germ (U : Filter I) ℝ)

lemma internalNormedPreNorm_nonneg (f : limitedSubmodule U E) :
    0 ≤ internalNormedPreNorm U E f :=
  PaperLib.Ultrafilter.st_nonneg U (Germ.coe_le.mpr (Eventually.of_forall fun _ ↦ norm_nonneg _))
    (norm_germ_mem_nearstandard U E f)

private lemma internalNormedPreNorm_le_of_eventually {f : limitedSubmodule U E} {c : ℝ}
    (h : ∀ᶠ i in (U : Filter I), ‖f.1 i‖ ≤ c) : internalNormedPreNorm U E f ≤ c :=
  PaperLib.Ultrafilter.st_le_of_le_const U (Germ.coe_le.mpr h) (norm_germ_mem_nearstandard U E f)

private lemma internalNormedPreNorm_lt_eventually {f : limitedSubmodule U E} {ε : ℝ}
    (h : internalNormedPreNorm U E f < ε) : ∀ᶠ i in (U : Filter I), ‖f.1 i‖ < ε := by
  have hmon := U.st_mem_monadSet (norm_germ_mem_nearstandard U E f)
  exact (U.coe_mem_starSet _).mp (isOpen_Iio.monadSet_subset_starSet U (u := Set.Iio ε) h hmon)

lemma mem_infinitesimalSubmodule_iff_preNorm_eq_zero {f : limitedSubmodule U E} :
    f ∈ infinitesimalSubmodule U E ↔ internalNormedPreNorm U E f = 0 := by
  refine ⟨fun hf ↦ le_antisymm ?_ (internalNormedPreNorm_nonneg U E f), fun h0 n hn ↦ ?_⟩
  · by_contra! hpos
    obtain ⟨n, hn_lt⟩ := exists_nat_one_div_lt hpos
    have hle := internalNormedPreNorm_le_of_eventually U E
      ((hf (n + 1) (Nat.succ_pos n)).mono fun _ hi ↦ hi.le)
    push_cast at hn_lt hle
    linarith
  · exact internalNormedPreNorm_lt_eventually U E
      (h0 ▸ one_div_pos.mpr ((Nat.cast_pos (α := ℝ)).mpr hn))

lemma internalNormedPreNorm_add_le (f g : limitedSubmodule U E) :
    internalNormedPreNorm U E (f + g) ≤
      internalNormedPreNorm U E f + internalNormedPreNorm U E g := by
  have hnf := norm_germ_mem_nearstandard U E f
  have hng := norm_germ_mem_nearstandard U E g
  have hle : ((fun i ↦ ‖(f + g).1 i‖) : Filter.Germ (U : Filter I) ℝ) ≤
      ((fun i ↦ ‖f.1 i‖) : Filter.Germ (U : Filter I) ℝ) +
        ((fun i ↦ ‖g.1 i‖) : Filter.Germ (U : Filter I) ℝ) :=
    Germ.coe_le.mpr (Eventually.of_forall fun i ↦ norm_add_le (f.1 i) (g.1 i))
  have hmono := PaperLib.Ultrafilter.st_mono U hle (norm_germ_mem_nearstandard U E (f + g))
    (AddSubgroup.add_mem (U.nearstandardSubgroup ℝ) hnf hng)
  rwa [U.st_add hnf hng] at hmono

lemma internalNormedPreNorm_smul (c : ℝ) (f : limitedSubmodule U E) :
    internalNormedPreNorm U E (c • f) = ‖c‖ * internalNormedPreNorm U E f := by
  rw [internalNormedPreNorm, internalNormedPreNorm]
  have hnf := norm_germ_mem_nearstandard U E f
  have hc := U.const_mem_nearstandard ‖c‖
  have heq : ((fun i ↦ ‖(c • f).1 i‖) : Filter.Germ (U : Filter I) ℝ) =
      (‖c‖ : Filter.Germ (U : Filter I) ℝ) *
        ((fun i ↦ ‖f.1 i‖) : Filter.Germ (U : Filter I) ℝ) :=
    Germ.coe_eq.mpr (Eventually.of_forall fun i ↦ by
      simp only [SetLike.val_smul, Pi.smul_apply, norm_smul])
  rw [heq, PaperLib.Ultrafilter.st_mul_real U hc hnf, U.st_const]

lemma internalNormedPreNorm_eq_of_sub_mem {f g : limitedSubmodule U E}
    (h : g - f ∈ infinitesimalSubmodule U E) :
    internalNormedPreNorm U E f = internalNormedPreNorm U E g := by
  have h0 : internalNormedPreNorm U E (g - f) = 0 :=
    (mem_infinitesimalSubmodule_iff_preNorm_eq_zero U E).mp h
  have hneg : internalNormedPreNorm U E (f - g) = 0 := by
    have : f - g = (-1 : ℝ) • (g - f) := by simp [neg_sub]
    rw [this, internalNormedPreNorm_smul, h0, mul_zero]
  have h1 : internalNormedPreNorm U E f ≤ internalNormedPreNorm U E g := by
    have := internalNormedPreNorm_add_le U E g (f - g)
    simpa [hneg] using this
  have h2 : internalNormedPreNorm U E g ≤ internalNormedPreNorm U E f := by
    have := internalNormedPreNorm_add_le U E f (g - f)
    simpa [h0] using this
  exact le_antisymm h1 h2

/-- Quotient normed vector space `\widehat{E}_w = B_w / E_w` of an internal family of normed
spaces `E` along `U`. -/
@[expose] def InternalNormedHull (U : Ultrafilter I) (E : I → Type v)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] : Type (max u v) :=
  limitedSubmodule U E ⧸ infinitesimalSubmodule U E

lemma internalNormedPreNorm_respects {f g : limitedSubmodule U E}
    (h : (Submodule.quotientRel (infinitesimalSubmodule U E)).r f g) :
    internalNormedPreNorm U E f = internalNormedPreNorm U E g := by
  rw [Submodule.quotientRel_def] at h
  exact internalNormedPreNorm_eq_of_sub_mem U E
    (neg_sub f g ▸ (infinitesimalSubmodule U E).neg_mem h)

/-- Normed additive commutative group structure on `InternalNormedHull U E`. -/
noncomputable instance instNormedAddCommGroupInternalNormedHull :
    NormedAddCommGroup (InternalNormedHull U E) :=
  let : AddCommGroup (InternalNormedHull U E) :=
    Submodule.Quotient.addCommGroup (infinitesimalSubmodule U E)
  let : Module ℝ (InternalNormedHull U E) :=
    Submodule.Quotient.module (infinitesimalSubmodule U E)
  let : Norm (InternalNormedHull U E) :=
    ⟨Quotient.lift (internalNormedPreNorm U E) fun _ _ h ↦
      internalNormedPreNorm_respects U E h⟩
  NormedAddCommGroup.ofCore
    { norm_nonneg := fun x ↦ Quotient.inductionOn x fun f ↦ internalNormedPreNorm_nonneg U E f
      norm_smul := fun c x ↦ Quotient.inductionOn x fun f ↦ internalNormedPreNorm_smul U E c f
      norm_triangle := fun x y ↦ Quotient.inductionOn₂ x y fun f g ↦
        internalNormedPreNorm_add_le U E f g
      norm_eq_zero_iff := fun x ↦ Quotient.inductionOn x fun f ↦ by
        change internalNormedPreNorm U E f = 0 ↔
          (Submodule.Quotient.mk f : limitedSubmodule U E ⧸ infinitesimalSubmodule U E) = 0
        rw [← mem_infinitesimalSubmodule_iff_preNorm_eq_zero, Submodule.Quotient.mk_eq_zero] }

/-- Real normed space structure on `InternalNormedHull U E`. -/
noncomputable instance instNormedSpaceInternalNormedHull :
    NormedSpace ℝ (InternalNormedHull U E) :=
  { __ := Submodule.Quotient.module (infinitesimalSubmodule U E)
    norm_smul_le := fun c x ↦ Quotient.inductionOn x fun f ↦
      (internalNormedPreNorm_smul U E c f).le }

/-- Canonical quotient linear map `limitedSubmodule U E →ₗ[ℝ] InternalNormedHull U E`. -/
def internalNormedHullMk : limitedSubmodule U E →ₗ[ℝ] InternalNormedHull U E where
  toFun := Submodule.Quotient.mk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma norm_internalNormedHullMk (f : limitedSubmodule U E) :
    ‖internalNormedHullMk U E f‖ = internalNormedPreNorm U E f := by rfl

lemma dist_internalNormedHullMk (f g : limitedSubmodule U E) :
    dist (internalNormedHullMk U E f) (internalNormedHullMk U E g) =
      internalNormedPreNorm U E (f - g) := by
  rw [dist_eq_norm, ← map_sub, norm_internalNormedHullMk]

/-- Completeness of `InternalNormedHull U E` for any countably incomplete ultrafilter `U`. -/
theorem completeSpace_internalNormedHull (hU : (U : Filter I).IsCountablyIncomplete) :
    CompleteSpace (InternalNormedHull U E) := by
  classical
  refine Metric.complete_of_cauchySeq_tendsto fun F hF ↦ ?_
  let f : ℕ → limitedSubmodule U E := fun n ↦ Quotient.out (F n)
  have hf_mk : ∀ n, internalNormedHullMk U E (f n) = F n := fun n ↦ Quotient.out_eq (F n)
  have hmod : ∀ k : ℕ, ∃ N : ℕ, k ≤ N ∧
      ∀ m n : ℕ, N ≤ n → n ≤ m → dist (F n) (F m) < 1 / (k + 1 : ℝ) := by
    intro k
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hF (1 / (k + 1 : ℝ)) (by positivity)
    exact ⟨max k N₀, le_max_left k N₀, fun m n hn hnm ↦
      hN₀ n ((le_max_right k N₀).trans hn) m ((le_max_right k N₀).trans (hn.trans hnm))⟩
  choose N hN_ge hN_cauchy using hmod
  let R : ℕ → I → Set ℕ := fun k i ↦
    { m : ℕ | N k ≤ m ∧ ∀ n : ℕ, N k ≤ n → n ≤ m →
      ‖(f n).1 i - (f m).1 i‖ < 1 / (k + 1 : ℝ) }
  have hR : ∀ k : ℕ, ∀ᶠ i in (U : Filter I), ∃ m : ℕ, ∀ l ≤ k, m ∈ R l i := by
    intro k
    let m : ℕ := (Finset.range (k + 1)).sup N
    have hm_ge : ∀ l ≤ k, N l ≤ m := fun l hl ↦
      Finset.le_sup (f := N) (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
    let pairs : Finset (ℕ × ℕ) := (Finset.range (k + 1)) ×ˢ (Finset.range (m + 1))
    have hev : ∀ᶠ i in (U : Filter I), ∀ p ∈ pairs,
        N p.1 ≤ p.2 → p.2 ≤ m → ‖(f p.2).1 i - (f m).1 i‖ < 1 / (p.1 + 1 : ℝ) :=
      (Filter.eventually_all_finset pairs).mpr fun p _ ↦ by
        by_cases hcond : N p.1 ≤ p.2 ∧ p.2 ≤ m
        · have hdist : internalNormedPreNorm U E (f p.2 - f m) < 1 / (p.1 + 1 : ℝ) := by
            rw [← dist_internalNormedHullMk, hf_mk, hf_mk]
            exact hN_cauchy p.1 m p.2 hcond.1 hcond.2
          exact (internalNormedPreNorm_lt_eventually U E hdist).mono fun _ hi _ _ ↦ hi
        · exact Eventually.of_forall fun _ h1 h2 ↦ (hcond ⟨h1, h2⟩).elim
    refine hev.mono fun i hi ↦ ⟨m, fun l hl ↦ ⟨hm_ge l hl, fun n hn1 hn2 ↦ ?_⟩⟩
    exact hi (l, n) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hl),
      Finset.mem_range.mpr (Nat.lt_succ_of_le hn2)⟩) hn1 hn2
  obtain ⟨m, hm⟩ := Ultrafilter.IsCountablyIncomplete.exists_forall_eventually_mem hU R hR
  let gFun : ∀ i, E i := fun i ↦ (f (m i)).1 i
  have hg_lim : gFun ∈ limitedSubmodule U E := by
    obtain ⟨C, hC⟩ := (mem_limitedSubmodule_iff U E).mp (f (N 0)).2
    refine ⟨C + 1, ((hm 0).and hC).mono fun i ⟨hi0, hiC⟩ ↦ ?_⟩
    have h1 : ‖(f (N 0)).1 i - gFun i‖ < 1 := by
      have := hi0.2 (N 0) le_rfl hi0.1
      simpa using this
    have htri : ‖gFun i‖ ≤ ‖(f (N 0)).1 i‖ + ‖(f (N 0)).1 i - gFun i‖ := by
      have : gFun i = (f (N 0)).1 i - ((f (N 0)).1 i - gFun i) := by abel
      calc ‖gFun i‖ = ‖(f (N 0)).1 i - ((f (N 0)).1 i - gFun i)‖ := congrArg norm this
        _ ≤ ‖(f (N 0)).1 i‖ + ‖(f (N 0)).1 i - gFun i‖ := norm_sub_le _ _
    push_cast
    linarith
  let g : limitedSubmodule U E := ⟨gFun, hg_lim⟩
  refine ⟨internalNormedHullMk U E g, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  refine ⟨N k, fun n hn ↦ ?_⟩
  have hle_dist : dist (F n) (internalNormedHullMk U E g) ≤ 1 / (k + 1 : ℝ) := by
    rw [← hf_mk n, dist_internalNormedHullMk]
    refine internalNormedPreNorm_le_of_eventually U E (((hm k).and (hm n)).mono
      fun i ⟨hik, hin⟩ ↦ ?_)
    exact (hik.2 n hn ((hN_ge n).trans hin.1)).le
  exact hle_dist.trans_lt hk

end InternalNormedHull

/-! ### Subsection 4.7: Neutrices and External Numbers -/

section NeutricesAndExternalNumbers

variable {I : Type u}

/-- A *neutrix* in `Filter.Germ (U : Filter I) ℝ` is a nonempty order-convex additive subgroup. -/
def IsNeutrix (U : Ultrafilter I) (N : Set (Filter.Germ (U : Filter I) ℝ)) : Prop :=
  (0 : Filter.Germ (U : Filter I) ℝ) ∈ N ∧
    (∀ x ∈ N, ∀ y ∈ N, x + y ∈ N) ∧
    (∀ x ∈ N, -x ∈ N) ∧
    (∀ x ∈ N, ∀ z ∈ N, ∀ y, x ≤ y → y ≤ z → y ∈ N)

lemma isNeutrix_def (U : Ultrafilter I) (N : Set (Filter.Germ (U : Filter I) ℝ)) :
    IsNeutrix U N = ((0 : Filter.Germ (U : Filter I) ℝ) ∈ N ∧
      (∀ x ∈ N, ∀ y ∈ N, x + y ∈ N) ∧
      (∀ x ∈ N, -x ∈ N) ∧
      (∀ x ∈ N, ∀ z ∈ N, ∀ y, x ≤ y → y ≤ z → y ∈ N)) := by rfl

lemma isNeutrix_iff {U : Ultrafilter I} {N : Set (Filter.Germ (U : Filter I) ℝ)} :
    IsNeutrix U N ↔ (0 : Filter.Germ (U : Filter I) ℝ) ∈ N ∧
      (∀ x ∈ N, ∀ y ∈ N, x + y ∈ N) ∧
      (∀ x ∈ N, -x ∈ N) ∧
      (∀ x ∈ N, ∀ z ∈ N, ∀ y, x ≤ y → y ≤ z → y ∈ N) := by rfl

lemma IsNeutrix.zero_mem {U : Ultrafilter I} {N : Set (Filter.Germ (U : Filter I) ℝ)}
    (hN : IsNeutrix U N) : 0 ∈ N := hN.1

lemma IsNeutrix.add_mem {U : Ultrafilter I} {N : Set (Filter.Germ (U : Filter I) ℝ)}
    (hN : IsNeutrix U N) {x y : Filter.Germ (U : Filter I) ℝ} (hx : x ∈ N) (hy : y ∈ N) :
    x + y ∈ N := hN.2.1 x hx y hy

lemma IsNeutrix.neg_mem {U : Ultrafilter I} {N : Set (Filter.Germ (U : Filter I) ℝ)}
    (hN : IsNeutrix U N) {x : Filter.Germ (U : Filter I) ℝ} (hx : x ∈ N) : -x ∈ N :=
  hN.2.2.1 x hx

lemma IsNeutrix.sub_mem {U : Ultrafilter I} {N : Set (Filter.Germ (U : Filter I) ℝ)}
    (hN : IsNeutrix U N) {x y : Filter.Germ (U : Filter I) ℝ} (hx : x ∈ N) (hy : y ∈ N) :
    x - y ∈ N := by
  rw [sub_eq_add_neg]
  exact hN.add_mem hx (hN.neg_mem hy)

lemma IsNeutrix.mem_of_le_of_le {U : Ultrafilter I} {N : Set (Filter.Germ (U : Filter I) ℝ)}
    (hN : IsNeutrix U N) {x y z : Filter.Germ (U : Filter I) ℝ} (hx : x ∈ N) (hz : z ∈ N)
    (hxy : x ≤ y) (hyz : y ≤ z) : y ∈ N :=
  hN.2.2.2 x hx z hz y hxy hyz

/-- The trivial zero neutrix `{0}`. -/
theorem isNeutrix_bot (U : Ultrafilter I) :
    IsNeutrix U ({(0 : Filter.Germ (U : Filter I) ℝ)} : Set _) :=
  ⟨rfl, fun _ hx _ hy ↦ by simp_all, fun _ hx ↦ by simp_all,
    fun x hx z hz y h1 h2 ↦ by
      rw [Set.mem_singleton_iff] at hx hz ⊢
      subst hx hz
      exact le_antisymm h2 h1⟩

/-- The improper neutrix `Set.univ` (all hyperreals). -/
theorem isNeutrix_top (U : Ultrafilter I) :
    IsNeutrix U (Set.univ : Set (Filter.Germ (U : Filter I) ℝ)) :=
  ⟨trivial, fun _ _ _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ _ _ _ _ _ ↦ trivial⟩

/-- The monad of zero `U.monadSet 0` is a neutrix. -/
theorem isNeutrix_monad_zero (U : Ultrafilter I) : IsNeutrix U (U.monadSet (0 : ℝ)) := by
  refine ⟨U.const_mem_monadSet 0, fun x hx y hy ↦ ?_, fun x hx ↦ ?_, fun x hx z hz y hxy hyz ↦ ?_⟩
  · simpa using U.add_mem_monadSet hx hy
  · simpa using U.neg_mem_monadSet hx
  · have hzero : ((0 : ℝ) : Filter.Germ (U : Filter I) ℝ) = 0 := rfl
    refine (PaperLib.Ultrafilter.mem_monadSet_real_iff_lt U (c := 0)).mpr fun ε hε ↦ ?_
    have hx' := (PaperLib.Ultrafilter.mem_monadSet_real_iff_lt U (c := 0)).mp hx ε hε
    have hz' := (PaperLib.Ultrafilter.mem_monadSet_real_iff_lt U (c := 0)).mp hz ε hε
    rw [hzero, sub_zero] at hx' hz' ⊢
    rw [abs_lt] at hx' hz' ⊢
    exact ⟨hx'.1.trans_le hxy, hyz.trans_lt hz'.2⟩

/-- The galaxy of zero `U.nearstandard ℝ` (all limited hyperreals) is a neutrix. -/
theorem isNeutrix_galaxy_zero (U : Ultrafilter I) : IsNeutrix U (U.nearstandard ℝ) :=
  ⟨U.const_mem_nearstandard 0,
    fun _ hx _ hy ↦ AddSubgroup.add_mem (U.nearstandardSubgroup ℝ) hx hy,
    fun _ hx ↦ AddSubgroup.neg_mem (U.nearstandardSubgroup ℝ) hx,
    fun x hx z hz y hxy hyz ↦ by
      obtain ⟨Cx, hCx⟩ := (PaperLib.Ultrafilter.mem_nearstandard_real_iff_exists_abs_le U).mp hx
      obtain ⟨Cz, hCz⟩ := (PaperLib.Ultrafilter.mem_nearstandard_real_iff_exists_abs_le U).mp hz
      refine PaperLib.Ultrafilter.mem_nearstandard_real_of_le U (a := -Cx) (b := Cz) ?_ ?_
      · exact (abs_le.mp hCx).1.trans hxy
      · exact hyz.trans (abs_le.mp hCz).2⟩

/-- Any two neutrices in `Filter.Germ (U : Filter I) ℝ` are comparable by inclusion. -/
theorem IsNeutrix.subset_or_subset {U : Ultrafilter I}
    {N₁ N₂ : Set (Filter.Germ (U : Filter I) ℝ)}
    (hN₁ : IsNeutrix U N₁) (hN₂ : IsNeutrix U N₂) : N₁ ⊆ N₂ ∨ N₂ ⊆ N₁ := by
  by_contra hnot
  rw [not_or, Set.not_subset, Set.not_subset] at hnot
  obtain ⟨⟨x, hx1, hx2⟩, ⟨y, hy2, hy1⟩⟩ := hnot
  have hax : |x| ∈ N₁ :=
    (abs_choice x).elim (fun h ↦ h.symm ▸ hx1) (fun h ↦ h.symm ▸ hN₁.neg_mem hx1)
  have hay : |y| ∈ N₂ :=
    (abs_choice y).elim (fun h ↦ h.symm ▸ hy2) (fun h ↦ h.symm ▸ hN₂.neg_mem hy2)
  rcases le_total |x| |y| with hle | hle
  · have hax2 : |x| ∈ N₂ := hN₂.mem_of_le_of_le hN₂.zero_mem hay (abs_nonneg x) hle
    exact hx2 (hN₂.mem_of_le_of_le (hN₂.neg_mem hax2) hax2 (neg_le.mpr (neg_le_abs x))
      (le_abs_self x))
  · have hay1 : |y| ∈ N₁ := hN₁.mem_of_le_of_le hN₁.zero_mem hax (abs_nonneg y) hle
    exact hy1 (hN₁.mem_of_le_of_le (hN₁.neg_mem hay1) hay1 (neg_le.mpr (neg_le_abs y))
      (le_abs_self y))

/-- The Minkowski sum of two neutrices is their union and hence a neutrix. -/
theorem IsNeutrix.add {U : Ultrafilter I} {N₁ N₂ : Set (Filter.Germ (U : Filter I) ℝ)}
    (hN₁ : IsNeutrix U N₁) (hN₂ : IsNeutrix U N₂) :
    IsNeutrix U { z | ∃ x ∈ N₁, ∃ y ∈ N₂, z = x + y } := by
  have hsum_eq : { z | ∃ x ∈ N₁, ∃ y ∈ N₂, z = x + y } = N₁ ∪ N₂ := by
    ext z
    refine ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      rcases hN₁.subset_or_subset hN₂ with hsub | hsub
      · exact Or.inr (hN₂.add_mem (hsub hx) hy)
      · exact Or.inl (hN₁.add_mem hx (hsub hy))
    · rcases hz with hz | hz
      · exact ⟨z, hz, 0, hN₂.zero_mem, (add_zero z).symm⟩
      · exact ⟨0, hN₁.zero_mem, z, hz, (zero_add z).symm⟩
  rw [hsum_eq]
  rcases hN₁.subset_or_subset hN₂ with hsub | hsub
  · rwa [Set.union_eq_right.mpr hsub]
  · rwa [Set.union_eq_left.mpr hsub]

/-- An *external number* over `U` is a subset `a + N ⊆ Filter.Germ (U : Filter I) ℝ` for some
hyperreal center `a` and neutrix `N`. -/
@[ext]
structure ExternalNumber (U : Ultrafilter I) where
  /-- Underlying subset of hyperreals representing the external number. -/
  carrier : Set (Filter.Germ (U : Filter I) ℝ)
  /-- Witness that `carrier = a + N` for some hyperreal center `a` and neutrix `N`. -/
  exists_repr : ∃ a : Filter.Germ (U : Filter I) ℝ,
    ∃ N : Set (Filter.Germ (U : Filter I) ℝ), IsNeutrix U N ∧ carrier = { x | x - a ∈ N }

instance instMembershipExternalNumber (U : Ultrafilter I) :
    Membership (Filter.Germ (U : Filter I) ℝ) (ExternalNumber U) :=
  ⟨fun A x ↦ x ∈ A.carrier⟩

lemma mem_externalNumber_iff {U : Ultrafilter I} {A : ExternalNumber U}
    {x : Filter.Germ (U : Filter I) ℝ} :
    x ∈ A ↔ x ∈ A.carrier := by rfl

/-- Construct the external number `a + N` from a hyperreal `a` and a neutrix `N`. -/
def ExternalNumber.ofNeutrix (U : Ultrafilter I) (a : Filter.Germ (U : Filter I) ℝ)
    (N : Set (Filter.Germ (U : Filter I) ℝ)) (hN : IsNeutrix U N) : ExternalNumber U where
  carrier := { x | x - a ∈ N }
  exists_repr := ⟨a, N, hN, rfl⟩

@[simp]
lemma mem_ofNeutrix_iff {U : Ultrafilter I} {a x : Filter.Germ (U : Filter I) ℝ}
    {N : Set (Filter.Germ (U : Filter I) ℝ)} (hN : IsNeutrix U N) :
    x ∈ ExternalNumber.ofNeutrix U a N hN ↔ x - a ∈ N := by rfl

/-- Canonical embedding of `Filter.Germ (U : Filter I) ℝ` into `ExternalNumber U` (`a ↦ a + {0}`).
-/
def ExternalNumber.ofGerm (U : Ultrafilter I) (a : Filter.Germ (U : Filter I) ℝ) :
    ExternalNumber U :=
  ExternalNumber.ofNeutrix U a {0} (isNeutrix_bot U)

/-- Canonical embedding of `ℝ` into `ExternalNumber U`. -/
def ExternalNumber.ofReal (U : Ultrafilter I) (r : ℝ) : ExternalNumber U :=
  ExternalNumber.ofGerm U (r : Filter.Germ (U : Filter I) ℝ)

@[simp]
lemma mem_ofGerm_iff {U : Ultrafilter I} {a x : Filter.Germ (U : Filter I) ℝ} :
    x ∈ ExternalNumber.ofGerm U a ↔ x = a := by
  rw [ExternalNumber.ofGerm, mem_ofNeutrix_iff, Set.mem_singleton_iff, sub_eq_zero]

theorem ExternalNumber.ofGerm_injective (U : Ultrafilter I) :
    Function.Injective (ExternalNumber.ofGerm U) := by
  intro a b hab
  have ha : a ∈ ExternalNumber.ofGerm U a := mem_ofGerm_iff.mpr rfl
  rw [hab, mem_ofGerm_iff] at ha
  exact ha

/-- Minkowski addition of two external numbers. -/
noncomputable def ExternalNumber.add {U : Ultrafilter I} (A B : ExternalNumber U) :
    ExternalNumber U where
  carrier := { z | ∃ x ∈ A, ∃ y ∈ B, z = x + y }
  exists_repr := by
    obtain ⟨a, N₁, hN₁, hA⟩ := A.exists_repr
    obtain ⟨b, N₂, hN₂, hB⟩ := B.exists_repr
    refine ⟨a + b, { w | ∃ u ∈ N₁, ∃ v ∈ N₂, w = u + v }, hN₁.add hN₂, ?_⟩
    ext z
    simp only [mem_externalNumber_iff, hA, hB, Set.mem_ofPred_eq]
    refine ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨x - a, hx, y - b, hy, by linear_combination hxy⟩, ?_⟩
    rintro ⟨u, hu, v, hv, hw⟩
    exact ⟨a + u, by simpa using hu, b + v, by simpa using hv, by linear_combination hw⟩

noncomputable instance instNegExternalNumber (U : Ultrafilter I) : Neg (ExternalNumber U) where
  neg A :=
    { carrier := { z | -z ∈ A }
      exists_repr := by
        obtain ⟨a, N, hN, hA⟩ := A.exists_repr
        refine ⟨-a, N, hN, ?_⟩
        ext z
        simp only [mem_externalNumber_iff, hA, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ (show z - (-a) = -((-z) - a) by ring) ▸ hN.neg_mem h,
          fun h ↦ (show -z - a = -(z - (-a)) by ring) ▸ hN.neg_mem h⟩ }

noncomputable instance instAddCommMonoidExternalNumber (U : Ultrafilter I) :
    AddCommMonoid (ExternalNumber U) where
  zero := ExternalNumber.ofGerm U 0
  add := ExternalNumber.add
  add_assoc A B C := by
    ext z
    change z ∈ ExternalNumber.add (ExternalNumber.add A B) C ↔
      z ∈ ExternalNumber.add A (ExternalNumber.add B C)
    simp only [ExternalNumber.add, mem_externalNumber_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, ⟨a, ha, b, hb, hab⟩, c, hc, hzc⟩ ↦
        ⟨a, ha, b + c, ⟨b, hb, c, hc, rfl⟩, by linear_combination hzc + hab⟩,
      fun ⟨a, ha, _, ⟨b, hb, c, hc, hbc⟩, hza⟩ ↦
        ⟨a + b, ⟨a, ha, b, hb, rfl⟩, c, hc, by linear_combination hza + hbc⟩⟩
  zero_add A := by
    ext z
    change z ∈ ExternalNumber.add (ExternalNumber.ofGerm U 0) A ↔ z ∈ A
    simp only [ExternalNumber.add, mem_externalNumber_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ by simpa [hxy, mem_ofGerm_iff.mp hx] using hy,
      fun hz ↦ ⟨0, mem_ofGerm_iff.mpr rfl, z, hz, (zero_add z).symm⟩⟩
  add_zero A := by
    ext z
    change z ∈ ExternalNumber.add A (ExternalNumber.ofGerm U 0) ↔ z ∈ A
    simp only [ExternalNumber.add, mem_externalNumber_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ by simpa [hxy, mem_ofGerm_iff.mp hy] using hx,
      fun hz ↦ ⟨z, hz, 0, mem_ofGerm_iff.mpr rfl, (add_zero z).symm⟩⟩
  add_comm A B := by
    ext z
    change z ∈ ExternalNumber.add A B ↔ z ∈ ExternalNumber.add B A
    simp only [ExternalNumber.add, mem_externalNumber_iff, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨x, hx, y, hy, rfl⟩ <;> exact ⟨y, hy, x, hx, add_comm x y⟩
  nsmul := @nsmulRec _ ⟨ExternalNumber.ofGerm U 0⟩ ⟨ExternalNumber.add⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl

@[simp]
lemma mem_add_externalNumber_iff {U : Ultrafilter I} {A B : ExternalNumber U}
    {z : Filter.Germ (U : Filter I) ℝ} :
    z ∈ A + B ↔ ∃ x ∈ A, ∃ y ∈ B, z = x + y := by rfl

@[simp]
lemma mem_neg_externalNumber_iff {U : Ultrafilter I} {A : ExternalNumber U}
    {z : Filter.Germ (U : Filter I) ℝ} :
    z ∈ -A ↔ -z ∈ A := by rfl

/-- Minkowski addition of `(a + N₁)` and `(b + N₂)` equals `(a + b) + (N₁ ∪ N₂)`. -/
theorem ofNeutrix_add (U : Ultrafilter I) (a b : Filter.Germ (U : Filter I) ℝ)
    {N₁ N₂ : Set (Filter.Germ (U : Filter I) ℝ)} (hN₁ : IsNeutrix U N₁) (hN₂ : IsNeutrix U N₂) :
    ExternalNumber.ofNeutrix U a N₁ hN₁ + ExternalNumber.ofNeutrix U b N₂ hN₂ =
      ExternalNumber.ofNeutrix U (a + b) (N₁ ∪ N₂) (by
        rcases hN₁.subset_or_subset hN₂ with hsub | hsub
        · rwa [Set.union_eq_right.mpr hsub]
        · rwa [Set.union_eq_left.mpr hsub]) := by
  ext z
  change z ∈ ExternalNumber.ofNeutrix U a N₁ hN₁ + ExternalNumber.ofNeutrix U b N₂ hN₂ ↔
    z ∈ ExternalNumber.ofNeutrix U (a + b) (N₁ ∪ N₂) _
  rw [mem_add_externalNumber_iff, mem_ofNeutrix_iff]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    rw [mem_ofNeutrix_iff] at hx hy
    have heq : x + y - (a + b) = (x - a) + (y - b) := by ring
    rw [heq]
    rcases hN₁.subset_or_subset hN₂ with hsub | hsub
    · exact Or.inr (hN₂.add_mem (hsub hx) hy)
    · exact Or.inl (hN₁.add_mem hx (hsub hy))
  · rintro (hz | hz)
    · exact ⟨a + (z - (a + b)), (mem_ofNeutrix_iff hN₁).mpr (by simpa using hz),
        b, (mem_ofNeutrix_iff hN₂).mpr (by simpa using hN₂.zero_mem), by ring⟩
    · exact ⟨a, (mem_ofNeutrix_iff hN₁).mpr (by simpa using hN₁.zero_mem),
        b + (z - (a + b)), (mem_ofNeutrix_iff hN₂).mpr (by simpa using hz), by ring⟩

/-- Equality criterion for external numbers: `a + N₁ = b + N₂` iff `N₁ = N₂` and `a - b ∈ N₁`. -/
theorem ofNeutrix_eq_iff (U : Ultrafilter I) {a b : Filter.Germ (U : Filter I) ℝ}
    {N₁ N₂ : Set (Filter.Germ (U : Filter I) ℝ)} (hN₁ : IsNeutrix U N₁) (hN₂ : IsNeutrix U N₂) :
    ExternalNumber.ofNeutrix U a N₁ hN₁ = ExternalNumber.ofNeutrix U b N₂ hN₂ ↔
      N₁ = N₂ ∧ a - b ∈ N₁ := by
  constructor
  · intro heq
    have hab : a ∈ ExternalNumber.ofNeutrix U b N₂ hN₂ := by
      rw [← heq, mem_ofNeutrix_iff, sub_self]
      exact hN₁.zero_mem
    have hba : b ∈ ExternalNumber.ofNeutrix U a N₁ hN₁ := by
      rw [heq, mem_ofNeutrix_iff, sub_self]
      exact hN₂.zero_mem
    rw [mem_ofNeutrix_iff] at hab hba
    have hba' : a - b ∈ N₁ := by simpa using hN₁.neg_mem hba
    refine ⟨Set.ext fun u ↦ ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩, hba'⟩
    · have hu_mem : a + u ∈ ExternalNumber.ofNeutrix U b N₂ hN₂ := by
        rw [← heq, mem_ofNeutrix_iff]
        simpa using hu
      rw [mem_ofNeutrix_iff] at hu_mem
      have : u = (a + u - b) - (a - b) := by ring
      exact this ▸ hN₂.sub_mem hu_mem hab
    · have hu_mem : b + u ∈ ExternalNumber.ofNeutrix U a N₁ hN₁ := by
        rw [heq, mem_ofNeutrix_iff]
        simpa using hu
      rw [mem_ofNeutrix_iff] at hu_mem
      have : u = (b + u - a) - (b - a) := by ring
      exact this ▸ hN₁.sub_mem hu_mem hba
  · rintro ⟨rfl, hab⟩
    ext z
    change z ∈ ExternalNumber.ofNeutrix U a N₁ hN₁ ↔ z ∈ ExternalNumber.ofNeutrix U b N₁ hN₁
    rw [mem_ofNeutrix_iff, mem_ofNeutrix_iff]
    constructor
    · intro hza
      have : z - b = (z - a) + (a - b) := by ring
      exact this ▸ hN₁.add_mem hza hab
    · intro hzb
      have : z - a = (z - b) - (a - b) := by ring
      exact this ▸ hN₁.sub_mem hzb hab

end NeutricesAndExternalNumbers

end Papers.arxiv_2301_00367
