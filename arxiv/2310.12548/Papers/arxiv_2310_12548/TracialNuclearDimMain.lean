module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George A. Elliott, Qingzhai Fan, Xiaochun
   Fang, "Non unital generalized tracially approximated C*-algebras", arXiv:2310.12548,
   https://arxiv.org/abs/2310.12548. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorAlgebraClassification.NuclearDimension
public import PaperLib.Analysis.OperatorAlgebraClassification.NuclearIntertwining.Nuclear
public import Papers.arxiv_2310_12548.CuntzCalculus
public import Papers.arxiv_2310_12548.Defs
public import Papers.arxiv_2310_12548.SimpleCuntzStructure
public import Papers.arxiv_2310_12548.TracialNuclearDim
public import Papers.arxiv_2310_12548.UnitalEquiv

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Projection
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.RingTheory.TwoSidedIdeal.Basic
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Permanence of Second-Type Tracial Nuclear Dimension (Theorem 3.3)

Formalizes the Section 2 comparison remark and **Theorem 3.3** from George A. Elliott,
Qingzhai Fan, and Xiaochun Fang, *Non unital generalized tracially approximated $C^*$-algebras*
(`arXiv:2310.12548`):

- `hasSecondTracialNuclearDimensionLe_of_hasUnitalTracialNuclearDimensionLe` (Remark after
  Definition 2.8): for any unital $C^*$-algebra $A$, $\mathrm{Tdim}_{\mathrm{nuc}}(A) \le n$
  implies $\mathrm{T}^2\mathrm{dim}_{\mathrm{nuc}}(A) \le n$.
- `hasSecondTracialNuclearDimensionLe_of_elementary_simple`: every elementary simple $C^*$-algebra
  satisfies $\mathrm{T}^2\mathrm{dim}_{\mathrm{nuc}}(A) \le n$ for every $n \in \mathbb{N}$
  (proved directly from the minimal projection and finite-rank matrix compression).
- `hasSecondTracialNuclearDimensionLe_of_inGTA`: if $\Omega$ is a class of
  nuclear $C^*$-algebras with $\mathrm{T}^2\mathrm{dim}_{\mathrm{nuc}}(D) \le n$ for all
  $D \in \Omega$, then $\mathrm{T}^2\mathrm{dim}_{\mathrm{nuc}}(A) \le n$ for every simple
  $C^*$-algebra $A \in \mathrm{gTA}\Omega$.
- `hasSecondTracialNuclearDimensionLe_of_inGTA_unital`: unital specialization of Theorem 3.3
  for $A \in \mathrm{WTA}\Omega$.
- `hasUnitalTracialNuclearDimensionLe_complex`, `hasUnitalTracialNuclearDimensionLe_cstarMatrix`,
  `hasSecondTracialNuclearDimensionLe_complex`, and
  `hasSecondTracialNuclearDimensionLe_cstarMatrix`: concrete intended-domain non-vacuity
  witnesses on $\mathbb{C}$ and $\mathrm{M}_k(\mathbb{C})$.

## Main declarations

In `namespace Papers.arxiv_2310_12548`:
- `hasSecondTracialNuclearDimensionLe_of_hasUnitalTracialNuclearDimensionLe`
- `hasSecondTracialNuclearDimensionLe_of_elementary_simple`
- `hasSecondTracialNuclearDimensionLe_of_inGTA`
- `hasSecondTracialNuclearDimensionLe_of_inGTA_unital`
- `hasUnitalTracialNuclearDimensionLe_complex`
- `hasUnitalTracialNuclearDimensionLe_cstarMatrix`
- `hasSecondTracialNuclearDimensionLe_complex`
- `hasSecondTracialNuclearDimensionLe_cstarMatrix`

## Source correspondence

- `main.tex` (`arXiv:2310.12548`):
  - Remark following `\label{def:2.8}` (lines 316–317):
    `hasSecondTracialNuclearDimensionLe_of_hasUnitalTracialNuclearDimensionLe`
  - `\label{thm:3.3}`: `hasSecondTracialNuclearDimensionLe_of_inGTA`,
    `hasSecondTracialNuclearDimensionLe_of_inGTA_unital`
-/

public section
noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2310_12548

universe u

/-! ### Comparison Between Tracial Nuclear Dimensions -/

section UnitalRemark

/-- **Remark after Definition 2.8**: for any unital $C^*$-algebra $A$,
$\mathrm{Tdim}_{\mathrm{nuc}}(A) \le n$ implies $\mathrm{T}^2\mathrm{dim}_{\mathrm{nuc}}(A) \le n$.
-/
theorem hasSecondTracialNuclearDimensionLe_of_hasUnitalTracialNuclearDimensionLe
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {n : ℕ}
    (h : HasUnitalTracialNuclearDimensionLe A n) :
    HasSecondTracialNuclearDimensionLe A n := by
  intro ℱ hℱ ε hε a ha ha_ne
  obtain ⟨_, h⟩ := h
  obtain ⟨m, c, α, β, γ, hα, _, hβ, _, _, happrox, hγ1⟩ := h ℱ ε hε a ha ha_ne
  refine ⟨m, c, α, β, hα, hβ, fun x hx ↦ ?_⟩
  have hx0 : 0 ≤ x := hℱ x hx
  have hγx0 : 0 ≤ γ x := map_nonneg γ hx0
  have hx_le : x ≤ ‖x‖ • (1 : A) := by
    simpa only [Algebra.algebraMap_eq_smul_one] using hx0.isSelfAdjoint.le_algebraMap_norm_self
  have hγx_le : γ x ≤ ‖x‖ • γ 1 := by
    have hmono : γ x ≤ γ (‖x‖ • (1 : A)) := OrderHomClass.mono γ hx_le
    rwa [← algebraMap_smul ℂ ‖x‖ (1 : A), map_smul, algebraMap_smul] at hmono
  have hγx_sub : CStarAlgebra.CuntzSubequiv (γ x) a := by
    by_cases hxn : ‖x‖ = 0
    · rw [hxn, zero_smul] at hγx_le
      rw [le_antisymm hγx_le hγx0]
      exact CStarAlgebra.cuntzSubequiv_zero_left a
    · have hxp : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hxn)
      let αs : ℂ := ((Real.sqrt ‖x‖ : ℝ) : ℂ)
      have hαs_ne : αs ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hxp))
      have hnorm_sq : ‖αs‖ ^ 2 = ‖x‖ := by
        dsimp [αs]
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hxp.le]
      have hce := CStarAlgebra.cuntzEquiv_norm_sq_smul
        (map_nonneg γ (zero_le_one : (0 : A) ≤ 1)) hαs_ne
      rw [hnorm_sq] at hce
      exact ((CStarAlgebra.CuntzSubequiv.of_le hγx0 hγx_le).trans hce.2).trans hγ1
  exact ⟨γ x, hγx0, hγx_sub, happrox x hx⟩

end UnitalRemark

/-! ### Elementary Simple $C^*$-Algebras Have $\mathrm{T}^2\mathrm{dim}_{\mathrm{nuc}} \le n$ -/

section ElementarySimple

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma exists_minimal_proj_of_not_isNonElementarySimple
    (hsimp : CStarAlgebra.IsSimpleCStarAlgebra A) (helem : ¬ IsNonElementarySimple A) :
    ∃ p : A, IsStarProjection p ∧ p ≠ 0 ∧ ∀ x : A, ∃ c : ℂ, p * x * p = c • p := by
  have h1 : ∃ (a : A) (ha : 0 ≤ a), a ≠ 0 ∧
      ∀ b ∈ CStarAlgebra.hereditaryGen ha, ∃ c : ℂ, b = c • a := by
    by_contra hnone
    push Not at hnone
    exact helem ⟨hsimp, hnone⟩
  obtain ⟨a₀, ha₀, ha₀_ne, hspan⟩ := h1
  have ha₀_mem : a₀ ∈ CStarAlgebra.hereditaryGen ha₀ := CStarAlgebra.self_mem_hereditaryGen ha₀
  have hsq_mem : a₀ * a₀ ∈ CStarAlgebra.hereditaryGen ha₀ :=
    (CStarAlgebra.hereditaryGen ha₀).mul_mem ha₀_mem ha₀_mem
  obtain ⟨c₀, hc₀⟩ := hspan (a₀ * a₀) hsq_mem
  have hnorm_pos : 0 < ‖a₀‖ := norm_pos_iff.mpr ha₀_ne
  have hc₀_eq : c₀ = (‖a₀‖ : ℂ) := by
    have hnn_sq : 0 ≤ a₀ * a₀ := by
      simpa only [ha₀.isSelfAdjoint.star_eq] using star_mul_self_nonneg a₀
    have hc₀_sa : star c₀ = c₀ := by
      have hst : star (c₀ • a₀) = c₀ • a₀ := hc₀ ▸ hnn_sq.isSelfAdjoint.star_eq
      rw [star_smul, ha₀.isSelfAdjoint.star_eq] at hst
      have hsub : (star c₀ - c₀) • a₀ = 0 := by rw [sub_smul, hst, sub_self]
      have hsc : star c₀ - c₀ = 0 := by
        by_contra hne
        have h0 := congrArg ((star c₀ - c₀)⁻¹ • ·) hsub
        rw [inv_smul_smul₀ hne, smul_zero] at h0
        exact ha₀_ne h0
      exact sub_eq_zero.mp hsc
    have hre : c₀ = (c₀.re : ℂ) := by
      apply Complex.ext
      · rfl
      · have him := congrArg Complex.im hc₀_sa
        simp only [Complex.star_def, Complex.conj_im] at him
        simp only [Complex.ofReal_im]
        linarith
    have hnorm_c₀ : ‖c₀‖ = ‖a₀‖ := by
      have h1 : ‖a₀ * a₀‖ = ‖a₀‖ * ‖a₀‖ := by
        simpa only [ha₀.isSelfAdjoint.star_eq] using CStarRing.norm_star_mul_self (x := a₀)
      rw [hc₀, norm_smul] at h1
      exact mul_right_cancel₀ hnorm_pos.ne' h1
    have hre_nonneg : 0 ≤ c₀.re := by
      by_contra hlt
      push Not at hlt
      have hneg : 0 ≤ (-c₀.re) • a₀ := smul_nonneg (by linarith) ha₀
      have hneg_eq : (-c₀.re) • a₀ = -(a₀ * a₀) := by
        calc (-c₀.re) • a₀ = -(c₀.re • a₀) := neg_smul _ _
          _ = -((c₀.re : ℂ) • a₀) := by rw [Complex.coe_smul]
          _ = -(c₀ • a₀) := by rw [← hre]
          _ = -(a₀ * a₀) := by rw [hc₀]
      rw [hneg_eq, Right.nonneg_neg_iff] at hneg
      have h0 : a₀ * a₀ = 0 := le_antisymm hneg hnn_sq
      have hna0 : ‖a₀‖ * ‖a₀‖ = 0 := by
        simpa only [ha₀.isSelfAdjoint.star_eq, h0, norm_zero] using
          (CStarRing.norm_star_mul_self (x := a₀)).symm
      exact hnorm_pos.ne' (mul_self_eq_zero.mp hna0)
    have hre_eq : c₀.re = ‖a₀‖ := by
      have h2 : ‖c₀‖ = |c₀.re| := by
        conv_lhs => rw [hre]
        rw [Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg hre_nonneg] at h2
      linarith
    rw [hre, hre_eq]
  let p : A := ‖a₀‖⁻¹ • a₀
  have hp_mem : p ∈ CStarAlgebra.hereditaryGen ha₀ := by
    change ‖a₀‖⁻¹ • a₀ ∈ CStarAlgebra.hereditaryGen ha₀
    rw [← Complex.coe_smul]
    exact (CStarAlgebra.hereditaryGen ha₀).smul_mem _ ha₀_mem
  have hp_proj : IsStarProjection p := by
    rw [isStarProjection_iff]
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem]
      dsimp [p]
      rw [smul_mul_smul_comm, hc₀, hc₀_eq, Complex.coe_smul, smul_smul]
      congr 1
      field_simp [hnorm_pos.ne']
    · rw [IsSelfAdjoint, star_smul, star_trivial, ha₀.isSelfAdjoint.star_eq]
  have hp_ne : p ≠ 0 := by
    intro h0
    have ha0 : a₀ = 0 := by
      have := congrArg (‖a₀‖ • ·) h0
      simp only [p, smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul, smul_zero] at this
      exact this
    exact ha₀_ne ha0
  refine ⟨p, hp_proj, hp_ne, fun x ↦ ?_⟩
  have hpxp_mem : p * x * p ∈ CStarAlgebra.hereditaryGen ha₀ :=
    (CStarAlgebra.isHereditary_hereditaryGen ha₀).mul_mem_sandwich hp_mem hp_mem x
  obtain ⟨c, hc⟩ := hspan (p * x * p) hpxp_mem
  refine ⟨c * (‖a₀‖ : ℂ), ?_⟩
  rw [hc]
  dsimp [p]
  rw [← Complex.coe_smul, smul_smul]
  congr 1
  rw [mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hnorm_pos.ne', Complex.ofReal_one, mul_one]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma dense_span_rankOne_of_simple {p : A} (hsimp : CStarAlgebra.IsSimpleCStarAlgebra A)
    (hp : IsStarProjection p) (hp_ne : p ≠ 0) :
    closure (Submodule.span ℂ { z : A | ∃ u v : A, z = u * p * star v } : Set A) = Set.univ := by
  let S : Set A := (Submodule.span ℂ { z : A | ∃ u v : A, z = u * p * star v } : Set A)
  have hS_add : ∀ {x y : A}, x ∈ S → y ∈ S → x + y ∈ S := fun hx hy ↦ Submodule.add_mem _ hx hy
  have hS_neg : ∀ {x : A}, x ∈ S → -x ∈ S := fun hx ↦ Submodule.neg_mem _ hx
  have hS_mul_left : ∀ {w x : A}, x ∈ S → w * x ∈ S := by
    intro w x hx
    refine Submodule.span_induction (p := fun y _ ↦ w * y ∈ S) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨u, v, rfl⟩
      refine Submodule.subset_span ⟨w * u, v, ?_⟩
      simp only [mul_assoc]
    · rw [mul_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
  have hS_mul_right : ∀ {x w : A}, x ∈ S → x * w ∈ S := by
    intro x w hx
    refine Submodule.span_induction (p := fun y _ ↦ y * w ∈ S) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨u, v, rfl⟩
      refine Submodule.subset_span ⟨u, star w * v, ?_⟩
      rw [star_mul, star_star, mul_assoc]
    · rw [zero_mul]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [add_mul]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha
  let I : TwoSidedIdeal A :=
    TwoSidedIdeal.mk' (closure S)
      (subset_closure (Submodule.zero_mem _))
      (fun {x y} hx hy ↦ map_mem_closure₂ (f := (· + ·)) continuous_add hx hy fun _ ha _ hb ↦
        hS_add ha hb)
      (fun {x} hx ↦ map_mem_closure (f := Neg.neg) continuous_neg hx fun _ ha ↦ hS_neg ha)
      (fun {w x} hx ↦ map_mem_closure (f := (w * ·)) (continuous_const_mul w) hx fun _ ha ↦
        hS_mul_left ha)
      (fun {x w} hx ↦ map_mem_closure (f := (· * w)) (continuous_mul_const w) hx fun _ ha ↦
        hS_mul_right ha)
  have hI_set : (I : Set A) = closure S := Set.ext fun x ↦ TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x
  have hI_closed : IsClosed (I : Set A) := hI_set ▸ isClosed_closure
  have hp_in_I : p ∈ I := by
    rw [TwoSidedIdeal.mem_mk']
    refine subset_closure (Submodule.subset_span ⟨p, p, ?_⟩)
    rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq, hp.isIdempotentElem.eq]
  rcases hsimp.2 I hI_closed with hbot | htop
  · exfalso
    have hp0 : p ∈ (⊥ : TwoSidedIdeal A) := hbot ▸ hp_in_I
    rw [TwoSidedIdeal.mem_bot] at hp0
    exact hp_ne hp0
  · rw [← hI_set, htop]; rfl

omit [PartialOrder A] [StarOrderedRing A] in
private lemma exists_fin_rankOne_approx {p : A} (hsimp : CStarAlgebra.IsSimpleCStarAlgebra A)
    (hp : IsStarProjection p) (hp_ne : p ≠ 0) (x : A) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (u v : Fin k → A),
      ‖x - ∑ j : Fin k, (u j * p) * star (v j * p)‖ < ε := by
  have hcl : x ∈ closure (Submodule.span ℂ { z : A | ∃ u v : A, z = u * p * star v } : Set A) := by
    rw [dense_span_rankOne_of_simple hsimp hp hp_ne]; trivial
  obtain ⟨y, hy_span, hxy⟩ := Metric.mem_closure_iff.mp hcl ε hε
  rw [SetLike.mem_coe, Submodule.mem_span_set] at hy_span
  obtain ⟨f, hf_supp, rfl⟩ := hy_span
  let supp := f.support
  have hterm (z : supp) : ∃ u v : A, (z : A) = u * p * star v := hf_supp z.2
  choose u₀ v₀ huv₀ using hterm
  let e := supp.equivFin
  refine ⟨supp.card, fun j ↦ f (e.symm j) • u₀ (e.symm j), fun j ↦ v₀ (e.symm j), ?_⟩
  have hsum_eq : (f.sum fun mi r ↦ r • mi) =
      ∑ j : Fin supp.card,
        ((f (e.symm j) • u₀ (e.symm j)) * p) * star (v₀ (e.symm j) * p) := by
    rw [Finsupp.sum, ← Finset.sum_coe_sort supp, ← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [huv₀ (e.symm j), star_mul, hp.isSelfAdjoint.star_eq, smul_mul_assoc, smul_mul_assoc]
    congr 1
    calc u₀ (e.symm j) * p * star (v₀ (e.symm j))
        = u₀ (e.symm j) * (p * p) * star (v₀ (e.symm j)) := by rw [hp.isIdempotentElem.eq]
      _ = u₀ (e.symm j) * p * (p * star (v₀ (e.symm j))) := by simp only [mul_assoc]
  rw [← hsum_eq]
  simpa only [dist_eq_norm] using hxy

private def minimalCoeff {p : A} (hp_min : ∀ x : A, ∃ c : ℂ, p * x * p = c • p) (x : A) : ℂ :=
  Classical.choose (hp_min x)

omit [PartialOrder A] [StarOrderedRing A] in
private lemma minimalCoeff_spec {p : A} (hp_min : ∀ x : A, ∃ c : ℂ, p * x * p = c • p) (x : A) :
    p * x * p = minimalCoeff hp_min x • p :=
  Classical.choose_spec (hp_min x)

omit [PartialOrder A] [StarOrderedRing A] in
private lemma minimalCoeff_unique {p : A} (hp_ne : p ≠ 0) {c₁ c₂ : ℂ} (h : c₁ • p = c₂ • p) :
    c₁ = c₂ := by
  have hsub : (c₁ - c₂) • p = 0 := by rw [sub_smul, h, sub_self]
  by_contra hne
  have h0 := congrArg ((c₁ - c₂)⁻¹ • ·) hsub
  rw [inv_smul_smul₀ (sub_ne_zero.mpr hne), smul_zero] at h0
  exact hp_ne h0

omit [PartialOrder A] [StarOrderedRing A] in
private lemma minimalCoeff_add {p : A} (hp_ne : p ≠ 0)
    (hp_min : ∀ x : A, ∃ c : ℂ, p * x * p = c • p) (x y : A) :
    minimalCoeff hp_min (x + y) = minimalCoeff hp_min x + minimalCoeff hp_min y :=
  minimalCoeff_unique hp_ne <| by
    rw [add_smul, ← minimalCoeff_spec hp_min x, ← minimalCoeff_spec hp_min y,
      ← minimalCoeff_spec hp_min (x + y), mul_add, add_mul]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma minimalCoeff_smul {p : A} (hp_ne : p ≠ 0)
    (hp_min : ∀ x : A, ∃ c : ℂ, p * x * p = c • p) (c : ℂ) (x : A) :
    minimalCoeff hp_min (c • x) = c * minimalCoeff hp_min x :=
  minimalCoeff_unique hp_ne <| by
    rw [mul_smul, ← minimalCoeff_spec hp_min x, ← minimalCoeff_spec hp_min (c • x),
      mul_smul_comm, smul_mul_assoc]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma minimalCoeff_star {p : A} (hp : IsStarProjection p) (hp_ne : p ≠ 0)
    (hp_min : ∀ x : A, ∃ c : ℂ, p * x * p = c • p) (x : A) :
    minimalCoeff hp_min (star x) = starRingEnd ℂ (minimalCoeff hp_min x) :=
  minimalCoeff_unique hp_ne <| by
    have hst := congrArg star (minimalCoeff_spec hp_min x)
    simp only [star_mul, hp.isSelfAdjoint.star_eq, star_smul, Complex.star_def] at hst
    rw [← mul_assoc] at hst
    exact (minimalCoeff_spec hp_min (star x)).symm.trans hst

private lemma minimalCoeff_nonneg {p : A} (hp : IsStarProjection p) (hp_ne : p ≠ 0)
    (hp_min : ∀ x : A, ∃ c : ℂ, p * x * p = c • p) {x : A} (hx : 0 ≤ x) :
    0 ≤ minimalCoeff hp_min x := by
  have hpxp : 0 ≤ p * x * p := hp.isSelfAdjoint.conjugate_nonneg hx
  rw [minimalCoeff_spec hp_min x] at hpxp
  have hcsa : star (minimalCoeff hp_min x) = minimalCoeff hp_min x := by
    have h1 := minimalCoeff_star hp hp_ne hp_min x
    rw [hx.isSelfAdjoint.star_eq] at h1
    exact h1.symm
  have hre : minimalCoeff hp_min x = ((minimalCoeff hp_min x).re : ℂ) := by
    apply Complex.ext
    · rfl
    · have him := congrArg Complex.im hcsa
      simp only [Complex.star_def, Complex.conj_im] at him
      simp only [Complex.ofReal_im]
      linarith
  have hre_nn : 0 ≤ (minimalCoeff hp_min x).re := by
    by_contra hlt
    push Not at hlt
    have hneg : 0 ≤ (-(minimalCoeff hp_min x).re) • p := smul_nonneg (by linarith) hp.nonneg
    have hneg_eq : (-(minimalCoeff hp_min x).re) • p = -(minimalCoeff hp_min x • p) := by
      calc (-(minimalCoeff hp_min x).re) • p = -((minimalCoeff hp_min x).re • p) := neg_smul _ _
        _ = -(((minimalCoeff hp_min x).re : ℂ) • p) := by rw [Complex.coe_smul]
        _ = -(minimalCoeff hp_min x • p) := by rw [← hre]
    rw [hneg_eq, Right.nonneg_neg_iff] at hneg
    have h0 : minimalCoeff hp_min x • p = 0 := le_antisymm hneg hpxp
    have hc0 : minimalCoeff hp_min x = 0 := minimalCoeff_unique hp_ne (by simpa using h0)
    rw [hc0, Complex.zero_re] at hlt
    exact lt_irrefl 0 hlt
  rw [hre]
  exact Complex.zero_le_real.mpr hre_nn

private structure MinProjVec (V : Submodule ℂ A) where
  toSub : V

private instance instAddCommGroupMinProjVec (V : Submodule ℂ A) :
    AddCommGroup (MinProjVec V) where
  add u v := ⟨u.toSub + v.toSub⟩
  zero := ⟨0⟩
  neg u := ⟨-u.toSub⟩
  sub u v := ⟨u.toSub - v.toSub⟩
  nsmul n u := ⟨n • u.toSub⟩
  zsmul n u := ⟨n • u.toSub⟩
  add_assoc a b c := congrArg MinProjVec.mk (add_assoc a.toSub b.toSub c.toSub)
  zero_add a := congrArg MinProjVec.mk (zero_add a.toSub)
  add_zero a := congrArg MinProjVec.mk (add_zero a.toSub)
  add_comm a b := congrArg MinProjVec.mk (add_comm a.toSub b.toSub)
  neg_add_cancel a := congrArg MinProjVec.mk (neg_add_cancel a.toSub)
  sub_eq_add_neg a b := congrArg MinProjVec.mk (sub_eq_add_neg a.toSub b.toSub)
  nsmul_zero a := congrArg MinProjVec.mk (zero_nsmul a.toSub)
  nsmul_succ n a := congrArg MinProjVec.mk (succ_nsmul a.toSub n)
  zsmul_zero' a := congrArg MinProjVec.mk (zero_zsmul a.toSub)
  zsmul_succ' n a := congrArg MinProjVec.mk (SubNegMonoid.zsmul_succ' n a.toSub)
  zsmul_neg' n a := congrArg MinProjVec.mk (SubNegMonoid.zsmul_neg' n a.toSub)

private instance instModuleMinProjVec (V : Submodule ℂ A) :
    Module ℂ (MinProjVec V) where
  smul c u := ⟨c • u.toSub⟩
  one_smul a := congrArg MinProjVec.mk (one_smul ℂ a.toSub)
  mul_smul c₁ c₂ a := congrArg MinProjVec.mk (mul_smul c₁ c₂ a.toSub)
  smul_zero c := congrArg MinProjVec.mk (smul_zero c)
  smul_add c a b := congrArg MinProjVec.mk (smul_add c a.toSub b.toSub)
  add_smul c₁ c₂ a := congrArg MinProjVec.mk (add_smul c₁ c₂ a.toSub)
  zero_smul a := congrArg MinProjVec.mk (zero_smul ℂ a.toSub)

private def minProjVecEquiv (V : Submodule ℂ A) : MinProjVec V ≃ₗ[ℂ] V where
  toFun := MinProjVec.toSub
  invFun := MinProjVec.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma exists_matrix_unit_approx_of_minimal_proj
    (hsimp : CStarAlgebra.IsSimpleCStarAlgebra A) {p : A} (hp : IsStarProjection p) (hp_ne : p ≠ 0)
    (hp_min : ∀ x : A, ∃ c : ℂ, p * x * p = c • p) (ℱ : Finset A) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (ψ₀ : A →CP CStarMatrix (Fin d) (Fin d) ℂ)
      (φ₀ : CStarMatrix (Fin d) (Fin d) ℂ →CP A),
      ψ₀.IsContractive ∧ φ₀.IsContractive ∧ φ₀.IsOrderZero ∧
      ∀ x ∈ ℱ, ‖x - φ₀ (ψ₀ x)‖ < ε := by
  have happrox_each (x : A) : ∃ (k : ℕ) (u v : Fin k → A),
      ‖x - ∑ j : Fin k, (u j * p) * star (v j * p)‖ < ε / 2 :=
    exists_fin_rankOne_approx hsimp hp hp_ne x (half_pos hε)
  choose k_of u_of v_of h_of using happrox_each
  let S : Set A := ⋃ x ∈ (ℱ : Set A),
    (Set.range (fun j : Fin (k_of x) ↦ u_of x j * p) ∪
     Set.range (fun j : Fin (k_of x) ↦ v_of x j * p))
  have hS_fin : S.Finite :=
    (ℱ.finite_toSet).biUnion fun x _ ↦ (Set.finite_range _).union (Set.finite_range _)
  let V : Submodule ℂ A := Submodule.span ℂ S
  have hV_fin : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ hS_fin
  have _ : FiniteDimensional ℂ (MinProjVec V) :=
    (minProjVecEquiv V).symm.finiteDimensional
  have hVp : ∀ v ∈ V, v * p = v := by
    intro v hv
    refine Submodule.span_induction (p := fun y _ ↦ y * p = y) ?_ ?_ ?_ ?_ hv
    · intro y hy
      simp only [S, Set.mem_iUnion, Set.mem_union, Set.mem_range] at hy
      obtain ⟨x, _, ⟨j, rfl⟩ | ⟨j, rfl⟩⟩ := hy <;> rw [mul_assoc, hp.isIdempotentElem.eq]
    · exact zero_mul p
    · intro a b _ _ ha hb; rw [add_mul, ha, hb]
    · intro c a _ ha; rw [smul_mul_assoc, ha]
  let core : InnerProductSpace.Core ℂ (MinProjVec V) :=
    { inner ξ η := minimalCoeff hp_min (star (ξ.toSub : A) * (η.toSub : A))
      conj_inner_symm ξ η := by
        rw [← minimalCoeff_star hp hp_ne hp_min, star_mul, star_star]
      re_inner_nonneg ξ :=
        (Complex.le_def.mp (minimalCoeff_nonneg hp hp_ne hp_min
          (star_mul_self_nonneg (ξ.toSub : A)))).1
      definite ξ h0 := by
        cases ξ with | mk v =>
        apply congrArg MinProjVec.mk
        apply Subtype.ext
        have hspec := minimalCoeff_spec hp_min (star (v : A) * (v : A))
        rw [h0, zero_smul] at hspec
        have hstar_mul : star (v : A) * (v : A) = 0 := by
          have hvp : (v : A) * p = (v : A) := hVp v.1 v.2
          have hpv : p * star (v : A) = star (v : A) := by
            simpa only [star_mul, hp.isSelfAdjoint.star_eq] using congrArg star hvp
          calc star (v : A) * (v : A) = (p * star (v : A)) * ((v : A) * p) := by rw [hpv, hvp]
            _ = p * (star (v : A) * (v : A)) * p := by simp only [mul_assoc]
            _ = 0 := hspec
        have hn := CStarRing.norm_star_mul_self (x := (v : A))
        rw [hstar_mul, norm_zero] at hn
        exact norm_eq_zero.mp (mul_self_eq_zero.mp hn.symm)
      add_left ξ₁ ξ₂ η := by
        change minimalCoeff hp_min (star ((ξ₁.toSub : A) + (ξ₂.toSub : A)) * (η.toSub : A)) = _
        rw [star_add, add_mul, minimalCoeff_add hp_ne hp_min]
      smul_left ξ η c := by
        change minimalCoeff hp_min (star (c • (ξ.toSub : A)) * (η.toSub : A)) = _
        rw [star_smul, smul_mul_assoc, minimalCoeff_smul hp_ne hp_min, Complex.star_def] }
  let _ : NormedAddCommGroup (MinProjVec V) := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ (MinProjVec V) := InnerProductSpace.ofCore core.toCore
  let d : ℕ := Module.finrank ℂ (MinProjVec V)
  let e : OrthonormalBasis (Fin d) ℂ (MinProjVec V) := stdOrthonormalBasis ℂ (MinProjVec V)
  let ev : Fin d → A := fun i ↦ ((e i).toSub : A)
  have hev_p (i : Fin d) : ev i * p = ev i := hVp (e i).toSub.1 (e i).toSub.2
  have hp_star_ev (i : Fin d) : p * star (ev i) = star (ev i) := by
    simpa only [star_mul, hp.isSelfAdjoint.star_eq] using congrArg star (hev_p i)
  have hev_orth (i j : Fin d) : star (ev i) * ev j = if i = j then p else 0 := by
    have hinner : ⟪e i, e j⟫_ℂ = if i = j then 1 else 0 :=
      (orthonormal_iff_ite.mp e.orthonormal) i j
    have hspec := minimalCoeff_spec hp_min (star (ev i) * ev j)
    have hcoeff : minimalCoeff hp_min (star (ev i) * ev j) = if i = j then 1 else 0 := hinner
    rw [hcoeff] at hspec
    calc star (ev i) * ev j = (p * star (ev i)) * (ev j * p) := by rw [hp_star_ev, hev_p]
      _ = p * (star (ev i) * ev j) * p := by simp only [mul_assoc]
      _ = (if i = j then (1 : ℂ) else 0) • p := hspec
      _ = if i = j then p else 0 := by split_ifs <;> simp
  let φHom : CStarMatrix (Fin d) (Fin d) ℂ →⋆ₙₐ[ℂ] A :=
    { toFun M := ∑ i : Fin d, ∑ j : Fin d, M i j • (ev i * star (ev j))
      map_zero' := by simp
      map_add' M N := by
        simp only [CStarMatrix.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' c M := by
        simp only [CStarMatrix.smul_apply, MonoidHom.id_apply, smul_eq_mul, mul_smul,
          ← Finset.smul_sum]
      map_mul' M N := by
        simp only [CStarMatrix.mul_apply]
        have hlhs : (∑ i : Fin d, ∑ j : Fin d,
            (∑ k : Fin d, M i k * N k j) • (ev i * star (ev j))) =
            ∑ i : Fin d, ∑ k : Fin d, ∑ j : Fin d,
              (M i k * N k j) • (ev i * star (ev j)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [Finset.sum_smul]
          exact Finset.sum_comm
        have hrhs : (∑ i : Fin d, ∑ k : Fin d, M i k • (ev i * star (ev k))) *
            (∑ l : Fin d, ∑ j : Fin d, N l j • (ev l * star (ev j))) =
            ∑ i : Fin d, ∑ k : Fin d, ∑ j : Fin d,
              (M i k * N k j) • (ev i * star (ev j)) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_eq_single k]
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [smul_mul_smul_comm]
            congr 1
            calc (ev i * star (ev k)) * (ev k * star (ev j))
                = ev i * (star (ev k) * ev k) * star (ev j) := by simp only [mul_assoc]
              _ = ev i * p * star (ev j) := by rw [hev_orth k k, ite_eq_left rfl]
              _ = ev i * star (ev j) := by rw [hev_p i]
          · intro l _ hlk
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            rw [smul_mul_smul_comm]
            have h0 : (ev i * star (ev k)) * (ev l * star (ev j)) = 0 := by
              calc (ev i * star (ev k)) * (ev l * star (ev j))
                  = ev i * (star (ev k) * ev l) * star (ev j) := by simp only [mul_assoc]
                _ = ev i * 0 * star (ev j) := by rw [hev_orth k l, ite_eq_right (Ne.symm hlk)]
                _ = 0 := by simp
            rw [h0, smul_zero]
          · intro hmem; exact absurd (Finset.mem_univ k) hmem
        exact hlhs.trans hrhs.symm
      map_star' M := by
        rw [star_sum]
        simp_rw [star_sum, star_smul, star_mul, star_star]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp [CStarMatrix.star_apply] }
  have hφHom_inj : Function.Injective φHom := by
    intro M N hMN
    ext i j
    have hsand := congrArg (fun z : A ↦ star (ev i) * z * ev j) hMN
    have heval (K : CStarMatrix (Fin d) (Fin d) ℂ) :
        star (ev i) * φHom K * ev j = K i j • p := by
      dsimp [φHom]
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single i]
      · rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single j]
        · rw [mul_smul_comm, smul_mul_assoc]
          congr 1
          calc star (ev i) * (ev i * star (ev j)) * ev j
              = (star (ev i) * ev i) * (star (ev j) * ev j) := by simp only [mul_assoc]
            _ = p * p := by rw [hev_orth i i, ite_eq_left rfl, hev_orth j j, ite_eq_left rfl]
            _ = p := hp.isIdempotentElem.eq
        · intro b _ hbj
          rw [mul_smul_comm, smul_mul_assoc]
          have h0 : star (ev i) * (ev i * star (ev b)) * ev j = 0 := by
            calc star (ev i) * (ev i * star (ev b)) * ev j
                = (star (ev i) * ev i) * (star (ev b) * ev j) := by simp only [mul_assoc]
              _ = (star (ev i) * ev i) * 0 := by rw [hev_orth b j, ite_eq_right hbj]
              _ = 0 := mul_zero _
          rw [h0, smul_zero]
        · intro hmem; exact absurd (Finset.mem_univ j) hmem
      · intro a _ hai
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [mul_smul_comm, smul_mul_assoc]
        have h0 : star (ev i) * (ev a * star (ev b)) * ev j = 0 := by
          calc star (ev i) * (ev a * star (ev b)) * ev j
              = (star (ev i) * ev a) * (star (ev b) * ev j) := by simp only [mul_assoc]
            _ = 0 * (star (ev b) * ev j) := by rw [hev_orth i a, ite_eq_right (Ne.symm hai)]
            _ = 0 := zero_mul _
        rw [h0, smul_zero]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    rw [heval M, heval N] at hsand
    exact minimalCoeff_unique hp_ne hsand
  let ψLin : A →ₗ[ℂ] CStarMatrix (Fin d) (Fin d) ℂ :=
    { toFun x := CStarMatrix.ofMatrix <| Matrix.of fun i j ↦
        minimalCoeff hp_min (star (ev i) * x * ev j)
      map_add' x y := by
        ext i j
        simp only [CStarMatrix.add_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
          mul_add, add_mul, minimalCoeff_add hp_ne hp_min]
      map_smul' c x := by
        ext i j
        simp only [CStarMatrix.smul_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
          RingHom.id_apply, smul_eq_mul, mul_smul_comm, smul_mul_assoc,
          minimalCoeff_smul hp_ne hp_min] }
  let minLin : A →ₗ[ℂ] ℂ :=
    { toFun := minimalCoeff hp_min
      map_add' := minimalCoeff_add hp_ne hp_min
      map_smul' c x := minimalCoeff_smul hp_ne hp_min c x }
  let ψ₀ : A →CP CStarMatrix (Fin d) (Fin d) ℂ :=
    { toLinearMap := ψLin
      map_cstarMatrix_nonneg' := fun k M hM ↦ by
        rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
        intro W
        rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
        intro v
        let w : Fin k → Fin d → ℂ := fun a r ↦ ∑ i : Fin d, (W a) r i * v i
        let z : Fin k → A := fun a ↦ ∑ r : Fin d, w a r • ev r
        have hsum_eq : (∑ i : Fin d, ∑ j : Fin d,
              star (v i) * (∑ a : Fin k, ∑ b : Fin k,
                star (W a) * M.map ψLin a b * W b) i j * v j) =
            minLin (∑ a : Fin k, ∑ b : Fin k, star (z a) * M a b * z b) := by
          have hright : minLin (∑ a : Fin k, ∑ b : Fin k, star (z a) * M a b * z b) =
              ∑ a : Fin k, ∑ b : Fin k, ∑ r : Fin d, ∑ s : Fin d,
                star (w a r) * minLin (star (ev r) * M a b * ev s) * w b s := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [map_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            have hexp : star (z a) * M a b * z b =
                ∑ r : Fin d, ∑ s : Fin d,
                  (star (w a r) * w b s) • (star (ev r) * M a b * ev s) := by
              dsimp [z]
              rw [star_sum, Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]; rfl
            rw [hexp, map_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [map_sum]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [map_smul, smul_eq_mul]; ring
          rw [hright]
          have hL : (∑ i : Fin d, ∑ j : Fin d,
                star (v i) * (∑ a : Fin k, ∑ b : Fin k,
                  star (W a) * M.map ψLin a b * W b) i j * v j) =
              ∑ i : Fin d, ∑ j : Fin d, ∑ a : Fin k, ∑ b : Fin k, ∑ s : Fin d, ∑ r : Fin d,
                star ((W a) r i * v i) * minLin (star (ev r) * M a b * ev s) *
                  ((W b) s j * v j) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [CStarMatrix.sum_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply,
              CStarMatrix.map_apply, ψLin, LinearMap.coe_mk, AddHom.coe_mk,
              CStarMatrix.ofMatrix_apply, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
              Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
            change star (v i) * (star ((W a) r i) * minLin (star (ev r) * M a b * ev s) *
              (W b) s j) * v j = _
            rw [star_mul]; ring
          have hR : (∑ a : Fin k, ∑ b : Fin k, ∑ r : Fin d, ∑ s : Fin d,
                star (w a r) * minLin (star (ev r) * M a b * ev s) * w b s) =
              ∑ a : Fin k, ∑ b : Fin k, ∑ r : Fin d, ∑ s : Fin d, ∑ i : Fin d, ∑ j : Fin d,
                star ((W a) r i * v i) * minLin (star (ev r) * M a b * ev s) *
                  ((W b) s j * v j) := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
              Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
            have hsw : star (w a r) = ∑ i : Fin d, star ((W a) r i * v i) := star_sum ..
            rw [hsw, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
          rw [hL, hR]
          let f : Fin d → Fin d → Fin k → Fin k → Fin d → Fin d → ℂ := fun i j a b r s ↦
            star ((W a) r i * v i) * minLin (star (ev r) * M a b * ev s) * ((W b) s j * v j)
          change (∑ i, ∑ j, ∑ a, ∑ b, ∑ s, ∑ r, f i j a b r s) =
            ∑ a, ∑ b, ∑ r, ∑ s, ∑ i, ∑ j, f i j a b r s
          calc (∑ i, ∑ j, ∑ a, ∑ b, ∑ s, ∑ r, f i j a b r s)
              = ∑ i, ∑ j, ∑ a, ∑ b, ∑ r, ∑ s, f i j a b r s := by
                refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
                  Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
            _ = ∑ a, ∑ b, ∑ r, ∑ s, ∑ i, ∑ j, f i j a b r s := by
                trans (∑ i, ∑ a, ∑ b, ∑ r, ∑ s, ∑ j, f i j a b r s)
                · refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun a _ ↦ ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun b _ ↦ ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
                · rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun a _ ↦ ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun b _ ↦ ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
        rw [hsum_eq]
        exact minimalCoeff_nonneg hp hp_ne hp_min
          (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hM z) }
  let q : A := ∑ i : Fin d, ev i * star (ev i)
  have hq_proj : IsStarProjection q := by
    rw [isStarProjection_iff]
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem]
      dsimp [q]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · calc (ev i * star (ev i)) * (ev i * star (ev i))
            = ev i * (star (ev i) * ev i) * star (ev i) := by simp only [mul_assoc]
          _ = ev i * p * star (ev i) := by rw [hev_orth i i, ite_eq_left rfl]
          _ = ev i * star (ev i) := by rw [hev_p i]
      · intro j _ hji
        calc (ev i * star (ev i)) * (ev j * star (ev j))
            = ev i * (star (ev i) * ev j) * star (ev j) := by simp only [mul_assoc]
          _ = ev i * 0 * star (ev j) := by rw [hev_orth i j, ite_eq_right (Ne.symm hji)]
          _ = 0 := by simp
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    · rw [IsSelfAdjoint]
      dsimp [q]
      rw [star_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [star_mul, star_star]
  have hq_norm : ‖q‖ ≤ 1 := by
    have hsq : ‖q‖ * ‖q‖ = ‖q‖ := by
      rw [← CStarRing.norm_star_mul_self, hq_proj.isSelfAdjoint.star_eq,
        hq_proj.isIdempotentElem.eq]
    nlinarith [norm_nonneg q]
  have hφψ_eq (x : A) : φHom (ψ₀ x) = q * x * q := by
    have hpxp (i j : Fin d) :
        minimalCoeff hp_min (star (ev i) * x * ev j) • (ev i * star (ev j)) =
          (ev i * star (ev i)) * x * (ev j * star (ev j)) := by
      calc minimalCoeff hp_min (star (ev i) * x * ev j) • (ev i * star (ev j))
          = ev i * (minimalCoeff hp_min (star (ev i) * x * ev j) • p) * star (ev j) := by
            rw [mul_smul_comm, smul_mul_assoc, hev_p i]
        _ = ev i * (p * (star (ev i) * x * ev j) * p) * star (ev j) := by
            rw [← minimalCoeff_spec hp_min]
        _ = ev i * (p * star (ev i)) * x * (ev j * p) * star (ev j) := by simp only [mul_assoc]
        _ = (ev i * star (ev i)) * x * (ev j * star (ev j)) := by
            rw [hp_star_ev i, hev_p j]; simp only [mul_assoc]
    calc φHom (ψ₀ x)
        = ∑ i : Fin d, ∑ j : Fin d,
            minimalCoeff hp_min (star (ev i) * x * ev j) • (ev i * star (ev j)) := rfl
      _ = ∑ i : Fin d, ∑ j : Fin d, (ev i * star (ev i)) * x * (ev j * star (ev j)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hpxp i j
      _ = ∑ i : Fin d, ((ev i * star (ev i)) * x) * q :=
          Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm
      _ = q * x * q := by
          rw [← Finset.sum_mul]; exact congrArg (· * q) (Finset.sum_mul ..).symm
  have hψ₀_contr : ψ₀.IsContractive := by
    intro x
    rw [← NonUnitalStarAlgHom.norm_map φHom hφHom_inj (ψ₀ x), hφψ_eq x]
    calc ‖q * x * q‖ ≤ ‖q‖ * ‖x‖ * ‖q‖ := norm_mul₃_le
      _ ≤ 1 * ‖x‖ * 1 := by gcongr
      _ = ‖x‖ := by ring
  let φ₀ : CStarMatrix (Fin d) (Fin d) ℂ →CP A :=
    CompletelyPositiveMap.ofNonUnitalStarAlgHom φHom
  have hq_fix (v : A) (hv : v ∈ V) : q * v = v := by
    let v' : MinProjVec V := ⟨⟨v, hv⟩⟩
    have hrep : v = ∑ i : Fin d, (e.repr v').ofLp i • ev i := by
      have h1 := congrArg (fun w : MinProjVec V ↦ ((minProjVecEquiv V w : V) : A)) (e.sum_repr v')
      rw [map_sum, Submodule.coe_sum] at h1
      exact h1.symm
    conv_lhs => rw [hrep]
    dsimp [q]
    rw [Finset.mul_sum]
    conv_rhs => rw [hrep]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_smul_comm, Finset.sum_mul, Finset.sum_eq_single j]
    · congr 1
      calc (ev j * star (ev j)) * ev j = ev j * (star (ev j) * ev j) := by simp only [mul_assoc]
        _ = ev j * p := by rw [hev_orth j j, ite_eq_left rfl]
        _ = ev j := hev_p j
    · intro i _ hij
      calc (ev i * star (ev i)) * ev j = ev i * (star (ev i) * ev j) := by simp only [mul_assoc]
        _ = ev i * 0 := by rw [hev_orth i j, ite_eq_right hij]
        _ = 0 := mul_zero _
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  have hq_fix_star (v : A) (hv : v ∈ V) : star v * q = star v := by
    simpa only [star_mul, hq_proj.isSelfAdjoint.star_eq] using congrArg star (hq_fix v hv)
  refine ⟨d, ψ₀, φ₀, hψ₀_contr,
    CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom φHom,
    CompletelyPositiveMap.isOrderZero_ofNonUnitalStarAlgHom φHom, fun x hx ↦ ?_⟩
  let y : A := ∑ j : Fin (k_of x), (u_of x j * p) * star (v_of x j * p)
  have hqyq : q * y * q = y := by
    have heach (j : Fin (k_of x)) :
        q * ((u_of x j * p) * star (v_of x j * p)) * q = (u_of x j * p) * star (v_of x j * p) := by
      have hu_mem : u_of x j * p ∈ V :=
        Submodule.subset_span (Set.mem_biUnion hx (Or.inl ⟨j, rfl⟩))
      have hv_mem : v_of x j * p ∈ V :=
        Submodule.subset_span (Set.mem_biUnion hx (Or.inr ⟨j, rfl⟩))
      calc q * ((u_of x j * p) * star (v_of x j * p)) * q
          = (q * (u_of x j * p)) * (star (v_of x j * p) * q) := by simp only [mul_assoc]
        _ = (u_of x j * p) * star (v_of x j * p) := by rw [hq_fix _ hu_mem, hq_fix_star _ hv_mem]
    calc q * y * q
        = (∑ j : Fin (k_of x), q * ((u_of x j * p) * star (v_of x j * p))) * q := by
          dsimp [y]
          rw [Finset.mul_sum Finset.univ (fun j ↦ (u_of x j * p) * star (v_of x j * p)) q]
      _ = ∑ j : Fin (k_of x), q * ((u_of x j * p) * star (v_of x j * p)) * q := by
          rw [Finset.sum_mul Finset.univ (fun j ↦ q * ((u_of x j * p) * star (v_of x j * p))) q]
      _ = y := Finset.sum_congr rfl fun j _ ↦ heach j
  have hxy_lt : ‖x - y‖ < ε / 2 := h_of x
  rw [show φ₀ (ψ₀ x) = q * x * q from hφψ_eq x,
    show x - q * x * q = (x - y) - q * (x - y) * q by rw [mul_sub, sub_mul, hqyq]; abel]
  calc ‖(x - y) - q * (x - y) * q‖
      ≤ ‖x - y‖ + ‖q * (x - y) * q‖ := norm_sub_le _ _
    _ ≤ ‖x - y‖ + ‖q‖ * ‖x - y‖ * ‖q‖ := add_le_add le_rfl norm_mul₃_le
    _ ≤ ‖x - y‖ + 1 * ‖x - y‖ * 1 := by gcongr
    _ < ε := by linarith

/-- Every elementary simple $C^*$-algebra has $\mathrm{T}^2\mathrm{dim}_{\mathrm{nuc}}(A) \le n$
for every $n \in \mathbb{N}$ (even with zero Cuntz error term $x' = 0$). -/
theorem hasSecondTracialNuclearDimensionLe_of_elementary_simple
    (hsimp : CStarAlgebra.IsSimpleCStarAlgebra A) (helem : ¬ IsNonElementarySimple A) (n : ℕ) :
    HasSecondTracialNuclearDimensionLe A n := by
  obtain ⟨p, hp, hp_ne, hp_min⟩ := exists_minimal_proj_of_not_isNonElementarySimple hsimp helem
  intro ℱ _hℱ ε hε a _ha _ha_ne
  obtain ⟨d, ψ₀, φ₀, hψ₀, hφ₀, hφ₀_oz, happrox⟩ :=
    exists_matrix_unit_approx_of_minimal_proj hsimp hp hp_ne hp_min ℱ hε
  let m : Fin (n + 1) → ℕ := Fin.cases 1 (fun _ ↦ 0)
  let c : ∀ i : Fin (n + 1), Fin (m i) → ℕ :=
    Fin.cases (motive := fun i ↦ Fin (m i) → ℕ) (fun _ ↦ d) (fun _ ↦ Fin.elim0)
  let e0 : CStarMatrix (Fin d) (Fin d) ℂ ≃⋆ₐ[ℂ] CStarMatrix.MultiMatrixCStar (c 0) :=
    { toFun M := fun _ ↦ M
      invFun f := f ⟨0, Nat.zero_lt_one⟩
      left_inv _ := rfl
      right_inv f := funext fun j ↦ by fin_cases j; rfl
      map_mul' _ _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      map_star' _ := rfl }
  let ψ : ∀ i : Fin (n + 1), A →CP CStarMatrix.MultiMatrixCStar (c i) :=
    Fin.cases (motive := fun i ↦ A →CP CStarMatrix.MultiMatrixCStar (c i))
      ((CompletelyPositiveMap.ofNonUnitalStarAlgHom e0.toNonUnitalStarAlgHom).comp ψ₀)
      (fun _ ↦ 0)
  let φ : ∀ i : Fin (n + 1), CStarMatrix.MultiMatrixCStar (c i) →CP A :=
    Fin.cases (motive := fun i ↦ CStarMatrix.MultiMatrixCStar (c i) →CP A)
      (φ₀.comp (CompletelyPositiveMap.ofNonUnitalStarAlgHom e0.symm.toNonUnitalStarAlgHom))
      (fun _ ↦ 0)
  refine ⟨m, c, ψ, φ, ?_, ?_, ?_⟩
  · intro x
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact ((CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom _).comp hψ₀) x
    · simp only [ψ, Fin.cases_succ, CompletelyPositiveMap.zero_apply, norm_zero, norm_nonneg]
  · intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact ⟨hφ₀.comp (CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom _),
        hφ₀_oz.comp_ofNonUnitalStarAlgHom _⟩
    · exact ⟨CompletelyPositiveMap.isContractive_zero, CompletelyPositiveMap.isOrderZero_zero⟩
  · intro x hx
    refine ⟨0, le_rfl, CStarAlgebra.cuntzSubequiv_zero_left a, ?_⟩
    have hsum : (∑ i : Fin (n + 1), φ i (ψ i x)) = φ₀ (ψ₀ x) := by
      rw [Fin.sum_univ_succ]
      simp only [φ, ψ, Fin.cases_zero, Fin.cases_succ, CompletelyPositiveMap.zero_apply,
        Finset.sum_const_zero, add_zero, CompletelyPositiveMap.comp_apply,
        CompletelyPositiveMap.ofNonUnitalStarAlgHom_apply]
      rfl
    rw [sub_zero, hsum]
    exact happrox x hx

end ElementarySimple

/-! ### Permanence of $\mathrm{T}^2\mathrm{dim}_{\mathrm{nuc}} \le n$ under $\mathrm{gTA}\Omega$
(Theorem 3.3) -/

section Theorem33

private lemma exists_inr_eq_one_sub_sqrt_conj {A : Type*} [NonUnitalCStarAlgebra A] (g a : A) :
    ∃ z : A, (z : Unitization ℂ A) =
      CFC.sqrt (1 - (g : Unitization ℂ A)) * (a : Unitization ℂ A) *
        CFC.sqrt (1 - (g : Unitization ℂ A)) := by
  let _ : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing _
  let w : Unitization ℂ A :=
    CFC.sqrt (1 - (g : Unitization ℂ A)) * (a : Unitization ℂ A) *
      CFC.sqrt (1 - (g : Unitization ℂ A))
  refine ⟨w.toProd.2, ?_⟩
  apply Unitization.ext
  · simp [w]
  · rw [Unitization.snd_inr]

private lemma norm_one_sub_sqrt_le_one {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {g : A} (hg : 0 ≤ g) (hg1 : ‖g‖ ≤ 1) :
    let _ : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder _
    let _ : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing _
    0 ≤ (1 : Unitization ℂ A) - (g : Unitization ℂ A) ∧
      ‖(1 : Unitization ℂ A) - (g : Unitization ℂ A)‖ ≤ 1 ∧
      ‖CFC.sqrt ((1 : Unitization ℂ A) - (g : Unitization ℂ A))‖ ≤ 1 := by
  let _ : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing _
  have hg_le : (g : Unitization ℂ A) ≤ 1 := by
    have h1 := (hg.isSelfAdjoint.inr ℂ).le_algebraMap_norm_self
    rw [Algebra.algebraMap_eq_smul_one, Unitization.norm_inr] at h1
    exact h1.trans ((smul_le_smul_of_nonneg_right hg1 zero_le_one).trans_eq (one_smul ℝ 1))
  have h1g_nn : 0 ≤ (1 : Unitization ℂ A) - (g : Unitization ℂ A) := sub_nonneg.mpr hg_le
  have h1g_le : (1 : Unitization ℂ A) - (g : Unitization ℂ A) ≤ 1 :=
    sub_le_self 1 (Unitization.inr_nonneg_iff.mpr hg)
  have h1g_norm : ‖(1 : Unitization ℂ A) - (g : Unitization ℂ A)‖ ≤ 1 := by
    refine (CStarAlgebra.norm_le_norm_of_le_of_nonneg h1g_le h1g_nn).trans ?_
    have hsq : ‖(1 : Unitization ℂ A)‖ * ‖(1 : Unitization ℂ A)‖ = ‖(1 : Unitization ℂ A)‖ := by
      rw [← CStarRing.norm_star_mul_self, star_one, mul_one]
    nlinarith [norm_nonneg (1 : Unitization ℂ A)]
  have hsqrt_norm : ‖CFC.sqrt ((1 : Unitization ℂ A) - (g : Unitization ℂ A))‖ ≤ 1 := by
    have hsq : ‖CFC.sqrt ((1 : Unitization ℂ A) - (g : Unitization ℂ A))‖ ^ 2 ≤ 1 := by
      rw [sq, ← CStarRing.norm_star_mul_self,
        (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ h1g_nn]
      exact h1g_norm
    nlinarith [norm_nonneg (CFC.sqrt ((1 : Unitization ℂ A) - (g : Unitization ℂ A)))]
  exact ⟨h1g_nn, h1g_norm, hsqrt_norm⟩

private lemma norm_sqrt_le_one_of_norm_le_one {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {g : A} (hg : 0 ≤ g) (hg1 : ‖g‖ ≤ 1) :
    ‖CFC.sqrt g‖ ≤ 1 := by
  have hsq : ‖CFC.sqrt g‖ ^ 2 ≤ 1 := by
    rw [sq, ← CStarRing.norm_star_mul_self, (CFC.sqrt_nonneg g).isSelfAdjoint.star_eq,
      CFC.sqrt_mul_sqrt_self g hg]
    exact hg1
  nlinarith [norm_nonneg (CFC.sqrt g)]

private lemma norm_sqrt_conj_ge_norm_conj {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {g b : A} (hg : 0 ≤ g) (hg1 : ‖g‖ ≤ 1) :
    ‖g * b * g‖ ≤ ‖CFC.sqrt g * b * CFC.sqrt g‖ := by
  have hsq : g = CFC.sqrt g * CFC.sqrt g := (CFC.sqrt_mul_sqrt_self g hg).symm
  have hsg : ‖CFC.sqrt g‖ ≤ 1 := norm_sqrt_le_one_of_norm_le_one hg hg1
  calc ‖g * b * g‖
      = ‖CFC.sqrt g * (CFC.sqrt g * b * CFC.sqrt g) * CFC.sqrt g‖ := by
        conv_lhs => rw [hsq]
        congr 1; simp only [mul_assoc]
    _ ≤ ‖CFC.sqrt g‖ * ‖CFC.sqrt g * b * CFC.sqrt g‖ * ‖CFC.sqrt g‖ := norm_mul₃_le
    _ ≤ 1 * ‖CFC.sqrt g * b * CFC.sqrt g‖ * 1 := by gcongr
    _ = ‖CFC.sqrt g * b * CFC.sqrt g‖ := by ring

private lemma norm_cutDown_ge_norm_sub {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {x : A} (hx : 0 ≤ x) {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖x‖ - δ ≤ ‖CStarAlgebra.cutDown δ x‖ := by
  have htri : ‖x‖ ≤ ‖CStarAlgebra.cutDown δ x‖ + ‖CStarAlgebra.cutDown δ x - x‖ := by
    calc ‖x‖ = ‖CStarAlgebra.cutDown δ x - (CStarAlgebra.cutDown δ x - x)‖ := by abel_nf
      _ ≤ ‖CStarAlgebra.cutDown δ x‖ + ‖CStarAlgebra.cutDown δ x - x‖ := norm_sub_le _ _
  linarith [CStarAlgebra.norm_cutDown_sub_self_le hx hδ]

private lemma exists_pos_approx_in_subalgebra {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (B : NonUnitalStarSubalgebra ℂ A) [IsClosed (B : Set A)]
    {x : A} (hx : 0 ≤ x) {δ : ℝ} (happrox : ApproxMemSubalgebra x δ (B : Set A)) :
    ∃ b : B, 0 ≤ b ∧ ‖x - (b : A)‖ < 2 * δ := by
  obtain ⟨w, hwB, hxw⟩ := happrox
  let s : A := (1 / 2 : ℝ) • (w + star w)
  have hsB : s ∈ B := by
    change (1 / 2 : ℝ) • (w + star w) ∈ B
    rw [← Complex.coe_smul]; exact B.smul_mem _ (B.add_mem hwB (B.star_mem' hwB))
  have hs_sa : IsSelfAdjoint s := by
    rw [IsSelfAdjoint, star_smul, star_trivial, star_add, star_star, add_comm]
  have hxs : ‖x - s‖ < δ := by
    have heq : x - s = (1 / 2 : ℝ) • (x - w) + (1 / 2 : ℝ) • star (x - w) := by
      dsimp [s]; rw [star_sub, hx.isSelfAdjoint.star_eq, ← smul_add, sub_add_sub_comm, smul_sub]
      rw [show (1 / 2 : ℝ) • (x + x) = x by rw [← two_smul ℝ x, smul_smul]; norm_num]
    rw [heq]
    calc ‖(1 / 2 : ℝ) • (x - w) + (1 / 2 : ℝ) • star (x - w)‖
        ≤ ‖(1 / 2 : ℝ) • (x - w)‖ + ‖(1 / 2 : ℝ) • star (x - w)‖ := norm_add_le _ _
      _ = (1 / 2 : ℝ) * ‖x - w‖ + (1 / 2 : ℝ) * ‖x - w‖ := by
          simp only [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), norm_star]
      _ < δ := by linarith
  let bA : A := cfcₙ (fun t : ℝ ↦ max t 0) s
  have hbA_mem : bA ∈ B := cfcₙ_mem (fun t : ℝ ↦ max t 0) hsB
  have hbA_nn : 0 ≤ bA := cfcₙ_nonneg fun _ _ ↦ le_max_right _ _
  have hsbA : ‖s - bA‖ ≤ ‖x - s‖ := by
    have hdiff : s - bA = cfcₙ (fun t : ℝ ↦ t - max t 0) s := by
      dsimp [bA]
      rw [cfcₙ_sub (fun t : ℝ ↦ t) (fun t : ℝ ↦ max t 0) s continuousOn_id rfl
        (continuous_id.max continuous_const).continuousOn (max_self 0), cfcₙ_id' ℝ s hs_sa]
    rw [hdiff]
    refine norm_cfcₙ_le fun t ht ↦ ?_
    by_cases ht0 : 0 ≤ t
    · rw [max_eq_left ht0, sub_self, norm_zero]; exact norm_nonneg _
    · push Not at ht0
      rw [max_eq_right ht0.le, sub_zero, Real.norm_eq_abs, abs_of_neg ht0]
      let _ : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder _
      let _ : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing _
      have hspec_le : -‖x - s‖ ≤ t := by
        have h1 := ((hx.isSelfAdjoint.sub hs_sa).inr ℂ).le_algebraMap_norm_self
        rw [Algebra.algebraMap_eq_smul_one, Unitization.norm_inr, Unitization.inr_sub] at h1
        have hle_s : -(‖x - s‖ • (1 : Unitization ℂ A)) ≤ (s : Unitization ℂ A) := by
          have hx0 : (0 : Unitization ℂ A) ≤ (x : Unitization ℂ A) :=
            Unitization.inr_nonneg_iff.mpr hx
          have h3 : (x : Unitization ℂ A) - ‖x - s‖ • (1 : Unitization ℂ A) ≤
              (s : Unitization ℂ A) :=
            sub_le_iff_le_add.mpr ((sub_le_iff_le_add.mp h1).trans_eq (add_comm _ _))
          calc -(‖x - s‖ • (1 : Unitization ℂ A))
              = 0 - ‖x - s‖ • (1 : Unitization ℂ A) := (zero_sub _).symm
            _ ≤ (x : Unitization ℂ A) - ‖x - s‖ • (1 : Unitization ℂ A) := sub_le_sub_right hx0 _
            _ ≤ (s : Unitization ℂ A) := h3
        have hspec_s : t ∈ spectrum ℝ (s : Unitization ℂ A) := by
          rwa [← Unitization.quasispectrum_eq_spectrum_inr' ℝ ℂ s]
        have hle_cfc : cfc (fun _ : ℝ ↦ -‖x - s‖) (s : Unitization ℂ A) ≤
            cfc (fun r : ℝ ↦ r) (s : Unitization ℂ A) := by
          rw [cfc_const (-‖x - s‖) _ (hs_sa.inr ℂ), cfc_id' ℝ _ (hs_sa.inr ℂ),
            Algebra.algebraMap_eq_smul_one, neg_smul]
          exact hle_s
        exact (cfc_le_iff (fun _ : ℝ ↦ -‖x - s‖) (fun r : ℝ ↦ r) (s : Unitization ℂ A)
          continuousOn_const continuousOn_id (hs_sa.inr ℂ)).mp hle_cfc t hspec_s
      linarith
  refine ⟨⟨bA, hbA_mem⟩, hbA_nn, ?_⟩
  calc ‖x - bA‖ = ‖(x - s) + (s - bA)‖ := by abel_nf
    _ ≤ ‖x - s‖ + ‖s - bA‖ := norm_add_le _ _
    _ ≤ ‖x - s‖ + ‖x - s‖ := add_le_add le_rfl hsbA
    _ < 2 * δ := by linarith

/-- **Theorem 3.3 (`\label{thm:3.3}`, Elliott–Fan–Fang)**: let $\Omega$ be a class of nuclear
$C^*$-algebras with second-type tracial nuclear dimension at most $n$. Then
$\mathrm{T}^2\mathrm{dim}_{\mathrm{nuc}}(A) \le n$ for every simple $C^*$-algebra
$A \in \mathrm{gTA}\Omega$. -/
theorem hasSecondTracialNuclearDimensionLe_of_inGTA (Ω : NonUnitalCStarClass.{u}) (n : ℕ)
    (hΩ_nuc : ∀ (D : Type u) [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D],
      Ω D → CStarAlgebra.IsNuclearCStarAlgebra D)
    (hΩ_dim : ∀ (D : Type u) [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D],
      Ω D → HasSecondTracialNuclearDimensionLe D n)
    (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hA : InGTA Ω A) :
    HasSecondTracialNuclearDimensionLe A n := by
  by_cases hne : IsNonElementarySimple A
  · classical
    intro ℱ hℱ ε hε b hb hb_ne
    let _ : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder _
    let _ : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing _
    obtain ⟨b₁, b₂, hb₁_nn, _hb₁_norm, hb₂_nn, hb₂_norm, hb₁₂, hb₁₂_eq, hsum_b⟩ :=
      exists_orth_cuntzEquiv_of_isNonElementarySimple hne hb hb_ne
    let s : A := ∑ x ∈ ℱ, x
    have hs_nn : 0 ≤ s := Finset.sum_nonneg fun x hx ↦ hℱ x hx
    let y : A := CFC.sqrt s
    have hy_nn : 0 ≤ y := CFC.sqrt_nonneg s
    have hy_sq : y * y = s := CFC.sqrt_mul_sqrt_self s hs_nn
    let M : ℝ := 1 + ‖b₂‖ + ‖y‖ + ‖s‖ + ∑ x ∈ ℱ, ‖x‖
    have hM_ge_one : 1 ≤ M := by
      have h4 : 0 ≤ ∑ x ∈ ℱ, ‖x‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith [norm_nonneg b₂, norm_nonneg y, norm_nonneg s]
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge_one
    let ε₀ : ℝ := min (1 / 10) (ε / (12 * ((n : ℝ) + 2)))
    have hε₀ : 0 < ε₀ := by positivity
    have hε₀_le_tenth : ε₀ ≤ 1 / 10 := min_le_left _ _
    have hε₀_le : ε₀ ≤ ε / (12 * ((n : ℝ) + 2)) := min_le_right _ _
    let η : ℝ := ε₀ / (8 * M)
    have hη : 0 < η := by positivity
    obtain ⟨δ₁, hδ₁, hcomm_sqrt⟩ := exists_delta_norm_cfcₙ_comm_lt hM_pos
      (f := Real.sqrt) Real.continuous_sqrt.continuousOn Real.sqrt_zero hη
    obtain ⟨δ₂, hδ₂, hcomm_1sub⟩ := exists_delta_norm_cfc_comm_lt hM_pos
      (f := fun t : ℝ ↦ Real.sqrt (1 - t))
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn hη
    let ε' : ℝ := min (min (ε₀ / 4) η) (min δ₁ δ₂)
    have hε' : 0 < ε' := by positivity
    have hε'_le_ε₀ : ε' ≤ ε₀ / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have hε'_le_η : ε' ≤ η := (min_le_left _ _).trans (min_le_right _ _)
    have hε'_le_δ₁ : ε' ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
    have hε'_le_δ₂ : ε' ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
    let H : Finset A := insert b₂ (insert y ℱ)
    have hb₂_ne : b₂ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hb₂_norm
      norm_num at hb₂_norm
    obtain ⟨B, hB_closed, g, hB_Ω, hgB, hg_nn, hg_norm, hcomm_g, happrox_g, hcut_y_b₂, hgb₂g⟩ :=
      hA.2 ε' hε' H b₂ y hb₂_nn hb₂_ne hy_nn
    have hcut_y : CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown ε' (y * y - y * g * y)) b₁ :=
      hcut_y_b₂.trans hb₁₂_eq.2
    let _ : IsClosed (B : Set A) := hB_closed
    let _ : CStarAlgebra.IsNuclearCStarAlgebra B := hΩ_nuc B hB_Ω
    have hB_dim : HasSecondTracialNuclearDimensionLe B n := hΩ_dim B hB_Ω
    let valHom : B →⋆ₙₐ[ℂ] A :=
      { toFun := Subtype.val
        map_mul' _ _ := rfl
        map_zero' := rfl
        map_add' _ _ := rfl
        map_smul' _ _ := rfl
        map_star' _ := rfl }
    let sg : A := CFC.sqrt g
    have hsg_nn : 0 ≤ sg := CFC.sqrt_nonneg g
    have hsg_sa : IsSelfAdjoint sg := hsg_nn.isSelfAdjoint
    have hsg_sq : sg * sg = g := CFC.sqrt_mul_sqrt_self g hg_nn
    have hsg_norm : ‖sg‖ ≤ 1 := norm_sqrt_le_one_of_norm_le_one hg_nn hg_norm
    have hsg_mem : sg ∈ B := cfcₙ_nnreal_mem NNReal.sqrt hgB
    have hsg_eq_real : sg = cfcₙ Real.sqrt g := CFC.sqrt_eq_real_sqrt g hg_nn
    obtain ⟨h1g_nn, _h1g_norm, h1g_sqrt_norm⟩ := norm_one_sub_sqrt_le_one hg_nn hg_norm
    let s1g : Unitization ℂ A := CFC.sqrt ((1 : Unitization ℂ A) - (g : Unitization ℂ A))
    have hs1g_sa : IsSelfAdjoint s1g := (CFC.sqrt_nonneg _).isSelfAdjoint
    have hs1g_sq : s1g * s1g = 1 - (g : Unitization ℂ A) := CFC.sqrt_mul_sqrt_self _ h1g_nn
    have hs1g_cfc : s1g = cfc (fun t : ℝ ↦ Real.sqrt (1 - t)) (g : Unitization ℂ A) := by
      have h1 : (1 : Unitization ℂ A) - (g : Unitization ℂ A) =
          cfc (fun t : ℝ ↦ (1 : ℝ) - t) (g : Unitization ℂ A) := by
        rw [cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun t : ℝ ↦ t) (g : Unitization ℂ A)
          continuousOn_const continuousOn_id, cfc_const (1 : ℝ) _ (hg_nn.isSelfAdjoint.inr ℂ),
          cfc_id' ℝ _ (hg_nn.isSelfAdjoint.inr ℂ), map_one]
      dsimp [s1g]
      rw [CFC.sqrt_eq_real_sqrt _ h1g_nn,
        cfcₙ_eq_cfc (hf := Real.continuous_sqrt.continuousOn) (hf0 := Real.sqrt_zero), h1]
      exact (cfc_comp Real.sqrt (fun t : ℝ ↦ (1 : ℝ) - t) (g : Unitization ℂ A)
        (hg_nn.isSelfAdjoint.inr ℂ) Real.continuous_sqrt.continuousOn
        (continuous_const.sub continuous_id).continuousOn).symm
    have hnorm_in_H (x : A) (hx : x ∈ H) : ‖x‖ ≤ M := by
      have h3 : 0 ≤ ∑ z ∈ ℱ, ‖z‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      rcases (by simpa [H] using hx : x = b₂ ∨ x = y ∨ x ∈ ℱ) with hxb | hxy | hxF
      · rw [hxb]; dsimp [M]; linarith [norm_nonneg b₂, norm_nonneg y, norm_nonneg s]
      · rw [hxy]; dsimp [M]; linarith [norm_nonneg b₂, norm_nonneg y, norm_nonneg s]
      · have hle : ‖x‖ ≤ ∑ z ∈ ℱ, ‖z‖ :=
          Finset.single_le_sum (f := fun z : A ↦ ‖z‖) (fun z _ ↦ norm_nonneg z) hxF
        dsimp [M]; linarith [norm_nonneg b₂, norm_nonneg y, norm_nonneg s]
    have hcomm_sg (x : A) (hx : x ∈ H) : ‖sg * x - x * sg‖ < η := by
      rw [hsg_eq_real]
      exact hcomm_sqrt hg_nn.isSelfAdjoint (hg_norm.trans hM_ge_one) (hnorm_in_H x hx)
        (by rw [norm_sub_rev]; exact (hcomm_g x hx).trans_le hε'_le_δ₁)
    have hcomm_s1g (x : A) (hx : x ∈ H) :
        ‖s1g * (x : Unitization ℂ A) - (x : Unitization ℂ A) * s1g‖ < η := by
      rw [hs1g_cfc]
      have hgx : ‖(g : Unitization ℂ A) * (x : Unitization ℂ A) -
          (x : Unitization ℂ A) * (g : Unitization ℂ A)‖ < δ₂ := by
        rw [← Unitization.inr_mul, ← Unitization.inr_mul, ← Unitization.inr_sub,
          Unitization.norm_inr, norm_sub_rev]
        exact (hcomm_g x hx).trans_le hε'_le_δ₂
      exact hcomm_1sub (hg_nn.isSelfAdjoint.inr ℂ)
        ((Unitization.norm_inr g).le.trans (hg_norm.trans hM_ge_one))
        ((Unitization.norm_inr x).le.trans (hnorm_in_H x hx)) hgx
    have happrox_sg_conj (x : A) (hx : x ∈ H) (hx_nn : 0 ≤ x) :
        ∃ x' : B, 0 ≤ x' ∧ ‖sg * x * sg - (x' : A)‖ < ε₀ / 2 := by
      obtain ⟨w, hwB, hgx_w⟩ := (happrox_g x hx).1
      have hclose : ‖sg * x * sg - w‖ < ε₀ / 4 := by
        have hdiff : sg * x * sg - w = sg * (x * sg - sg * x) + (g * x - w) := by
          rw [mul_sub, ← mul_assoc (sg : A) sg x, hsg_sq, mul_assoc]; abel
        rw [hdiff]
        have hcomm_rev : ‖x * sg - sg * x‖ < η := by rw [norm_sub_rev]; exact hcomm_sg x hx
        have h1 : ‖sg * (x * sg - sg * x)‖ ≤ η :=
          (norm_mul_le _ _).trans ((mul_le_mul hsg_norm hcomm_rev.le (norm_nonneg _)
            zero_le_one).trans_eq (one_mul η))
        have hη_le : η ≤ ε₀ / 8 := div_le_div_of_nonneg_left hε₀.le (by positivity) (by linarith)
        calc ‖sg * (x * sg - sg * x) + (g * x - w)‖
            ≤ ‖sg * (x * sg - sg * x)‖ + ‖g * x - w‖ := norm_add_le _ _
          _ < η + ε' := add_lt_add_of_le_of_lt h1 hgx_w
          _ ≤ ε₀ / 8 + ε₀ / 8 := add_le_add hη_le (hε'_le_η.trans hη_le)
          _ = ε₀ / 4 := by ring
      obtain ⟨x', hx'_nn, hx'_dist⟩ := exists_pos_approx_in_subalgebra B
        (hsg_sa.conjugate_nonneg hx_nn)
        (show ApproxMemSubalgebra (sg * x * sg) (ε₀ / 4) (B : Set A) from ⟨w, hwB, hclose⟩)
      exact ⟨x', hx'_nn, hx'_dist.trans_eq (by ring)⟩
    have hb₂_mem_H : b₂ ∈ H := Finset.mem_insert_self b₂ _
    have hy_mem_H : y ∈ H := Finset.mem_insert_of_mem (Finset.mem_insert_self y _)
    obtain ⟨b₂', hb₂'_nn, hb₂'_dist⟩ := happrox_sg_conj b₂ hb₂_mem_H hb₂_nn
    have happrox_F (x : A) :
        ∃ x' : B, (x ∈ ℱ → 0 ≤ x' ∧ ‖sg * x * sg - (x' : A)‖ < ε₀ / 2) := by
      by_cases hx : x ∈ ℱ
      · obtain ⟨x', hx'_nn, hx'_dist⟩ :=
          happrox_sg_conj x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)) (hℱ x hx)
        exact ⟨x', fun _ ↦ ⟨hx'_nn, hx'_dist⟩⟩
      · exact ⟨0, fun h ↦ absurd h hx⟩
    choose a' ha' using happrox_F
    let b₂Cut : B := CStarAlgebra.cutDown (3 * ε₀) b₂'
    have hb₂Cut_nn : 0 ≤ b₂Cut := CStarAlgebra.cutDown_nonneg _ _
    have hb₂Cut_coe : (b₂Cut : A) = CStarAlgebra.cutDown (3 * ε₀) (b₂' : A) := by
      dsimp [b₂Cut]
      rw [CStarAlgebra.cutDown_def, CStarAlgebra.cutDown_def]
      exact NonUnitalStarAlgHom.map_cfcₙ (R := ℝ) valHom (CStarAlgebra.cutFun (3 * ε₀)) b₂'
        (CStarAlgebra.continuous_cutFun _).continuousOn
        (CStarAlgebra.cutFun_zero_of_nonneg (by positivity))
        continuous_subtype_val hb₂'_nn.isSelfAdjoint
        (show IsSelfAdjoint (valHom b₂') from congrArg Subtype.val hb₂'_nn.isSelfAdjoint.star_eq)
    have hb₂Cut_ne : b₂Cut ≠ 0 := by
      have hgb₂_ge : 1 - ε₀ / 4 ≤ ‖sg * b₂ * sg‖ := by
        have h1 : ‖b₂‖ - ε' ≤ ‖g * b₂ * g‖ := hgb₂g
        rw [hb₂_norm] at h1
        linarith [norm_sqrt_conj_ge_norm_conj (b := b₂) hg_nn hg_norm]
      have hb₂'_ge : 1 - 3 * ε₀ / 4 ≤ ‖(b₂' : A)‖ := by
        have htri : ‖sg * b₂ * sg‖ ≤ ‖(b₂' : A)‖ + ‖sg * b₂ * sg - (b₂' : A)‖ := by
          calc ‖sg * b₂ * sg‖ = ‖(b₂' : A) + (sg * b₂ * sg - (b₂' : A))‖ := by abel_nf
            _ ≤ ‖(b₂' : A)‖ + ‖sg * b₂ * sg - (b₂' : A)‖ := norm_add_le _ _
        linarith
      have hcut_norm : 1 - 15 * ε₀ / 4 ≤ ‖b₂Cut‖ := by
        have h1 := norm_cutDown_ge_norm_sub (x := b₂') hb₂'_nn (by positivity : 0 ≤ 3 * ε₀)
        have h2 : ‖b₂'‖ = ‖(b₂' : A)‖ := rfl
        linarith
      intro h0
      rw [h0, norm_zero] at hcut_norm
      linarith
    let ℱ' : Finset B := ℱ.image a'
    obtain ⟨ψ'', hψ''_contr, hψ''_approx⟩ :=
      exists_ccp_approx_retract_of_isNuclearCStarAlgebra B ℱ' (half_pos hε₀)
    have hℱ'_pos : ∀ x ∈ ℱ', 0 ≤ x := by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      exact (ha' z hz).1
    obtain ⟨m, c, ψ', φ', hψ'_norm, hφ', hB_approx⟩ :=
      hB_dim ℱ' hℱ'_pos (ε₀ / 2) (half_pos hε₀) b₂Cut hb₂Cut_nn hb₂Cut_ne
    let ψ : ∀ i : Fin (n + 1), A →CP CStarMatrix.MultiMatrixCStar (c i) :=
      fun i ↦ (ψ' i).comp (ψ''.comp (CompletelyPositiveMap.conj sg))
    let φ : ∀ i : Fin (n + 1), CStarMatrix.MultiMatrixCStar (c i) →CP A :=
      fun i ↦ (CompletelyPositiveMap.ofNonUnitalStarAlgHom valHom).comp (φ' i)
    have hb₂Cut_sub_b₂ : CStarAlgebra.CuntzSubequiv (b₂Cut : A) b₂ := by
      rw [hb₂Cut_coe]
      have hcut1 : CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown (3 * ε₀) (b₂' : A))
          (sg * b₂ * sg) :=
        cutDown_cuntzSubequiv_of_norm_lt (a := (b₂' : A)) (b := sg * b₂ * sg) (ε := 3 * ε₀)
          hb₂'_nn (hsg_sa.conjugate_nonneg hb₂_nn) (by rw [norm_sub_rev]; linarith)
      have hcut2 : CStarAlgebra.CuntzSubequiv (sg * b₂ * sg) b₂ := by
        simpa only [hsg_sa.star_eq] using CStarAlgebra.cuntzSubequiv_star_mul_mul b₂ sg
      exact hcut1.trans hcut2
    obtain ⟨s1g_s, hs1g_s_eq⟩ := exists_inr_eq_one_sub_sqrt_conj g s
    have hs1g_s_nn : 0 ≤ s1g_s := by
      rw [← Unitization.inr_nonneg_iff, hs1g_s_eq]
      exact hs1g_sa.conjugate_nonneg (Unitization.inr_nonneg_iff.mpr hs_nn)
    have hs1g_s_sub_b₁ : CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown ε₀ s1g_s) b₁ := by
      have hdiff_lt : ‖s1g_s - (y * y - y * g * y)‖ < ε₀ / 2 := by
        rw [← Unitization.norm_inr (𝕜 := ℂ), Unitization.inr_sub, hs1g_s_eq, Unitization.inr_sub,
          Unitization.inr_mul, Unitization.inr_mul, Unitization.inr_mul]
        have hrhs : (y : Unitization ℂ A) * (y : Unitization ℂ A) -
            (y : Unitization ℂ A) * (g : Unitization ℂ A) * (y : Unitization ℂ A) =
            (y : Unitization ℂ A) * (s1g * s1g) * (y : Unitization ℂ A) := by
          rw [hs1g_sq, mul_sub, sub_mul, mul_one]
        have hs_eq : (s : Unitization ℂ A) = (y : Unitization ℂ A) * (y : Unitization ℂ A) := by
          rw [← Unitization.inr_mul, hy_sq]
        rw [hrhs, hs_eq]
        have halg : s1g * ((y : Unitization ℂ A) * (y : Unitization ℂ A)) * s1g -
            (y : Unitization ℂ A) * (s1g * s1g) * (y : Unitization ℂ A) =
            (s1g * (y : Unitization ℂ A) - (y : Unitization ℂ A) * s1g) *
              ((y : Unitization ℂ A) * s1g) +
            ((y : Unitization ℂ A) * s1g) *
              ((y : Unitization ℂ A) * s1g - s1g * (y : Unitization ℂ A)) := by noncomm_ring
        rw [halg]
        have hcy : ‖s1g * (y : Unitization ℂ A) - (y : Unitization ℂ A) * s1g‖ < η :=
          hcomm_s1g y hy_mem_H
        have hcy' : ‖(y : Unitization ℂ A) * s1g - s1g * (y : Unitization ℂ A)‖ < η := by
          rw [norm_sub_rev]; exact hcy
        have hys1g_norm : ‖(y : Unitization ℂ A) * s1g‖ ≤ M :=
          (norm_mul_le _ _).trans ((mul_le_mul ((Unitization.norm_inr y).le.trans
            (hnorm_in_H y hy_mem_H)) h1g_sqrt_norm (norm_nonneg _) hM_pos.le).trans_eq
            (mul_one M))
        calc ‖(s1g * (y : Unitization ℂ A) - (y : Unitization ℂ A) * s1g) *
                ((y : Unitization ℂ A) * s1g) +
              ((y : Unitization ℂ A) * s1g) *
                ((y : Unitization ℂ A) * s1g - s1g * (y : Unitization ℂ A))‖
            ≤ ‖s1g * (y : Unitization ℂ A) - (y : Unitization ℂ A) * s1g‖ *
                ‖(y : Unitization ℂ A) * s1g‖ +
              ‖(y : Unitization ℂ A) * s1g‖ *
                ‖(y : Unitization ℂ A) * s1g - s1g * (y : Unitization ℂ A)‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
          _ ≤ η * M + M * η := add_le_add
              (mul_le_mul hcy.le hys1g_norm (norm_nonneg _) hη.le)
              (mul_le_mul hys1g_norm hcy'.le (norm_nonneg _) hM_pos.le)
          _ = ε₀ / 4 := by dsimp [η]; field_simp [hM_pos.ne']; ring
          _ < ε₀ / 2 := by linarith
      have hygy_nn : 0 ≤ y * y - y * g * y := by
        rw [← Unitization.inr_nonneg_iff, Unitization.inr_sub, Unitization.inr_mul,
          Unitization.inr_mul, Unitization.inr_mul]
        have heq : (y : Unitization ℂ A) * (y : Unitization ℂ A) -
            (y : Unitization ℂ A) * (g : Unitization ℂ A) * (y : Unitization ℂ A) =
            (y : Unitization ℂ A) * ((1 : Unitization ℂ A) - (g : Unitization ℂ A)) *
              (y : Unitization ℂ A) := by rw [mul_sub, sub_mul, mul_one]
        rw [heq]
        exact (hy_nn.isSelfAdjoint.inr ℂ).conjugate_nonneg h1g_nn
      have hcut_step1 : CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown ε₀ s1g_s)
          (CStarAlgebra.cutDown (ε₀ / 4) (y * y - y * g * y)) := by
        have h1 := cuntzSubequiv_cutDown_add_of_norm_sub_lt (ε := ε₀) hs1g_s_nn hygy_nn
          (le_rfl : (0 : A) ≤ 0) (by positivity : 0 ≤ ε₀ / 4) le_rfl (half_pos hε₀)
          (by simpa using hdiff_lt) (by linarith)
        simpa [CStarAlgebra.cutDown_zero_eps (le_rfl : (0 : A) ≤ 0)] using h1
      have hcut_step2 : CStarAlgebra.CuntzSubequiv
          (CStarAlgebra.cutDown (ε₀ / 4) (y * y - y * g * y))
          (CStarAlgebra.cutDown ε' (y * y - y * g * y)) := by
        refine CStarAlgebra.CuntzSubequiv.of_le (CStarAlgebra.cutDown_nonneg _ _) ?_
        rw [CStarAlgebra.cutDown_def, CStarAlgebra.cutDown_def]
        refine cfcₙ_mono (fun t _ ↦ ?_)
          (CStarAlgebra.continuous_cutFun (ε₀ / 4)).continuousOn
          (CStarAlgebra.continuous_cutFun ε').continuousOn
          (CStarAlgebra.cutFun_zero_of_nonneg (by positivity))
          (CStarAlgebra.cutFun_zero_of_nonneg hε'.le)
        rw [CStarAlgebra.cutFun_apply, CStarAlgebra.cutFun_apply]
        exact max_le_max_right 0 (by linarith)
      exact (hcut_step1.trans hcut_step2).trans hcut_y
    refine ⟨m, c, ψ, φ, ?_, ?_, ?_⟩
    · intro x
      exact (hψ'_norm _).trans ((hψ''_contr _).trans
        (CompletelyPositiveMap.isContractive_conj hsg_norm x))
    · intro i
      exact ⟨(CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom valHom).comp (hφ' i).1,
        (hφ' i).2.ofNonUnitalStarAlgHom_comp valHom⟩
    · intro x hx
      have hx_nn : 0 ≤ x := hℱ x hx
      have hx_H : x ∈ H := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
      obtain ⟨hx'_nn, hx'_dist⟩ := ha' x hx
      obtain ⟨x'', hx''_nn, hx''_sub, hx''_approx⟩ :=
        hB_approx (a' x) (Finset.mem_image_of_mem a' hx)
      obtain ⟨s1g_x, hs1g_x_eq⟩ := exists_inr_eq_one_sub_sqrt_conj g x
      have hs1g_x_nn : 0 ≤ s1g_x := by
        rw [← Unitization.inr_nonneg_iff, hs1g_x_eq]
        exact hs1g_sa.conjugate_nonneg (Unitization.inr_nonneg_iff.mpr hx_nn)
      have hs1g_x_le_s : s1g_x ≤ s1g_s := by
        rw [← Unitization.inr_le_inr_iff, hs1g_x_eq, hs1g_s_eq]
        exact hs1g_sa.conjugate_le_conjugate
          (Unitization.inr_mono (Finset.single_le_sum (fun z hz ↦ hℱ z hz) hx))
      let xBar : A := CStarAlgebra.cutDown ε₀ s1g_x + (x'' : A)
      have hxBar_nn : 0 ≤ xBar := add_nonneg (CStarAlgebra.cutDown_nonneg _ _) hx''_nn
      have hxBar_sub : CStarAlgebra.CuntzSubequiv xBar b :=
        (cuntzSubequiv_add_of_mul_eq_zero hb₁_nn hb₂_nn hb₁₂
          ((cutDown_cuntzSubequiv_of_le hs1g_x_nn hs1g_x_le_s hε₀.le).trans hs1g_s_sub_b₁)
          ((hx''_sub.map valHom).trans hb₂Cut_sub_b₂)).trans hsum_b
      refine ⟨xBar, hxBar_nn, hxBar_sub, ?_⟩
      have hdecomp_x : ‖x - (a' x : A) - s1g_x‖ < ε₀ := by
        have h1 : ‖x - sg * x * sg - s1g_x‖ < 2 * η := by
          rw [← Unitization.norm_inr (𝕜 := ℂ), Unitization.inr_sub, Unitization.inr_sub,
            Unitization.inr_mul, Unitization.inr_mul, hs1g_x_eq]
          have halg : (x : Unitization ℂ A) -
              (sg : Unitization ℂ A) * (x : Unitization ℂ A) * (sg : Unitization ℂ A) -
              s1g * (x : Unitization ℂ A) * s1g =
              (sg : Unitization ℂ A) *
                ((sg : Unitization ℂ A) * (x : Unitization ℂ A) -
                  (x : Unitization ℂ A) * (sg : Unitization ℂ A)) +
              s1g * (s1g * (x : Unitization ℂ A) - (x : Unitization ℂ A) * s1g) := by
            have hsum1 : (sg : Unitization ℂ A) * (sg : Unitization ℂ A) + s1g * s1g = 1 := by
              rw [← Unitization.inr_mul, hsg_sq, hs1g_sq, add_sub_cancel]
            calc (x : Unitization ℂ A) -
                  (sg : Unitization ℂ A) * (x : Unitization ℂ A) * (sg : Unitization ℂ A) -
                  s1g * (x : Unitization ℂ A) * s1g
                = ((sg : Unitization ℂ A) * (sg : Unitization ℂ A) + s1g * s1g) *
                    (x : Unitization ℂ A) -
                  (sg : Unitization ℂ A) * (x : Unitization ℂ A) * (sg : Unitization ℂ A) -
                  s1g * (x : Unitization ℂ A) * s1g := by rw [hsum1, one_mul]
              _ = _ := by noncomm_ring
          rw [halg]
          have hc1 : ‖(sg : Unitization ℂ A) * (x : Unitization ℂ A) -
              (x : Unitization ℂ A) * (sg : Unitization ℂ A)‖ < η := by
            rw [← Unitization.inr_mul, ← Unitization.inr_mul, ← Unitization.inr_sub,
              Unitization.norm_inr]
            exact hcomm_sg x hx_H
          have hc2 : ‖s1g * (x : Unitization ℂ A) - (x : Unitization ℂ A) * s1g‖ < η :=
            hcomm_s1g x hx_H
          calc ‖(sg : Unitization ℂ A) *
                  ((sg : Unitization ℂ A) * (x : Unitization ℂ A) -
                    (x : Unitization ℂ A) * (sg : Unitization ℂ A)) +
                s1g * (s1g * (x : Unitization ℂ A) - (x : Unitization ℂ A) * s1g)‖
              ≤ ‖(sg : Unitization ℂ A)‖ *
                  ‖(sg : Unitization ℂ A) * (x : Unitization ℂ A) -
                    (x : Unitization ℂ A) * (sg : Unitization ℂ A)‖ +
                ‖s1g‖ * ‖s1g * (x : Unitization ℂ A) - (x : Unitization ℂ A) * s1g‖ :=
                (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
            _ < 1 * η + 1 * η := add_lt_add
                ((mul_le_mul_of_nonneg_right ((Unitization.norm_inr sg).le.trans hsg_norm)
                  (norm_nonneg _)).trans_lt (by linarith))
                ((mul_le_mul_of_nonneg_right h1g_sqrt_norm (norm_nonneg _)).trans_lt (by linarith))
            _ = 2 * η := by ring
        have h2η : 2 * η ≤ ε₀ / 4 := by
          have : 2 * η = ε₀ / (4 * M) := by dsimp [η]; field_simp [hM_pos.ne']; ring
          rw [this]
          exact div_le_div_of_nonneg_left hε₀.le (by positivity) (by linarith)
        rw [show x - (a' x : A) - s1g_x = (x - sg * x * sg - s1g_x) + (sg * x * sg - a' x) by abel]
        calc ‖(x - sg * x * sg - s1g_x) + (sg * x * sg - (a' x : A))‖
            ≤ ‖x - sg * x * sg - s1g_x‖ + ‖sg * x * sg - (a' x : A)‖ := norm_add_le _ _
          _ < 2 * η + ε₀ / 2 := add_lt_add h1 hx'_dist
          _ < ε₀ := by linarith
      have hφ'_sum_lip (u v : B) :
          ‖(∑ i : Fin (n + 1), (φ' i (ψ' i u) : A)) -
            ∑ i : Fin (n + 1), (φ' i (ψ' i v) : A)‖ ≤ ((n : ℝ) + 1) * ‖u - v‖ := by
        rw [← Finset.sum_sub_distrib]
        calc ‖∑ i : Fin (n + 1), ((φ' i (ψ' i u) : A) - (φ' i (ψ' i v) : A))‖
            ≤ ∑ i : Fin (n + 1), ‖(φ' i (ψ' i u) : A) - (φ' i (ψ' i v) : A)‖ := norm_sum_le _ _
          _ ≤ ∑ _i : Fin (n + 1), ‖u - v‖ := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hsub_eq : (φ' i (ψ' i u) : A) - (φ' i (ψ' i v) : A) =
                  (φ' i (ψ' i (u - v)) : A) := by rw [map_sub, map_sub]; rfl
              rw [hsub_eq]
              exact ((hφ' i).1 _).trans ((norm_le_pi_norm (fun j ↦ ψ' j (u - v)) i).trans
                (hψ'_norm (u - v)))
          _ = ((n : ℝ) + 1) * ‖u - v‖ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
      have hsum_φψ : (∑ i : Fin (n + 1), φ i (ψ i x)) =
          ∑ i : Fin (n + 1), (φ' i (ψ' i (ψ'' (sg * x * sg))) : A) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change (φ' i (ψ' i (ψ'' (CompletelyPositiveMap.conj sg x))) : A) = _
        rw [CompletelyPositiveMap.conj_apply, hsg_sa.star_eq]
      have hB_approx_A : ‖(a' x : A) - (x'' : A) -
          ∑ i : Fin (n + 1), (φ' i (ψ' i (a' x)) : A)‖ < ε₀ / 2 := by
        have heq : valHom (a' x - x'' - ∑ i : Fin (n + 1), φ' i (ψ' i (a' x))) =
            (a' x : A) - (x'' : A) - ∑ i : Fin (n + 1), (φ' i (ψ' i (a' x)) : A) := by
          rw [map_sub, map_sub, map_sum]; rfl
        rw [← heq]
        exact hx''_approx
      have hψ''_a' : ‖ψ'' (a' x : A) - a' x‖ < ε₀ / 2 :=
        hψ''_approx (a' x) (Finset.mem_image_of_mem a' hx)
      have hψ''_diff : ‖ψ'' (sg * x * sg) - a' x‖ < ε₀ := by
        rw [show ψ'' (sg * x * sg) - a' x =
            ψ'' (sg * x * sg - (a' x : A)) + (ψ'' (a' x : A) - a' x) by rw [map_sub]; abel]
        calc ‖ψ'' (sg * x * sg - (a' x : A)) + (ψ'' (a' x : A) - a' x)‖
            ≤ ‖ψ'' (sg * x * sg - (a' x : A))‖ + ‖ψ'' (a' x : A) - a' x‖ := norm_add_le _ _
          _ ≤ ‖sg * x * sg - (a' x : A)‖ + ‖ψ'' (a' x : A) - a' x‖ :=
              add_le_add (hψ''_contr _) le_rfl
          _ < ε₀ / 2 + ε₀ / 2 := add_lt_add hx'_dist hψ''_a'
          _ = ε₀ := add_halves ε₀
      rw [hsum_φψ]
      rw [show x - xBar - ∑ i : Fin (n + 1), (φ' i (ψ' i (ψ'' (sg * x * sg))) : A) =
          (s1g_x - CStarAlgebra.cutDown ε₀ s1g_x) + (x - (a' x : A) - s1g_x) +
          ((a' x : A) - (x'' : A) - ∑ i : Fin (n + 1), (φ' i (ψ' i (a' x)) : A)) +
          ((∑ i : Fin (n + 1), (φ' i (ψ' i (a' x)) : A)) -
            ∑ i : Fin (n + 1), (φ' i (ψ' i (ψ'' (sg * x * sg))) : A)) by dsimp [xBar]; abel]
      have hterm1 : ‖s1g_x - CStarAlgebra.cutDown ε₀ s1g_x‖ ≤ ε₀ := by
        rw [norm_sub_rev]; exact CStarAlgebra.norm_cutDown_sub_self_le hs1g_x_nn hε₀.le
      have hterm4 : ‖(∑ i : Fin (n + 1), (φ' i (ψ' i (a' x)) : A)) -
            ∑ i : Fin (n + 1), (φ' i (ψ' i (ψ'' (sg * x * sg))) : A)‖ ≤
          ((n : ℝ) + 1) * ε₀ := by
        calc ‖(∑ i : Fin (n + 1), (φ' i (ψ' i (a' x)) : A)) -
                ∑ i : Fin (n + 1), (φ' i (ψ' i (ψ'' (sg * x * sg))) : A)‖
            ≤ ((n : ℝ) + 1) * ‖a' x - ψ'' (sg * x * sg)‖ := hφ'_sum_lip _ _
          _ = ((n : ℝ) + 1) * ‖ψ'' (sg * x * sg) - a' x‖ := by rw [norm_sub_rev]
          _ ≤ ((n : ℝ) + 1) * ε₀ := mul_le_mul_of_nonneg_left hψ''_diff.le (by positivity)
      let T₁ := s1g_x - CStarAlgebra.cutDown ε₀ s1g_x
      let T₂ := x - (a' x : A) - s1g_x
      let T₃ := (a' x : A) - (x'' : A) - ∑ i : Fin (n + 1), (φ' i (ψ' i (a' x)) : A)
      let T₄ := (∑ i : Fin (n + 1), (φ' i (ψ' i (a' x)) : A)) -
        ∑ i : Fin (n + 1), (φ' i (ψ' i (ψ'' (sg * x * sg))) : A)
      have htri : ‖T₁ + T₂ + T₃ + T₄‖ ≤ ‖T₁‖ + ‖T₂‖ + ‖T₃‖ + ‖T₄‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      calc ‖T₁ + T₂ + T₃ + T₄‖ < ε₀ + ε₀ + ε₀ / 2 + ((n : ℝ) + 1) * ε₀ := by
            change ‖T₁‖ ≤ ε₀ at hterm1
            change ‖T₂‖ < ε₀ at hdecomp_x
            change ‖T₃‖ < ε₀ / 2 at hB_approx_A
            change ‖T₄‖ ≤ ((n : ℝ) + 1) * ε₀ at hterm4
            linarith
        _ < 12 * ((n : ℝ) + 2) * ε₀ := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
        _ ≤ 12 * ((n : ℝ) + 2) * (ε / (12 * ((n : ℝ) + 2))) :=
            mul_le_mul_of_nonneg_left hε₀_le (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
  · exact hasSecondTracialNuclearDimensionLe_of_elementary_simple hA.1 hne n

/-- Unital specialization of **Theorem 3.3**: if $\Omega$ is a class of unital
nuclear $C^*$-algebras with $\mathrm{T}^2\mathrm{dim}_{\mathrm{nuc}}(D) \le n$ for all
$D \in \Omega$, then $\mathrm{T}^2\mathrm{dim}_{\mathrm{nuc}}(A) \le n$ for every simple unital
$C^*$-algebra $A \in \mathrm{WTA}\Omega$. -/
theorem hasSecondTracialNuclearDimensionLe_of_inGTA_unital (Ω : UnitalCStarClass.{u}) (n : ℕ)
    (hΩ_nuc : ∀ (D : Type u) [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D],
      Ω D → CStarAlgebra.IsNuclearCStarAlgebra D)
    (hΩ_dim : ∀ (D : Type u) [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D],
      Ω D → HasSecondTracialNuclearDimensionLe D n)
    (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hA : InWTA Ω A) :
    HasSecondTracialNuclearDimensionLe A n := by
  refine hasSecondTracialNuclearDimensionLe_of_inGTA Ω.toNonUnital n ?_ ?_ A
    ((inGTA_iff_inWTA Ω A).mpr hA)
  · rintro D _ _ _ ⟨hC, hSO, rfl, hΩD⟩; exact @hΩ_nuc D hC _ hSO hΩD
  · rintro D _ _ _ ⟨hC, hSO, rfl, hΩD⟩; exact @hΩ_dim D hC _ hSO hΩD

end Theorem33

/-! ### Concrete Non-Vacuity Witnesses -/

section NonVacuity

open CompletelyPositiveMap in
private lemma hasUnitalTracialNuclearDimensionLe_of_starAlgEquiv_matrix
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hsimp : CStarAlgebra.IsSimpleCStarAlgebra A) (k n : ℕ)
    (e : A ≃⋆ₐ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ) : HasUnitalTracialNuclearDimensionLe A n := by
  refine ⟨hsimp, fun _ ε hε a _ _ ↦ ?_⟩
  let m : Fin (n + 1) → ℕ := Fin.cases 1 (fun _ ↦ 0)
  let c : ∀ i : Fin (n + 1), Fin (m i) → ℕ :=
    Fin.cases (motive := fun i ↦ Fin (m i) → ℕ) (fun _ ↦ k) (fun _ ↦ Fin.elim0)
  let e0 : A ≃⋆ₐ[ℂ] CStarMatrix.MultiMatrixCStar (c 0) := e.trans
    { toFun M := fun _ ↦ M, invFun f := f ⟨0, Nat.zero_lt_one⟩, left_inv _ := rfl,
      right_inv f := funext fun j ↦ by fin_cases j; rfl,
      map_mul' _ _ := rfl, map_add' _ _ := rfl, map_smul' _ _ := rfl, map_star' _ := rfl }
  let α : ∀ i : Fin (n + 1), A →CP CStarMatrix.MultiMatrixCStar (c i) := Fin.cases
    (motive := fun i ↦ A →CP CStarMatrix.MultiMatrixCStar (c i))
    (ofNonUnitalStarAlgHom e0.toNonUnitalStarAlgHom) (fun _ ↦ 0)
  let β : ∀ i : Fin (n + 1), CStarMatrix.MultiMatrixCStar (c i) →CP A := Fin.cases
    (motive := fun i ↦ CStarMatrix.MultiMatrixCStar (c i) →CP A)
    (ofNonUnitalStarAlgHom e0.symm.toNonUnitalStarAlgHom) (fun _ ↦ 0)
  refine ⟨m, c, α, β, 0, fun x ↦ (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    (Fin.cases (isContractive_ofNonUnitalStarAlgHom _ x) fun _ ↦ by simp [α]),
    isContractive_zero, Fin.cases ⟨isContractive_ofNonUnitalStarAlgHom _,
      isOrderZero_ofNonUnitalStarAlgHom _⟩ fun _ ↦ ⟨isContractive_zero, isOrderZero_zero⟩,
    ⟨0, fun h0 ↦ ?_⟩, fun _ _ _ ↦ by simp [CompletelyPositiveMap.zero_apply], fun x _ ↦ ?_,
    by rw [CompletelyPositiveMap.zero_apply]; exact CStarAlgebra.cuntzSubequiv_zero_left a⟩
  · have := hsimp.1; exact one_ne_zero (α := A) <| by
      simpa [β, CompletelyPositiveMap.zero_apply] using congrArg (fun φ ↦ φ (e0 1)) h0
  · rw [CompletelyPositiveMap.zero_apply, sub_zero, Fin.sum_univ_succ]; simp [β, α, hε]

/-- Concrete witness: $\mathbb{C}$ satisfies $\mathrm{Tdim}_{\mathrm{nuc}}(\mathbb{C}) \le n$. -/
theorem hasUnitalTracialNuclearDimensionLe_complex (n : ℕ) :
    HasUnitalTracialNuclearDimensionLe ℂ n :=
  hasUnitalTracialNuclearDimensionLe_of_starAlgEquiv_matrix
    CStarAlgebra.isSimpleCStarAlgebra_complex 1 n (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ)

/-- Non-vacuity: $\mathrm{Tdim}_{\mathrm{nuc}}(\mathrm{M}_k(\mathbb{C})) \le n$ ($k \ge 1$). -/
theorem hasUnitalTracialNuclearDimensionLe_cstarMatrix {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    HasUnitalTracialNuclearDimensionLe (CStarMatrix (Fin k) (Fin k) ℂ) n :=
  hasUnitalTracialNuclearDimensionLe_of_starAlgEquiv_matrix
    (CStarAlgebra.isSimpleCStarAlgebra_cstarMatrix hk) k n (StarAlgEquiv.refl ℂ _)

/-- Concrete non-vacuity witness: $\mathbb{C}$ satisfies
$\mathrm{T}^2\mathrm{dim}_{\mathrm{nuc}}(\mathbb{C}) \le n$ for every $n \in \mathbb{N}$. -/
theorem hasSecondTracialNuclearDimensionLe_complex (n : ℕ) :
    HasSecondTracialNuclearDimensionLe ℂ n := by
  refine hasSecondTracialNuclearDimensionLe_of_elementary_simple
    CStarAlgebra.isSimpleCStarAlgebra_complex ?_ n
  intro hne
  obtain ⟨b, _hb, hnot⟩ := hne.2 (1 : ℂ) zero_le_one one_ne_zero
  exact hnot b (by simp)

/-- Non-vacuity: $\mathrm{T}^2\mathrm{dim}_{\mathrm{nuc}}(\mathrm{M}_k(\mathbb{C})) \le n$. -/
theorem hasSecondTracialNuclearDimensionLe_cstarMatrix (k n : ℕ) :
    HasSecondTracialNuclearDimensionLe (CStarMatrix (Fin k) (Fin k) ℂ) n := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact fun _ _ _ _ a _ ha_ne ↦ absurd (by ext i; exact Fin.elim0 i) ha_ne
  · exact hasSecondTracialNuclearDimensionLe_of_hasUnitalTracialNuclearDimensionLe
      (hasUnitalTracialNuclearDimensionLe_cstarMatrix hk n)

end NonVacuity

end Papers.arxiv_2310_12548
