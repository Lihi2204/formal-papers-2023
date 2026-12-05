module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Guthrie, "A Differentiable Signed
   Distance Representation for Continuous Collision Avoidance in Optimization-Based Motion
   Planning", arXiv:2302.09704 (v1), https://arxiv.org/abs/2302.09704, DOI:
   https://doi.org/10.1109/CDC51059.2022.9992439. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.TranslationalDistanceSeparation
public import Papers.arxiv_2302_09704.SupportAndSignedDist

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Sign Characterizations, Separating Certificates, and Minkowski Ball Inflation

This module formalizes the sign characterizations (Section II-B), existence of unit-norm
separating certificates, and closed-ball Minkowski inflation identity of James Guthrie,
"A Differentiable Signed Distance Representation for Continuous Collision Avoidance in
Optimization-Based Motion Planning" (`arXiv:2302.09704v1`, Section II-B, Section IV, and
Appendix A), delegating shared Euclidean distance, separation, and ball-inflation theory to
`PaperLib.Geometry.Convex.TranslationalDistanceSeparation`:

- Sign characterizations (`disjoint_of_signedDist_pos`, `signedDist_pos_of_disjoint`,
  `inter_nonempty_of_signedDist_neg`, `inter_interior_nonempty_of_signedDist_neg`,
  `signedDist_neg_of_inter_interior`, `signedDist_eq_zero_of_touching`, Section II-B).
- Properness of bounded sets (`ne_univ_of_isBounded`), attainment and positivity of `setDist`
  (`exists_mem_norm_sub_eq_setDist`, `setDist_pos_of_disjoint`), separating translations
  (`exists_disjoint_add_interior`), and attainment/positivity of `penetrationDepth`
  (`penetrationDepth_pos_of_inter_interior`, `exists_mem_norm_eq_penetrationDepth`).
- Unit separating direction attaining $\mathrm{sd}(\mathcal{C}, \mathcal{D}) = \mu_{\mathcal{C}}(c)
  - \sigma_{\mathcal{D}}(c)$ (`exists_unit_costFun_sub_supportFun_eq_signedDist` and
  `exists_unit_costFun_sub_supportFun_eq_signedDist_of_isCompact`).
- Closed-ball support/cost formulas (`supportFun_closedBall_zero`, `costFun_closedBall_zero`) and
  Minkowski ball inflation (`signedDist_add_closedBall` and
  `signedDist_add_closedBall_of_isCompact`).
- One-dimensional boundary refutations (`counterexample_sd_c_exists_1d`,
  `counterexample_sd_ball_1d`) for $\mathcal{C} = [-1, 1]$, $\mathcal{D} = \{0\}$
  ($\mathrm{int}(\mathcal{D}) = \emptyset$, $\mathcal{C} \cap \mathcal{D} \neq \emptyset$),
  where literal $\mathrm{sd}(\mathcal{C}, \mathcal{D}) = 0$ under Eq. (2)–(3), refuting the
  unregularized statements of Lemma 5 and Lemma 7, alongside non-degenerate $\mathbb{R}^2$
  joint-hypothesis witnesses.

## Formalization notes

See `Papers/arxiv_2302_09704/README.md` (`## Formalization Notes`) for details on the boundary
regularity condition $(\mathrm{int}\,\mathcal{D}).\mathrm{Nonempty} \vee \mathrm{Disjoint}$ in
Lemma 5 and Lemma 7 and the accompanying 1D counterexamples under literal Eq. (2).
-/

@[expose] public section

namespace Papers.arxiv_2302_09704

open Set Metric
open scoped Pointwise RealInnerProductSpace

/-! ### 1. Attainment of distance and penetration depth -/

section Attainment

variable {n : ℕ}

/-- Every bounded subset of `ℝⁿ` (`n ≥ 1`) is a proper subset (`≠ Set.univ`). -/
theorem ne_univ_of_isBounded [NeZero n] {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : Bornology.IsBounded S) : S ≠ Set.univ :=
  Convex.ne_univ_of_isBounded hS

/-- On nonempty closed sets `C, D ⊆ ℝⁿ` with at least one bounded, `setDist C D` is attained
by a pair `(x₀, y₀) ∈ C × D`. -/
theorem exists_mem_norm_sub_eq_setDist {C D : Set (EuclideanSpace ℝ (Fin n))}
    (hCclosed : IsClosed C) (hCne : C.Nonempty)
    (hDclosed : IsClosed D) (hDne : D.Nonempty)
    (hbdd : Bornology.IsBounded C ∨ Bornology.IsBounded D) :
    ∃ x₀ ∈ C, ∃ y₀ ∈ D, ‖x₀ - y₀‖ = setDist C D :=
  Convex.exists_mem_norm_sub_eq_setDist hCclosed hCne hDclosed hDne hbdd

/-- Disjoint nonempty closed sets in `ℝⁿ` with at least one bounded have strictly positive
`setDist`. -/
theorem setDist_pos_of_disjoint {C D : Set (EuclideanSpace ℝ (Fin n))}
    (hCclosed : IsClosed C) (hCne : C.Nonempty)
    (hDclosed : IsClosed D) (hDne : D.Nonempty)
    (hbdd : Bornology.IsBounded C ∨ Bornology.IsBounded D)
    (hdisj : Disjoint C D) :
    0 < setDist C D :=
  Convex.setDist_pos_of_disjoint hCclosed hCne hDclosed hDne hbdd hdisj

/-- For proper closed convex sets `C, D ⊆ ℝⁿ` (`n ≥ 1`) with at least one bounded, there exists
a translation `v` separating `C + {v}` from `interior D`. -/
theorem exists_disjoint_add_interior {C D : Set (EuclideanSpace ℝ (Fin n))}
    (hCclosed : IsClosed C) (hCconv : Convex ℝ C) (hCne_univ : C ≠ Set.univ)
    (hDclosed : IsClosed D) (hDconv : Convex ℝ D) (hDne_univ : D ≠ Set.univ)
    (hbdd : Bornology.IsBounded C ∨ Bornology.IsBounded D) :
    ∃ v : EuclideanSpace ℝ (Fin n), Disjoint (C + {v}) (interior D) := by
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · exact ⟨0, by simp⟩
  · rcases D.eq_empty_or_nonempty with rfl | hDne
    · exact ⟨0, by simp⟩
    · obtain ⟨v, hv⟩ := Convex.exists_disjoint_add_interior hCclosed hCconv hCne hCne_univ
        hDclosed hDconv hDne hDne_univ hbdd
      have hopen_sub : interior D - C ⊆ interior (D - C) :=
        interior_maximal (sub_subset_sub interior_subset Subset.rfl) isOpen_interior.sub_right
      refine ⟨v, disjoint_left.mpr ?_⟩
      rintro _ ⟨x, hx, w, hw, hxw⟩ hy
      rw [mem_singleton_iff] at hw
      subst w
      rw [← hxw] at hy
      exact hv (hopen_sub ⟨x + v, hy, x, hx, add_sub_cancel_left x v⟩)

/-- If `C` meets `interior D` and there exists a translation separating `C` from `interior D`,
then `penetrationDepth C D` is strictly positive. -/
theorem penetrationDepth_pos_of_inter_interior {C D : Set (EuclideanSpace ℝ (Fin n))}
    (hsep : ∃ v : EuclideanSpace ℝ (Fin n), Disjoint (C + {v}) (interior D))
    (hint : (C ∩ interior D).Nonempty) :
    0 < penetrationDepth C D := by
  obtain ⟨x, hxC, hxD⟩ := hint
  obtain ⟨r, hrpos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hxD
  obtain ⟨v₀, hv₀⟩ := hsep
  have hr_le : r ≤ penetrationDepth C D := by
    rw [penetrationDepth_def]
    refine le_csInf ⟨‖v₀‖, v₀, rfl, hv₀⟩ ?_
    rintro _ ⟨v, rfl, hdisj⟩
    by_contra hlt
    push Not at hlt
    have hxv_ball : x + v ∈ Metric.ball x r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hlt
    exact disjoint_left.mp hdisj ⟨x, hxC, v, mem_singleton v, rfl⟩ (hball hxv_ball)
  exact hrpos.trans_le hr_le

/-- Whenever there exists a translation separating `C` from `interior D`, `penetrationDepth C D`
is attained by a translation `t` with `Disjoint (C + {t}) (interior D)`. -/
theorem exists_mem_norm_eq_penetrationDepth {C D : Set (EuclideanSpace ℝ (Fin n))}
    (hsep : ∃ v : EuclideanSpace ℝ (Fin n), Disjoint (C + {v}) (interior D)) :
    ∃ t : EuclideanSpace ℝ (Fin n), ‖t‖ = penetrationDepth C D ∧
      Disjoint (C + {t}) (interior D) := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := {v | Disjoint (C + {v}) (interior D)}
  have hS_eq : S = (interior D - C)ᶜ := by
    ext v
    simp only [S, mem_ofPred_eq, mem_compl_iff, mem_sub, not_exists, not_and]
    constructor
    · intro hdisj y hy x hx hyx
      have hmem : y ∈ C + {v} :=
        ⟨x, hx, v, mem_singleton v, by rw [← hyx]; exact add_sub_cancel x y⟩
      exact disjoint_left.mp hdisj hmem hy
    · intro hnot
      refine disjoint_left.mpr fun y hyC hyD ↦ ?_
      rcases hyC with ⟨x, hx, w, hw, rfl⟩
      rw [mem_singleton_iff] at hw
      subst w
      exact hnot (x + v) hyD x hx (add_sub_cancel_left x v)
  have hSclosed : IsClosed S := by
    rw [hS_eq]
    exact isOpen_interior.sub_right.isClosed_compl
  obtain ⟨v₀, hv₀⟩ := hsep
  let K : Set (EuclideanSpace ℝ (Fin n)) := S ∩ Metric.closedBall 0 ‖v₀‖
  have hKcpt : IsCompact K := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ‖v₀‖).inter_left
    hSclosed
  have hKne : K.Nonempty := ⟨v₀, hv₀, by simp⟩
  obtain ⟨t, htK, htmin⟩ := hKcpt.exists_isMinOn hKne continuous_norm.continuousOn
  refine ⟨t, le_antisymm ?_ ?_, htK.1⟩
  · rw [penetrationDepth_def]
    refine le_csInf ⟨‖v₀‖, v₀, rfl, hv₀⟩ ?_
    rintro _ ⟨v, rfl, hv⟩
    by_cases hle : ‖v‖ ≤ ‖v₀‖
    · exact htmin ⟨hv, by simpa using hle⟩
    · push Not at hle
      exact (htmin ⟨hv₀, by simp⟩).trans hle.le
  · rw [penetrationDepth_def]
    exact csInf_le ⟨0, fun _ ⟨_, hr, _⟩ ↦ hr ▸ norm_nonneg _⟩ ⟨t, rfl, htK.1⟩

end Attainment

/-! ### 2. Sign characterizations and Lemma 5 -/

section Separation

variable {n : ℕ}

/-- **Section II-B (Positive signed distance implies separation)**: if
$\mathrm{sd}(\mathcal{C}, \mathcal{D}) > 0$, then $\mathcal{C}$ and $\mathcal{D}$ are disjoint. -/
theorem disjoint_of_signedDist_pos {C D : Set (EuclideanSpace ℝ (Fin n))}
    (h : 0 < signedDist C D) : Disjoint C D := by
  by_contra hnot
  have hdist : setDist C D = 0 :=
    setDist_eq_zero_of_inter_nonempty (not_disjoint_iff_nonempty_inter.mp hnot)
  have hpen : 0 ≤ penetrationDepth C D := penetrationDepth_nonneg C D
  rw [signedDist_def, hdist] at h
  linarith

/-- **Section II-B (Disjoint closed sets have positive signed distance)**: if $\mathcal{C},
\mathcal{D} \subseteq \mathbb{R}^n$ are nonempty closed disjoint sets with at least one bounded,
then $\mathrm{sd}(\mathcal{C}, \mathcal{D}) > 0$. -/
theorem signedDist_pos_of_disjoint {C D : Set (EuclideanSpace ℝ (Fin n))}
    (hCclosed : IsClosed C) (hCne : C.Nonempty)
    (hDclosed : IsClosed D) (hDne : D.Nonempty)
    (hbdd : Bornology.IsBounded C ∨ Bornology.IsBounded D)
    (hdisj : Disjoint C D) :
    0 < signedDist C D := by
  rw [signedDist_def, penetrationDepth_eq_zero_of_disjoint hdisj, sub_zero]
  exact setDist_pos_of_disjoint hCclosed hCne hDclosed hDne hbdd hdisj

/-- **Section II-B (Negative signed distance implies overlap)**: if
$\mathrm{sd}(\mathcal{C}, \mathcal{D}) < 0$, then $\mathcal{C} \cap \mathcal{D} \neq \emptyset$.
-/
theorem inter_nonempty_of_signedDist_neg {C D : Set (EuclideanSpace ℝ (Fin n))}
    (h : signedDist C D < 0) : (C ∩ D).Nonempty := by
  by_contra hnot
  rw [← not_disjoint_iff_nonempty_inter] at hnot
  push Not at hnot
  have hpen : penetrationDepth C D = 0 := penetrationDepth_eq_zero_of_disjoint hnot
  have hdist : 0 ≤ setDist C D := setDist_nonneg C D
  rw [signedDist_def, hpen] at h
  linarith

/-- **Section II-B (Negative signed distance implies interior overlap)**: if
$\mathrm{sd}(\mathcal{C}, \mathcal{D}) < 0$, then
$\mathcal{C} \cap \mathrm{int}(\mathcal{D}) \neq \emptyset$. -/
theorem inter_interior_nonempty_of_signedDist_neg {C D : Set (EuclideanSpace ℝ (Fin n))}
    (h : signedDist C D < 0) : (C ∩ interior D).Nonempty := by
  by_contra hnot
  rw [← not_disjoint_iff_nonempty_inter] at hnot
  push Not at hnot
  have hpen0 : penetrationDepth C D = 0 := penetrationDepth_eq_zero_of_disjoint_interior hnot
  have hdist0 : 0 ≤ setDist C D := setDist_nonneg C D
  rw [signedDist_def, hpen0] at h
  linarith

/-- **Section II-B (Interior overlap implies negative signed distance)**: if $\mathcal{C}$ meets
$\mathrm{int}(\mathcal{D})$ and there exists a translation separating $\mathcal{C}$ from
$\mathrm{int}(\mathcal{D})$, then $\mathrm{sd}(\mathcal{C}, \mathcal{D}) < 0$. -/
theorem signedDist_neg_of_inter_interior {C D : Set (EuclideanSpace ℝ (Fin n))}
    (hsep : ∃ v : EuclideanSpace ℝ (Fin n), Disjoint (C + {v}) (interior D))
    (hint : (C ∩ interior D).Nonempty) :
    signedDist C D < 0 := by
  have hdist0 : setDist C D = 0 :=
    setDist_eq_zero_of_inter_nonempty (hint.mono (inter_subset_inter_right C interior_subset))
  have hpen : 0 < penetrationDepth C D := penetrationDepth_pos_of_inter_interior hsep hint
  rw [signedDist_def, hdist0, zero_sub]
  linarith

/-- **Section II-B (Touching sets have zero signed distance)**: if $\mathcal{C} \cap \mathcal{D}
\neq \emptyset$ and $\mathcal{C} \cap \mathrm{int}(\mathcal{D}) = \emptyset$, then
$\mathrm{sd}(\mathcal{C}, \mathcal{D}) = 0$. -/
theorem signedDist_eq_zero_of_touching {C D : Set (EuclideanSpace ℝ (Fin n))}
    (hinter : (C ∩ D).Nonempty) (hdisj_int : Disjoint C (interior D)) :
    signedDist C D = 0 := by
  rw [signedDist_def, setDist_eq_zero_of_inter_nonempty hinter,
    penetrationDepth_eq_zero_of_disjoint_interior hdisj_int, sub_zero]

private lemma inner_sub_nonneg_of_isMinOn_norm {C : Set (EuclideanSpace ℝ (Fin n))}
    (hCconv : Convex ℝ C) {x₀ y₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ C)
    (hmin : ∀ x ∈ C, ‖x₀ - y₀‖ ≤ ‖x - y₀‖) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) :
    0 ≤ inner ℝ (x₀ - y₀) (x - x₀) := by
  by_contra hlt; push Not at hlt
  let a : ℝ := -inner ℝ (x₀ - y₀) (x - x₀)
  have ha : 0 < a := neg_pos.mpr hlt
  let θ : ℝ := min 1 (a / (‖x - x₀‖ ^ 2 + 1))
  have hθpos : 0 < θ := lt_min zero_lt_one (div_pos ha (by positivity))
  have hmem : (1 - θ) • x₀ + θ • x ∈ C :=
    hCconv hx₀ hx (sub_nonneg.mpr (min_le_left _ _)) hθpos.le (sub_add_cancel 1 θ)
  have hvec : ((1 - θ) • x₀ + θ • x) - y₀ = (x₀ - y₀) + θ • (x - x₀) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  have hsq : ‖x₀ - y₀‖ ^ 2 ≤ ‖(x₀ - y₀) + θ • (x - x₀)‖ ^ 2 := by
    rw [← hvec]; exact sq_le_sq.mpr (by rw [abs_norm, abs_norm]; exact hmin _ hmem)
  rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hθpos.le] at hsq
  have hquad : 0 ≤ θ * (2 * inner ℝ (x₀ - y₀) (x - x₀) + θ * ‖x - x₀‖ ^ 2) := by
    nlinarith [sq_nonneg θ, sq_nonneg ‖x - x₀‖]
  have hlin : 0 ≤ 2 * inner ℝ (x₀ - y₀) (x - x₀) + θ * ‖x - x₀‖ ^ 2 :=
    nonneg_of_mul_nonneg_right hquad hθpos
  have hθbound : θ * ‖x - x₀‖ ^ 2 ≤ a := by
    calc θ * ‖x - x₀‖ ^ 2 ≤ (a / (‖x - x₀‖ ^ 2 + 1)) * ‖x - x₀‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      _ ≤ (a / (‖x - x₀‖ ^ 2 + 1)) * (‖x - x₀‖ ^ 2 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg ha.le (by positivity))
      _ = a := div_mul_cancel₀ a (by positivity)
  linarith

private lemma exists_unit_eq_signedDist_of_disjoint {C D : Set (EuclideanSpace ℝ (Fin n))}
    (hCclosed : IsClosed C) (hCne : C.Nonempty) (hCconv : Convex ℝ C)
    (hDclosed : IsClosed D) (hDne : D.Nonempty) (hDconv : Convex ℝ D)
    (hbdd : Bornology.IsBounded C ∨ Bornology.IsBounded D) (hdisj : Disjoint C D) :
    ∃ c : EuclideanSpace ℝ (Fin n), ‖c‖ = 1 ∧
      BddBelow ((fun x ↦ inner ℝ c x) '' C) ∧
      BddAbove ((fun x ↦ inner ℝ c x) '' D) ∧
      signedDist C D = costFun C c - supportFun D c := by
  obtain ⟨x₀, hx₀, y₀, hy₀, heq⟩ :=
    exists_mem_norm_sub_eq_setDist hCclosed hCne hDclosed hDne hbdd
  have hpos : 0 < ‖x₀ - y₀‖ :=
    heq.symm ▸ setDist_pos_of_disjoint hCclosed hCne hDclosed hDne hbdd hdisj
  have hmin : ∀ x ∈ C, ∀ y ∈ D, ‖x₀ - y₀‖ ≤ ‖x - y‖ := by
    intro x hx y hy; rw [heq, setDist_def]
    exact csInf_le ⟨0, by rintro _ ⟨v, hv, _⟩; exact hv ▸ norm_nonneg v⟩
      ⟨y - x, norm_sub_rev x y, ⟨y, ⟨x, hx, y - x, mem_singleton _, add_sub_cancel x y⟩, hy⟩⟩
  have hminC : ∀ x ∈ C, 0 ≤ inner ℝ (x₀ - y₀) (x - x₀) :=
    fun x hx ↦ inner_sub_nonneg_of_isMinOn_norm hCconv hx₀ (fun z hz ↦ hmin z hz y₀ hy₀) hx
  have hminD : ∀ y ∈ D, 0 ≤ inner ℝ (y₀ - x₀) (y - y₀) :=
    fun y hy ↦ inner_sub_nonneg_of_isMinOn_norm hDconv hy₀ (fun z hz ↦ by
      simpa [norm_sub_rev] using hmin x₀ hx₀ z hz) hy
  let c : EuclideanSpace ℝ (Fin n) := ‖x₀ - y₀‖⁻¹ • (x₀ - y₀)
  have hc : ‖c‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  have hC_ge : ∀ x ∈ C, inner ℝ c x₀ ≤ inner ℝ c x := fun x hx ↦ by
    have h1 : 0 ≤ inner ℝ c (x - x₀) := by
      simp only [c, real_inner_smul_left]
      exact mul_nonneg (inv_nonneg.mpr hpos.le) (hminC x hx)
    rw [inner_sub_right] at h1; linarith
  have hD_le : ∀ y ∈ D, inner ℝ c y ≤ inner ℝ c y₀ := fun y hy ↦ by
    have h1 : 0 ≤ inner ℝ (y₀ - x₀) (y - y₀) := hminD y hy
    have h2 : inner ℝ (x₀ - y₀) (y - y₀) ≤ 0 := by
      rw [← neg_sub x₀ y₀, inner_neg_left] at h1; linarith
    have h3 : inner ℝ c (y - y₀) ≤ 0 := by
      simp only [c, real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hpos.le) h2
    rw [inner_sub_right] at h3; linarith
  have hC_bdd : BddBelow ((fun x ↦ inner ℝ c x) '' C) :=
    ⟨inner ℝ c x₀, by rintro _ ⟨x, hx, rfl⟩; exact hC_ge x hx⟩
  have hD_bdd : BddAbove ((fun x ↦ inner ℝ c x) '' D) :=
    ⟨inner ℝ c y₀, by rintro _ ⟨y, hy, rfl⟩; exact hD_le y hy⟩
  have hcost : costFun C c = inner ℝ c x₀ :=
    le_antisymm (costFun_le_inner_of_bddBelow hC_bdd hx₀)
      ((le_costFun_iff_of_bddBelow hCne hC_bdd _).mpr hC_ge)
  have hsupp : supportFun D c = inner ℝ c y₀ :=
    le_antisymm ((supportFun_le_iff_of_bddAbove hDne hD_bdd _).mpr hD_le)
      (inner_le_supportFun_of_bddAbove hD_bdd hy₀)
  refine ⟨c, hc, hC_bdd, hD_bdd, ?_⟩
  rw [signedDist_def, penetrationDepth_eq_zero_of_disjoint hdisj, sub_zero, ← heq, hcost, hsupp,
    ← inner_sub_right]
  simp only [c, real_inner_smul_left, real_inner_self_eq_norm_sq]
  field_simp [hpos.ne']

private lemma exists_unit_supportFun_le_costFun_of_disjoint_interior
    {C D : Set (EuclideanSpace ℝ (Fin n))}
    (hCne : C.Nonempty) (hCconv : Convex ℝ C)
    (hDclosed : IsClosed D) (hDconv : Convex ℝ D)
    (hDint_ne : (interior D).Nonempty) (hdisj : Disjoint C (interior D)) :
    ∃ c : EuclideanSpace ℝ (Fin n), ‖c‖ = 1 ∧
      BddBelow ((fun x ↦ inner ℝ c x) '' C) ∧
      BddAbove ((fun x ↦ inner ℝ c x) '' D) ∧
      supportFun D c ≤ costFun C c := by
  obtain ⟨f, u, hfU, hfC⟩ :=
    geometric_hahn_banach_open hDconv.interior isOpen_interior hCconv hdisj.symm
  let v : EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f
  have hfv : ∀ z, f z = inner ℝ v z := fun z ↦ by simp [v]
  have ⟨x₀, hx₀⟩ := hCne; have ⟨y₀, hy₀⟩ := hDint_ne
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h1 : (0 : ℝ) < u := by simpa [hfv, hv0] using hfU y₀ hy₀
    have h2 : u ≤ (0 : ℝ) := by simpa [hfv, hv0] using hfC x₀ hx₀
    linarith
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let c : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
  let u' : ℝ := ‖v‖⁻¹ * u
  have hc : ‖c‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have hU_lt : ∀ y ∈ interior D, inner ℝ c y < u' := fun y hy ↦ by
    simp only [c, u', real_inner_smul_left, ← hfv]
    exact mul_lt_mul_of_pos_left (hfU y hy) (inv_pos.mpr hv_pos)
  have hC_ge : ∀ x ∈ C, u' ≤ inner ℝ c x := fun x hx ↦ by
    simp only [c, u', real_inner_smul_left, ← hfv]
    exact mul_le_mul_of_nonneg_left (hfC x hx) (inv_nonneg.mpr hv_pos.le)
  have hclos : closure (interior D) = D :=
    (hDconv.closure_interior_eq_closure_of_nonempty_interior hDint_ne).trans hDclosed.closure_eq
  have hD_le : ∀ y ∈ D, inner ℝ c y ≤ u' := fun y hy ↦ by
    rw [← hclos] at hy
    exact isClosed_le (continuous_const.inner continuous_id) continuous_const
      |>.closure_subset_iff.mpr (fun z hz ↦ (hU_lt z hz).le) hy
  have hC_bdd : BddBelow ((fun x ↦ inner ℝ c x) '' C) :=
    ⟨u', by rintro _ ⟨x, hx, rfl⟩; exact hC_ge x hx⟩
  have hD_bdd : BddAbove ((fun x ↦ inner ℝ c x) '' D) :=
    ⟨u', by rintro _ ⟨y, hy, rfl⟩; exact hD_le y hy⟩
  have hDne : D.Nonempty := hDint_ne.mono interior_subset
  exact ⟨c, hc, hC_bdd, hD_bdd, ((supportFun_le_iff_of_bddAbove hDne hD_bdd u').mpr hD_le).trans
    ((le_costFun_iff_of_bddBelow hCne hC_bdd u').mpr hC_ge)⟩

/-- **Lemma 5**: For nonempty proper closed convex sets
$\mathcal{C}, \mathcal{D} \subseteq \mathbb{R}^n$ ($n \ge 1$) with at least one bounded such that
either $\mathrm{int}(\mathcal{D}) \neq \emptyset$ or $\mathcal{C} \cap \mathcal{D} = \emptyset$,
there exists a unit vector $c \in \mathbb{R}^n$ ($\|c\| = 1$) with directional bounds satisfying
$\mathrm{sd}(\mathcal{C}, \mathcal{D}) = \mu_{\mathcal{C}}(c) - \sigma_{\mathcal{D}}(c)$. -/
theorem exists_unit_costFun_sub_supportFun_eq_signedDist
    {C D : Set (EuclideanSpace ℝ (Fin n))}
    (hCclosed : IsClosed C) (hCne : C.Nonempty) (hCconv : Convex ℝ C) (hCne_univ : C ≠ Set.univ)
    (hDclosed : IsClosed D) (hDne : D.Nonempty) (hDconv : Convex ℝ D) (hDne_univ : D ≠ Set.univ)
    (hbdd : Bornology.IsBounded C ∨ Bornology.IsBounded D)
    (hreg : (interior D).Nonempty ∨ Disjoint C D) :
    ∃ c : EuclideanSpace ℝ (Fin n), ‖c‖ = 1 ∧
      BddBelow ((fun x ↦ inner ℝ c x) '' C) ∧
      BddAbove ((fun x ↦ inner ℝ c x) '' D) ∧
      signedDist C D = costFun C c - supportFun D c := by
  by_cases hdisj : Disjoint C D
  · exact exists_unit_eq_signedDist_of_disjoint hCclosed hCne hCconv hDclosed hDne hDconv hbdd hdisj
  · have hCD_inter : (C ∩ D).Nonempty := not_disjoint_iff_nonempty_inter.mp hdisj
    have hDint_ne : (interior D).Nonempty := hreg.resolve_right hdisj
    have hdist0 : setDist C D = 0 := setDist_eq_zero_of_inter_nonempty hCD_inter
    by_cases hdisj_int : Disjoint C (interior D)
    · have hpen0 : penetrationDepth C D = 0 :=
        penetrationDepth_eq_zero_of_disjoint_interior hdisj_int
      obtain ⟨c, hc, hC_bdd, hD_bdd, hle⟩ := exists_unit_supportFun_le_costFun_of_disjoint_interior
        hCne hCconv hDclosed hDconv hDint_ne hdisj_int
      obtain ⟨z, hzC, hzD⟩ := hCD_inter
      have hge : costFun C c ≤ supportFun D c :=
        (costFun_le_inner_of_bddBelow hC_bdd hzC).trans (inner_le_supportFun_of_bddAbove hD_bdd hzD)
      refine ⟨c, hc, hC_bdd, hD_bdd, ?_⟩
      rw [signedDist_def, hdist0, hpen0, sub_zero]; linarith
    · have hCint_inter : (C ∩ interior D).Nonempty :=
        not_disjoint_iff_nonempty_inter.mp hdisj_int
      have hsep_ex : ∃ v : EuclideanSpace ℝ (Fin n), Disjoint (C + {v}) (interior D) :=
        exists_disjoint_add_interior hCclosed hCconv hCne_univ hDclosed hDconv hDne_univ hbdd
      obtain ⟨t, ht_norm, ht_disj⟩ := exists_mem_norm_eq_penetrationDepth hsep_ex
      obtain ⟨c, hc, hCt_bdd, hD_bdd, hsep⟩ :=
        exists_unit_supportFun_le_costFun_of_disjoint_interior
        (hCne.add (singleton_nonempty t)) (hCconv.add (convex_singleton t))
        hDclosed hDconv hDint_ne ht_disj
      have hC_bdd : BddBelow ((fun x ↦ inner ℝ c x) '' C) := by
        obtain ⟨m, hm⟩ := hCt_bdd
        refine ⟨m - inner ℝ c t, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        have hmem : m ≤ inner ℝ c (x + t) := hm ⟨x + t, ⟨x, hx, t, mem_singleton t, rfl⟩, rfl⟩
        rw [inner_add_right] at hmem; linarith
      rw [costFun_add_singleton_of_bddBelow hCne hC_bdd] at hsep
      have hc_inner : inner ℝ c c = 1 := by rw [real_inner_self_eq_norm_sq, hc, one_pow]
      obtain ⟨z, hzC, hzint⟩ := hCint_inter
      obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hzint
      have hz_shift : z + (ε / 2) • c ∈ interior D := hball <| by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity), hc, mul_one]; linarith
      have hstrict : costFun C c < supportFun D c := by
        have h1 := costFun_le_inner_of_bddBelow hC_bdd hzC
        have h2 := inner_le_supportFun_of_bddAbove hD_bdd (interior_subset hz_shift)
        rw [inner_add_right, inner_smul_right, hc_inner, mul_one] at h2; linarith
      have hct_pos : 0 < inner ℝ c t := by linarith
      have hct_le_norm : inner ℝ c t ≤ ‖t‖ :=
        (le_abs_self _).trans ((abs_real_inner_le_norm c t).trans (by rw [hc, one_mul]))
      have hct_eq : inner ℝ c t = ‖t‖ := by
        refine le_antisymm hct_le_norm ?_
        by_contra hlt; push Not at hlt
        let κ : ℝ := inner ℝ c t
        have hκ_disj : Disjoint (C + {κ • c}) (interior D) := by
          rw [disjoint_left]
          rintro y ⟨x, hxC, w, hw, hxw⟩ hyint
          rw [mem_singleton_iff] at hw; subst hw; rw [← hxw] at hyint
          have h2 := costFun_le_inner_of_bddBelow hC_bdd hxC
          obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.mp isOpen_interior (x + κ • c) hyint
          have hy_shift : (x + κ • c) + (δ / 2) • c ∈ D := interior_subset <| hδball <| by
            rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (by positivity), hc, mul_one]; linarith
          have h4 := inner_le_supportFun_of_bddAbove hD_bdd hy_shift
          rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
            hc_inner, mul_one, mul_one] at h4
          linarith
        have hpen_le : penetrationDepth C D ≤ ‖κ • c‖ := by
          rw [penetrationDepth_def]
          exact csInf_le ⟨0, fun _ ⟨_, hr, _⟩ ↦ hr ▸ norm_nonneg _⟩ ⟨κ • c, rfl, hκ_disj⟩
        have hκ_norm : ‖κ • c‖ = κ := by
          rw [norm_smul, Real.norm_of_nonneg hct_pos.le, hc, mul_one]
        linarith
      refine ⟨c, hc, hC_bdd, hD_bdd, ?_⟩
      have hle_sd := costFun_sub_supportFun_le_signedDist_of_bdd hCne hDne hc hC_bdd hD_bdd
      rw [signedDist_def, hdist0, zero_sub, ← ht_norm, ← hct_eq] at hle_sd ⊢
      linarith

/-- Compact specialization of **Lemma 5**: for nonempty compact convex
sets $\mathcal{C}, \mathcal{D} \subseteq \mathbb{R}^n$ ($n \ge 1$) with
$(\mathrm{int}\,\mathcal{D}).\mathrm{Nonempty} \vee \mathrm{Disjoint}\,\mathcal{C}\,\mathcal{D}$,
there exists a unit vector $c$ attaining $\mathrm{sd}(\mathcal{C}, \mathcal{D}) =
\mu_{\mathcal{C}}(c) - \sigma_{\mathcal{D}}(c)$. -/
theorem exists_unit_costFun_sub_supportFun_eq_signedDist_of_isCompact [NeZero n]
    {C D : Set (EuclideanSpace ℝ (Fin n))}
    (hCcpt : IsCompact C) (hCne : C.Nonempty) (hCconv : Convex ℝ C)
    (hDcpt : IsCompact D) (hDne : D.Nonempty) (hDconv : Convex ℝ D)
    (hreg : (interior D).Nonempty ∨ Disjoint C D) :
    ∃ c : EuclideanSpace ℝ (Fin n), ‖c‖ = 1 ∧
      signedDist C D = costFun C c - supportFun D c := by
  obtain ⟨c', hc', heq'⟩ := Convex.exists_unit_costFun_sub_supportFun_eq_signedDist_of_isCompact
    hCcpt hCconv hCne hDcpt hDconv hDne hreg
  refine ⟨-c', by rw [norm_neg, hc'], ?_⟩
  rw [signedDist_eq_convexSignedDist hCne hCconv hDconv hreg,
    costFun_eq_neg_supportFun_neg C (-c'), supportFun_eq_neg_costFun_neg D (-c'), neg_neg]
  change Convex.signedDist C D = -(Convex.supportFun C c') - -(Convex.costFun D c')
  linarith [heq']

end Separation

/-! ### 3. Closed-ball support/cost functions and Minkowski ball inflation (Lemma 7) -/

section BallInflation

variable {n : ℕ}

/-- The support function of the closed ball `Metric.closedBall 0 r` of radius `r ≥ 0` is
`r * ‖c‖`. -/
theorem supportFun_closedBall_zero {r : ℝ} (hr : 0 ≤ r) (c : EuclideanSpace ℝ (Fin n)) :
    supportFun (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) c = r * ‖c‖ :=
  Convex.supportFun_closedBall hr c

/-- The cost function of the closed ball `Metric.closedBall 0 r` of radius `r ≥ 0` is
`-(r * ‖c‖)`. -/
theorem costFun_closedBall_zero {r : ℝ} (hr : 0 ≤ r) (c : EuclideanSpace ℝ (Fin n)) :
    costFun (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) c = -(r * ‖c‖) :=
  Convex.costFun_closedBall hr c

private lemma isClosed_add_isCompact {S K : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsClosed S) (hK : IsCompact K) : IsClosed (S + K) := by
  refine isSeqClosed_iff_isClosed.mp fun u z hu huz ↦ ?_
  choose a ha b hb hab using hu
  obtain ⟨y, hyK, φ, hφmono, hφlim⟩ := hK.tendsto_subseq hb
  have hzlim : Filter.Tendsto (fun k ↦ u (φ k) - b (φ k)) Filter.atTop (nhds (z - y)) :=
    (huz.comp hφmono.tendsto_atTop).sub hφlim
  have haeq : (fun k ↦ u (φ k) - b (φ k)) = fun k ↦ a (φ k) := by
    ext k; rw [← hab (φ k), add_sub_cancel_right]
  rw [haeq] at hzlim
  have hzyS : z - y ∈ S := hS.mem_of_tendsto hzlim (Filter.Eventually.of_forall fun k ↦ ha (φ k))
  exact ⟨z - y, hzyS, y, hyK, sub_add_cancel z y⟩

private lemma add_closedBall_ne_univ {S : Set (EuclideanSpace ℝ (Fin n))}
    (hSclosed : IsClosed S) (hSconv : Convex ℝ S) (hSne_univ : S ≠ Set.univ) (r : ℝ) :
    S + Metric.closedBall 0 r ≠ Set.univ := by
  by_cases hr : 0 ≤ r
  · rcases S.eq_empty_or_nonempty with rfl | hSne
    · simpa using hSne_univ
    · intro huniv
      obtain ⟨p, hp⟩ := (Set.ne_univ_iff_exists_notMem S).mp hSne_univ
      obtain ⟨f, u, hfp, hfS⟩ := geometric_hahn_banach_point_closed hSconv hSclosed hp
      let v : EuclideanSpace ℝ (Fin n) :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f
      have hfv : ∀ z, f z = inner ℝ v z := fun z ↦ by simp [v]
      obtain ⟨y₀, hy₀⟩ := hSne
      have hv_ne : v ≠ 0 := by
        intro hv0
        have h1 : (0 : ℝ) < u := by simpa [hfv, hv0] using hfp
        have h2 : u < (0 : ℝ) := by simpa [hfv, hv0] using hfS y₀ hy₀
        linarith
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      let w : EuclideanSpace ℝ (Fin n) := ((u - ‖v‖ * r - 1) / ‖v‖ ^ 2) • v
      obtain ⟨x, hx, b, hb, hadd⟩ := (huniv ▸ mem_univ w : w ∈ S + Metric.closedBall 0 r)
      have hb_norm : ‖b‖ ≤ r := by simpa using hb
      have hvb : -(‖v‖ * r) ≤ inner ℝ v b := by
        have habs := abs_le.mp ((abs_real_inner_le_norm v b).trans
          (mul_le_mul_of_nonneg_left hb_norm (norm_nonneg v)))
        exact habs.1
      have hvw : inner ℝ v w = u - ‖v‖ * r - 1 := by
        dsimp [w]
        rw [inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hv_pos.ne']
      rw [← hadd, inner_add_right] at hvw
      have hvx : u < inner ℝ v x := by simpa [hfv] using hfS x hx
      linarith
  · push Not at hr
    rw [Metric.closedBall_eq_empty.mpr hr, add_empty]
    exact Set.empty_ne_univ

private lemma bddBelow_inner_add {A B : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} (hA : BddBelow ((fun x ↦ inner ℝ c x) '' A))
    (hB : BddBelow ((fun x ↦ inner ℝ c x) '' B)) :
    BddBelow ((fun x ↦ inner ℝ c x) '' (A + B)) := by
  obtain ⟨mA, hmA⟩ := hA; obtain ⟨mB, hmB⟩ := hB
  refine ⟨mA + mB, ?_⟩
  rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩; dsimp only; rw [inner_add_right]
  exact add_le_add (hmA (mem_image_of_mem _ hx)) (hmB (mem_image_of_mem _ hy))

private lemma bddAbove_inner_add {A B : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} (hA : BddAbove ((fun x ↦ inner ℝ c x) '' A))
    (hB : BddAbove ((fun x ↦ inner ℝ c x) '' B)) :
    BddAbove ((fun x ↦ inner ℝ c x) '' (A + B)) := by
  obtain ⟨MA, hMA⟩ := hA; obtain ⟨MB, hMB⟩ := hB
  refine ⟨MA + MB, ?_⟩
  rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩; dsimp only; rw [inner_add_right]
  exact add_le_add (hMA (mem_image_of_mem _ hx)) (hMB (mem_image_of_mem _ hy))

/-- **Lemma 7**: For nonempty proper closed convex sets
$\mathcal{C}, \mathcal{D} \subseteq \mathbb{R}^n$ ($n \ge 1$) with at least one bounded and
radii $r_{\mathcal{C}}, r_{\mathcal{D}} \ge 0$ such that
$(\mathrm{int}\,\mathcal{D}).\mathrm{Nonempty}$ or
$\mathrm{Disjoint}\,(\mathcal{C} \oplus B_{r_{\mathcal{C}}})\,
(\mathcal{D} \oplus B_{r_{\mathcal{D}}})$,
$$\mathrm{sd}(\mathcal{C} \oplus B_{r_{\mathcal{C}}}, \mathcal{D} \oplus B_{r_{\mathcal{D}}}) =
\mathrm{sd}(\mathcal{C}, \mathcal{D}) - r_{\mathcal{C}} - r_{\mathcal{D}}.$$ -/
theorem signedDist_add_closedBall {C D : Set (EuclideanSpace ℝ (Fin n))}
    (hCclosed : IsClosed C) (hCne : C.Nonempty) (hCconv : Convex ℝ C) (hCne_univ : C ≠ Set.univ)
    (hDclosed : IsClosed D) (hDne : D.Nonempty) (hDconv : Convex ℝ D) (hDne_univ : D ≠ Set.univ)
    (hbdd : Bornology.IsBounded C ∨ Bornology.IsBounded D)
    {rC rD : ℝ} (hrC : 0 ≤ rC) (hrD : 0 ≤ rD)
    (hreg : (interior D).Nonempty ∨
      Disjoint (C + Metric.closedBall 0 rC) (D + Metric.closedBall 0 rD)) :
    signedDist (C + Metric.closedBall 0 rC) (D + Metric.closedBall 0 rD) =
      signedDist C D - rC - rD := by
  have hBCne := Metric.nonempty_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))).mpr hrC
  have hBDne := Metric.nonempty_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))).mpr hrD
  have hBCcpt : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) rC) :=
    isCompact_closedBall 0 rC
  have hBDcpt : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) rD) :=
    isCompact_closedBall 0 rD
  have hCsub : C ⊆ C + Metric.closedBall 0 rC :=
    fun x hx ↦ ⟨x, hx, 0, Metric.mem_closedBall_self hrC, add_zero x⟩
  have hDsub : D ⊆ D + Metric.closedBall 0 rD :=
    fun y hy ↦ ⟨y, hy, 0, Metric.mem_closedBall_self hrD, add_zero y⟩
  have hcalc : ∀ {c : EuclideanSpace ℝ (Fin n)}, ‖c‖ = 1 →
      BddBelow ((fun x ↦ inner ℝ c x) '' C) → BddAbove ((fun x ↦ inner ℝ c x) '' D) →
      costFun (C + Metric.closedBall 0 rC) c - supportFun (D + Metric.closedBall 0 rD) c =
        costFun C c - supportFun D c - rC - rD := by
    intro c hc hCb hDb
    rw [costFun_add_of_bddBelow hCne hCb hBCne (bddBelow_inner_image hBCcpt.isBounded c),
      supportFun_add_of_bddAbove hDne hDb hBDne (bddAbove_inner_image hBDcpt.isBounded c),
      costFun_closedBall_zero hrC, supportFun_closedBall_zero hrD, hc, mul_one, mul_one]; ring
  refine le_antisymm ?_ ?_
  · obtain ⟨c, hc, hC1b, hD1b, heq⟩ := exists_unit_costFun_sub_supportFun_eq_signedDist
      (isClosed_add_isCompact hCclosed hBCcpt) (hCne.add hBCne)
      (hCconv.add (convex_closedBall 0 rC)) (add_closedBall_ne_univ hCclosed hCconv hCne_univ rC)
      (isClosed_add_isCompact hDclosed hBDcpt) (hDne.add hBDne)
      (hDconv.add (convex_closedBall 0 rD)) (add_closedBall_ne_univ hDclosed hDconv hDne_univ rD)
      (hbdd.imp (·.add hBCcpt.isBounded) (·.add hBDcpt.isBounded))
      (hreg.imp_left fun ⟨y₀, hy₀⟩ ↦ ⟨y₀, interior_mono hDsub hy₀⟩)
    have hCb := hC1b.mono (image_mono hCsub); have hDb := hD1b.mono (image_mono hDsub)
    have hle := costFun_sub_supportFun_le_signedDist_of_bdd hCne hDne hc hCb hDb
    rw [heq, hcalc hc hCb hDb]; linarith
  · obtain ⟨c, hc, hCb, hDb, heq⟩ := exists_unit_costFun_sub_supportFun_eq_signedDist
      hCclosed hCne hCconv hCne_univ hDclosed hDne hDconv hDne_univ hbdd
      (hreg.imp_right fun hdisj ↦ hdisj.mono hCsub hDsub)
    have hle := costFun_sub_supportFun_le_signedDist_of_bdd (hCne.add hBCne) (hDne.add hBDne) hc
      (bddBelow_inner_add hCb (bddBelow_inner_image hBCcpt.isBounded c))
      (bddAbove_inner_add hDb (bddAbove_inner_image hBDcpt.isBounded c))
    rw [hcalc hc hCb hDb, ← heq] at hle; exact hle

/-- Compact specialization of **Lemma 7**: Minkowski closed-ball
inflation identity for nonempty compact convex sets. -/
theorem signedDist_add_closedBall_of_isCompact [NeZero n]
    {C D : Set (EuclideanSpace ℝ (Fin n))}
    (hCcpt : IsCompact C) (hCne : C.Nonempty) (hCconv : Convex ℝ C)
    (hDcpt : IsCompact D) (hDne : D.Nonempty) (hDconv : Convex ℝ D)
    {rC rD : ℝ} (hrC : 0 ≤ rC) (hrD : 0 ≤ rD)
    (hreg : (interior D).Nonempty ∨
      Disjoint (C + Metric.closedBall 0 rC) (D + Metric.closedBall 0 rD)) :
    signedDist (C + Metric.closedBall 0 rC) (D + Metric.closedBall 0 rD) =
      signedDist C D - rC - rD :=
  signedDist_add_closedBall hCcpt.isClosed hCne hCconv (ne_univ_of_isBounded hCcpt.isBounded)
    hDcpt.isClosed hDne hDconv (ne_univ_of_isBounded hDcpt.isBounded)
    (Or.inl hCcpt.isBounded) hrC hrD hreg

end BallInflation

/-! ### 4. Boundary sharpness witnesses in 1D and non-degenerate $\mathbb{R}^2$ witnesses -/

section Witnesses

private lemma closedBall_zero_one_eq_Icc_1d :
    ({x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Icc (-1) 1} :
      Set (EuclideanSpace ℝ (Fin 1))) = Metric.closedBall 0 1 := by
  ext x
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  simp only [mem_ofPred_eq, mem_Icc, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
    Finset.sum_singleton, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, abs_le]

/-- In `ℝ¹`, for the nonempty compact convex sets `C = [-1, 1]` and `D = {0}` (where
`interior D = ∅` and `C ∩ D = {0} ≠ ∅`), the literal `interior D`-based signed distance under
Eq. (2)–(3) satisfies `penetrationDepth C D = 0` and `signedDist C D = 0`, whereas
`costFun C c - supportFun D c = -1 ≠ 0` for every unit vector `c` (`‖c‖ = 1`), refuting the
unregularized statement of Lemma 5. -/
theorem counterexample_sd_c_exists_1d :
    let C : Set (EuclideanSpace ℝ (Fin 1)) := {x | x.ofLp 0 ∈ Set.Icc (-1) 1}
    let D : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧
      D.Nonempty ∧ IsCompact D ∧ Convex ℝ D ∧
      penetrationDepth C D = 0 ∧
      signedDist C D = 0 ∧
      ∀ c : EuclideanSpace ℝ (Fin 1), ‖c‖ = 1 →
        costFun C c - supportFun D c = -1 ∧ costFun C c - supportFun D c ≠ signedDist C D := by
  intro C D
  have hC_ball : C = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    closedBall_zero_one_eq_Icc_1d
  have hDint : interior D = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hx0 : x = 0 := mem_singleton_iff.mp (interior_subset hx); subst hx0
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ ε / 2
    have hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) ε := by
      rw [mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        y, Real.norm_eq_abs, sq_abs, Real.sqrt_sq (by positivity : 0 ≤ ε / 2)]
      linarith
    have hval := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0)
      (mem_singleton_iff.mp (interior_subset (hball hy)))
    simp [y] at hval; linarith
  have hpen0 : penetrationDepth C D = 0 :=
    penetrationDepth_eq_zero_of_disjoint_interior (by simp [hDint])
  have hsd0 : signedDist C D = 0 := by
    rw [signedDist_def,
      setDist_eq_zero_of_inter_nonempty ⟨0, by simp [C], mem_singleton 0⟩,
      hpen0, sub_zero]
  refine ⟨hC_ball ▸ Metric.nonempty_closedBall.mpr zero_le_one,
    hC_ball ▸ isCompact_closedBall 0 1, hC_ball ▸ convex_closedBall 0 1,
    singleton_nonempty 0, isCompact_singleton, convex_singleton 0, hpen0, hsd0, fun c hc ↦ ?_⟩
  have hval : costFun C c - supportFun D c = -1 := by
    rw [hC_ball, costFun_closedBall_zero zero_le_one, hc, one_mul, supportFun_def]
    simp [D]
  exact ⟨hval, by linarith⟩

/-- In `ℝ¹`, for `C = [-1, 1]` and `D = {0}`, literal `signedDist C D = 0` under Eq. (2)–(3),
whereas `signedDist (C + closedBall 0 0) (D + closedBall 0 1) = -2 ≠ -1 = signedDist C D - 0 - 1`,
refuting the unregularized statement of Lemma 7. -/
theorem counterexample_sd_ball_1d :
    let C : Set (EuclideanSpace ℝ (Fin 1)) := {x | x.ofLp 0 ∈ Set.Icc (-1) 1}
    let D : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧
      D.Nonempty ∧ IsCompact D ∧ Convex ℝ D ∧
      signedDist C D = 0 ∧
      signedDist (C + Metric.closedBall 0 0) (D + Metric.closedBall 0 1) = -2 ∧
      signedDist (C + Metric.closedBall 0 0) (D + Metric.closedBall 0 1) ≠
        signedDist C D - 0 - 1 := by
  intro C D
  obtain ⟨hCne, hCcpt, hCconv, hDne, hDcpt, hDconv, _, hsd0, _⟩ := counterexample_sd_c_exists_1d
  have hC_ball : C = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    closedBall_zero_one_eq_Icc_1d
  have hC0 : C + Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 0 = C := by
    rw [Metric.closedBall_zero]; simp
  have hD1 : D + Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 = C := by
    rw [hC_ball]; simp [D]
  have hsd_infl : signedDist (C + Metric.closedBall 0 0) (D + Metric.closedBall 0 1) = -2 := by
    have hC_int : (interior C).Nonempty :=
      ⟨0, by rw [hC_ball, interior_closedBall _ one_ne_zero]; exact mem_ball_self zero_lt_one⟩
    rw [hC0, hD1, signedDist_eq_convexSignedDist
      (hC_ball ▸ Metric.nonempty_closedBall.mpr zero_le_one)
      (hC_ball ▸ convex_closedBall 0 1) (hC_ball ▸ convex_closedBall 0 1) (Or.inl hC_int)]
    have hball_eq := Convex.signedDist_add_closedBall_of_isCompact
      isCompact_singleton (convex_singleton (0 : EuclideanSpace ℝ (Fin 1))) (singleton_nonempty 0)
      (hC_ball ▸ isCompact_closedBall 0 1) (hC_ball ▸ convex_closedBall 0 1)
      (hC_ball ▸ Metric.nonempty_closedBall.mpr zero_le_one)
      (Or.inl hC_int) zero_le_one
    have h0C : Convex.signedDist ({0} : Set (EuclideanSpace ℝ (Fin 1))) C = -1 := by
      have hsd_unit : ∃ c : EuclideanSpace ℝ (Fin 1), ‖c‖ = 1 ∧
          Convex.costFun C c - Convex.supportFun ({0} : Set (EuclideanSpace ℝ (Fin 1))) c =
            Convex.signedDist ({0} : Set (EuclideanSpace ℝ (Fin 1))) C :=
        Convex.exists_unit_costFun_sub_supportFun_eq_signedDist_of_isCompact
          isCompact_singleton (convex_singleton 0) (singleton_nonempty 0)
          (hC_ball ▸ isCompact_closedBall 0 1) (hC_ball ▸ convex_closedBall 0 1)
          (hC_ball ▸ Metric.nonempty_closedBall.mpr zero_le_one) (Or.inl hC_int)
      obtain ⟨c, hc, hce⟩ := hsd_unit
      rw [← hce, hC_ball, Convex.costFun_closedBall zero_le_one, hc, mul_one]
      simp [Convex.supportFun_def]
    have hC_shift : ({0} : Set (EuclideanSpace ℝ (Fin 1))) + Metric.closedBall 0 1 = C := by
      rw [hC_ball]; simp
    rw [hC_shift, h0C] at hball_eq
    linarith
  exact ⟨hCne, hCcpt, hCconv, hDne, hDcpt, hDconv, hsd0, hsd_infl, by linarith⟩

/-- Unconditional non-degenerate joint-hypothesis witness in `ℝ²` for Lemma 5 and Lemma 7. -/
theorem witness_lemma5_lemma7_r2 :
    let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall (WithLp.toLp 2 ![4, 0]) 1
    IsCompact C ∧ C.Nonempty ∧ Convex ℝ C ∧
      IsCompact D ∧ D.Nonempty ∧ Convex ℝ D ∧
      ((interior D).Nonempty ∨ Disjoint C D) ∧
      (∃ c : EuclideanSpace ℝ (Fin 2), ‖c‖ = 1 ∧
        signedDist C D = costFun C c - supportFun D c) ∧
      signedDist (C + Metric.closedBall 0 (1 / 2)) (D + Metric.closedBall 0 (1 / 2)) =
        signedDist C D - (1 / 2) - (1 / 2) := by
  intro C D
  have hCcpt : IsCompact C := isCompact_closedBall 0 1
  have hCne : C.Nonempty := Metric.nonempty_closedBall.mpr zero_le_one
  have hCconv : Convex ℝ C := convex_closedBall 0 1
  have hDcpt : IsCompact D := isCompact_closedBall _ 1
  have hDne : D.Nonempty := Metric.nonempty_closedBall.mpr zero_le_one
  have hDconv : Convex ℝ D := convex_closedBall _ 1
  have hDint : (interior D).Nonempty := ⟨WithLp.toLp 2 ![4, 0], by
    rw [interior_closedBall _ one_ne_zero]
    exact mem_ball_self zero_lt_one⟩
  refine ⟨hCcpt, hCne, hCconv, hDcpt, hDne, hDconv, Or.inl hDint,
    exists_unit_costFun_sub_supportFun_eq_signedDist_of_isCompact
      hCcpt hCne hCconv hDcpt hDne hDconv (Or.inl hDint),
    signedDist_add_closedBall_of_isCompact
      hCcpt hCne hCconv hDcpt hDne hDconv (by norm_num) (by norm_num) (Or.inl hDint)⟩

end Witnesses

end Papers.arxiv_2302_09704
