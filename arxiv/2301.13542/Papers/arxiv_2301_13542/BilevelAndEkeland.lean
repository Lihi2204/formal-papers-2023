module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavia Esposito, Laura Selicato, Caterina
   Sportelli, "Theoretical aspects in penalty hyperparameters optimization", arXiv:2301.13542,
   https://arxiv.org/abs/2301.13542, DOI: https://doi.org/10.1007/s00009-023-02497-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic

import PaperLib.Analysis.Variational.Ekeland

/-!
# Bi-level Hyperparameter Optimization and Ekeland's Variational Principle

This module formalizes the bi-level formulation of penalty hyperparameter optimization (HPO) and
the variational principle preliminaries from Sections 2 and 3 of Flavia Esposito, Laura Selicato,
and Caterina Sportelli, *Theoretical aspects in penalty hyperparameters optimization*
(`arXiv:2301.13542`).

## Main declarations

- **Bi-level HPO formulation**:
  - `Papers.arxiv_2301_13542.innerArgmin`: set of global minimizers of the inner objective
    `L lam`.
  - `Papers.arxiv_2301_13542.responseFunction`: outer response functional
    `J(lam) = inf {E(w, lam) | w ∈ argmin L lam}`.
  - `Papers.arxiv_2301_13542.supervisedInnerLoss`,
    `Papers.arxiv_2301_13542.supervisedOuterLoss`: supervised penalized empirical training loss
    and validation error.
  - `Papers.arxiv_2301_13542.unsupervisedOuterLoss`,
    `Papers.arxiv_2301_13542.unsupervisedInnerLoss`: unsupervised outer empirical error and inner
    penalized objective with general penalty functional `R(lam, w)`.
- **Existence of bi-level optimal solutions under compactness and boundedness**:
  - `Papers.arxiv_2301_13542.continuousOn_innerMinimizer_of_hypothesis`: continuity of the unique
    inner minimizer map `lam ↦ wStar lam` on `Λ` under joint continuity and boundedness of inner
    solutions in a proper metric space.
  - `Papers.arxiv_2301_13542.continuousOn_responseFunction_of_hypothesis`: continuity of the
    response function `responseFunction E L` on `Λ`.
  - `Papers.arxiv_2301_13542.exists_bilevel_minimizer_of_hypothesis`: existence of an optimal
    hyperparameter `lam_star ∈ Λ` and accompanying inner minimizer `w_star` attaining the bi-level
    minimum.
  - `Papers.arxiv_2301_13542.exists_bilevel_hypothesis_witness`: concrete Tikhonov-regularized
    quadratic witness on `EuclideanSpace ℝ (Fin 2)` and `Set.Icc (1 : ℝ) 2`.
- **Ekeland's variational principle and its square-root specialization**:
  - `Papers.arxiv_2301_13542.ekeland_variational_principle`: real-valued two-parameter Ekeland
    variational principle on a complete metric space.
  - `Papers.arxiv_2301_13542.ekeland_sqrt_corollary`: real-valued `√ε`-localized Ekeland
    corollary.
  - `Papers.arxiv_2301_13542.ekeland_variational_principle_ereal`: extended-real (`EReal`) Ekeland
    variational principle for proper lower semicontinuous functionals bounded below.
  - `Papers.arxiv_2301_13542.ekeland_sqrt_corollary_ereal`: extended-real `√ε`-localized Ekeland
    corollary.
  - `Papers.arxiv_2301_13542.exists_ereal_ekeland_witness`: non-degenerate extended-real witness
    taking both finite values and `⊤` with an unattained infimum.

## Source correspondence

Read against `main.tex` (`arXiv:2301.13542`):

- Eqs. (4), (5): `Papers.arxiv_2301_13542.innerArgmin`,
  `Papers.arxiv_2301_13542.responseFunction`,
  `Papers.arxiv_2301_13542.responseFunction_le_of_mem_innerArgmin`.
- Hypothesis 1, Eq. (7): `Papers.arxiv_2301_13542.responseFunction_eq_of_unique`,
  `Papers.arxiv_2301_13542.continuousOn_innerMinimizer_of_hypothesis`,
  `Papers.arxiv_2301_13542.continuousOn_responseFunction_of_hypothesis`,
  `Papers.arxiv_2301_13542.exists_bilevel_minimizer_of_hypothesis`,
  `Papers.arxiv_2301_13542.exists_bilevel_hypothesis_witness`.
- Eqs. (8)–(9): `Papers.arxiv_2301_13542.supervisedInnerLoss`,
  `Papers.arxiv_2301_13542.supervisedOuterLoss`,
  `Papers.arxiv_2301_13542.supervisedInnerLoss_eq_outer_add_mul_penalty`.
- Theorem 1: `Papers.arxiv_2301_13542.ekeland_variational_principle`,
  `Papers.arxiv_2301_13542.ekeland_variational_principle_ereal`.
- Eqs. (10), (11): `Papers.arxiv_2301_13542.unsupervisedOuterLoss`,
  `Papers.arxiv_2301_13542.unsupervisedInnerLoss`,
  `Papers.arxiv_2301_13542.unsupervisedInnerLoss_eq_outer_add_penalty`.
- Corollary 1: `Papers.arxiv_2301_13542.ekeland_sqrt_corollary`,
  `Papers.arxiv_2301_13542.ekeland_sqrt_corollary_ereal`,
  `Papers.arxiv_2301_13542.exists_ereal_ekeland_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2301_13542

open Filter Set Topology

/-! ### Bi-level HPO formulation -/

section BilevelFormulation

variable {W Λ : Type*}

/-- The set of global minimizers of the inner objective `L lam : W → ℝ`. -/
def innerArgmin (L : Λ → W → ℝ) (lam : Λ) : Set W :=
  {w | IsMinOn (L lam) univ w}

/-- Definitional equality expanding `Papers.arxiv_2301_13542.innerArgmin`. -/
theorem innerArgmin_def (L : Λ → W → ℝ) (lam : Λ) :
    innerArgmin L lam = {w | IsMinOn (L lam) univ w} := rfl

@[simp, grind =]
theorem mem_innerArgmin_iff {L : Λ → W → ℝ} {lam : Λ} {w : W} :
    w ∈ innerArgmin L lam ↔ IsMinOn (L lam) univ w := Iff.rfl

/-- Characterization of membership in `Papers.arxiv_2301_13542.innerArgmin` by pointwise
optimality. -/
theorem mem_innerArgmin_iff_forall_le {L : Λ → W → ℝ} {lam : Λ} {w : W} :
    w ∈ innerArgmin L lam ↔ ∀ u : W, L lam w ≤ L lam u := by
  simp [isMinOn_univ_iff]

/-- If `L lam` admits a global minimizer, then `Papers.arxiv_2301_13542.innerArgmin L lam` is
nonempty. -/
theorem innerArgmin_nonempty_of_exists_isMinOn {L : Λ → W → ℝ} {lam : Λ}
    (h : ∃ w : W, IsMinOn (L lam) univ w) : (innerArgmin L lam).Nonempty := h

/-- The response function `J(lam) = inf {E(w, lam) | w ∈ argmin L lam}` of a bi-level
hyperparameter optimization problem. -/
noncomputable def responseFunction (E : W → Λ → ℝ) (L : Λ → W → ℝ) (lam : Λ) : ℝ :=
  sInf ((fun w ↦ E w lam) '' innerArgmin L lam)

/-- Definitional equality expanding `Papers.arxiv_2301_13542.responseFunction`. -/
theorem responseFunction_def (E : W → Λ → ℝ) (L : Λ → W → ℝ) (lam : Λ) :
    responseFunction E L lam = sInf ((fun w ↦ E w lam) '' innerArgmin L lam) := rfl

/-- When the inner problem has a unique minimizer `w₀`, the response function evaluates directly to
`E w₀ lam`. -/
theorem responseFunction_eq_of_unique {E : W → Λ → ℝ} {L : Λ → W → ℝ} {lam : Λ} {w₀ : W}
    (h : innerArgmin L lam = {w₀}) : responseFunction E L lam = E w₀ lam := by
  rw [responseFunction_def, h, image_singleton, csInf_singleton]

/-- Every inner minimizer `w ∈ innerArgmin L lam` upper-bounds the response function whenever the
image of `E · lam` on `innerArgmin L lam` is bounded below. -/
theorem responseFunction_le_of_mem_innerArgmin {E : W → Λ → ℝ} {L : Λ → W → ℝ} {lam : Λ} {w : W}
    (hbdd : BddBelow ((fun u ↦ E u lam) '' innerArgmin L lam)) (hw : w ∈ innerArgmin L lam) :
    responseFunction E L lam ≤ E w lam :=
  csInf_le hbdd (mem_image_of_mem _ hw)

/-- Any uniform lower bound for `E · lam` on a nonempty inner argmin set lower-bounds the response
function. -/
theorem le_responseFunction_of_forall_mem_innerArgmin {E : W → Λ → ℝ} {L : Λ → W → ℝ} {lam : Λ}
    {c : ℝ} (hne : (innerArgmin L lam).Nonempty)
    (h : ∀ w ∈ innerArgmin L lam, c ≤ E w lam) :
    c ≤ responseFunction E L lam := by
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨w, hw, rfl⟩
  exact h w hw

end BilevelFormulation

/-! ### Supervised and unsupervised empirical loss formulations -/

section EmpiricalLosses

/-- Penalized empirical training loss for supervised hyperparameter optimization:
`∑ i ∈ D_tr, loss (model w (data i).1) (data i).2 + lam * penalty w`. -/
def supervisedInnerLoss {ι W X Y : Type*} (D_tr : Finset ι) (data : ι → X × Y)
    (loss : Y → Y → ℝ) (model : W → X → Y) (penalty : W → ℝ) (lam : ℝ) (w : W) : ℝ :=
  (∑ i ∈ D_tr, loss (model w (data i).1) (data i).2) + lam * penalty w

/-- Definitional equality expanding `Papers.arxiv_2301_13542.supervisedInnerLoss`. -/
theorem supervisedInnerLoss_def {ι W X Y : Type*} (D_tr : Finset ι) (data : ι → X × Y)
    (loss : Y → Y → ℝ) (model : W → X → Y) (penalty : W → ℝ) (lam : ℝ) (w : W) :
    supervisedInnerLoss D_tr data loss model penalty lam w =
      (∑ i ∈ D_tr, loss (model w (data i).1) (data i).2) + lam * penalty w := rfl

/-- Unregularized empirical validation loss for supervised hyperparameter optimization:
`∑ i ∈ D_val, loss (model w (data i).1) (data i).2`. -/
def supervisedOuterLoss {ι W X Y : Type*} (D_val : Finset ι) (data : ι → X × Y)
    (loss : Y → Y → ℝ) (model : W → X → Y) (w : W) : ℝ :=
  ∑ i ∈ D_val, loss (model w (data i).1) (data i).2

/-- Definitional equality expanding `Papers.arxiv_2301_13542.supervisedOuterLoss`. -/
theorem supervisedOuterLoss_def {ι W X Y : Type*} (D_val : Finset ι) (data : ι → X × Y)
    (loss : Y → Y → ℝ) (model : W → X → Y) (w : W) :
    supervisedOuterLoss D_val data loss model w =
      ∑ i ∈ D_val, loss (model w (data i).1) (data i).2 := rfl

@[simp, grind =]
theorem supervisedOuterLoss_empty {ι W X Y : Type*} (data : ι → X × Y) (loss : Y → Y → ℝ)
    (model : W → X → Y) (w : W) :
    supervisedOuterLoss (∅ : Finset ι) data loss model w = 0 := by
  simp [supervisedOuterLoss_def]

/-- The supervised inner loss equals the empirical loss on `D_tr` plus `lam * penalty w`. -/
@[simp, grind =]
theorem supervisedInnerLoss_eq_outer_add_mul_penalty {ι W X Y : Type*} (D_tr : Finset ι)
    (data : ι → X × Y) (loss : Y → Y → ℝ) (model : W → X → Y) (penalty : W → ℝ) (lam : ℝ)
    (w : W) :
    supervisedInnerLoss D_tr data loss model penalty lam w =
      supervisedOuterLoss D_tr data loss model w + lam * penalty w := rfl

/-- At zero penalty coefficient, the supervised inner loss coincides with the unregularized
empirical loss on `D_tr`. -/
theorem supervisedInnerLoss_zero {ι W X Y : Type*} (D_tr : Finset ι) (data : ι → X × Y)
    (loss : Y → Y → ℝ) (model : W → X → Y) (penalty : W → ℝ) (w : W) :
    supervisedInnerLoss D_tr data loss model penalty 0 w =
      supervisedOuterLoss D_tr data loss model w := by
  simp

/-- Outer empirical error for unsupervised hyperparameter optimization on data indexed by `D`:
`∑ i ∈ D, loss (model w (data i))`. -/
def unsupervisedOuterLoss {ι W X Z : Type*} (D : Finset ι) (data : ι → X)
    (loss : Z → ℝ) (model : W → X → Z) (w : W) : ℝ :=
  ∑ i ∈ D, loss (model w (data i))

/-- Definitional equality expanding `Papers.arxiv_2301_13542.unsupervisedOuterLoss`. -/
theorem unsupervisedOuterLoss_def {ι W X Z : Type*} (D : Finset ι) (data : ι → X)
    (loss : Z → ℝ) (model : W → X → Z) (w : W) :
    unsupervisedOuterLoss D data loss model w = ∑ i ∈ D, loss (model w (data i)) := rfl

@[simp, grind =]
theorem unsupervisedOuterLoss_empty {ι W X Z : Type*} (data : ι → X) (loss : Z → ℝ)
    (model : W → X → Z) (w : W) :
    unsupervisedOuterLoss (∅ : Finset ι) data loss model w = 0 := by
  simp [unsupervisedOuterLoss_def]

/-- Inner penalized objective for unsupervised hyperparameter optimization with general penalty
functional `penalty : Λ → W → ℝ`: `∑ i ∈ D, loss (model w (data i)) + penalty lam w`. -/
def unsupervisedInnerLoss {ι W X Z Λ : Type*} (D : Finset ι) (data : ι → X)
    (loss : Z → ℝ) (model : W → X → Z) (penalty : Λ → W → ℝ) (lam : Λ) (w : W) : ℝ :=
  (∑ i ∈ D, loss (model w (data i))) + penalty lam w

/-- Definitional equality expanding `Papers.arxiv_2301_13542.unsupervisedInnerLoss`. -/
theorem unsupervisedInnerLoss_def {ι W X Z Λ : Type*} (D : Finset ι) (data : ι → X)
    (loss : Z → ℝ) (model : W → X → Z) (penalty : Λ → W → ℝ) (lam : Λ) (w : W) :
    unsupervisedInnerLoss D data loss model penalty lam w =
      (∑ i ∈ D, loss (model w (data i))) + penalty lam w := rfl

/-- The unsupervised inner objective decomposes as the unsupervised outer error plus the penalty
functional `penalty lam w`. -/
@[simp, grind =]
theorem unsupervisedInnerLoss_eq_outer_add_penalty {ι W X Z Λ : Type*} (D : Finset ι)
    (data : ι → X) (loss : Z → ℝ) (model : W → X → Z) (penalty : Λ → W → ℝ) (lam : Λ) (w : W) :
    unsupervisedInnerLoss D data loss model penalty lam w =
      unsupervisedOuterLoss D data loss model w + penalty lam w := rfl

end EmpiricalLosses

/-! ### Existence of bi-level optimal solutions -/

section BilevelExistence

/-- **Continuity of the unique inner minimizer map.** Let `Λ` be a subset of a topological space
`P` and let `W` be a proper metric space. Suppose `(w, lam) ↦ L lam w` is jointly continuous on
`Set.univ ×ˢ Λ`, the inner argmin `innerArgmin L lam` is the singleton `{wStar lam}` for every
`lam ∈ Λ`, and the union `⋃ lam ∈ Λ, innerArgmin L lam` is bounded. Then `wStar` is continuous on
`Λ`. -/
theorem continuousOn_innerMinimizer_of_hypothesis {P W : Type*} [TopologicalSpace P]
    [MetricSpace W] [ProperSpace W] {Λ : Set P} {L : P → W → ℝ} {wStar : P → W}
    (hL_cont : ContinuousOn (fun p : W × P ↦ L p.2 p.1) (univ ×ˢ Λ))
    (hwStar : ∀ lam ∈ Λ, innerArgmin L lam = {wStar lam})
    (hbdd : Bornology.IsBounded (⋃ lam ∈ Λ, innerArgmin L lam)) :
    ContinuousOn wStar Λ := by
  intro lam hlam
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (wStar lam) |>.mp hbdd
  have hK : IsCompact (Metric.closedBall (wStar lam) R) := isCompact_closedBall (wStar lam) R
  have hmemK : ∀ μ ∈ Λ, wStar μ ∈ Metric.closedBall (wStar lam) R := fun μ hμ ↦ by
    refine hR (mem_biUnion hμ ?_)
    rw [hwStar μ hμ]
    exact mem_singleton _
  have hev : ∀ᶠ μ in 𝓝[Λ] lam, wStar μ ∈ Metric.closedBall (wStar lam) R :=
    eventually_nhdsWithin_of_forall hmemK
  refine hK.tendsto_nhds_of_unique_mapClusterPt hev fun w₀ _ hcl ↦ ?_
  have hw₀_min : w₀ ∈ innerArgmin L lam := by
    rw [mem_innerArgmin_iff_forall_le]
    intro u
    by_contra hlt
    push Not at hlt
    let m : ℝ := (L lam u + L lam w₀) / 2
    have hlt_u : L lam u < m := by dsimp [m]; linarith
    have hlt_w₀ : m < L lam w₀ := by dsimp [m]; linarith
    have hcont_w₀ : ContinuousWithinAt (fun p : W × P ↦ L p.2 p.1) (univ ×ˢ Λ) (w₀, lam) :=
      hL_cont (w₀, lam) ⟨mem_univ w₀, hlam⟩
    have hcont_u : ContinuousWithinAt (fun p : W × P ↦ L p.2 p.1) (univ ×ˢ Λ) (u, lam) :=
      hL_cont (u, lam) ⟨mem_univ u, hlam⟩
    have hpre_w₀ : {p : W × P | m < L p.2 p.1} ∈ 𝓝 w₀ ×ˢ 𝓝[Λ] lam := by
      have h := hcont_w₀.tendsto (Ioi_mem_nhds hlt_w₀)
      rwa [mem_map, nhdsWithin_prod_eq, nhdsWithin_univ] at h
    have hpre_u : {p : W × P | L p.2 p.1 < m} ∈ 𝓝 u ×ˢ 𝓝[Λ] lam := by
      have h := hcont_u.tendsto (Iio_mem_nhds hlt_u)
      rwa [mem_map, nhdsWithin_prod_eq, nhdsWithin_univ] at h
    rcases Filter.mem_prod_iff.mp hpre_w₀ with ⟨U₁, hU₁, V₁, hV₁, hsub₁⟩
    rcases Filter.mem_prod_iff.mp hpre_u with ⟨U₂, hU₂, V₂, hV₂, hsub₂⟩
    have hV : V₁ ∩ V₂ ∩ Λ ∈ 𝓝[Λ] lam :=
      Filter.inter_mem (Filter.inter_mem hV₁ hV₂) self_mem_nhdsWithin
    have hfreq : ∃ᶠ μ in 𝓝[Λ] lam, wStar μ ∈ U₁ :=
      (mapClusterPt_iff_frequently.mp hcl) U₁ hU₁
    obtain ⟨μ, hμU₁, hμ⟩ := (hfreq.and_eventually hV).exists
    have hm_lt : m < L μ (wStar μ) := hsub₁ (mk_mem_prod hμU₁ hμ.1.1)
    have hlt_m : L μ u < m := hsub₂ (mk_mem_prod (mem_of_mem_nhds hU₂) hμ.1.2)
    have hopt : L μ (wStar μ) ≤ L μ u := by
      have hmem : wStar μ ∈ innerArgmin L μ := by rw [hwStar μ hμ.2]; exact mem_singleton _
      exact (mem_innerArgmin_iff_forall_le.mp hmem) u
    linarith
  rw [hwStar lam hlam] at hw₀_min
  exact mem_singleton_iff.mp hw₀_min

/-- **Continuity of the bi-level response function.** Under joint continuity of the outer error
`E` and inner objective `L`, uniqueness of inner minimizers for every `lam ∈ Λ`, and boundedness
of inner solutions in a proper metric space `W`, the response function `responseFunction E L` is
continuous on `Λ`. -/
theorem continuousOn_responseFunction_of_hypothesis {P W : Type*} [TopologicalSpace P]
    [MetricSpace W] [ProperSpace W] {Λ : Set P} {E : W → P → ℝ} {L : P → W → ℝ}
    (hE_cont : ContinuousOn (Function.uncurry E) (univ ×ˢ Λ))
    (hL_cont : ContinuousOn (fun p : W × P ↦ L p.2 p.1) (univ ×ˢ Λ))
    (hunique : ∀ lam ∈ Λ, ∃! w : W, w ∈ innerArgmin L lam)
    (hbdd : Bornology.IsBounded (⋃ lam ∈ Λ, innerArgmin L lam)) :
    ContinuousOn (responseFunction E L) Λ := by
  classical
  by_cases hΛ : Λ.Nonempty
  · obtain ⟨lam₀, hlam₀⟩ := hΛ
    obtain ⟨w₀, _, _⟩ := hunique lam₀ hlam₀
    have hex : ∀ lam : P, ∃ w : W, lam ∈ Λ → innerArgmin L lam = {w} := fun lam ↦ by
      by_cases h : lam ∈ Λ
      · obtain ⟨w, hw, hw_uniq⟩ := hunique lam h
        refine ⟨w, fun _ ↦ ?_⟩
        ext u
        exact ⟨fun hu ↦ hw_uniq u hu, fun hu ↦ hu ▸ hw⟩
      · exact ⟨w₀, fun h' ↦ (h h').elim⟩
    choose wStar hwStar using hex
    have hwStar_cont : ContinuousOn wStar Λ :=
      continuousOn_innerMinimizer_of_hypothesis hL_cont hwStar hbdd
    have hcomp : ContinuousOn (fun lam ↦ Function.uncurry E (wStar lam, lam)) Λ :=
      hE_cont.comp (hwStar_cont.prodMk continuousOn_id) fun lam hlam ↦ ⟨mem_univ _, hlam⟩
    refine hcomp.congr fun lam hlam ↦ ?_
    exact responseFunction_eq_of_unique (hwStar lam hlam)
  · rw [Set.not_nonempty_iff_eq_empty.mp hΛ]
    exact continuousOn_empty _

/-- **Existence of an optimal solution to the bi-level HPO problem.** Under compactness and
nonemptiness of `Λ`, joint continuity of `E` and `L`, uniqueness of inner minimizers on `Λ`, and
boundedness of inner solutions in a proper metric space `W`, there exists an optimal
hyperparameter `lam_star ∈ Λ` minimizing `responseFunction E L` over `Λ` together with a matching
inner minimizer `w_star ∈ innerArgmin L lam_star`. -/
theorem exists_bilevel_minimizer_of_hypothesis {P W : Type*} [TopologicalSpace P]
    [MetricSpace W] [ProperSpace W] {Λ : Set P} {E : W → P → ℝ} {L : P → W → ℝ}
    (hΛ_ne : Λ.Nonempty) (hΛ_compact : IsCompact Λ)
    (hE_cont : ContinuousOn (Function.uncurry E) (univ ×ˢ Λ))
    (hL_cont : ContinuousOn (fun p : W × P ↦ L p.2 p.1) (univ ×ˢ Λ))
    (hunique : ∀ lam ∈ Λ, ∃! w : W, w ∈ innerArgmin L lam)
    (hbdd : Bornology.IsBounded (⋃ lam ∈ Λ, innerArgmin L lam)) :
    ∃ lam_star ∈ Λ, IsMinOn (responseFunction E L) Λ lam_star ∧
      ∃ w_star ∈ innerArgmin L lam_star, responseFunction E L lam_star = E w_star lam_star := by
  have hJ_cont : ContinuousOn (responseFunction E L) Λ :=
    continuousOn_responseFunction_of_hypothesis hE_cont hL_cont hunique hbdd
  obtain ⟨lam_star, hlam_star, hmin⟩ := hΛ_compact.exists_isMinOn hΛ_ne hJ_cont
  obtain ⟨w_star, hw_star, hw_uniq⟩ := hunique lam_star hlam_star
  have hsing : innerArgmin L lam_star = {w_star} := by
    ext u
    exact ⟨fun hu ↦ hw_uniq u hu, fun hu ↦ hu ▸ hw_star⟩
  exact ⟨lam_star, hlam_star, hmin, w_star, hw_star, responseFunction_eq_of_unique hsing⟩

/-- Concrete non-degenerate Tikhonov-regularized quadratic witness on `EuclideanSpace ℝ (Fin 2)`
and `Λ = Set.Icc (1 : ℝ) 2`, showing joint consistency of all hypotheses of
`Papers.arxiv_2301_13542.exists_bilevel_minimizer_of_hypothesis` with a strictly interior optimal
hyperparameter `lam_star = 3 / 2`. -/
theorem exists_bilevel_hypothesis_witness :
    let Λ : Set ℝ := Icc 1 2
    let w₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let w₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (2 / 5 : ℝ)
    let L : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun lam w ↦ ‖w - w₀‖ ^ 2 + lam * ‖w‖ ^ 2
    let E : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun w _ ↦ ‖w - w₁‖ ^ 2
    ∃ lam_star ∈ Λ, IsMinOn (responseFunction E L) Λ lam_star ∧
      ∃ w_star ∈ innerArgmin L lam_star, responseFunction E L lam_star = E w_star lam_star ∧
        responseFunction E L lam_star = 0 ∧ responseFunction E L 1 ≠ 0 := by
  intro Λ w₀ w₁ L E
  have hΛ_ne : Λ.Nonempty := ⟨1, left_mem_Icc.mpr (by norm_num)⟩
  have hΛ_compact : IsCompact Λ := isCompact_Icc
  have hE_cont : ContinuousOn (Function.uncurry E) (univ ×ˢ Λ) :=
    ((continuous_fst.sub continuous_const).norm.pow 2).continuousOn
  have hL_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ L p.2 p.1) (univ ×ˢ Λ) :=
    (((continuous_fst.sub continuous_const).norm.pow 2).add
      (continuous_snd.mul (continuous_fst.norm.pow 2))).continuousOn
  have hquad : ∀ lam ∈ Λ, ∀ w : EuclideanSpace ℝ (Fin 2),
      L lam w = (1 + lam) * ‖w - (1 + lam)⁻¹ • w₀‖ ^ 2 +
        (‖w₀‖ ^ 2 - (1 + lam) * ‖(1 + lam)⁻¹ • w₀‖ ^ 2) := fun lam hlam w ↦ by
    have hpos : 0 < 1 + lam := by linarith [hlam.1]
    have hne : (1 + lam) ≠ 0 := hpos.ne'
    set u : EuclideanSpace ℝ (Fin 2) := (1 + lam)⁻¹ • w₀
    have h1 : ‖w - w₀‖ ^ 2 = ‖w‖ ^ 2 - 2 * @inner ℝ _ _ w w₀ + ‖w₀‖ ^ 2 :=
      norm_sub_sq_real w w₀
    have h2 : ‖w - u‖ ^ 2 = ‖w‖ ^ 2 - 2 * @inner ℝ _ _ w u + ‖u‖ ^ 2 :=
      norm_sub_sq_real w u
    have hinner : @inner ℝ _ _ w u = (1 + lam)⁻¹ * @inner ℝ _ _ w w₀ :=
      inner_smul_right w w₀ (1 + lam)⁻¹
    simp only [L]
    rw [h1, h2, hinner]
    field_simp [hne]
    ring
  have hsing : ∀ lam ∈ Λ, innerArgmin L lam = {(1 + lam)⁻¹ • w₀} := fun lam hlam ↦ by
    have hpos : 0 < 1 + lam := by linarith [hlam.1]
    set u : EuclideanSpace ℝ (Fin 2) := (1 + lam)⁻¹ • w₀
    ext w
    simp only [mem_innerArgmin_iff_forall_le, mem_singleton_iff]
    constructor
    · intro hmin
      have hle := hmin u
      rw [hquad lam hlam w, hquad lam hlam u, sub_self, norm_zero] at hle
      have hsq : (1 + lam) * ‖w - u‖ ^ 2 ≤ 0 := by nlinarith
      have hnorm_sq : ‖w - u‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hsq hpos
      have hnorm : ‖w - u‖ = 0 := by nlinarith [norm_nonneg (w - u)]
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
    · rintro rfl v
      rw [hquad lam hlam u, hquad lam hlam v, sub_self, norm_zero]
      nlinarith [sq_nonneg ‖v - u‖]
  have hunique : ∀ lam ∈ Λ, ∃! w : EuclideanSpace ℝ (Fin 2), w ∈ innerArgmin L lam :=
    fun lam hlam ↦ by
      refine ⟨(1 + lam)⁻¹ • w₀, ?_, ?_⟩
      · rw [hsing lam hlam]; exact mem_singleton _
      · intro w hw; rw [hsing lam hlam] at hw; exact mem_singleton_iff.mp hw
  have hbdd : Bornology.IsBounded (⋃ lam ∈ Λ, innerArgmin L lam) := by
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := ‖w₀‖)).subset ?_
    intro w hw
    rcases mem_iUnion₂.mp hw with ⟨lam, hlam, hmem⟩
    rw [hsing lam hlam, mem_singleton_iff] at hmem
    subst hmem
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
    have h1le : (1 : ℝ) ≤ 1 + lam := by linarith [hlam.1]
    have hinv_le : |(1 + lam)⁻¹| ≤ 1 := by
      rw [abs_of_pos (inv_pos.mpr (by linarith))]
      exact inv_le_one_of_one_le₀ h1le
    nlinarith [norm_nonneg w₀]
  obtain ⟨lam_star, hlam_star, hmin, w_star, hw_star, hresp⟩ :=
    exists_bilevel_minimizer_of_hypothesis hΛ_ne hΛ_compact hE_cont hL_cont hunique hbdd
  have h32_mem : (3 / 2 : ℝ) ∈ Λ := ⟨by norm_num, by norm_num⟩
  have hresp_32 : responseFunction E L (3 / 2) = 0 := by
    rw [responseFunction_eq_of_unique (hsing (3 / 2) h32_mem)]
    have heq : (1 + (3 / 2 : ℝ))⁻¹ • w₀ = w₁ := by
      ext i
      fin_cases i <;> simp [w₀, w₁, EuclideanSpace.single]
      norm_num
    simp [E, heq]
  have hresp_zero : responseFunction E L lam_star = 0 := by
    refine le_antisymm ?_ ?_
    · exact (hmin h32_mem).trans_eq hresp_32
    · rw [hresp]; exact sq_nonneg _
  have hresp_1 : responseFunction E L 1 ≠ 0 := by
    have h1_mem : (1 : ℝ) ∈ Λ := ⟨by norm_num, by norm_num⟩
    rw [responseFunction_eq_of_unique (hsing 1 h1_mem)]
    have hne : (1 + (1 : ℝ))⁻¹ • w₀ ≠ w₁ := by
      intro heq
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
      simp [w₀, w₁, EuclideanSpace.single] at h0
      norm_num at h0
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  exact ⟨lam_star, hlam_star, hmin, w_star, hw_star, hresp, hresp_zero, hresp_1⟩

end BilevelExistence

/-! ### Ekeland's variational principle and its `√ε` specialization -/

section EkelandPrinciple

/-- **Ekeland's variational principle (real-valued form).** Let `(V, d)` be a complete metric space
and `J : V → ℝ` be lower semicontinuous and bounded below. Given `ε > 0`, `v₀ : V` satisfying
`J v₀ ≤ (⨅ v, J v) + ε`, and `ρ > 0`, there exists `v_ρ : V` such that `J v_ρ ≤ J v₀`,
`dist v_ρ v₀ ≤ ε / ρ`, and `J v_ρ < J v + ρ * dist v_ρ v` for all `v ≠ v_ρ`. -/
theorem ekeland_variational_principle {V : Type*} [MetricSpace V] [CompleteSpace V]
    {J : V → ℝ} (hJ : LowerSemicontinuous J) (hbdd : BddBelow (range J))
    {ε : ℝ} (hε : 0 < ε) {v₀ : V} (hmin : J v₀ ≤ (⨅ v, J v) + ε)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ v_ρ : V, J v_ρ ≤ J v₀ ∧ dist v_ρ v₀ ≤ ε / ρ ∧
      ∀ v : V, v ≠ v_ρ → J v_ρ < J v + ρ * dist v_ρ v := by
  have hslope : ε / (ε / ρ) = ρ := by field_simp [hε.ne', hρ.ne']
  obtain ⟨v_ρ, hle, hdist, hstrict⟩ :=
    TauCeti.ekeland_two_param hJ hbdd hε (div_pos hε hρ) hmin
  rw [hslope] at hle
  refine ⟨v_ρ, by nlinarith [hρ.le, @dist_nonneg _ _ v_ρ v₀], hdist, fun v hv ↦ ?_⟩
  have h := hstrict v hv
  rwa [hslope, dist_comm] at h

/-- **Balanced `√ε`-localized Ekeland corollary (real-valued form).** Specializing
`Papers.arxiv_2301_13542.ekeland_variational_principle` to `ρ = √ε` yields `z : V` with
`J z ≤ J lam₀`, `dist z lam₀ ≤ √ε`, and `J z < J lam + √ε * dist z lam` for all `lam ≠ z`. -/
theorem ekeland_sqrt_corollary {V : Type*} [MetricSpace V] [CompleteSpace V]
    {J : V → ℝ} (hJ : LowerSemicontinuous J) (hbdd : BddBelow (range J))
    {ε : ℝ} (hε : 0 < ε) {lam₀ : V} (hmin : J lam₀ ≤ (⨅ lam, J lam) + ε) :
    ∃ z : V, J z ≤ J lam₀ ∧ dist z lam₀ ≤ Real.sqrt ε ∧
      ∀ lam : V, lam ≠ z → J z < J lam + Real.sqrt ε * dist z lam := by
  obtain ⟨z, hle, hdist, hstrict⟩ :=
    ekeland_variational_principle hJ hbdd hε hmin (Real.sqrt_pos.mpr hε)
  rw [Real.div_sqrt] at hdist
  exact ⟨z, hle, hdist, hstrict⟩

/-- **Ekeland's variational principle (extended-real form).** Let `(V, d)` be a complete metric
space and `J : V → EReal` be lower semicontinuous and bounded below by a real constant `M`. Given
`ε > 0`, a finite point `v₀ : V` (`J v₀ ≠ ⊤`) satisfying `J v₀ ≤ (⨅ v, J v) + ε`, and `ρ > 0`,
there exists `v_ρ : V` with `J v_ρ ≤ J v₀`, `dist v_ρ v₀ ≤ ε / ρ`, and
`J v_ρ < J v + ρ * dist v_ρ v` for all `v ≠ v_ρ`. -/
theorem ekeland_variational_principle_ereal {V : Type*} [MetricSpace V] [CompleteSpace V]
    {J : V → EReal} (hJ : LowerSemicontinuous J)
    (hbdd : ∃ M : ℝ, ∀ v : V, (M : EReal) ≤ J v)
    {ε : ℝ} (hε : 0 < ε) {v₀ : V} (hfin : J v₀ ≠ ⊤)
    (hmin : J v₀ ≤ (⨅ v, J v) + (ε : EReal))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ v_ρ : V, J v_ρ ≤ J v₀ ∧ dist v_ρ v₀ ≤ ε / ρ ∧
      ∀ v : V, v ≠ v_ρ → J v_ρ < J v + ((ρ * dist v_ρ v : ℝ) : EReal) := by
  obtain ⟨M, hM⟩ := hbdd
  set S : Set V := {v | J v ≤ J v₀}
  set φ : V → ℝ := fun v ↦ (J v).toReal
  have hne_bot : ∀ v : V, J v ≠ ⊥ := fun v hv ↦ by
    have := hM v
    rw [hv] at this
    exact (EReal.bot_lt_coe M).not_ge this
  have hcoe_on_S : ∀ v ∈ S, ((φ v : ℝ) : EReal) = J v := fun v hv ↦
    EReal.coe_toReal (ne_top_of_le_ne_top hfin hv) (hne_bot v)
  have hS_closed : IsClosed S := hJ.isClosed_preimage (J v₀)
  have hv₀S : v₀ ∈ S := show J v₀ ≤ J v₀ from le_rfl
  have hφ_lsc : LowerSemicontinuousOn φ S := fun x hx y hy ↦ by
    have hy' : (y : EReal) < J x := by
      rw [← hcoe_on_S x hx]
      exact EReal.coe_lt_coe_iff.mpr hy
    have hev : ∀ᶠ z in 𝓝[S] x, (y : EReal) < J z :=
      (hJ x (y : EReal) hy').filter_mono nhdsWithin_le_nhds
    refine (hev.and self_mem_nhdsWithin).mono fun z ⟨hlt, hzS⟩ ↦ ?_
    rw [← hcoe_on_S z hzS] at hlt
    exact EReal.coe_lt_coe_iff.mp hlt
  have hφ_bdd : BddBelow (φ '' S) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    have hle : (M : EReal) ≤ (φ v : EReal) := by
      rw [hcoe_on_S v hv]
      exact hM v
    exact EReal.coe_le_coe_iff.mp hle
  have hinf_ne_bot : (⨅ v, J v) ≠ ⊥ := by
    have hle : (M : EReal) ≤ ⨅ v, J v := le_iInf hM
    intro hbot
    rw [hbot] at hle
    exact (EReal.bot_lt_coe M).not_ge hle
  have hinf_ne_top : (⨅ v, J v) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (iInf_le J v₀)
  have hinf_le_sInf : (⨅ v, J v) ≤ ((sInf (φ '' S) : ℝ) : EReal) := by
    rw [← EReal.coe_toReal hinf_ne_top hinf_ne_bot, EReal.coe_le_coe_iff]
    refine le_csInf ⟨φ v₀, mem_image_of_mem φ hv₀S⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hinf_ne_top hinf_ne_bot, hcoe_on_S v hv]
    exact iInf_le J v
  have hφ_min : φ v₀ ≤ sInf (φ '' S) + ε := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, hcoe_on_S v₀ hv₀S]
    exact hmin.trans (add_le_add_left hinf_le_sInf (ε : EReal))
  have hslope : ε / (ε / ρ) = ρ := by field_simp [hε.ne', hρ.ne']
  obtain ⟨v_ρ, hv_ρS, hle, hdist, hstrict⟩ :=
    TauCeti.ekeland_on_isClosed hS_closed hφ_lsc hφ_bdd hε (div_pos hε hρ) hv₀S hφ_min
  rw [hslope] at hle
  have hJv_le : J v_ρ ≤ J v₀ := hv_ρS
  refine ⟨v_ρ, hJv_le, hdist, fun v hv ↦ ?_⟩
  by_cases hvS : v ∈ S
  · have hlt : φ v_ρ < φ v + ρ * dist v_ρ v := by
      have h := hstrict v hvS hv
      rwa [hslope, dist_comm] at h
    rw [← hcoe_on_S v_ρ hv_ρS, ← hcoe_on_S v hvS, ← EReal.coe_add]
    exact EReal.coe_lt_coe_iff.mpr hlt
  · have hv_gt : J v₀ < J v := lt_of_not_ge hvS
    have hlt : J v_ρ < J v := hJv_le.trans_lt hv_gt
    have hnonneg : (0 : EReal) ≤ ((ρ * dist v_ρ v : ℝ) : EReal) :=
      EReal.coe_nonneg.mpr (mul_nonneg hρ.le dist_nonneg)
    have hadd : J v ≤ J v + ((ρ * dist v_ρ v : ℝ) : EReal) := by
      simpa only [add_zero] using add_le_add le_rfl hnonneg
    exact hlt.trans_le hadd

/-- **Balanced `√ε`-localized Ekeland corollary (extended-real form).** Specializing
`Papers.arxiv_2301_13542.ekeland_variational_principle_ereal` to `ρ = √ε` yields `z : V` with
`J z ≤ J lam₀`, `dist z lam₀ ≤ √ε`, and `J z < J lam + √ε * dist z lam` for all `lam ≠ z`. -/
theorem ekeland_sqrt_corollary_ereal {V : Type*} [MetricSpace V] [CompleteSpace V]
    {J : V → EReal} (hJ : LowerSemicontinuous J)
    (hbdd : ∃ M : ℝ, ∀ v : V, (M : EReal) ≤ J v)
    {ε : ℝ} (hε : 0 < ε) {lam₀ : V} (hfin : J lam₀ ≠ ⊤)
    (hmin : J lam₀ ≤ (⨅ lam, J lam) + (ε : EReal)) :
    ∃ z : V, J z ≤ J lam₀ ∧ dist z lam₀ ≤ Real.sqrt ε ∧
      ∀ lam : V, lam ≠ z → J z < J lam + ((Real.sqrt ε * dist z lam : ℝ) : EReal) := by
  obtain ⟨z, hle, hdist, hstrict⟩ :=
    ekeland_variational_principle_ereal hJ hbdd hε hfin hmin (Real.sqrt_pos.mpr hε)
  rw [Real.div_sqrt] at hdist
  exact ⟨z, hle, hdist, hstrict⟩

/-- Non-degenerate extended-real witness for
`Papers.arxiv_2301_13542.ekeland_sqrt_corollary_ereal`: the functional `J(x) = (1 + x)⁻¹` on
`[0, ∞)` and `⊤` on `(-∞, 0)` takes both finite and infinite values, has unattained infimum `0`,
and admits an Ekeland approximate minimizer from `x₀ = 1` at tolerance `ε = 1`. -/
theorem exists_ereal_ekeland_witness :
    let J : ℝ → EReal := fun x ↦ if 0 ≤ x then (((1 + x)⁻¹ : ℝ) : EReal) else ⊤
    (∀ x : ℝ, (0 : EReal) < J x) ∧ J (-1) = ⊤ ∧
      ∃ z : ℝ, J z ≤ J 1 ∧ dist z 1 ≤ 1 ∧
        ∀ x : ℝ, x ≠ z → J z < J x + ((dist z x : ℝ) : EReal) := by
  intro J
  have hpos : ∀ x : ℝ, (0 : EReal) < J x := fun x ↦ by
    by_cases hx : 0 ≤ x
    · simp only [J, hx, ite_true]
      exact EReal.coe_lt_coe_iff.mpr (inv_pos.mpr (by linarith))
    · simp only [J, hx, ite_false]
      exact EReal.coe_lt_top 0
  have hneg1 : J (-1) = ⊤ := by simp [J]
  have hJ_lsc : LowerSemicontinuous J := fun x y hy ↦ by
    by_cases hx : 0 ≤ x
    · simp only [J, hx, ite_true] at hy
      cases y using EReal.rec with
      | bot =>
        exact Filter.Eventually.of_forall fun z ↦ (EReal.bot_lt_coe 0).trans (hpos z)
      | top =>
        exact (not_top_lt hy).elim
      | coe r =>
        have hr : r < (1 + x)⁻¹ := EReal.coe_lt_coe_iff.mp hy
        have h1x : (1 : ℝ) + x ≠ 0 := by linarith
        have hcont : ContinuousAt (fun t : ℝ ↦ (1 + t)⁻¹) x :=
          (continuousAt_const.add continuousAt_id).inv₀ h1x
        have hmem : (fun t : ℝ ↦ (1 + t)⁻¹) ⁻¹' Ioi r ∈ 𝓝 x :=
          hcont.tendsto (Ioi_mem_nhds hr)
        exact Filter.Eventually.mono hmem fun z hz ↦ by
          by_cases hzx : 0 ≤ z
          · simp only [J, hzx, ite_true]
            exact EReal.coe_lt_coe_iff.mpr hz
          · simp only [J, hzx, ite_false]
            exact EReal.coe_lt_top r
    · have hlt0 : x < 0 := lt_of_not_ge hx
      have hmem : Iio (0 : ℝ) ∈ 𝓝 x := Iio_mem_nhds hlt0
      exact Filter.Eventually.mono hmem fun z hz ↦ by
        have hnot : ¬ (0 ≤ z) := not_le.mpr hz
        simp only [J, hnot, ite_false]
        simp only [J, hx, ite_false] at hy
        exact hy
  have hbdd : ∃ M : ℝ, ∀ v : ℝ, (M : EReal) ≤ J v := ⟨0, fun v ↦ (hpos v).le⟩
  have hfin : J 1 ≠ ⊤ := by simp [J]
  have hmin : J 1 ≤ (⨅ v, J v) + (1 : ℝ) := by
    have hinf_nonneg : (0 : EReal) ≤ ⨅ v, J v := le_iInf fun v ↦ (hpos v).le
    have hJ1 : J 1 = ((2⁻¹ : ℝ) : EReal) := by
      simp only [J, show (0 : ℝ) ≤ 1 by norm_num, ite_true]
      norm_num
    rw [hJ1]
    have hle1 : ((2⁻¹ : ℝ) : EReal) ≤ ((1 : ℝ) : EReal) :=
      EReal.coe_le_coe_iff.mpr (by norm_num)
    have hadd : ((1 : ℝ) : EReal) ≤ (⨅ v, J v) + ((1 : ℝ) : EReal) := by
      simpa only [zero_add] using add_le_add_left hinf_nonneg ((1 : ℝ) : EReal)
    exact hle1.trans hadd
  obtain ⟨z, hle, hdist, hstrict⟩ :=
    ekeland_sqrt_corollary_ereal hJ_lsc hbdd one_pos hfin hmin
  rw [Real.sqrt_one] at hdist
  refine ⟨hpos, hneg1, z, hle, hdist, fun x hx ↦ ?_⟩
  simpa only [Real.sqrt_one, one_mul] using hstrict x hx

end EkelandPrinciple

end Papers.arxiv_2301_13542
