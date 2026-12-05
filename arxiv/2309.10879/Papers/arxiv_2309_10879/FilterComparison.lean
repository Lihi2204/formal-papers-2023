module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmytro Seliutin, "On integration with
   respect to filter", arXiv:2309.10879, https://arxiv.org/abs/2309.10879v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2309_10879.FilterIntegral

/-!
# Partition Metric and Comparison of Integration Filters

This module formalizes Section 3 of Dmytro Seliutin's *On integration with respect to filter*
(`arXiv:2309.10879v1`): the `ℓ¹`-based metric `ρ` on `TaggedPartition a b`, its explicit
piecewise-sum formula, the `ρ`-dominance preorder between filters, monotonicity of filter
integrability under filter refinement (`F₂ ≤ F₁`), and invariance of the filter integral of
bounded functions under `ρ`-dominance.

## Main declarations

- `Papers.arxiv_2309_10879.basisVec`: canonical embedding `t ↦ e_t` of `[a, b]` into
  `ℓ¹([a, b], ℝ)`.
- `Papers.arxiv_2309_10879.partitionDist`: the distance
  `ρ((Π₁, T₁), (Π₂, T₂)) = ‖S(𝔽, Π₁, T₁) - S(𝔽, Π₂, T₂)‖`.
- `Papers.arxiv_2309_10879.partitionDist_eq_sum`: explicit decomposition of `ρ` into sums over
  `T₁ ∩ T₂`, `T₁ \ T₂`, and `T₂ \ T₁`.
- `Papers.arxiv_2309_10879.instMetricSpaceTaggedPartition`: `MetricSpace (TaggedPartition a b)`
  induced by `partitionDist`.
- `Papers.arxiv_2309_10879.RhoDominates`: `F₂` `ρ`-dominates `F₁` (`F₂ ≻_ρ F₁`).
- `Papers.arxiv_2309_10879.rhoDominates_of_le`: finer filters (`F₂ ≤ F₁`) `ρ`-dominate coarser
  ones.
- `Papers.arxiv_2309_10879.FilterIntegrable.mono_filter`: filter integrability is preserved
  under passage to a finer filter (`F₂ ≤ F₁`).
- `Papers.arxiv_2309_10879.FilterIntegrableAt.of_rhoDominates` and
  `Papers.arxiv_2309_10879.FilterIntegrable.of_rhoDominates`: bounded functions integrable
  over `F₁` are integrable with the same integral over any `ρ`-dominating filter `F₂`.

## Source correspondence

- Dmytro Seliutin, *On integration with respect to filter* (`arXiv:2309.10879v1`), Section 3
  (`main.tex`, lines 202–302): distance formula (210–215),
  `ℓ¹` representation (217–229), metric axioms proposition (233–235), `ρ`-dominance definition
  (264–266), inclusion propositions (268–270, 280–282), and invariance theorem (284–286).

## Formalization Notes

- In `main.tex`, line 265, the definition of `ρ`-dominance prints
  `for every ε < 0`; since `ρ ≥ 0`, this is a typographical error for `for every ε > 0` (used
  in the proofs on lines 273 and 295). `RhoDominates` uses `∀ ε > 0`, and
  `not_rhoDominates_neg_eps` records the vacuity of the `ε < 0` formulation. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2309_10879

section PartitionMetric

variable {a b : ℝ}

/-- Canonical basis map `𝔽 : [a, b] → ℓ¹([a, b], ℝ)` sending `t` to the unit vector `e_t`. -/
@[expose] noncomputable def basisVec (t : Set.Icc a b) : lp (fun _ : Set.Icc a b ↦ ℝ) 1 :=
  lp.single 1 t 1

theorem basisVec_def (t : Set.Icc a b) :
    basisVec t = lp.single 1 t 1 := rfl

@[simp]
theorem basisVec_apply_self (t : Set.Icc a b) : (basisVec t) t = 1 := by
  rw [basisVec_def, lp.single_apply_self]

@[simp]
theorem basisVec_apply_ne {t τ : Set.Icc a b} (h : τ ≠ t) : (basisVec t) τ = 0 := by
  rw [basisVec_def, lp.single_apply_ne 1 t 1 h]

/-- Evaluation of `S(𝔽, Π, T)` at a point `τ ∈ [a, b]` equals `ℓ(Π, T, τ)`. -/
@[simp]
theorem riemannSum_basisVec_apply (p : TaggedPartition a b) (τ : Set.Icc a b) :
    (riemannSum basisVec p) τ = p.lengthAt τ := by
  rw [riemannSum_eq_sum_lengthAt]
  have hadd : ∀ x y : lp (fun _ : Set.Icc a b ↦ ℝ) 1,
      ((x + y : lp (fun _ : Set.Icc a b ↦ ℝ) 1) : Set.Icc a b → ℝ) τ =
        (x : Set.Icc a b → ℝ) τ + (y : Set.Icc a b → ℝ) τ := fun _ _ ↦ rfl
  have hzero : ((0 : lp (fun _ : Set.Icc a b ↦ ℝ) 1) : Set.Icc a b → ℝ) τ = 0 := rfl
  have hsmul : ∀ (c : ℝ) (x : lp (fun _ : Set.Icc a b ↦ ℝ) 1),
      ((c • x : lp (fun _ : Set.Icc a b ↦ ℝ) 1) : Set.Icc a b → ℝ) τ =
        c * (x : Set.Icc a b → ℝ) τ := fun _ _ ↦ rfl
  have hsum : ∀ s : Finset (Set.Icc a b),
      ((∑ t ∈ s, p.lengthAt t • basisVec t : lp (fun _ : Set.Icc a b ↦ ℝ) 1) :
        Set.Icc a b → ℝ) τ =
        ∑ t ∈ s, p.lengthAt t * (basisVec t) τ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact hzero
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, hadd, hsmul, ih]
  rw [hsum]
  by_cases hmem : τ ∈ p.tagSet
  · rw [Finset.sum_eq_single τ]
    · simp
    · intro t _ ht
      simp [basisVec_apply_ne ht.symm]
    · intro hnot
      exact absurd hmem hnot
  · rw [p.lengthAt_of_not_mem_tagSet hmem]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have hne : τ ≠ t := fun heq ↦ hmem (heq ▸ ht)
    simp [basisVec_apply_ne hne]

/-- Distance `ρ((Π₁, T₁), (Π₂, T₂)) = ‖S(𝔽, Π₁, T₁) - S(𝔽, Π₂, T₂)‖` in `ℓ¹([a, b], ℝ)`. -/
@[expose] noncomputable def partitionDist (p₁ p₂ : TaggedPartition a b) : ℝ :=
  ‖riemannSum basisVec p₁ - riemannSum basisVec p₂‖

theorem partitionDist_def (p₁ p₂ : TaggedPartition a b) :
    partitionDist p₁ p₂ = ‖riemannSum basisVec p₁ - riemannSum basisVec p₂‖ := rfl

theorem partitionDist_nonneg (p₁ p₂ : TaggedPartition a b) : 0 ≤ partitionDist p₁ p₂ :=
  norm_nonneg _

@[simp]
theorem partitionDist_self (p : TaggedPartition a b) : partitionDist p p = 0 := by
  simp [partitionDist_def]

theorem partitionDist_comm (p₁ p₂ : TaggedPartition a b) :
    partitionDist p₁ p₂ = partitionDist p₂ p₁ := by
  rw [partitionDist_def, partitionDist_def, norm_sub_rev]

theorem partitionDist_triangle (p₁ p₂ p₃ : TaggedPartition a b) :
    partitionDist p₁ p₃ ≤ partitionDist p₁ p₂ + partitionDist p₂ p₃ := by
  rw [partitionDist_def, partitionDist_def, partitionDist_def]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- Expression of `partitionDist` as a finite sum over `T₁ ∪ T₂`. -/
theorem partitionDist_eq_sum_union (p₁ p₂ : TaggedPartition a b) :
    partitionDist p₁ p₂ =
      ∑ t ∈ p₁.tagSet ∪ p₂.tagSet, |p₁.lengthAt t - p₂.lengthAt t| := by
  rw [partitionDist_def, lp.norm_eq_tsum_rpow (by simp)]
  simp only [ENNReal.toReal_one, Real.rpow_one, div_self (one_ne_zero : (1 : ℝ) ≠ 0),
    Real.norm_eq_abs]
  have happly : ∀ t : Set.Icc a b,
      |(riemannSum basisVec p₁ - riemannSum basisVec p₂) t| =
        |p₁.lengthAt t - p₂.lengthAt t| := by
    intro t
    change |(riemannSum basisVec p₁) t - (riemannSum basisVec p₂) t| = _
    rw [riemannSum_basisVec_apply, riemannSum_basisVec_apply]
  simp_rw [happly]
  refine tsum_eq_sum fun t ht ↦ ?_
  rw [Finset.mem_union, not_or] at ht
  rw [p₁.lengthAt_of_not_mem_tagSet ht.1, p₂.lengthAt_of_not_mem_tagSet ht.2, sub_self, abs_zero]

/-- Explicit decomposition of `ρ((Π₁, T₁), (Π₂, T₂))` into sums over `T₁ ∩ T₂`, `T₁ \ T₂`,
and `T₂ \ T₁`. -/
theorem partitionDist_eq_sum (p₁ p₂ : TaggedPartition a b) :
    partitionDist p₁ p₂ =
      (∑ t ∈ p₁.tagSet ∩ p₂.tagSet, |p₁.lengthAt t - p₂.lengthAt t|) +
      (∑ t ∈ p₁.tagSet \ p₂.tagSet, p₁.lengthAt t) +
      (∑ t ∈ p₂.tagSet \ p₁.tagSet, p₂.lengthAt t) := by
  classical
  rw [partitionDist_eq_sum_union]
  have hunion : p₁.tagSet ∪ p₂.tagSet =
      (p₁.tagSet ∩ p₂.tagSet) ∪ ((p₁.tagSet \ p₂.tagSet) ∪ (p₂.tagSet \ p₁.tagSet)) := by
    ext t
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hdisj₁ : Disjoint (p₁.tagSet ∩ p₂.tagSet)
      ((p₁.tagSet \ p₂.tagSet) ∪ (p₂.tagSet \ p₁.tagSet)) := by
    rw [Finset.disjoint_left]
    intro t ht
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at ht ⊢
    tauto
  have hdisj₂ : Disjoint (p₁.tagSet \ p₂.tagSet) (p₂.tagSet \ p₁.tagSet) := by
    rw [Finset.disjoint_left]
    intro t ht
    simp only [Finset.mem_sdiff] at ht ⊢
    tauto
  rw [hunion, Finset.sum_union hdisj₁, Finset.sum_union hdisj₂, ← add_assoc]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mem_sdiff] at ht
    rw [p₂.lengthAt_of_not_mem_tagSet ht.2, sub_zero, abs_of_nonneg (p₁.lengthAt_nonneg t)]
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mem_sdiff] at ht
    rw [p₁.lengthAt_of_not_mem_tagSet ht.2, zero_sub, abs_neg,
      abs_of_nonneg (p₂.lengthAt_nonneg t)]

/-- Separation axiom for `partitionDist`: `ρ((Π₁, T₁), (Π₂, T₂)) = 0` implies
`(Π₁, T₁) = (Π₂, T₂)`. -/
theorem eq_of_partitionDist_eq_zero {p₁ p₂ : TaggedPartition a b}
    (h : partitionDist p₁ p₂ = 0) : p₁ = p₂ := by
  rw [partitionDist_eq_sum] at h
  have hs₁ : 0 ≤ ∑ t ∈ p₁.tagSet ∩ p₂.tagSet, |p₁.lengthAt t - p₂.lengthAt t| :=
    Finset.sum_nonneg fun t _ ↦ abs_nonneg _
  have hs₂ : 0 ≤ ∑ t ∈ p₁.tagSet \ p₂.tagSet, p₁.lengthAt t :=
    Finset.sum_nonneg fun t _ ↦ p₁.lengthAt_nonneg t
  have hs₃ : 0 ≤ ∑ t ∈ p₂.tagSet \ p₁.tagSet, p₂.lengthAt t :=
    Finset.sum_nonneg fun t _ ↦ p₂.lengthAt_nonneg t
  have hzero₁ : ∑ t ∈ p₁.tagSet ∩ p₂.tagSet, |p₁.lengthAt t - p₂.lengthAt t| = 0 := by linarith
  have hzero₂ : ∑ t ∈ p₁.tagSet \ p₂.tagSet, p₁.lengthAt t = 0 := by linarith
  have hzero₃ : ∑ t ∈ p₂.tagSet \ p₁.tagSet, p₂.lengthAt t = 0 := by linarith
  have hsub₁ : p₁.tagSet ⊆ p₂.tagSet := by
    intro t ht₁
    by_contra ht₂
    have hmem : t ∈ p₁.tagSet \ p₂.tagSet := Finset.mem_sdiff.mpr ⟨ht₁, ht₂⟩
    have hterm : p₁.lengthAt t = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ p₁.lengthAt_nonneg x)).mp hzero₂ t hmem
    exact absurd ((p₁.lengthAt_eq_zero_iff).mp hterm) (not_not.mpr ht₁)
  have hsub₂ : p₂.tagSet ⊆ p₁.tagSet := by
    intro t ht₂
    by_contra ht₁
    have hmem : t ∈ p₂.tagSet \ p₁.tagSet := Finset.mem_sdiff.mpr ⟨ht₂, ht₁⟩
    have hterm : p₂.lengthAt t = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ p₂.lengthAt_nonneg x)).mp hzero₃ t hmem
    exact absurd ((p₂.lengthAt_eq_zero_iff).mp hterm) (not_not.mpr ht₂)
  have htagSet : p₁.tagSet = p₂.tagSet := Finset.Subset.antisymm hsub₁ hsub₂
  have hn : p₁.n = p₂.n := by
    rw [← p₁.card_tagSet, ← p₂.card_tagSet, htagSet]
  have htags : ∀ k : Fin p₂.n, p₁.tags (Fin.cast hn.symm k) = p₂.tags k := by
    have hMono₁ : StrictMono (fun k : Fin p₂.n ↦ p₁.tags (Fin.cast hn.symm k)) :=
      fun i j hij ↦ p₁.tags_strictMono (Fin.cast_strictMono hn.symm hij)
    have hrange : Set.range (fun k : Fin p₂.n ↦ p₁.tags (Fin.cast hn.symm k)) =
        Set.range p₂.tags := by
      ext τ
      simp only [Set.mem_range]
      constructor
      · rintro ⟨k, rfl⟩
        have hmem : p₁.tags (Fin.cast hn.symm k) ∈ p₁.tagSet :=
          p₁.mem_tagSet.mpr ⟨_, rfl⟩
        rw [htagSet] at hmem
        exact p₂.mem_tagSet.mp hmem
      · rintro ⟨k, rfl⟩
        have hmem : p₂.tags k ∈ p₂.tagSet := p₂.mem_tagSet.mpr ⟨k, rfl⟩
        rw [← htagSet] at hmem
        obtain ⟨j, hj⟩ := p₁.mem_tagSet.mp hmem
        refine ⟨Fin.cast hn j, ?_⟩
        simpa using hj
    have heq_fn := (hMono₁.range_inj_of_wellFoundedLT p₂.tags_strictMono).mp hrange
    exact congrFun heq_fn
  have hlen : ∀ k : Fin p₂.n, p₁.subLength (Fin.cast hn.symm k) = p₂.subLength k := by
    intro k
    have hmem₂ : p₂.tags k ∈ p₂.tagSet := p₂.mem_tagSet.mpr ⟨k, rfl⟩
    have hmem₁ : p₂.tags k ∈ p₁.tagSet := htagSet ▸ hmem₂
    have hmem : p₂.tags k ∈ p₁.tagSet ∩ p₂.tagSet := Finset.mem_inter.mpr ⟨hmem₁, hmem₂⟩
    have habs : |p₁.lengthAt (p₂.tags k) - p₂.lengthAt (p₂.tags k)| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)).mp hzero₁ (p₂.tags k) hmem
    have hdiff : p₁.lengthAt (p₂.tags k) = p₂.lengthAt (p₂.tags k) :=
      sub_eq_zero.mp (abs_eq_zero.mp habs)
    rw [← htags k, p₁.lengthAt_tags, htags k, p₂.lengthAt_tags] at hdiff
    exact hdiff
  have hpts_nat : ∀ i : ℕ, (hi₁ : i < p₁.n + 1) → (hi₂ : i < p₂.n + 1) →
      p₁.pts ⟨i, hi₁⟩ = p₂.pts ⟨i, hi₂⟩ := by
    intro i
    induction i with
    | zero =>
      intro _ _
      exact p₁.pts_zero.trans p₂.pts_zero.symm
    | succ m ih =>
      intro hm₁ hm₂
      have hm₁' : m < p₁.n := by omega
      have hm₂' : m < p₂.n := by omega
      have hprev := ih (by omega) (by omega)
      have hstep := hlen ⟨m, hm₂'⟩
      have hcast : Fin.cast hn.symm ⟨m, hm₂'⟩ = (⟨m, hm₁'⟩ : Fin p₁.n) := rfl
      rw [hcast] at hstep
      have hs₁ : p₁.subLength ⟨m, hm₁'⟩ = p₁.pts ⟨m + 1, hm₁⟩ - p₁.pts ⟨m, by omega⟩ := rfl
      have hs₂ : p₂.subLength ⟨m, hm₂'⟩ = p₂.pts ⟨m + 1, hm₂⟩ - p₂.pts ⟨m, by omega⟩ := rfl
      linarith
  exact TaggedPartition.ext hn
    (fun i ↦ hpts_nat i.1 (by omega) i.2)
    htags

/-- The metric space structure on `TaggedPartition a b` induced by `partitionDist`. -/
noncomputable instance instMetricSpaceTaggedPartition : MetricSpace (TaggedPartition a b) where
  dist := partitionDist
  dist_self := partitionDist_self
  dist_comm := partitionDist_comm
  dist_triangle := partitionDist_triangle
  eq_of_dist_eq_zero := eq_of_partitionDist_eq_zero

end PartitionMetric

section FilterComparison

variable {a b : ℝ}

/-- Filter `F₂` `ρ`-dominates `F₁` (`F₂ ≻_ρ F₁`) if for every `ε > 0` and every `A₁ ∈ F₁`, there
exists `A₂ ∈ F₂` every element of which lies within `partitionDist < ε` of some element of `A₁`. -/
def RhoDominates (F₂ F₁ : Filter (TaggedPartition a b)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ A₁ ∈ F₁, ∃ A₂ ∈ F₂, ∀ p₂ ∈ A₂, ∃ p₁ ∈ A₁, partitionDist p₁ p₂ < ε

theorem rhoDominates_def (F₂ F₁ : Filter (TaggedPartition a b)) :
    RhoDominates F₂ F₁ ↔
      ∀ ε : ℝ, 0 < ε → ∀ A₁ ∈ F₁, ∃ A₂ ∈ F₂, ∀ p₂ ∈ A₂, ∃ p₁ ∈ A₁, partitionDist p₁ p₂ < ε :=
  Iff.rfl

/-- `RhoDominates` is reflexive. -/
theorem rhoDominates_refl (F : Filter (TaggedPartition a b)) : RhoDominates F F := by
  intro ε hε A hA
  exact ⟨A, hA, fun p hp ↦ ⟨p, hp, by simpa using hε⟩⟩

/-- If `F₂` is finer than `F₁` (`F₂ ≤ F₁`, i.e. `F₁ ⊆ F₂` as sets of filter elements), then `F₂`
`ρ`-dominates `F₁`. -/
theorem rhoDominates_of_le {F₁ F₂ : Filter (TaggedPartition a b)} (hle : F₂ ≤ F₁) :
    RhoDominates F₂ F₁ := by
  intro ε hε A₁ hA₁
  exact ⟨A₁, hle hA₁, fun p₂ hp₂ ↦ ⟨p₂, hp₂, by simpa using hε⟩⟩

/-- If `F₂ ≤ F₁` (`F₁ ⊆ F₂`) and `f` is `F₁`-integrable with value `I`, then `f` is `F₂`-integrable
with the same value `I`. -/
theorem FilterIntegrableAt.mono_filter {F₁ F₂ : Filter (TaggedPartition a b)}
    {f : Set.Icc a b → ℝ} {I : ℝ} (hle : F₂ ≤ F₁) (hf : FilterIntegrableAt F₁ f I) :
    FilterIntegrableAt F₂ f I :=
  hf.mono_left hle

/-- If `F₂ ≤ F₁` (`F₁ ⊆ F₂`) and `f` is `F₁`-integrable, then `f` is `F₂`-integrable. -/
theorem FilterIntegrable.mono_filter {F₁ F₂ : Filter (TaggedPartition a b)}
    {f : Set.Icc a b → ℝ} (hle : F₂ ≤ F₁) (hf : FilterIntegrable F₁ f) :
    FilterIntegrable F₂ f := by
  obtain ⟨I, hI⟩ := hf
  exact ⟨I, hI.mono_filter hle⟩

/-- Lipschitz estimate for Riemann sums with respect to `partitionDist` when `|f(t)| ≤ C`. -/
theorem abs_riemannSum_sub_le_mul_partitionDist {f : Set.Icc a b → ℝ} {C : ℝ}
    (_hC : 0 ≤ C) (hf : ∀ t : Set.Icc a b, |f t| ≤ C) (p₁ p₂ : TaggedPartition a b) :
    |riemannSum f p₁ - riemannSum f p₂| ≤ C * partitionDist p₁ p₂ := by
  rw [riemannSum_eq_sum_lengthAt, riemannSum_eq_sum_lengthAt, partitionDist_eq_sum_union]
  have hsum₁ : ∑ t ∈ p₁.tagSet, p₁.lengthAt t * f t =
      ∑ t ∈ p₁.tagSet ∪ p₂.tagSet, p₁.lengthAt t * f t := by
    refine Finset.sum_subset Finset.subset_union_left fun t _ ht ↦ ?_
    rw [p₁.lengthAt_of_not_mem_tagSet ht, zero_mul]
  have hsum₂ : ∑ t ∈ p₂.tagSet, p₂.lengthAt t * f t =
      ∑ t ∈ p₁.tagSet ∪ p₂.tagSet, p₂.lengthAt t * f t := by
    refine Finset.sum_subset Finset.subset_union_right fun t _ ht ↦ ?_
    rw [p₂.lengthAt_of_not_mem_tagSet ht, zero_mul]
  simp only [smul_eq_mul]
  rw [hsum₁, hsum₂, ← Finset.sum_sub_distrib, Finset.mul_sum]
  calc
    |∑ t ∈ p₁.tagSet ∪ p₂.tagSet, (p₁.lengthAt t * f t - p₂.lengthAt t * f t)| ≤
        ∑ t ∈ p₁.tagSet ∪ p₂.tagSet, |p₁.lengthAt t * f t - p₂.lengthAt t * f t| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ t ∈ p₁.tagSet ∪ p₂.tagSet, |p₁.lengthAt t - p₂.lengthAt t| * |f t| := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← sub_mul, abs_mul]
    _ ≤ ∑ t ∈ p₁.tagSet ∪ p₂.tagSet, C * |p₁.lengthAt t - p₂.lengthAt t| := by
      refine Finset.sum_le_sum fun t _ ↦ ?_
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left (hf t) (abs_nonneg _)

/-- If `f` is bounded on `[a, b]`, `F₂` `ρ`-dominates `F₁`, and `f` has `F₁`-integral `I`, then `f`
has `F₂`-integral `I`. -/
theorem FilterIntegrableAt.of_rhoDominates {F₁ F₂ : Filter (TaggedPartition a b)}
    {f : Set.Icc a b → ℝ} {I : ℝ}
    (hbdd : ∃ C : ℝ, ∀ t : Set.Icc a b, |f t| ≤ C)
    (hdom : RhoDominates F₂ F₁) (hf : FilterIntegrableAt F₁ f I) :
    FilterIntegrableAt F₂ f I := by
  obtain ⟨C₀, hC₀⟩ := hbdd
  set C : ℝ := max C₀ 0
  have hC_nonneg : 0 ≤ C := le_max_right C₀ 0
  have hfC : ∀ t : Set.Icc a b, |f t| ≤ C := fun t ↦ le_trans (hC₀ t) (le_max_left C₀ 0)
  rw [filterIntegrableAt_def, Metric.tendsto_nhds] at hf ⊢
  intro ε hε
  have hC2 : 0 < C + 2 := by linarith
  set δ : ℝ := ε / (C + 2)
  have hδ : 0 < δ := div_pos hε hC2
  have hA₁ : {p | dist (riemannSum f p) I < δ} ∈ F₁ := hf δ hδ
  obtain ⟨A₂, hA₂, hnear⟩ := hdom δ hδ _ hA₁
  refine Filter.mem_of_superset hA₂ fun p₂ hp₂ ↦ ?_
  obtain ⟨p₁, hp₁, hdist⟩ := hnear p₂ hp₂
  change dist (riemannSum f p₁) I < δ at hp₁
  change dist (riemannSum f p₂) I < ε
  rw [Real.dist_eq] at hp₁ ⊢
  have hlip := abs_riemannSum_sub_le_mul_partitionDist hC_nonneg hfC p₂ p₁
  rw [partitionDist_comm] at hlip
  have hlt_eps : (C + 1) * δ < ε := by
    dsimp [δ]
    rw [mul_div_assoc', div_lt_iff₀ hC2]
    nlinarith
  calc
    |riemannSum f p₂ - I| =
        |(riemannSum f p₂ - riemannSum f p₁) + (riemannSum f p₁ - I)| := by ring_nf
    _ ≤ |riemannSum f p₂ - riemannSum f p₁| + |riemannSum f p₁ - I| := abs_add_le _ _
    _ ≤ C * partitionDist p₁ p₂ + |riemannSum f p₁ - I| := by linarith
    _ ≤ C * δ + δ := by
      have hmul : C * partitionDist p₁ p₂ ≤ C * δ :=
        mul_le_mul_of_nonneg_left hdist.le hC_nonneg
      linarith
    _ = (C + 1) * δ := by ring
    _ < ε := hlt_eps

/-- If `f` is bounded on `[a, b]`, `F₂` `ρ`-dominates `F₁`, and `f` is `F₁`-integrable, then `f`
is `F₂`-integrable. -/
theorem FilterIntegrable.of_rhoDominates {F₁ F₂ : Filter (TaggedPartition a b)}
    {f : Set.Icc a b → ℝ}
    (hbdd : ∃ C : ℝ, ∀ t : Set.Icc a b, |f t| ≤ C)
    (hdom : RhoDominates F₂ F₁) (hf : FilterIntegrable F₁ f) :
    FilterIntegrable F₂ f := by
  obtain ⟨I, hI⟩ := hf
  exact ⟨I, hI.of_rhoDominates hbdd hdom⟩

/-- Counterexample witness for the `ε < 0` typo in `main.tex` line 265: for any proper filter
`F₂` on `TaggedPartition a b` (`a < b`), the `ε < 0` variant of `ρ`-dominance is always false. -/
theorem not_rhoDominates_neg_eps (_hab : a < b) (F₁ F₂ : Filter (TaggedPartition a b))
    [F₂.NeBot] :
    ¬ (∀ ε : ℝ, ε < 0 → ∀ A₁ ∈ F₁, ∃ A₂ ∈ F₂, ∀ p₂ ∈ A₂, ∃ p₁ ∈ A₁, partitionDist p₁ p₂ < ε) := by
  intro h
  obtain ⟨A₂, hA₂, hnear⟩ := h (-1) (by norm_num) Set.univ Filter.univ_mem
  obtain ⟨p₂, hp₂⟩ := Filter.nonempty_of_mem hA₂
  obtain ⟨p₁, _, hlt⟩ := hnear p₂ hp₂
  linarith [partitionDist_nonneg p₁ p₂]

end FilterComparison

end Papers.arxiv_2309_10879
