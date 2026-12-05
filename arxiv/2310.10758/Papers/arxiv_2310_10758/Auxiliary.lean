module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Chen, Yeshwanth Cherapanamjeri,
   "Statistical Barriers to Affine-equivariant Estimation", arXiv:2310.10758,
   https://arxiv.org/abs/2310.10758v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import PaperLib.Statistics.Multivariate.MahalanobisCalibration
public import PaperLib.Statistics.Sequential.InformationBound
public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Binomial

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Auxiliary Geometric, Matrix, Multinomial, and Binomial Results

Formalizes the remaining auxiliary lemmas from Appendix Section `sec:aux` (`content/auxiliary.tex`)
together with Ash's binomial tail lower bound (`content/lower_bound.tex:95`) for
Chen–Cherapanamjeri, *Statistical Barriers to Affine-equivariant Estimation* (`arXiv:2310.10758v1`):

- `helly_finite`, `helly_compact`, `helly_set_compact`: Helly's theorem (`thm:helly`).
- `abs_inner_le_sqrt_inner_mul_mahalanobisDist`, `div_sqrt_inner_le_mahalanobisDist`:
  one-dimensional Mahalanobis projection lower bound (`lem:one_d_proj`).
- `mahalanobisForm_antitone_of_posDef_le`, `mahalanobisDist_antitone_of_posDef_le`:
  Loewner monotonicity of the Mahalanobis form and norm (`lem:psd_maha`).
- `multinomial_cond_count_inter`, `multinomial_cond_count_div`, `multinomial_cond_count`,
  `multinomial_cond_count_inter_lt`, `multinomial_cond_count_div_lt`, `multinomial_cond_count_lt`:
  multinomial conditional count monotonicity (`lem:mult_cond_counts`).
- `binomial_ge_ash_lower_bound`: Ash's binomial upper-tail KL lower bound
  (`content/lower_bound.tex:95`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2310_10758

/-! ### Helly's theorem (`thm:helly`) -/

section Helly

/-- **Helly's theorem for finite convex families (`thm:helly`)**: if every subfamily of at most
`d + 1` sets in a finite convex family `K` in `ℝ^d` intersects, then `⋂₀ K` is nonempty. -/
theorem helly_finite {d : ℕ} {K : Finset (Set (EuclideanSpace ℝ (Fin d)))}
    (hconv : ∀ S ∈ K, Convex ℝ S)
    (hinter : ∀ G : Finset (Set (EuclideanSpace ℝ (Fin d))),
      G ⊆ K → G.card ≤ d + 1 → (⋂₀ (G : Set (Set (EuclideanSpace ℝ (Fin d))))).Nonempty) :
    (⋂₀ (K : Set (Set (EuclideanSpace ℝ (Fin d))))).Nonempty :=
  Convex.helly_theorem_set' (𝕜 := ℝ) hconv (by simpa [finrank_euclideanSpace_fin] using hinter)

/-- **Helly's theorem for compact convex families (`thm:helly`)**: if every at most `d + 1`
members of a compact convex family `K : ι → Set (ℝ^d)` intersect, then `⋂ i, K i` is nonempty. -/
theorem helly_compact {d : ℕ} {ι : Type*} {K : ι → Set (EuclideanSpace ℝ (Fin d))}
    (hconv : ∀ i, Convex ℝ (K i)) (hcomp : ∀ i, IsCompact (K i))
    (hinter : ∀ J : Finset ι, J.card ≤ d + 1 → (⋂ i ∈ J, K i).Nonempty) :
    (⋂ i, K i).Nonempty :=
  Convex.helly_theorem_compact' (𝕜 := ℝ) hconv hcomp
    (by simpa [finrank_euclideanSpace_fin] using hinter)

/-- **Helly's theorem for sets of compact convex subsets (`thm:helly`)**: if every member of
`K` is compact and convex and every finite subfamily of size `≤ d + 1` intersects, `⋂₀ K` is
nonempty. -/
theorem helly_set_compact {d : ℕ} {K : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hconv : ∀ S ∈ K, Convex ℝ S) (hcomp : ∀ S ∈ K, IsCompact S)
    (hinter : ∀ G : Finset (Set (EuclideanSpace ℝ (Fin d))),
      (G : Set (Set (EuclideanSpace ℝ (Fin d)))) ⊆ K → G.card ≤ d + 1 →
        (⋂₀ (G : Set (Set (EuclideanSpace ℝ (Fin d))))).Nonempty) :
    (⋂₀ K).Nonempty :=
  Convex.helly_theorem_set_compact' (𝕜 := ℝ) hconv hcomp
    (by simpa [finrank_euclideanSpace_fin] using hinter)

end Helly

/-! ### 1D Mahalanobis projection lower bound (`lem:one_d_proj`) -/

section OneDProjection

private lemma toEuclideanLin_mul_apply {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    A.toEuclideanLin (B.toEuclideanLin v) = (A * B).toEuclideanLin v := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma isUnit_det_cfcSqrt {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    IsUnit (CFC.sqrt S).det := by
  refine isUnit_iff_ne_zero.mpr fun h ↦ ?_
  have hp := hS.det_pos
  rw [← CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg, Matrix.det_mul, h, mul_zero] at hp
  exact lt_irrefl 0 hp

/-- **Cauchy–Schwarz Mahalanobis projection inequality (`lem:one_d_proj`)**: for positive definite
`S` and any `x v : EuclideanSpace ℝ (Fin d)`,
`|⟪x, v⟫| ≤ √⟪v, S.toEuclideanLin v⟫ * ProbabilityTheory.mahalanobisDist S 0 x`. -/
theorem abs_inner_le_sqrt_inner_mul_mahalanobisDist {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (x v : EuclideanSpace ℝ (Fin d)) :
    |⟪x, v⟫| ≤ Real.sqrt ⟪v, S.toEuclideanLin v⟫ * ProbabilityTheory.mahalanobisDist S 0 x := by
  let A : Matrix (Fin d) (Fin d) ℝ := (CFC.sqrt S)⁻¹
  let B : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt S
  let u : EuclideanSpace ℝ (Fin d) := A.toEuclideanLin x
  let w : EuclideanSpace ℝ (Fin d) := B.toEuclideanLin v
  have hsq : B * B = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hA_symm : A.conjTranspose = A :=
    (Matrix.conjTranspose_eq_transpose_of_trivial A).trans (isSymm_inv_cfcSqrt hS).eq
  have hB_symm : B.conjTranspose = B :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
  have hinner_uw : ⟪u, w⟫ = ⟪x, v⟫ := by
    rw [show u = A.toEuclideanLin x from rfl,
      (LinearMap.adjoint_inner_right A.toEuclideanLin x w).symm,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA_symm,
      show w = B.toEuclideanLin v from rfl, toEuclideanLin_mul_apply,
      Matrix.nonsing_inv_mul _ (isUnit_det_cfcSqrt hS)]
    simp
  have hw_sq : ‖w‖ ^ 2 = ⟪v, S.toEuclideanLin v⟫ := by
    rw [← real_inner_self_eq_norm_sq, show w = B.toEuclideanLin v from rfl,
      (LinearMap.adjoint_inner_right B.toEuclideanLin v _).symm,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hB_symm, toEuclideanLin_mul_apply, hsq]
  have hw_norm : ‖w‖ = Real.sqrt ⟪v, S.toEuclideanLin v⟫ := by
    rw [← hw_sq, Real.sqrt_sq (norm_nonneg w)]
  have hu_norm : ‖u‖ = ProbabilityTheory.mahalanobisDist S 0 x := by
    rw [mahalanobisDist_def, sub_zero, mahalanobisForm_eq_norm_sq_inv_cfcSqrt hS x,
      Real.sqrt_sq (norm_nonneg u)]
  calc |⟪x, v⟫| = |⟪u, w⟫| := by rw [hinner_uw]
    _ ≤ ‖u‖ * ‖w‖ := abs_real_inner_le_norm u w
    _ = Real.sqrt ⟪v, S.toEuclideanLin v⟫ * ProbabilityTheory.mahalanobisDist S 0 x := by
      rw [hu_norm, hw_norm, mul_comm]

/-- **One-dimensional Mahalanobis projection lower bound (`lem:one_d_proj`)**: for positive
definite `S`, any `x`, and any nonzero `v`,
`|⟪x, v⟫| / √⟪v, S.toEuclideanLin v⟫ ≤ ProbabilityTheory.mahalanobisDist S 0 x`. -/
theorem div_sqrt_inner_le_mahalanobisDist {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (x : EuclideanSpace ℝ (Fin d)) {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    |⟪x, v⟫| / Real.sqrt ⟪v, S.toEuclideanLin v⟫ ≤ ProbabilityTheory.mahalanobisDist S 0 x := by
  have hv_lp : v.ofLp ≠ 0 := fun h ↦ hv (by ext i; exact congrFun h i)
  have hinner_eq : ⟪v, S.toEuclideanLin v⟫ = v.ofLp ⬝ᵥ S.mulVec v.ofLp := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, mul_comm]
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (hinner_eq ▸ hS.dotProduct_mulVec_pos hv_lp)), mul_comm]
  exact abs_inner_le_sqrt_inner_mul_mahalanobisDist hS x v

end OneDProjection

/-! ### Loewner monotonicity of Mahalanobis form and distance (`lem:psd_maha`) -/

section LoewnerMonotonicity

/-- **Loewner antitonicity of the Mahalanobis quadratic form (`lem:psd_maha`)**: if `S₂.PosDef`
and `S₂ ≤ S₁`, then `mahalanobisForm S₁ x ≤ mahalanobisForm S₂ x`. -/
theorem mahalanobisForm_antitone_of_posDef_le {d : ℕ}
    {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ} (hS₂ : S₂.PosDef) (hle : S₂ ≤ S₁)
    (x : EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.mahalanobisForm S₁ x ≤ ProbabilityTheory.mahalanobisForm S₂ x := by
  have hnn : 0 ≤ ⟪x, (S₂⁻¹ - S₁⁻¹).toEuclideanLin x⟫ :=
    inner_toEuclideanLin_nonneg_of_posSemidef
      (Matrix.le_iff.mp (Matrix.PosDef.inv_le_inv hS₂ hle)) x
  have hsub : (S₂⁻¹ - S₁⁻¹).toEuclideanLin x = S₂⁻¹.toEuclideanLin x - S₁⁻¹.toEuclideanLin x := by
    ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [hsub, inner_sub_right] at hnn
  linarith [mahalanobisForm_def S₁ x, mahalanobisForm_def S₂ x]

/-- **Loewner antitonicity of the Mahalanobis distance (`lem:psd_maha`)**: if `S₂.PosDef` and
`S₂ ≤ S₁`, then `mahalanobisDist S₁ 0 x ≤ mahalanobisDist S₂ 0 x`. -/
theorem mahalanobisDist_antitone_of_posDef_le {d : ℕ}
    {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ} (hS₂ : S₂.PosDef) (hle : S₂ ≤ S₁)
    (x : EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.mahalanobisDist S₁ 0 x ≤ ProbabilityTheory.mahalanobisDist S₂ 0 x := by
  simp only [mahalanobisDist_def, sub_zero]
  exact Real.sqrt_le_sqrt (mahalanobisForm_antitone_of_posDef_le hS₂ hle x)

end LoewnerMonotonicity

/-! ### Multinomial conditional count monotonicity (`lem:mult_cond_counts`) -/

section MultinomialCounts

private def countFin {n k : ℕ} (x : Fin n → Fin k) (i : Fin k) : ℕ :=
  (Finset.univ.filter fun l ↦ x l = i).card

private lemma countFin_le {n k : ℕ} (x : Fin n → Fin k) (i : Fin k) : countFin x i ≤ n :=
  (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)

private lemma countFin_comp_perm {n k : ℕ} (e : Equiv.Perm (Fin n)) (x : Fin n → Fin k)
    (i : Fin k) : countFin (fun l ↦ x (e l)) i = countFin x i :=
  Finset.card_bij (fun l _ ↦ e l)
    (fun _ hl ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢; exact hl)
    (fun _ _ _ _ h ↦ e.injective h) fun m hm ↦ ⟨e.symm m,
      by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢; simpa using hm, by simp⟩

private lemma measureReal_pi_eq_sum {n k : ℕ} (D : Measure (Fin k)) [IsProbabilityMeasure D]
    (S : Set (Fin n → Fin k)) :
    (Measure.pi (fun _ : Fin n ↦ D)).real S =
      ∑ x : Fin n → Fin k, S.indicator (fun y ↦ ∏ l : Fin n, D.real {y l}) x := by
  classical
  let ν : Measure (Fin n → Fin k) := Measure.pi (fun _ : Fin n ↦ D)
  let F : Finset (Fin n → Fin k) := Finset.univ.filter fun x ↦ x ∈ S
  have hdisj : (F : Set (Fin n → Fin k)).PairwiseDisjoint
      (fun x : Fin n → Fin k ↦ ({x} : Set (Fin n → Fin k))) := fun _ _ _ _ h ↦ by simp [h]
  have hsingle : ∀ x : Fin n → Fin k, ν.real {x} = ∏ l : Fin n, D.real {x l} := fun x ↦ by
    have hpi : ({x} : Set (Fin n → Fin k)) = Set.univ.pi fun l ↦ ({x l} : Set (Fin k)) := by
      ext y; simp [funext_iff]
    rw [measureReal_def, hpi, show Measure.pi (fun _ : Fin n ↦ D) (Set.univ.pi fun l ↦ {x l}) =
      ∏ l : Fin n, D {x l} from Measure.pi_pi _ _, ENNReal.toReal_prod]; rfl
  rw [← show (⋃ x ∈ F, ({x} : Set (Fin n → Fin k))) = S by ext x; simp [F],
    measureReal_biUnion_finset hdisj fun _ _ ↦ MeasurableSet.singleton _,
    Finset.sum_congr rfl (fun x _ ↦ hsingle x), Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ S <;> simp [F, Set.indicator, hx]

private lemma chebyshev_upward_sum_le {n : ℕ} (r g : ℕ → ℝ) (P : ℕ → Prop)
    [DecidablePred P] (hr : ∀ t ∈ Finset.range (n + 1), 0 ≤ r t)
    (hr1 : ∑ t ∈ Finset.range (n + 1), r t = 1) (hP : ∀ t₁ t₂, t₂ ≤ t₁ → P t₂ → P t₁)
    (hg : ∀ t₁ ∈ Finset.range (n + 1), ∀ t₂ ∈ Finset.range (n + 1), t₂ ≤ t₁ → g t₂ ≤ g t₁) :
    (∑ t ∈ (Finset.range (n + 1)).filter P, r t) * (∑ t ∈ Finset.range (n + 1), r t * g t) ≤
      ∑ t ∈ (Finset.range (n + 1)).filter P, r t * g t := by
  let s := Finset.range (n + 1); let sP := s.filter P; let sN := s.filter (fun t ↦ ¬ P t)
  have hnonneg : 0 ≤ ∑ t₁ ∈ sP, ∑ t₂ ∈ sN, r t₁ * r t₂ * (g t₁ - g t₂) := by
    refine Finset.sum_nonneg fun t₁ ht₁ ↦ Finset.sum_nonneg fun t₂ ht₂ ↦ ?_
    rw [Finset.mem_filter] at ht₁ ht₂
    have hlt : t₂ ≤ t₁ := by by_contra hle; exact ht₂.2 (hP t₂ t₁ (le_of_not_ge hle) ht₁.2)
    exact mul_nonneg (mul_nonneg (hr t₁ ht₁.1) (hr t₂ ht₂.1))
      (sub_nonneg.mpr (hg t₁ ht₁.1 t₂ ht₂.1 hlt))
  simp_rw [show ∀ t₁ t₂, r t₁ * r t₂ * (g t₁ - g t₂) = (r t₁ * g t₁) * r t₂ - r t₁ * (r t₂ * g t₂)
    from fun _ _ ↦ by ring, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    at hnonneg
  have hsr : (∑ t ∈ sP, r t) + ∑ t ∈ sN, r t = 1 :=
    (Finset.sum_filter_add_sum_filter_not s P r).trans hr1
  have hsrg : ∑ t ∈ s, r t * g t = (∑ t ∈ sP, r t * g t) + ∑ t ∈ sN, r t * g t :=
    (Finset.sum_filter_add_sum_filter_not s P (fun t ↦ r t * g t)).symm
  have h2 : (∑ t ∈ sP, r t * g t) - (∑ t ∈ sP, r t) * (∑ t ∈ s, r t * g t) =
      (∑ t₁ ∈ sP, r t₁ * g t₁) * (∑ t₂ ∈ sN, r t₂) -
        (∑ t₁ ∈ sP, r t₁) * (∑ t₂ ∈ sN, r t₂ * g t₂) := by
    rw [hsrg]; linear_combination -(∑ t ∈ sP, r t * g t) * hsr
  linarith

private lemma tailSlice_card {n t : ℕ} (ht : t ≤ n) :
    (Finset.univ.filter fun l : Fin n ↦ n - t ≤ l.val).card = t := by
  rw [show (Finset.univ.filter fun l : Fin n ↦ n - t ≤ l.val).card = (Finset.Ico (n - t) n).card
    from Finset.card_bij (fun l _ ↦ l.val)
      (fun l hl ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hl).2, l.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩),
    Nat.card_Ico]; omega

private lemma perm_between_subsets {n : ℕ} (S T : Finset (Fin n)) (hST : S.card = T.card) :
    ∃ e : Equiv.Perm (Fin n), ∀ l, e l ∈ T ↔ l ∈ S := by
  classical
  have e₁ : {l : Fin n // l ∈ S} ≃ {l : Fin n // l ∈ T} := Fintype.equivOfCardEq (by simp [hST])
  have e₂ : {l : Fin n // l ∉ S} ≃ {l : Fin n // l ∉ T} := Fintype.equivOfCardEq
    (by simp only [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hST])
  let e : Equiv.Perm (Fin n) := (Equiv.sumCompl (fun l : Fin n ↦ l ∈ S)).symm.trans
    ((e₁.sumCongr e₂).trans (Equiv.sumCompl (fun l : Fin n ↦ l ∈ T)))
  refine ⟨e, fun l ↦ ?_⟩
  by_cases hl : l ∈ S
  · rw [show e l = (e₁ ⟨l, hl⟩).1 by simp [e, hl]]; simp [hl, (e₁ ⟨l, hl⟩).2]
  · rw [show e l = (e₂ ⟨l, hl⟩).1 by simp [e, hl]]; simp [hl, (e₂ ⟨l, hl⟩).2]

private lemma measureReal_pi_inter_slice_eq_count {n k : ℕ} (D : Measure (Fin k))
    [IsProbabilityMeasure D] (j : Fin k) (t : ℕ) (ht : t ≤ n) (U : Set (Fin n → Fin k))
    (hU : ∀ (e : Equiv.Perm (Fin n)) (x : Fin n → Fin k), x ∈ U ↔ (fun l ↦ x (e l)) ∈ U) :
    (Measure.pi (fun _ : Fin n ↦ D)).real (U ∩ {x | countFin x j = t}) =
      (n.choose t : ℝ) * (Measure.pi (fun _ : Fin n ↦ D)).real
        (U ∩ {x | (Finset.univ.filter fun l ↦ x l = j) =
          Finset.univ.filter fun l : Fin n ↦ n - t ≤ l.val}) := by
  classical
  let ν : Measure (Fin n → Fin k) := Measure.pi (fun _ : Fin n ↦ D)
  let S₀ : Finset (Fin n) := Finset.univ.filter fun l : Fin n ↦ n - t ≤ l.val
  let slice : Finset (Fin n) → Set (Fin n → Fin k) :=
    fun S ↦ {x | (Finset.univ.filter fun l ↦ x l = j) = S}
  have hpart : U ∩ {x | countFin x j = t} = ⋃ S ∈ Finset.univ.powersetCard t, U ∩ slice S := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
      Finset.mem_powersetCard, Finset.subset_univ, true_and, slice, countFin]
    exact ⟨fun ⟨hxU, hcnt⟩ ↦ ⟨_, hcnt, hxU, rfl⟩, fun ⟨_, hSc, hxU, hxeq⟩ ↦ ⟨hxU, hxeq ▸ hSc⟩⟩
  have hdisj : ((Finset.univ.powersetCard t : Finset (Finset (Fin n))) :
      Set (Finset (Fin n))).PairwiseDisjoint (fun S ↦ U ∩ slice S) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ hne (h1.symm.trans h2)
  have hconst : ∀ S ∈ Finset.univ.powersetCard t,
      ν.real (U ∩ slice S) = ν.real (U ∩ slice S₀) := fun S hS ↦ by
    obtain ⟨e, he⟩ := perm_between_subsets S S₀
      ((Finset.mem_powersetCard.mp hS).2.trans (tailSlice_card ht).symm)
    rw [measureReal_pi_eq_sum D (U ∩ slice S), measureReal_pi_eq_sum D (U ∩ slice S₀)]
    let φ : (Fin n → Fin k) ≃ (Fin n → Fin k) :=
      ⟨fun x l ↦ x (e.symm l), fun x l ↦ x (e l),
        fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩
    refine Fintype.sum_equiv φ _ _ fun x ↦ ?_
    have hmem : x ∈ U ∩ slice S ↔ φ x ∈ U ∩ slice S₀ := by
      refine and_congr (hU e.symm x) ?_
      simp only [slice, Set.mem_ofPred_eq, Finset.ext_iff, Finset.mem_filter,
        Finset.mem_univ, true_and, φ]
      refine ⟨fun h l ↦ (h (e.symm l)).trans (by simpa using (he (e.symm l)).symm),
        fun h l ↦ (by simpa using h (e l) : x l = j ↔ e l ∈ S₀).trans (he l)⟩
    by_cases hx : x ∈ U ∩ slice S
    · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mp hx)]
      exact (Fintype.prod_equiv e.symm _ (fun l ↦ D.real {x l}) fun _ ↦ rfl).symm
    · simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem.mpr hx)]
  rw [hpart, measureReal_biUnion_finset hdisj fun _ _ ↦ (Set.toFinite _).measurableSet,
    Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

private lemma coupling_slice_formula {n k : ℕ} (D : Measure (Fin k)) [IsProbabilityMeasure D]
    (j : Fin k) (hq0 : 0 < D.real ({j}ᶜ)) (t : ℕ) (ht : t ≤ n) (U : Set (Fin n → Fin k)) :
    let D_j : Measure (Fin k) := D[|{j}ᶜ]
    let coupling : (Fin n → Fin k) → (Fin n → Fin k) := fun y l ↦ if l.val < n - t then y l else j
    let S₀ : Finset (Fin n) := Finset.univ.filter fun l : Fin n ↦ n - t ≤ l.val
    (Measure.pi (fun _ : Fin n ↦ D)).real (U ∩ {x | (Finset.univ.filter fun l ↦ x l = j) = S₀}) =
      D.real {j} ^ t * D.real ({j}ᶜ) ^ (n - t) *
        (Measure.pi (fun _ : Fin n ↦ D_j)).real (coupling ⁻¹' U) := by
  classical
  intro D_j coupling S₀
  have hDj_prob : IsProbabilityMeasure D_j :=
    cond_isProbabilityMeasure fun h0 ↦ by simp [measureReal_def, h0] at hq0
  have hDj_j : D_j.real {j} = 0 := by
    simp [D_j, measureReal_def, cond_apply (MeasurableSet.singleton j).compl]
  have hDj_ne_j : ∀ a : Fin k, a ≠ j → D.real {a} = D.real ({j}ᶜ) * D_j.real {a} := fun a ha ↦ by
    have hinter : ({j}ᶜ ∩ {a} : Set (Fin k)) = {a} :=
      Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr ha)
    rw [show D_j.real {a} = (D.real ({j}ᶜ))⁻¹ * D.real {a} by
      simp [D_j, measureReal_def, cond_apply (MeasurableSet.singleton j).compl, hinter],
      ← mul_assoc, mul_inv_cancel₀ hq0.ne', one_mul]
  have hDj_sum : ∑ a : Fin k, D_j.real {a} = 1 := by
    have hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
        (fun a ↦ ({a} : Set (Fin k))) := fun _ _ _ _ h ↦ by simp [h]
    rw [← measureReal_biUnion_finset hdisj fun _ _ ↦ MeasurableSet.singleton _,
      show (⋃ a ∈ (Finset.univ : Finset (Fin k)), ({a} : Set (Fin k))) = Set.univ by ext a; simp,
      probReal_univ]
  let P₁ := {l : Fin n // l.val < n - t}; let P₂ := {l : Fin n // n - t ≤ l.val}
  let esum : P₁ ⊕ P₂ ≃ Fin n := ⟨Sum.elim Subtype.val Subtype.val,
    fun l ↦ if h : l.val < n - t then Sum.inl ⟨l, h⟩ else Sum.inr ⟨l, by omega⟩,
    fun s ↦ by rcases s with l | l <;> simp [l.2, Nat.not_lt.mpr],
    fun l ↦ by by_cases h : l.val < n - t <;> simp [h]⟩
  let splitEquiv : (Fin n → Fin k) ≃ (P₁ → Fin k) × (P₂ → Fin k) :=
    ⟨fun y ↦ (fun l ↦ y l.1, fun l ↦ y l.1),
      fun p l ↦ if h : l.val < n - t then p.1 ⟨l, h⟩ else p.2 ⟨l, by omega⟩,
      fun _ ↦ funext fun l ↦ by by_cases h : l.val < n - t <;> simp [h],
      fun _ ↦ Prod.ext (funext fun l ↦ by simp [l.2])
        (funext fun l ↦ by simp [Nat.not_lt.mpr l.2])⟩
  let lift : (P₁ → Fin k) → (Fin n → Fin k) :=
    fun y₁ l ↦ if h : l.val < n - t then y₁ ⟨l, h⟩ else j
  have hprod_split : ∀ f : Fin n → ℝ, ∏ l : Fin n, f l = (∏ l : P₁, f l.1) * (∏ l : P₂, f l.1) :=
    fun f ↦ by rw [← Fintype.prod_equiv esum
      (fun s ↦ Sum.elim (fun l : P₁ ↦ f l.1) (fun l : P₂ ↦ f l.1) s)
      f fun s ↦ by rcases s with l | l <;> rfl, Fintype.prod_sum_type]; rfl
  have hP₁_card : Fintype.card P₁ = n - t := by
    have hcomp : (Finset.univ.filter fun l : Fin n ↦ l.val < n - t) = S₀ᶜ := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, S₀, not_le]
    rw [Fintype.card_subtype, hcomp, Finset.card_compl, Fintype.card_fin, tailSlice_card ht]
  have hP₂_card : Fintype.card P₂ = t := (Fintype.card_subtype _).trans (tailSlice_card ht)
  have hνj_sum : (Measure.pi (fun _ : Fin n ↦ D_j)).real (coupling ⁻¹' U) =
      ∑ y₁ : P₁ → Fin k, if lift y₁ ∈ U then ∏ l : P₁, D_j.real {y₁ l} else 0 := by
    rw [measureReal_pi_eq_sum D_j (coupling ⁻¹' U), Fintype.sum_equiv splitEquiv _
      (fun p : (P₁ → Fin k) × (P₂ → Fin k) ↦ if lift p.1 ∈ U then
        (∏ l : P₁, D_j.real {p.1 l}) * (∏ l : P₂, D_j.real {p.2 l}) else 0) fun y ↦ ?_]
    · rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
      by_cases hy : lift y₁ ∈ U
      · simp only [hy, ↓reduceIte, ← Finset.mul_sum]
        rw [show ∑ y₂ : P₂ → Fin k, ∏ l : P₂, D_j.real {y₂ l} = 1 by
          rw [← Fintype.prod_sum (fun (_ : P₂) (a : Fin k) ↦ D_j.real {a})]
          simp [hDj_sum], mul_one]
      · simp [hy]
    · have hc_eq : coupling y = lift (splitEquiv y).1 := by
        ext l; by_cases hl : l.val < n - t <;> simp [coupling, lift, splitEquiv, hl]
      by_cases hy : coupling y ∈ U
      · simp only [Set.indicator_of_mem (Set.mem_preimage.mpr hy),
          show lift (splitEquiv y).1 ∈ U from hc_eq ▸ hy, ↓reduceIte,
          hprod_split (fun l ↦ D_j.real {y l})]; rfl
      · simp [Set.indicator_of_notMem (show y ∉ coupling ⁻¹' U from hy),
          show lift (splitEquiv y).1 ∉ U from fun h ↦ hy (hc_eq ▸ h)]
  rw [hνj_sum, Finset.mul_sum, measureReal_pi_eq_sum D, Fintype.sum_equiv splitEquiv _
    (fun p : (P₁ → Fin k) × (P₂ → Fin k) ↦
      if (∀ l : P₁, p.1 l ≠ j) ∧ (∀ l : P₂, p.2 l = j) ∧ lift p.1 ∈ U then
        (∏ l : P₁, D.real {p.1 l}) * (∏ l : P₂, D.real {p.2 l}) else 0) fun x ↦ ?_]
  · rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
    rw [Finset.sum_eq_single (fun _ : P₂ ↦ j)]
    · by_cases hy : (∀ l : P₁, y₁ l ≠ j) ∧ lift y₁ ∈ U
      · have hp1 : ∏ l : P₁, D.real {y₁ l} =
            D.real ({j}ᶜ) ^ (n - t) * ∏ l : P₁, D_j.real {y₁ l} := by
          simp_rw [fun l : P₁ ↦ hDj_ne_j (y₁ l) (hy.1 l), Finset.prod_mul_distrib,
            Finset.prod_const, Finset.card_univ, hP₁_card]
        have hp2 : ∏ _ : P₂, D.real {j} = D.real {j} ^ t := by
          rw [Finset.prod_const, Finset.card_univ, hP₂_card]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hy.1, fun _ ↦ rfl, hy.2⟩ h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hy.2 h), hp1, hp2]; ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd ⟨h.1, h.2.2⟩ hy)]
        by_cases hyU : lift y₁ ∈ U
        · obtain ⟨l₀, hl₀⟩ : ∃ l₀ : P₁, y₁ l₀ = j := by
            by_contra h; exact hy ⟨fun l hl ↦ h ⟨l, hl⟩, hyU⟩
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hyU h),
            Finset.prod_eq_zero (Finset.mem_univ l₀) (by rw [hl₀, hDj_j]), mul_zero]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hyU), mul_zero]
    · intro y₂ _ hy₂; simp [show ¬ ∀ l : P₂, y₂ l = j from fun h ↦ hy₂ (funext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hmem : x ∈ U ∩ {x | (Finset.univ.filter fun l ↦ x l = j) = S₀} ↔
        (∀ l : P₁, (splitEquiv x).1 l ≠ j) ∧ (∀ l : P₂, (splitEquiv x).2 l = j) ∧
          lift (splitEquiv x).1 ∈ U := by
      have hS₀_iff : (Finset.univ.filter fun l ↦ x l = j) = S₀ ↔
          (∀ l : P₁, (splitEquiv x).1 l ≠ j) ∧ (∀ l : P₂, (splitEquiv x).2 l = j) := by
        simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and, S₀, splitEquiv]
        exact ⟨fun h ↦ ⟨fun l hxj ↦ absurd ((h l.1).mp hxj) (Nat.not_le.mpr l.2),
          fun l ↦ (h l.1).mpr l.2⟩, fun ⟨h1, h2⟩ l ↦
          ⟨fun hxj ↦ by by_contra hn; exact h1 ⟨l, Nat.lt_of_not_ge hn⟩ hxj, fun hl ↦ h2 ⟨l, hl⟩⟩⟩
      have hlift : (∀ l : P₂, (splitEquiv x).2 l = j) → lift (splitEquiv x).1 = x := fun h2 ↦
        funext fun l ↦ by
          by_cases hl : l.val < n - t
          · simp [lift, splitEquiv, hl]
          · simp [lift, splitEquiv, hl, (h2 ⟨l, Nat.le_of_not_lt hl⟩).symm]
      exact ⟨fun ⟨hxU, hxS⟩ ↦ let ⟨h1, h2⟩ := hS₀_iff.mp hxS; ⟨h1, h2, by rwa [hlift h2]⟩,
        fun ⟨h1, h2, hU⟩ ↦ ⟨by rwa [← hlift h2], hS₀_iff.mpr ⟨h1, h2⟩⟩⟩
    by_cases hx : x ∈ U ∩ {x | (Finset.univ.filter fun l ↦ x l = j) = S₀}
    · rw [Set.indicator_of_mem hx, ite_eq_left_iff.mpr (fun h ↦ absurd (hmem.mp hx) h)]
      exact hprod_split (fun l ↦ D.real {x l})
    · rw [Set.indicator_of_notMem hx, ite_eq_right_iff.mpr (fun h ↦ absurd (hmem.mpr h) hx)]

private lemma multinomial_cond_count_inter_general {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n k : ℕ} {X : Fin n → Ω → Fin k} {D : Measure (Fin k)}
    [IsProbabilityMeasure D] (hX : ∀ l, Measurable (X l))
    (h_indep : iIndepFun X μ) (hiid : ∀ l, μ.map (X l) = D)
    (j : Fin k) (τj c : ℝ) (w : Fin k → ℕ → ℝ) (hw : ∀ i ∈ Finset.univ.erase j, Antitone (w i)) :
    μ.real {ω | τj ≤ ((Finset.univ.filter fun l ↦ X l ω = j).card : ℝ)} *
      μ.real {ω | c ≤ ∑ i ∈ Finset.univ.erase j,
        w i (Finset.univ.filter fun l ↦ X l ω = i).card} ≤
      μ.real ({ω | τj ≤ ((Finset.univ.filter fun l ↦ X l ω = j).card : ℝ)} ∩
        {ω | c ≤ ∑ i ∈ Finset.univ.erase j,
          w i (Finset.univ.filter fun l ↦ X l ω = i).card}) := by
  classical
  let _ : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  let ν : Measure (Fin n → Fin k) := Measure.pi (fun _ : Fin n ↦ D)
  let Φ : Ω → (Fin n → Fin k) := fun ω l ↦ X l ω
  have hΦ_meas : Measurable Φ := Measurable.of_eval hX
  have hΦ_map : μ.map Φ = ν := by
    rw [iIndepFun.map_fun_eq_pi_map (fun l ↦ (hX l).aemeasurable) h_indep]
    congr 1; exact funext hiid
  let A₀ : Set (Fin n → Fin k) := {x | τj ≤ (countFin x j : ℝ)}
  let B₀ : Set (Fin n → Fin k) := {x | c ≤ ∑ i ∈ Finset.univ.erase j, w i (countFin x i)}
  have hmA : MeasurableSet A₀ := (Set.toFinite _).measurableSet
  have hmB : MeasurableSet B₀ := (Set.toFinite _).measurableSet
  rw [show μ.real {ω | τj ≤ ((Finset.univ.filter fun l ↦ X l ω = j).card : ℝ)} = ν.real A₀ from by
      rw [← hΦ_map, map_measureReal_apply hΦ_meas hmA]; rfl,
    show μ.real {ω | c ≤ ∑ i ∈ Finset.univ.erase j,
        w i (Finset.univ.filter fun l ↦ X l ω = i).card} = ν.real B₀ from by
      rw [← hΦ_map, map_measureReal_apply hΦ_meas hmB]; rfl,
    show μ.real ({ω | τj ≤ ((Finset.univ.filter fun l ↦ X l ω = j).card : ℝ)} ∩
        {ω | c ≤ ∑ i ∈ Finset.univ.erase j,
          w i (Finset.univ.filter fun l ↦ X l ω = i).card}) = ν.real (A₀ ∩ B₀) from by
      rw [← hΦ_map, map_measureReal_apply hΦ_meas (hmA.inter hmB)]; rfl]
  have h_ae_const : ∀ t₀ : ℕ, (∀ x : Fin n → Fin k, countFin x j ≠ t₀ → ∏ l, D.real {x l} = 0) →
      ν.real A₀ * ν.real B₀ = ν.real (A₀ ∩ B₀) := fun t₀ hzero ↦ by
    let S₀ : Set (Fin n → Fin k) := {x | countFin x j = t₀}
    have hSc : ν.real S₀ᶜ = 0 := by
      rw [measureReal_pi_eq_sum D]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hx : x ∈ S₀ᶜ
      · rw [Set.indicator_of_mem hx, hzero x hx]
      · rw [Set.indicator_of_notMem hx]
    have hS1 : ν.real S₀ = 1 := by
      linarith [probReal_compl_eq_one_sub (μ := ν) (Set.toFinite S₀).measurableSet]
    by_cases hτ : τj ≤ (t₀ : ℝ)
    · have hA1 : ν.real A₀ = 1 := le_antisymm ((measureReal_mono (Set.subset_univ _)).trans_eq
        probReal_univ) (hS1 ▸ measureReal_mono fun x hx ↦ by
        change τj ≤ (countFin x j : ℝ); rw [show countFin x j = t₀ from hx]; exact hτ)
      have hAc : ν.real A₀ᶜ = 0 := by linarith [probReal_compl_eq_one_sub (μ := ν) hmA]
      have hBsub : B₀ ⊆ (A₀ ∩ B₀) ∪ A₀ᶜ := fun x hx ↦ by
        by_cases hxA : x ∈ A₀ <;> [exact Or.inl ⟨hxA, hx⟩; exact Or.inr hxA]
      have hAB : ν.real (A₀ ∩ B₀) = ν.real B₀ :=
        le_antisymm (measureReal_mono Set.inter_subset_right) (by
          linarith [measureReal_mono (μ := ν) hBsub, measureReal_union_le (μ := ν) (A₀ ∩ B₀) A₀ᶜ])
      rw [hA1, one_mul, hAB]
    · have hA0 : ν.real A₀ = 0 := le_antisymm (hSc ▸ measureReal_mono fun x hx h0 ↦ by
        dsimp only [A₀, S₀, Set.mem_compl_iff, Set.mem_ofPred_eq] at hx h0
        rw [h0] at hx; exact hτ hx) measureReal_nonneg
      rw [hA0, zero_mul, le_antisymm (hA0 ▸ measureReal_mono Set.inter_subset_left)
        measureReal_nonneg]
  by_cases hp0 : D.real {j} = 0
  · refine (h_ae_const 0 fun x hx ↦ ?_).le
    obtain ⟨l₀, hl₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hx)
    exact Finset.prod_eq_zero (Finset.mem_univ l₀) (by rw [(Finset.mem_filter.mp hl₀).2, hp0])
  by_cases hq0 : D.real ({j}ᶜ) = 0
  · refine (h_ae_const n fun x hx ↦ ?_).le
    have hex : ∃ l : Fin n, x l ≠ j := by
      by_contra hnone; push Not at hnone; exact hx (by simp [countFin, hnone])
    obtain ⟨l₀, hl₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ l₀)
      (le_antisymm (hq0 ▸ measureReal_mono (Set.singleton_subset_iff.mpr hl₀)) measureReal_nonneg)
  have hq_pos : 0 < D.real ({j}ᶜ) := lt_of_le_of_ne measureReal_nonneg (Ne.symm hq0)
  let D_j : Measure (Fin k) := D[|{j}ᶜ]
  let ν_j : Measure (Fin n → Fin k) := Measure.pi (fun _ : Fin n ↦ D_j)
  let coupling : ℕ → (Fin n → Fin k) → (Fin n → Fin k) :=
    fun t y l ↦ if l.val < n - t then y l else j
  let r : ℕ → ℝ := fun t ↦ ν.real {x | countFin x j = t}
  let g : ℕ → ℝ := fun t ↦ ν_j.real (coupling t ⁻¹' B₀)
  have hB₀_perm : ∀ (e : Equiv.Perm (Fin n)) (x : Fin n → Fin k),
      x ∈ B₀ ↔ (fun l ↦ x (e l)) ∈ B₀ := fun e x ↦ by simp [B₀, countFin_comp_perm]
  have hr_eq : ∀ t ∈ Finset.range (n + 1),
      r t = (n.choose t : ℝ) * D.real {j} ^ t * D.real ({j}ᶜ) ^ (n - t) := fun t ht ↦ by
    have hle : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    dsimp only [r]
    rw [show {x : Fin n → Fin k | countFin x j = t} =
        Set.univ ∩ {x : Fin n → Fin k | countFin x j = t} from (Set.univ_inter _).symm,
      measureReal_pi_inter_slice_eq_count D j t hle Set.univ (fun _ _ ↦ Iff.rfl),
      coupling_slice_formula D j hq_pos t hle Set.univ]
    have _ : IsProbabilityMeasure D_j :=
      cond_isProbabilityMeasure fun h ↦ by simp [measureReal_def, h] at hq0
    simp only [Set.preimage_univ, probReal_univ, mul_one, mul_assoc]
  have hrB_eq : ∀ t ∈ Finset.range (n + 1),
      ν.real (B₀ ∩ {x | countFin x j = t}) = r t * g t := fun t ht ↦ by
    have hle : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [measureReal_pi_inter_slice_eq_count D j t hle B₀ hB₀_perm,
      coupling_slice_formula D j hq_pos t hle B₀, hr_eq t ht]; dsimp only [g]; ring
  have hsum_part : ∀ (U : Set (Fin n → Fin k)) (Q : ℕ → Prop) [DecidablePred Q],
      (∀ x ∈ U, countFin x j ≤ n) → ν.real (U ∩ {x | Q (countFin x j)}) =
        ∑ t ∈ (Finset.range (n + 1)).filter Q, ν.real (U ∩ {x | countFin x j = t}) := by
    intro U Q _ hU_le
    have hU_eq : U ∩ {x | Q (countFin x j)} =
        ⋃ t ∈ (Finset.range (n + 1)).filter Q, U ∩ {x | countFin x j = t} := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
        Finset.mem_range]
      exact ⟨fun ⟨hxU, hxQ⟩ ↦ ⟨countFin x j, ⟨Nat.lt_succ_of_le (hU_le x hxU), hxQ⟩, hxU, rfl⟩,
        fun ⟨_, ⟨_, htQ⟩, hxU, hxeq⟩ ↦ ⟨hxU, hxeq ▸ htQ⟩⟩
    have hdisj : (((Finset.range (n + 1)).filter Q : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun t ↦ U ∩ {x : Fin n → Fin k | countFin x j = t}) :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ hne (h1.symm.trans h2)
    rw [hU_eq, measureReal_biUnion_finset hdisj fun _ _ ↦ (Set.toFinite _).measurableSet]
  have hνA : ν.real A₀ = ∑ t ∈ (Finset.range (n + 1)).filter (fun t : ℕ ↦ τj ≤ (t : ℝ)), r t := by
    simpa [A₀, r] using hsum_part Set.univ (fun t : ℕ ↦ τj ≤ (t : ℝ)) (fun x _ ↦ countFin_le x j)
  have hνB : ν.real B₀ = ∑ t ∈ Finset.range (n + 1), r t * g t := by
    have h1 := hsum_part B₀ (fun _ : ℕ ↦ True) (fun x _ ↦ countFin_le x j)
    simp only [Set.ofPred_true, Set.inter_univ, Finset.filter_true] at h1
    rw [h1]; exact Finset.sum_congr rfl hrB_eq
  have hνAB : ν.real (A₀ ∩ B₀) =
      ∑ t ∈ (Finset.range (n + 1)).filter (fun t : ℕ ↦ τj ≤ (t : ℝ)), r t * g t := by
    have h1 := hsum_part B₀ (fun t : ℕ ↦ τj ≤ (t : ℝ)) (fun x _ ↦ countFin_le x j)
    rw [Set.inter_comm]; change ν.real (B₀ ∩ {x | τj ≤ (countFin x j : ℝ)}) = _
    rw [h1]; exact Finset.sum_congr rfl fun t ht ↦ hrB_eq t (Finset.mem_filter.mp ht).1
  have hr1 : ∑ t ∈ Finset.range (n + 1), r t = 1 := by
    simpa [r] using (hsum_part Set.univ (fun _ : ℕ ↦ True) (fun x _ ↦ countFin_le x j)).symm
  have hg_mono : ∀ t₁ ∈ Finset.range (n + 1), ∀ t₂ ∈ Finset.range (n + 1),
      t₂ ≤ t₁ → g t₂ ≤ g t₁ := fun t₁ _ t₂ _ ht₂₁ ↦ by
    refine measureReal_mono fun y hy ↦ ?_
    simp only [Set.mem_preimage, B₀, Set.mem_ofPred_eq] at hy ⊢
    refine hy.trans (Finset.sum_le_sum fun i hi ↦ hw i hi (Finset.card_le_card fun l hl ↦ ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    have hlt1 : l.val < n - t₁ := by
      by_contra hge; simp [coupling, hge] at hl; exact (Finset.mem_erase.mp hi).1 hl.symm
    have hlt2 : l.val < n - t₂ := lt_of_lt_of_le hlt1 (Nat.sub_le_sub_left ht₂₁ n)
    simpa [coupling, hlt1, hlt2] using hl
  rw [hνA, hνB, hνAB]
  exact chebyshev_upward_sum_le r g (fun t : ℕ ↦ τj ≤ (t : ℝ)) (fun _ _ ↦ measureReal_nonneg) hr1
    (fun _ _ hle ht₂ ↦ ht₂.trans (Nat.cast_le.mpr hle)) hg_mono

private lemma cond_real_le_of_inter {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n k : ℕ} {X : Fin n → Ω → Fin k}
    (hX : ∀ l, Measurable (X l)) (j : Fin k) (τj : ℝ) (B : Set Ω)
    (hA : 0 < μ.real {ω | τj ≤ ((Finset.univ.filter fun l ↦ X l ω = j).card : ℝ)})
    (hinter : μ.real {ω | τj ≤ ((Finset.univ.filter fun l ↦ X l ω = j).card : ℝ)} * μ.real B ≤
      μ.real ({ω | τj ≤ ((Finset.univ.filter fun l ↦ X l ω = j).card : ℝ)} ∩ B)) :
    μ.real B ≤ (μ[|{ω | τj ≤ ((Finset.univ.filter fun l ↦ X l ω = j).card : ℝ)}]).real B := by
  let A : Set Ω := {ω | τj ≤ ((Finset.univ.filter fun l ↦ X l ω = j).card : ℝ)}
  have hm_count : Measurable (fun ω ↦ ((Finset.univ.filter fun l ↦ X l ω = j).card : ℝ)) := by
    rw [show (fun ω ↦ ((Finset.univ.filter fun l ↦ X l ω = j).card : ℝ)) =
      fun ω ↦ ∑ l : Fin n, if X l ω = j then (1 : ℝ) else 0 from by
      ext ω; rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> simp]
    exact Finset.measurable_sum Finset.univ fun l _ ↦
      Measurable.ite (hX l (MeasurableSet.singleton j)) measurable_const measurable_const
  have hmA : MeasurableSet A := measurableSet_le measurable_const hm_count
  have hcond : (μ[|A]).real B = μ.real (A ∩ B) / μ.real A := by
    rw [measureReal_def, show (μ[|A]) B = μ[B | A] from rfl, cond_apply hmA μ B,
      ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div]; rfl
  rw [hcond, le_div_iff₀ hA, mul_comm]; exact hinter

/-- **Multinomial conditional count intersection inequality (`lem:mult_cond_counts`)**:
for i.i.d. `X : Fin n → Ω → Fin k`, event `A = {ω | τ j ≤ m j ω}`, and
`B = {ω | c ≤ ∑ i ≠ j, 1{m i ω ≤ τ i}}`, `μ.real A * μ.real B ≤ μ.real (A ∩ B)`. -/
theorem multinomial_cond_count_inter {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n k : ℕ} {X : Fin n → Ω → Fin k} {D : Measure (Fin k)} [IsProbabilityMeasure D]
    (hX : ∀ l, Measurable (X l)) (h_indep : iIndepFun X μ) (hiid : ∀ l, μ.map (X l) = D)
    (j : Fin k) (τ : Fin k → ℝ) (c : ℝ) :
    μ.real {ω | τ j ≤ ((Finset.univ.filter fun l ↦ X l ω = j).card : ℝ)} *
      μ.real {ω | c ≤ ∑ i ∈ Finset.univ.erase j,
        if ((Finset.univ.filter fun l ↦ X l ω = i).card : ℝ) ≤ τ i then (1 : ℝ) else 0} ≤
      μ.real ({ω | τ j ≤ ((Finset.univ.filter fun l ↦ X l ω = j).card : ℝ)} ∩
        {ω | c ≤ ∑ i ∈ Finset.univ.erase j,
          if ((Finset.univ.filter fun l ↦ X l ω = i).card : ℝ) ≤ τ i then (1 : ℝ) else 0}) := by
  refine multinomial_cond_count_inter_general hX h_indep hiid j (τ j) c
    (fun i m ↦ if (m : ℝ) ≤ τ i then (1 : ℝ) else 0) fun i _ m₁ m₂ hm ↦ ?_
  by_cases h2 : (m₂ : ℝ) ≤ τ i
  · simp [(Nat.cast_le (α := ℝ)).mpr hm |>.trans h2, h2]
  · by_cases h1 : (m₁ : ℝ) ≤ τ i <;> simp [h1, h2]

/-- **Multinomial conditional count inequality (`lem:mult_cond_counts`, ratio form)**:
when `0 < μ.real A`, `μ.real B ≤ μ.real (A ∩ B) / μ.real A`. -/
theorem multinomial_cond_count_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n k : ℕ} {X : Fin n → Ω → Fin k} {D : Measure (Fin k)} [IsProbabilityMeasure D]
    (hX : ∀ l, Measurable (X l)) (h_indep : iIndepFun X μ) (hiid : ∀ l, μ.map (X l) = D)
    (j : Fin k) (τ : Fin k → ℝ) (c : ℝ)
    (hA : 0 < μ.real {ω | τ j ≤ ((Finset.univ.filter fun l ↦ X l ω = j).card : ℝ)}) :
    μ.real {ω | c ≤ ∑ i ∈ Finset.univ.erase j,
        if ((Finset.univ.filter fun l ↦ X l ω = i).card : ℝ) ≤ τ i then (1 : ℝ) else 0} ≤
      μ.real ({ω | τ j ≤ ((Finset.univ.filter fun l ↦ X l ω = j).card : ℝ)} ∩
        {ω | c ≤ ∑ i ∈ Finset.univ.erase j,
          if ((Finset.univ.filter fun l ↦ X l ω = i).card : ℝ) ≤ τ i then (1 : ℝ) else 0}) /
        μ.real {ω | τ j ≤ ((Finset.univ.filter fun l ↦ X l ω = j).card : ℝ)} := by
  rw [le_div_iff₀ hA, mul_comm]; exact multinomial_cond_count_inter hX h_indep hiid j τ c

/-- **Multinomial conditional count monotonicity (`lem:mult_cond_counts`)**:
for i.i.d. `X : Fin n → Ω → Fin k`, event `A = {ω | τ j ≤ m j ω}` with `0 < μ.real A`, and
`B = {ω | c ≤ ∑ i ≠ j, 1{m i ω ≤ τ i}}`, `μ.real B ≤ (μ[|A]).real B`. -/
theorem multinomial_cond_count {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n k : ℕ} {X : Fin n → Ω → Fin k} {D : Measure (Fin k)} [IsProbabilityMeasure D]
    (hX : ∀ l, Measurable (X l)) (h_indep : iIndepFun X μ) (hiid : ∀ l, μ.map (X l) = D)
    (j : Fin k) (τ : Fin k → ℝ) (c : ℝ)
    (hA : 0 < μ.real {ω | τ j ≤ ((Finset.univ.filter fun l ↦ X l ω = j).card : ℝ)}) :
    μ.real {ω | c ≤ ∑ i ∈ Finset.univ.erase j,
        if ((Finset.univ.filter fun l ↦ X l ω = i).card : ℝ) ≤ τ i then (1 : ℝ) else 0} ≤
      (μ[|{ω | τ j ≤ ((Finset.univ.filter fun l ↦ X l ω = j).card : ℝ)}]).real
        {ω | c ≤ ∑ i ∈ Finset.univ.erase j,
          if ((Finset.univ.filter fun l ↦ X l ω = i).card : ℝ) ≤ τ i then (1 : ℝ) else 0} :=
  cond_real_le_of_inter hX j (τ j) _ hA (multinomial_cond_count_inter hX h_indep hiid j τ c)

/-- **Strict-threshold multinomial conditional count intersection (`lem:mult_cond_counts`)**:
with `B = {ω | c ≤ ∑ i ≠ j, 1{m i ω < τ i}}`, `μ.real A * μ.real B ≤ μ.real (A ∩ B)`. -/
theorem multinomial_cond_count_inter_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n k : ℕ} {X : Fin n → Ω → Fin k} {D : Measure (Fin k)} [IsProbabilityMeasure D]
    (hX : ∀ l, Measurable (X l)) (h_indep : iIndepFun X μ) (hiid : ∀ l, μ.map (X l) = D)
    (j : Fin k) (τ : Fin k → ℝ) (c : ℝ) :
    μ.real {ω | τ j ≤ ((Finset.univ.filter fun l ↦ X l ω = j).card : ℝ)} *
      μ.real {ω | c ≤ ∑ i ∈ Finset.univ.erase j,
        if ((Finset.univ.filter fun l ↦ X l ω = i).card : ℝ) < τ i then (1 : ℝ) else 0} ≤
      μ.real ({ω | τ j ≤ ((Finset.univ.filter fun l ↦ X l ω = j).card : ℝ)} ∩
        {ω | c ≤ ∑ i ∈ Finset.univ.erase j,
          if ((Finset.univ.filter fun l ↦ X l ω = i).card : ℝ) < τ i then (1 : ℝ) else 0}) := by
  refine multinomial_cond_count_inter_general hX h_indep hiid j (τ j) c
    (fun i m ↦ if (m : ℝ) < τ i then (1 : ℝ) else 0) fun i _ m₁ m₂ hm ↦ ?_
  by_cases h2 : (m₂ : ℝ) < τ i
  · simp [lt_of_le_of_lt ((Nat.cast_le (α := ℝ)).mpr hm) h2, h2]
  · by_cases h1 : (m₁ : ℝ) < τ i <;> simp [h1, h2]

/-- **Strict-threshold multinomial conditional count (`lem:mult_cond_counts`, ratio form)**:
when `0 < μ.real A`, `μ.real B ≤ μ.real (A ∩ B) / μ.real A`. -/
theorem multinomial_cond_count_div_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n k : ℕ} {X : Fin n → Ω → Fin k} {D : Measure (Fin k)} [IsProbabilityMeasure D]
    (hX : ∀ l, Measurable (X l)) (h_indep : iIndepFun X μ) (hiid : ∀ l, μ.map (X l) = D)
    (j : Fin k) (τ : Fin k → ℝ) (c : ℝ)
    (hA : 0 < μ.real {ω | τ j ≤ ((Finset.univ.filter fun l ↦ X l ω = j).card : ℝ)}) :
    μ.real {ω | c ≤ ∑ i ∈ Finset.univ.erase j,
        if ((Finset.univ.filter fun l ↦ X l ω = i).card : ℝ) < τ i then (1 : ℝ) else 0} ≤
      μ.real ({ω | τ j ≤ ((Finset.univ.filter fun l ↦ X l ω = j).card : ℝ)} ∩
        {ω | c ≤ ∑ i ∈ Finset.univ.erase j,
          if ((Finset.univ.filter fun l ↦ X l ω = i).card : ℝ) < τ i then (1 : ℝ) else 0}) /
        μ.real {ω | τ j ≤ ((Finset.univ.filter fun l ↦ X l ω = j).card : ℝ)} := by
  rw [le_div_iff₀ hA, mul_comm]; exact multinomial_cond_count_inter_lt hX h_indep hiid j τ c

/-- **Strict-threshold multinomial conditional count monotonicity (`lem:mult_cond_counts`)**:
with `B = {ω | c ≤ ∑ i ≠ j, 1{m i ω < τ i}}` and `0 < μ.real A`,
`μ.real B ≤ (μ[|A]).real B`. -/
theorem multinomial_cond_count_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n k : ℕ} {X : Fin n → Ω → Fin k} {D : Measure (Fin k)} [IsProbabilityMeasure D]
    (hX : ∀ l, Measurable (X l)) (h_indep : iIndepFun X μ) (hiid : ∀ l, μ.map (X l) = D)
    (j : Fin k) (τ : Fin k → ℝ) (c : ℝ)
    (hA : 0 < μ.real {ω | τ j ≤ ((Finset.univ.filter fun l ↦ X l ω = j).card : ℝ)}) :
    μ.real {ω | c ≤ ∑ i ∈ Finset.univ.erase j,
        if ((Finset.univ.filter fun l ↦ X l ω = i).card : ℝ) < τ i then (1 : ℝ) else 0} ≤
      (μ[|{ω | τ j ≤ ((Finset.univ.filter fun l ↦ X l ω = j).card : ℝ)}]).real
        {ω | c ≤ ∑ i ∈ Finset.univ.erase j,
          if ((Finset.univ.filter fun l ↦ X l ω = i).card : ℝ) < τ i then (1 : ℝ) else 0} :=
  cond_real_le_of_inter hX j (τ j) _ hA (multinomial_cond_count_inter_lt hX h_indep hiid j τ c)

end MultinomialCounts

/-! ### Ash's Binomial tail lower bound (`content/lower_bound.tex:95`) -/

section AshBinomialTail

private lemma log_add_sub_log_sub_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.log (1 + t) - Real.log (1 - t) ≤ 2 * t / (1 - t ^ 2) := by
  let h : ℝ → ℝ := fun u ↦ Real.log (1 + u) - Real.log (1 - u) - 2 * u / (1 - u ^ 2)
  have hderiv : ∀ u ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt h (-4 * u ^ 2 / (1 - u ^ 2) ^ 2) u := fun u hu ↦ by
    have h1u : 0 < 1 + u := by linarith [hu.1]
    have h1mu : 0 < 1 - u := sub_pos.mpr hu.2
    have hsq_ne : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
    have d1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + u)) u := by
      simpa using ((hasDerivAt_id u).const_add 1).log h1u.ne'
    have d2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) ((-1) / (1 - u)) u := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id u).const_sub 1).log h1mu.ne'
    have d3 : HasDerivAt (fun x : ℝ ↦ 2 * x / (1 - x ^ 2))
        ((2 * (1 - u ^ 2) - 2 * u * (-2 * u)) / (1 - u ^ 2) ^ 2) u := by
      have dnum : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 u := by
        simpa using (hasDerivAt_id u).const_mul 2
      have dden : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * u) u := by
        simpa using (hasDerivAt_pow 2 u).const_sub 1
      convert dnum.div dden hsq_ne using 1
    refine ((d1.sub d2).sub d3).congr_deriv ?_
    field_simp [h1u.ne', h1mu.ne', hsq_ne]; ring
  have hanti : AntitoneOn h (Set.Ico 0 1) := antitoneOn_of_deriv_nonpos (convex_Ico 0 1)
    (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hderiv u (Set.Ioo_subset_Ico_self
      (by simpa [interior_Ico] using hu))).differentiableAt.differentiableWithinAt)
    fun u hu ↦ by
      rw [(hderiv u (Set.Ioo_subset_Ico_self (by simpa [interior_Ico] using hu))).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg _)
  have hle := hanti ⟨le_rfl, zero_lt_one⟩ ⟨ht0, ht1⟩ ht0
  dsimp only [h] at hle; linarith [show h 0 = 0 by simp [h]]

private lemma two_mul_sub_one_mul_log_ratio_le {x : ℝ} (hx : 2 ≤ x) :
    (2 * x - 1) * Real.log (x / (x - 1)) ≤ Real.log 8 := by
  let g : ℝ → ℝ := fun u ↦ (2 * u - 1) * (Real.log u - Real.log (u - 1))
  have hderiv : ∀ u ∈ Set.Ici (2 : ℝ),
      HasDerivAt g (2 * (Real.log u - Real.log (u - 1)) - (2 * u - 1) / (u * (u - 1))) u := by
    intro u hu
    have hu0 : 0 < u := by linarith [Set.mem_Ici.mp hu]
    have hu1 : 0 < u - 1 := by linarith [Set.mem_Ici.mp hu]
    have dlin : HasDerivAt (fun v : ℝ ↦ 2 * v - 1) 2 u := by
      simpa using ((hasDerivAt_id u).const_mul 2).sub_const 1
    have dlog1 : HasDerivAt (fun v : ℝ ↦ Real.log v) (1 / u) u := by
      simpa [one_div] using Real.hasDerivAt_log hu0.ne'
    have dlog2 : HasDerivAt (fun v : ℝ ↦ Real.log (v - 1)) (1 / (u - 1)) u := by
      simpa [one_div] using ((hasDerivAt_id u).sub_const 1).log hu1.ne'
    refine (dlin.mul (dlog1.sub dlog2)).congr_deriv ?_
    simp only [Pi.sub_apply]; field_simp [hu0.ne', hu1.ne']; ring
  have hanti : AntitoneOn g (Set.Ici 2) := antitoneOn_of_deriv_nonpos (convex_Ici 2)
    (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hderiv u (Set.Ioi_subset_Ici_self
      (by simpa [interior_Ici] using hu))).differentiableAt.differentiableWithinAt)
    fun u hu ↦ by
      have hu' : u ∈ Set.Ici (2 : ℝ) := Set.Ioi_subset_Ici_self (by simpa [interior_Ici] using hu)
      have hu0 : 0 < u := by linarith [Set.mem_Ici.mp hu']
      have hu1 : 0 < u - 1 := by linarith [Set.mem_Ici.mp hu']
      have h2u1 : 0 < 2 * u - 1 := by linarith [Set.mem_Ici.mp hu']
      rw [(hderiv u hu').deriv]
      let t : ℝ := 1 / (2 * u - 1)
      have ht0 : 0 ≤ t := by positivity
      have ht1 : t < 1 := by dsimp only [t]; rw [div_lt_one h2u1]; linarith [Set.mem_Ici.mp hu']
      have hratio : u / (u - 1) = (1 + t) / (1 - t) := by
        rw [show 1 + t = (2 * u) / (2 * u - 1) by dsimp only [t]; rw [one_add_div h2u1.ne']; ring,
          show 1 - t = (2 * u - 2) / (2 * u - 1) by dsimp only [t]; rw [one_sub_div h2u1.ne']; ring,
          div_div_div_cancel_right₀ h2u1.ne', div_eq_div_iff hu1.ne' (by linarith)]
        ring
      rw [show Real.log u - Real.log (u - 1) = Real.log (1 + t) - Real.log (1 - t) by
          rw [← Real.log_div hu0.ne' hu1.ne', hratio,
            Real.log_div (by linarith) (sub_pos.mpr ht1).ne'],
        show (2 * u - 1) / (u * (u - 1)) = 4 * t / (1 - t ^ 2) by
          have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith
          rw [show 4 * t / (1 - t ^ 2) = 2 * (2 * t / (1 - t ^ 2)) by ring]
          field_simp [hu0.ne', hu1.ne', h1mt2]; dsimp only [t]; field_simp [h2u1.ne']; ring]
      linarith [mul_le_mul_of_nonneg_left (log_add_sub_log_sub_le ht0 ht1) zero_le_two,
        show 2 * (2 * t / (1 - t ^ 2)) = 4 * t / (1 - t ^ 2) by ring]
  have hle := hanti (by simp) hx hx; dsimp only [g] at hle
  rw [← Real.log_div (by linarith : (0 : ℝ) < x).ne' (by linarith : (0 : ℝ) < x - 1).ne'] at hle
  exact hle.trans_eq (by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num [Real.log_one])

private lemma boundary_choose_one_bound {n : ℕ} (hn : 2 ≤ n) :
    1 / Real.sqrt (8 * (n : ℝ) * (1 / (n : ℝ)) * (1 - 1 / (n : ℝ))) ≤
      (n.choose 1 : ℝ) * (1 / (n : ℝ)) ^ 1 * (1 - 1 / (n : ℝ)) ^ (n - 1) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ n from by exact_mod_cast hn]
  have h1mn : 1 - 1 / (n : ℝ) = ((n : ℝ) - 1) / n := by field_simp [hn_pos.ne']
  have hexp : ((n : ℝ) / ((n : ℝ) - 1)) ^ (2 * n - 1) ≤ 8 := by
    rw [← show Real.exp ((2 * (n : ℝ) - 1) * Real.log ((n : ℝ) / ((n : ℝ) - 1))) =
        ((n : ℝ) / ((n : ℝ) - 1)) ^ (2 * n - 1) by
      rw [← show ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 by
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; ring,
        Real.exp_nat_mul, Real.exp_log (div_pos hn_pos hn1_pos)]]
    exact (Real.exp_le_exp.mpr (two_mul_sub_one_mul_log_ratio_le (by exact_mod_cast hn))).trans_eq
      (Real.exp_log (by norm_num))
  have hsq_le : 1 / (8 * (n : ℝ) * (1 / (n : ℝ)) * (1 - 1 / (n : ℝ))) ≤
      (((n.choose 1 : ℝ) * (1 / (n : ℝ)) ^ 1 * (1 - 1 / (n : ℝ)) ^ (n - 1))) ^ 2 := by
    rw [Nat.choose_one_right, pow_one, h1mn,
      show 1 / (8 * (n : ℝ) * (1 / (n : ℝ)) * (((n : ℝ) - 1) / n)) = (n : ℝ) / (8 * ((n : ℝ) - 1))
        by field_simp [hn_pos.ne', hn1_pos.ne'],
      show ((n : ℝ) * (1 / (n : ℝ)) * (((n : ℝ) - 1) / n) ^ (n - 1)) ^ 2 =
        (((n : ℝ) - 1) / n) ^ (2 * (n - 1)) by
        rw [show (n : ℝ) * (1 / (n : ℝ)) = 1 by field_simp [hn_pos.ne'], one_mul, ← pow_mul,
          mul_comm (n - 1) 2],
      show (((n : ℝ) - 1) / n) ^ (2 * (n - 1)) = 1 / ((n : ℝ) / ((n : ℝ) - 1)) ^ (2 * (n - 1))
        by rw [one_div, ← inv_pow, inv_div], le_div_iff₀ (by positivity)]
    linarith [hexp, show (n : ℝ) / (8 * ((n : ℝ) - 1)) * ((n : ℝ) / ((n : ℝ) - 1)) ^ (2 * (n - 1)) =
        ((n : ℝ) / ((n : ℝ) - 1)) ^ (2 * n - 1) / 8 by
      rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega, pow_add, pow_one,
        show (n : ℝ) / (8 * ((n : ℝ) - 1)) = ((n : ℝ) / ((n : ℝ) - 1)) / 8 by
          rw [div_div, mul_comm]]
      ring]
  have hsqrt_le := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by rw [h1mn]; positivity)]
    at hsqrt_le

private lemma two_pi_exp_one_sixth_lt_eight : 2 * Real.pi * Real.exp (1 / 6) < 8 := by
  have hexp : Real.exp (1 / 6) < 1.2 := by
    have hpow : Real.exp (1 / 6) ^ 6 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    exact lt_of_pow_lt_pow_left₀ 6 (by norm_num) (hpow ▸ Real.exp_one_lt_d9.trans (by norm_num))
  nlinarith [Real.exp_pos (1 / 6 : ℝ), Real.pi_pos, Real.pi_lt_d2]

private lemma choose_mul_freq_pow_ge {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    1 / Real.sqrt (8 * (n : ℝ) * ((k : ℝ) / (n : ℝ)) * (1 - (k : ℝ) / (n : ℝ))) ≤
      (n.choose k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ k * (1 - (k : ℝ) / (n : ℝ)) ^ (n - k) := by
  have hn2 : 2 ≤ n := by omega
  rcases eq_or_ne k 1 with rfl | hk1
  · simpa using boundary_choose_one_bound hn2
  rcases eq_or_ne k (n - 1) with rfl | hkn1
  · have hn_pos : (0 : ℝ) < n := by positivity
    rw [Nat.choose_symm (by omega : 1 ≤ n),
      show ((n - 1 : ℕ) : ℝ) / (n : ℝ) = 1 - 1 / (n : ℝ) by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; field_simp [hn_pos.ne'],
      show 1 - (1 - 1 / (n : ℝ)) = 1 / (n : ℝ) by ring, show n - (n - 1) = 1 by omega,
      show 8 * (n : ℝ) * (1 - 1 / (n : ℝ)) * (1 / (n : ℝ)) =
        8 * (n : ℝ) * (1 / (n : ℝ)) * (1 - 1 / (n : ℝ)) by ring,
      show (n.choose 1 : ℝ) * (1 - 1 / (n : ℝ)) ^ (n - 1) * (1 / (n : ℝ)) ^ 1 =
        (n.choose 1 : ℝ) * (1 / (n : ℝ)) ^ 1 * (1 - 1 / (n : ℝ)) ^ (n - 1) by ring]
    exact boundary_choose_one_bound hn2
  let m : ℕ := n - k
  have hk2 : 2 ≤ k := by omega
  have hm2 : 2 ≤ m := by omega
  have hkm : k + m = n := Nat.add_sub_cancel' hkn.le
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_st : Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n < (n.factorial : ℝ) :=
    (lt_mul_of_one_lt_right (by positivity)
      (Real.one_lt_exp_iff.mpr (by positivity : (0 : ℝ) < 1 / (12 * (n : ℝ) + 1)))).trans
      (Real.stirling_robbins_lt_factorial (by omega : 1 ≤ n))
  have hfac_eq : (n.factorial : ℝ) = (n.choose k : ℝ) * ((k.factorial : ℝ) * (m.factorial : ℝ)) :=
    by exact_mod_cast (by linarith [Nat.choose_mul_factorial_mul_factorial hkn.le] :
      n.factorial = n.choose k * (k.factorial * m.factorial))
  have h12 : 1 / (12 * (k : ℝ)) + 1 / (12 * (m : ℝ)) ≤ 1 / 12 := by
    have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    linarith [div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith : (24 : ℝ) ≤ 12 * k),
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith : (24 : ℝ) ≤ 12 * m)]
  have hfac_prod : (k.factorial : ℝ) * (m.factorial : ℝ) <
      (Real.sqrt (2 * Real.pi * k) * Real.sqrt (2 * Real.pi * m) * Real.exp (1 / 12)) *
        ((k : ℝ) ^ k * (m : ℝ) ^ m / Real.exp 1 ^ n) := by
    calc (k.factorial : ℝ) * (m.factorial : ℝ)
        < (Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k *
            Real.exp (1 / (12 * (k : ℝ)))) * (Real.sqrt (2 * Real.pi * m) *
            ((m : ℝ) / Real.exp 1) ^ m * Real.exp (1 / (12 * (m : ℝ)))) :=
          mul_lt_mul' (Real.factorial_lt_stirling_robbins (by omega : 1 ≤ k)).le
            (Real.factorial_lt_stirling_robbins (by omega : 1 ≤ m)) (by positivity) (by positivity)
      _ = (Real.sqrt (2 * Real.pi * k) * Real.sqrt (2 * Real.pi * m) *
            (Real.exp (1 / (12 * (k : ℝ))) * Real.exp (1 / (12 * (m : ℝ))))) *
              (((k : ℝ) / Real.exp 1) ^ k * ((m : ℝ) / Real.exp 1) ^ m) := by ring
      _ ≤ _ := by
        rw [show ((k : ℝ) / Real.exp 1) ^ k * ((m : ℝ) / Real.exp 1) ^ m =
          (k : ℝ) ^ k * (m : ℝ) ^ m / Real.exp 1 ^ n by rw [div_pow, div_pow, ← hkm, pow_add]; ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr h12) (by positivity)) (by positivity)
  have hsqrt_le : Real.sqrt (2 * Real.pi * k) * Real.sqrt (2 * Real.pi * m) * Real.exp (1 / 12) <
      Real.sqrt (8 * (k : ℝ) * (m : ℝ) / n) * Real.sqrt (2 * Real.pi * n) := by
    have hsq_lt : (Real.sqrt (2 * Real.pi * k) * Real.sqrt (2 * Real.pi * m) *
        Real.exp (1 / 12)) ^ 2 <
        (Real.sqrt (8 * (k : ℝ) * (m : ℝ) / n) * Real.sqrt (2 * Real.pi * n)) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← Real.exp_nat_mul,
        show (2 : ℕ) * (1 / 12 : ℝ) = 1 / 6 by norm_num]
      calc 2 * Real.pi * (k : ℝ) * (2 * Real.pi * (m : ℝ)) * Real.exp (1 / 6)
          = (2 * Real.pi * Real.exp (1 / 6)) * (2 * Real.pi * (k : ℝ) * (m : ℝ)) := by ring
        _ < 8 * (2 * Real.pi * (k : ℝ) * (m : ℝ)) :=
          mul_lt_mul_of_pos_right two_pi_exp_one_sixth_lt_eight (by positivity)
        _ = 8 * (k : ℝ) * (m : ℝ) / n * (2 * Real.pi * n) := by field_simp [hn_pos.ne']
    exact (Real.sqrt_sq (by positivity)).symm.trans_lt
      ((Real.sqrt_lt_sqrt (by positivity) hsq_lt).trans_eq (Real.sqrt_sq (by positivity)))
  have hmain : (n : ℝ) ^ n <
      Real.sqrt (8 * (k : ℝ) * (m : ℝ) / n) * (n.choose k : ℝ) * (k : ℝ) ^ k * (m : ℝ) ^ m := by
    refine lt_of_mul_lt_mul_left ?_ (by positivity :
      0 ≤ Real.sqrt (2 * Real.pi * n) / Real.exp 1 ^ n)
    calc (Real.sqrt (2 * Real.pi * n) / Real.exp 1 ^ n) * (n : ℝ) ^ n
        = Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n := by rw [div_pow]; ring
      _ < (n.choose k : ℝ) * ((k.factorial : ℝ) * (m.factorial : ℝ)) := hfac_eq ▸ hn_st
      _ < (n.choose k : ℝ) *
            ((Real.sqrt (8 * (k : ℝ) * (m : ℝ) / n) * Real.sqrt (2 * Real.pi * n)) *
              ((k : ℝ) ^ k * (m : ℝ) ^ m / Real.exp 1 ^ n)) :=
          mul_lt_mul_of_pos_left
            (hfac_prod.trans (mul_lt_mul_of_pos_right hsqrt_le (by positivity)))
            (by exact_mod_cast Nat.choose_pos hkn.le)
      _ = _ := by ring
  have h1ma_eq : 1 - (k : ℝ) / (n : ℝ) = (m : ℝ) / (n : ℝ) := by
    dsimp only [m]; rw [Nat.cast_sub hkn.le]; field_simp [hn_pos.ne']
  rw [show 8 * (n : ℝ) * ((k : ℝ) / (n : ℝ)) * (1 - (k : ℝ) / (n : ℝ)) =
      8 * (k : ℝ) * (m : ℝ) / n by rw [h1ma_eq]; field_simp [hn_pos.ne'],
    show n - k = m from rfl,
    show (n.choose k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ k * (1 - (k : ℝ) / (n : ℝ)) ^ m =
      (n.choose k : ℝ) * (k : ℝ) ^ k * (m : ℝ) ^ m / (n : ℝ) ^ n by
      rw [h1ma_eq, div_pow, div_pow, ← hkm, pow_add]; ring,
    div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (pow_pos hn_pos n)]
  linarith [hmain]

/-- **Ash's binomial upper-tail lower bound (`content/lower_bound.tex:95`)**:
for `0 < k < n` and `0 < p < 1`, letting `a = k / n`,
`(1 / √(8 * n * a * (1 - a))) * exp (-n * binaryKLDiv a p) ≤ Bin(n, p).real (Set.Ici k)`. -/
theorem binomial_ge_ash_lower_bound {n k : ℕ} {p : ℝ}
    (hk0 : 0 < k) (hkn : k < n) (hp0 : 0 < p) (hp1 : p < 1) :
    (1 / Real.sqrt (8 * (n : ℝ) * ((k : ℝ) / (n : ℝ)) * (1 - (k : ℝ) / (n : ℝ)))) *
        Real.exp (-(n : ℝ) * InformationTheory.binaryKLDiv ((k : ℝ) / (n : ℝ)) p) ≤
      (ProbabilityTheory.binomial n ⟨p, hp0.le, hp1.le⟩).real (Set.Ici k) := by
  let q : Set.Icc (0 : ℝ) 1 := ⟨p, hp0.le, hp1.le⟩
  let a : ℝ := (k : ℝ) / (n : ℝ)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast lt_trans hk0 hkn
  have ha_pos : 0 < a := div_pos (by exact_mod_cast hk0) hn_pos
  have ha1 : a < 1 := by dsimp only [a]; rw [div_lt_one hn_pos]; exact_mod_cast hkn
  have h1ma_eq : 1 - a = ((n - k : ℕ) : ℝ) / (n : ℝ) := by
    dsimp only [a]; rw [Nat.cast_sub hkn.le]; field_simp [hn_pos.ne']
  have hkl_eq : -(n : ℝ) * InformationTheory.binaryKLDiv a p =
      (k : ℝ) * Real.log (p / a) + ((n - k : ℕ) : ℝ) * Real.log ((1 - p) / (1 - a)) := by
    rw [InformationTheory.binaryKLDiv_def,
      show Real.log (a / p) = -Real.log (p / a) by rw [← Real.log_inv, inv_div],
      show Real.log ((1 - a) / (1 - p)) = -Real.log ((1 - p) / (1 - a)) by
        rw [← Real.log_inv, inv_div]]
    calc -(n : ℝ) * (a * (-Real.log (p / a)) + (1 - a) * (-Real.log ((1 - p) / (1 - a))))
        = ((n : ℝ) * a) * Real.log (p / a) + ((n : ℝ) * (1 - a)) * Real.log ((1 - p) / (1 - a)) :=
          by ring
      _ = _ := by
        rw [show (n : ℝ) * a = k by dsimp only [a]; field_simp [hn_pos.ne'],
          show (n : ℝ) * (1 - a) = ((n - k : ℕ) : ℝ) by rw [h1ma_eq]; field_simp [hn_pos.ne']]
  have hexp_eq : Real.exp (-(n : ℝ) * InformationTheory.binaryKLDiv a p) =
      (p / a) ^ k * ((1 - p) / (1 - a)) ^ (n - k) := by
    rw [hkl_eq, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (div_pos hp0 ha_pos), Real.exp_log (div_pos (sub_pos.mpr hp1) (sub_pos.mpr ha1))]
  have hsingle : (ProbabilityTheory.binomial n q).real {k} =
      (n.choose k : ℝ) * a ^ k * (1 - a) ^ (n - k) *
        Real.exp (-(n : ℝ) * InformationTheory.binaryKLDiv a p) := by
    rw [ProbabilityTheory.binomial_real_singleton, hexp_eq, show (q : ℝ) = p from rfl,
      ← show a ^ k * (p / a) ^ k = p ^ k by rw [← mul_pow, mul_div_cancel₀ _ ha_pos.ne'],
      ← show (1 - a) ^ (n - k) * ((1 - p) / (1 - a)) ^ (n - k) = (1 - p) ^ (n - k) by
        rw [← mul_pow, mul_div_cancel₀ _ (sub_pos.mpr ha1).ne']]
    ring
  refine le_trans ?_ (measureReal_mono (Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr le_rfl)))
  rw [hsingle]
  exact mul_le_mul_of_nonneg_right (choose_mul_freq_pow_ge hk0 hkn) (Real.exp_pos _).le

end AshBinomialTail

end Papers.arxiv_2310_10758
