module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Levine, Donald Richards, Jianxi Su,
   "Non-Steepness and Maximum Likelihood Estimation Properties of the Truncated Multivariate
   Normal Distributions", arXiv:2303.10287 (v3), https://arxiv.org/abs/2303.10287. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10287.NonRegularity
public import PaperLib.Statistics.ExponentialFamily.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Matrix.PosDef

/-!
# Truncated Multivariate Normal Exponential Family: Parameter Space Geometry

Canonical exponential-family bridge to `PaperLib.Statistics.ExponentialFamily.Basic`,
fullness, minimality, convexity of $\mathcal{D}$, strict convexity of $K_T$, and exact positive
semidefinite stratification
$\mathcal{D} \cap \{\boldsymbol{\Theta} \succeq 0\} = \bigcup_{r=0}^d \mathcal{D}_r$
(where the strata $\mathcal{D}_r$ are denoted $\Omega_r$ in earlier versions) under standard Lean
axioms (`arXiv:2303.10287v3`, Section 2 and Section 7.1).

## Main declarations

- Dimension, fullness & canonical bridge: `card_upperTriIdx`, `card_sufficientStat_idx`,
  `sufficientStatIdxEquiv`, `truncNormStat`, `dualParamOfNat`, `laplaceTransform_eq_partitionFn`,
  `cgf_eq_logPartition`, `mem_naturalParamSpace_iff_mem_naturalParamDomain`,
  `dualParamOfNat_image_naturalParamSpace`, `nefMeasure_eq_expFamilyMeasure`,
  `natLinearForm_ae_const_iff`, `isMinimalExpFamily_truncNorm`,
  `affineSpan_naturalParamSpace_eq_top`.
- Convexity: `convex_naturalParamSpace`, `convexOn_cgf`, `strictConvexOn_cgf`.
- Positive semidefinite stratification:
  `mem_naturalParamSpace_iff_mem_omegaRank_of_mem_symPosSemidefRank`,
  `naturalParamSpace_inter_posSemidef_eq`.

## Source correspondence

- `truncated_multivariate_normal_TEST_v6.tex` (`arXiv:2303.10287v3`,
  Section 2 and Section 7.1):
  - `\label{eq_LT_omega}`, lines 335–366: sufficient-statistic dimension, canonical
    exponential-family bridge, convexity of $\mathcal{D}$, strict convexity of $K_T$.
  - `\label{thm_parameter_space}`, lines 387–395 and 765–825: fullness, minimality, exact rank-$r$
    iff, and sharp PSD-cone stratification
    $\mathcal{D} \cap \{\boldsymbol{\Theta} \succeq 0\} = \bigcup_{r=0}^d \mathcal{D}_r$
    (with $\mathcal{D}_r$ corresponding to $\Omega_r$ in `omegaZero`, `omegaRank`, `omegaFull`).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2303_10287

/-! ### Sufficient-Statistic Dimension and Canonical Exponential-Family Bridge -/

/-- There are $\frac{1}{2} d(d+1)$ upper-triangular index pairs $(i, j)$ with $i \le j$. -/
theorem card_upperTriIdx (d : ℕ) : Fintype.card (UpperTriIdx d) = d * (d + 1) / 2 := by
  let sLe : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  let sGe : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.2 ≤ p.1
  have hunion : sLe ∪ sGe = Finset.univ := by
    ext p; simp only [sLe, sGe, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]; exact le_total p.1 p.2
  have hinter : sLe ∩ sGe = Finset.univ.image (fun i : Fin d ↦ (i, i)) := by
    ext ⟨i, j⟩
    simp only [sLe, sGe, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨i, rfl, le_antisymm h1 h2⟩, fun ⟨_, h1, h2⟩ ↦ by subst h1 h2; simp⟩
  have hswap : sGe.card = sLe.card :=
    Finset.card_bij (fun p _ ↦ p.swap) (fun p hp ↦ by simpa [sLe, sGe] using hp)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ⟨p.swap, by simpa [sLe, sGe] using hp, Prod.swap_swap p⟩)
  have hdiag : (sLe ∩ sGe).card = d := by
    rw [hinter, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fin]
  have hsum := Finset.card_union_add_card_inter sLe sGe
  rw [hunion, hswap, hdiag, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hsum
  have h2 : 2 * sLe.card = d * (d + 1) := by
    have : d * d + d = d * (d + 1) := by ring
    linarith
  have hcard : Fintype.card (UpperTriIdx d) = sLe.card := Fintype.card_subtype _
  rw [hcard]; omega

/-- The sufficient-statistic index type has cardinality $d + \frac{1}{2} d(d+1)$. -/
theorem card_sufficientStat_idx (d : ℕ) :
    Fintype.card (Fin d ⊕ UpperTriIdx d) = d + d * (d + 1) / 2 := by
  rw [Fintype.card_sum, Fintype.card_fin, card_upperTriIdx]

/-- Canonical equivalence indexing the sufficient statistics by `Fin (d + d * (d + 1) / 2)`. -/
noncomputable def sufficientStatIdxEquiv (d : ℕ) :
    (Fin d ⊕ UpperTriIdx d) ≃ Fin (d + d * (d + 1) / 2) :=
  Fintype.equivFinOfCardEq (card_sufficientStat_idx d)

theorem sufficientStatIdxEquiv_def (d : ℕ) :
    sufficientStatIdxEquiv d = Fintype.equivFinOfCardEq (card_sufficientStat_idx d) := by
  rw [sufficientStatIdxEquiv]

/-- Sufficient-statistic vector $T : \mathbb{R}^d \to \mathbb{R}^{d + d(d+1)/2}$. -/
noncomputable def truncNormStat (d : ℕ) (t : EuclideanSpace ℝ (Fin d))
    (k : Fin (d + d * (d + 1) / 2)) : ℝ :=
  sufficientStat d t ((sufficientStatIdxEquiv d).symm k)

theorem truncNormStat_def (d : ℕ) (t : EuclideanSpace ℝ (Fin d)) :
    truncNormStat d t = fun k ↦ sufficientStat d t ((sufficientStatIdxEquiv d).symm k) := by
  funext k; rw [truncNormStat]

@[simp]
theorem truncNormStat_apply (d : ℕ) (t : EuclideanSpace ℝ (Fin d))
    (k : Fin (d + d * (d + 1) / 2)) :
    truncNormStat d t k = sufficientStat d t ((sufficientStatIdxEquiv d).symm k) := by
  rw [truncNormStat]

/-- Measurability of `truncNormStat d`. -/
theorem measurable_truncNormStat (d : ℕ) : Measurable (truncNormStat d) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  have hfun : (fun t : EuclideanSpace ℝ (Fin d) ↦ truncNormStat d t k) =
      fun t ↦ sufficientStat d t ((sufficientStatIdxEquiv d).symm k) := by
    funext t; exact truncNormStat_apply d t k
  rw [hfun]
  cases h : (sufficientStatIdxEquiv d).symm k with
  | inl i => simp only [sufficientStat_inl]; exact (PiLp.continuous_apply 2 _ i).measurable
  | inr q =>
    simp only [sufficientStat_inr]
    exact ((PiLp.continuous_apply 2 _ q.1.1).mul (PiLp.continuous_apply 2 _ q.1.2)).measurable

/-- Linear map sending $(\boldsymbol{\theta}, \boldsymbol{\Theta}) \in \mathbb{R}^d \times
\mathcal{S}^{d \times d}$ to the canonical dual parameter $\boldsymbol{\eta} \in \mathbb{R}^k$. -/
noncomputable def dualParamOfNat (d : ℕ) (p : EuclideanSpace ℝ (Fin d) × SymMat d)
    (k : Fin (d + d * (d + 1) / 2)) : ℝ :=
  match (sufficientStatIdxEquiv d).symm k with
  | Sum.inl i => p.1 i
  | Sum.inr q =>
    if q.1.1 = q.1.2 then -((p.2 : Matrix (Fin d) (Fin d) ℝ) q.1.1 q.1.2)
    else -(2 * ((p.2 : Matrix (Fin d) (Fin d) ℝ) q.1.1 q.1.2))

theorem dualParamOfNat_def (d : ℕ) (p : EuclideanSpace ℝ (Fin d) × SymMat d) :
    dualParamOfNat d p = fun k ↦
      match (sufficientStatIdxEquiv d).symm k with
      | Sum.inl i => p.1 i
      | Sum.inr q =>
        if q.1.1 = q.1.2 then -((p.2 : Matrix (Fin d) (Fin d) ℝ) q.1.1 q.1.2)
        else -(2 * ((p.2 : Matrix (Fin d) (Fin d) ℝ) q.1.1 q.1.2)) := by
  funext k; unfold dualParamOfNat; rfl

@[simp]
theorem dualParamOfNat_apply (d : ℕ) (p : EuclideanSpace ℝ (Fin d) × SymMat d)
    (k : Fin (d + d * (d + 1) / 2)) :
    dualParamOfNat d p k =
      match (sufficientStatIdxEquiv d).symm k with
      | Sum.inl i => p.1 i
      | Sum.inr q =>
        if q.1.1 = q.1.2 then -((p.2 : Matrix (Fin d) (Fin d) ℝ) q.1.1 q.1.2)
        else -(2 * ((p.2 : Matrix (Fin d) (Fin d) ℝ) q.1.1 q.1.2)) := by
  unfold dualParamOfNat; rfl

/-- Additivity of `dualParamOfNat d`. -/
theorem dualParamOfNat_add (d : ℕ) (p q : EuclideanSpace ℝ (Fin d) × SymMat d) :
    dualParamOfNat d (p + q) = dualParamOfNat d p + dualParamOfNat d q := by
  funext k; simp only [dualParamOfNat_apply, Pi.add_apply, Prod.fst_add, Prod.snd_add,
    AddSubgroup.coe_add, Matrix.add_apply]
  cases (sufficientStatIdxEquiv d).symm k with
  | inl i => rfl
  | inr u => dsimp only; split_ifs <;> ring

/-- Scalar homogeneity of `dualParamOfNat d`. -/
theorem dualParamOfNat_smul (d : ℕ) (a : ℝ) (p : EuclideanSpace ℝ (Fin d) × SymMat d) :
    dualParamOfNat d (a • p) = a • dualParamOfNat d p := by
  funext k
  simp only [dualParamOfNat_apply, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  cases (sufficientStatIdxEquiv d).symm k with
  | inl i => rfl
  | inr u =>
    dsimp only; simp only [selfAdjoint.val_smul, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> ring

/-- Linearity of `dualParamOfNat d` on linear combinations. -/
theorem dualParamOfNat_smul_add (d : ℕ) (a b : ℝ)
    (p q : EuclideanSpace ℝ (Fin d) × SymMat d) :
    dualParamOfNat d (a • p + b • q) = a • dualParamOfNat d p + b • dualParamOfNat d q := by
  rw [dualParamOfNat_add, dualParamOfNat_smul, dualParamOfNat_smul]

/-- The linear pairing $\sum_k \eta_k T_k(\mathbf{t})$ equals `natLinearForm d θ M t`. -/
theorem dualParamOfNat_inner_eq_natLinearForm {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d)
    (t : EuclideanSpace ℝ (Fin d)) :
    ∑ k, dualParamOfNat d (θ, M) k * truncNormStat d t k = natLinearForm d θ M t := by
  rw [natLinearForm_eq_sum, ← (sufficientStatIdxEquiv d).sum_comp, Fintype.sum_sum_type]
  simp only [dualParamOfNat_apply, truncNormStat_apply, Equiv.symm_apply_apply,
    sufficientStat_inl, sufficientStat_inr]
  rw [sub_eq_add_neg]; congr 1
  rw [← Fintype.sum_prod_type', ← Finset.sum_neg_distrib]
  let f : Fin d × Fin d → UpperTriIdx d := fun q ↦
    if h : q.1 ≤ q.2 then ⟨(q.1, q.2), h⟩ else ⟨(q.2, q.1), le_of_not_ge h⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun ⟨⟨a, b⟩, hab⟩ _ ↦ ?_
  by_cases heq : a = b
  · subst heq
    have hfib : (Finset.univ.filter fun q : Fin d × Fin d ↦ f q = ⟨(a, a), le_rfl⟩) = {(a, a)} := by
      ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Prod.mk.injEq, f]; split_ifs <;> simp [and_comm]
    rw [hfib, Finset.sum_singleton]; simp; ring
  · have hfib : (Finset.univ.filter fun q : Fin d × Fin d ↦ f q = ⟨(a, b), hab⟩) =
        {(a, b), (b, a)} := by
      ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, f]
      split_ifs with huv <;> simp only [Subtype.mk.injEq, Prod.mk.injEq]
      · exact ⟨Or.inl, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); · exact ⟨rfl, rfl⟩
                          · exact absurd (le_antisymm hab huv) heq⟩
      · exact ⟨fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩, by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact absurd hab huv
          · exact ⟨rfl, rfl⟩⟩
    rw [hfib, Finset.sum_pair (fun h ↦ heq (Prod.mk.inj h).1)]
    simp only [heq, ↓reduceIte, (symMat_isSymm M).apply a b]; ring

/-- `dualParamOfNat d` is injective. -/
theorem dualParamOfNat_injective (d : ℕ) : Function.Injective (dualParamOfNat d) := by
  rintro ⟨θ₁, M₁⟩ ⟨θ₂, M₂⟩ h
  refine Prod.ext (by ext i; simpa using congrFun h (sufficientStatIdxEquiv d (Sum.inl i))) ?_
  apply Subtype.ext; ext i j
  by_cases hij : i ≤ j
  · have hq := congrFun h (sufficientStatIdxEquiv d (Sum.inr ⟨(i, j), hij⟩))
    simp only [dualParamOfNat_apply, Equiv.symm_apply_apply] at hq; split_ifs at hq <;> linarith
  · have hq := congrFun h (sufficientStatIdxEquiv d (Sum.inr ⟨(j, i), le_of_not_ge hij⟩))
    simp only [dualParamOfNat_apply, Equiv.symm_apply_apply] at hq
    rw [← (symMat_isSymm M₁).apply j i, ← (symMat_isSymm M₂).apply j i] at hq
    split_ifs at hq <;> linarith

/-- `dualParamOfNat d` is surjective onto `Fin (d + d * (d + 1) / 2) → ℝ`. -/
theorem dualParamOfNat_surjective (d : ℕ) : Function.Surjective (dualParamOfNat d) := by
  intro η
  let A : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦
    if h : i = j then -η (sufficientStatIdxEquiv d (Sum.inr ⟨(i, j), le_of_eq h⟩))
    else if hij : i ≤ j then -(η (sufficientStatIdxEquiv d (Sum.inr ⟨(i, j), hij⟩)) / 2)
    else -(η (sufficientStatIdxEquiv d (Sum.inr ⟨(j, i), le_of_not_ge hij⟩)) / 2)
  have hA : A.IsSymm := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply, A]
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hle : i ≤ j
      · simp [hij, Ne.symm hij, hle, not_le.mpr (lt_of_le_of_ne hle hij)]
      · simp [hij, Ne.symm hij, hle, le_of_not_ge hle]
  let M : SymMat d := mkSymMat A hA
  have hM_coe : (M : Matrix (Fin d) (Fin d) ℝ) = A := coe_mkSymMat A hA
  refine ⟨(WithLp.toLp 2 (fun i ↦ η (sufficientStatIdxEquiv d (Sum.inl i))), M), ?_⟩
  funext k; obtain ⟨idx, rfl⟩ := (sufficientStatIdxEquiv d).surjective k
  simp only [dualParamOfNat_apply, Equiv.symm_apply_apply]
  cases idx with
  | inl i => rfl
  | inr q =>
    obtain ⟨⟨i, j⟩, hij⟩ := q; dsimp only; rw [hM_coe]; simp only [A, Matrix.of_apply]
    split_ifs with heq
    · subst heq; simp
    · ring

/-- The Laplace transform equals `ProbabilityTheory.partitionFn` under `dualParamOfNat`. -/
theorem laplaceTransform_eq_partitionFn {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) :
    laplaceTransform d θ M = ProbabilityTheory.partitionFn (orthantLebesgue d) (fun _ ↦ 1)
      (truncNormStat d) (dualParamOfNat d (θ, M)) := by
  rw [laplaceTransform_def, ProbabilityTheory.partitionFn_def]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  rw [ProbabilityTheory.expFamilyIntegrand_apply, one_mul, dualParamOfNat_inner_eq_natLinearForm]

/-- The cumulant-generating function equals `ProbabilityTheory.logPartition`. -/
theorem cgf_eq_logPartition {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) :
    cgf d θ M = ProbabilityTheory.logPartition (orthantLebesgue d) (fun _ ↦ 1)
      (truncNormStat d) (dualParamOfNat d (θ, M)) := by
  rw [cgf_def, ProbabilityTheory.logPartition_def, laplaceTransform_eq_partitionFn]

/-- Membership in `naturalParamSpace d` matches `ProbabilityTheory.naturalParamDomain`. -/
theorem mem_naturalParamSpace_iff_mem_naturalParamDomain {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d) × SymMat d} :
    p ∈ naturalParamSpace d ↔ dualParamOfNat d p ∈
      ProbabilityTheory.naturalParamDomain (orthantLebesgue d) (fun _ ↦ 1) (truncNormStat d) := by
  have hint_eq :
      ProbabilityTheory.expFamilyIntegrand (fun _ ↦ 1) (truncNormStat d) (dualParamOfNat d p) =
      fun w ↦ Real.exp (natLinearForm d p.1 p.2 w) := by
    funext w
    rw [ProbabilityTheory.expFamilyIntegrand_apply, one_mul, dualParamOfNat_inner_eq_natLinearForm]
  rw [mem_naturalParamSpace_iff, ProbabilityTheory.mem_naturalParamDomain_iff, hint_eq,
    ← laplaceTransform_eq_partitionFn]
  exact ⟨fun hp ↦ ⟨hp, laplaceTransform_pos_of_mem (mem_naturalParamSpace_iff.mpr hp)⟩, And.left⟩

/-- `nefMeasure d p.1 p.2` equals `ProbabilityTheory.expFamilyMeasure`. -/
theorem nefMeasure_eq_expFamilyMeasure {d : ℕ} (p : EuclideanSpace ℝ (Fin d) × SymMat d) :
    nefMeasure d p.1 p.2 = ProbabilityTheory.expFamilyMeasure (orthantLebesgue d) (fun _ ↦ 1)
      (truncNormStat d) (dualParamOfNat d p) := by
  rw [nefMeasure_def, ProbabilityTheory.expFamilyMeasure_def]
  refine withDensity_congr_ae ?_
  rw [orthantLebesgue_def]
  refine ae_restrict_of_forall_mem (measurableSet_posOrthant d) fun t ht ↦ ?_
  dsimp only; congr 1
  rw [nefDensity_of_mem p.1 p.2 ht, ProbabilityTheory.expFamilyPDFReal_apply, one_mul,
    dualParamOfNat_inner_eq_natLinearForm, cgf_eq_logPartition, orthantLebesgue_def]

/-- Affine non-degeneracy: `natLinearForm d θ M` is a.e. constant on $\mathbb{R}_+^d$ if and only
if $\boldsymbol{\theta} = \mathbf{0}$ and $\boldsymbol{\Theta} = \mathbf{0}$. -/
theorem natLinearForm_ae_const_iff {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)} {M : SymMat d} :
    (∃ c : ℝ, ∀ᵐ w ∂(orthantLebesgue d), natLinearForm d θ M w = c) ↔ θ = 0 ∧ M = 0 := by
  constructor
  · rintro ⟨c, hae⟩
    have hpos : ∀ w ∈ posOrthant d, natLinearForm d θ M w = c := fun w hw ↦ by
      by_contra hne
      have hopen : IsOpen (posOrthant d ∩ {x | natLinearForm d θ M x ≠ c}) :=
        (isOpen_posOrthant d).inter
          (isClosed_singleton.isOpen_compl.preimage (continuous_natLinearForm θ M))
      rw [orthantLebesgue_def, ae_iff, Measure.restrict_apply' (measurableSet_posOrthant d)] at hae
      exact hopen.measure_ne_zero volume ⟨w, hw, hne⟩ (by simpa [inter_comm] using hae)
    have hnonneg : ∀ w ∈ nonnegOrthant d, natLinearForm d θ M w = c := fun w hw ↦ by
      let oneVec : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
      have hcont : Continuous (fun t : ℝ ↦ natLinearForm d θ M (w + t • oneVec)) :=
        (continuous_natLinearForm θ M).comp
          (continuous_const.add (continuous_id.smul continuous_const))
      have ht1 : Tendsto (fun t : ℝ ↦ natLinearForm d θ M (w + t • oneVec)) (𝓝[>] (0 : ℝ))
          (𝓝 (natLinearForm d θ M w)) := by
        have h0 : Tendsto (fun t : ℝ ↦ natLinearForm d θ M (w + t • oneVec)) (𝓝[>] (0 : ℝ))
            (𝓝 (natLinearForm d θ M (w + (0 : ℝ) • oneVec))) :=
          (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        simpa using h0
      have ht2 : Tendsto (fun t : ℝ ↦ natLinearForm d θ M (w + t • oneVec)) (𝓝[>] (0 : ℝ))
          (𝓝 c) := tendsto_const_nhds.congr' <| by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        exact (hpos _ (mem_posOrthant_iff.mpr fun i ↦ by
          change 0 < w i + t * 1; linarith [mem_nonnegOrthant_iff.mp hw i])).symm
      exact tendsto_nhds_unique ht1 ht2
    have hc0 : c = 0 := by
      have h0 := hnonneg 0 (mem_nonnegOrthant_iff.mpr fun _ ↦ le_rfl)
      rw [natLinearForm_def] at h0; simpa using h0.symm
    subst hc0
    let e : Fin d → EuclideanSpace ℝ (Fin d) :=
      fun i ↦ WithLp.toLp 2 (fun k ↦ if k = i then (1 : ℝ) else 0)
    have he_nn : ∀ i, e i ∈ nonnegOrthant d := fun i ↦ mem_nonnegOrthant_iff.mpr fun k ↦ by
      change 0 ≤ (if k = i then (1 : ℝ) else 0); split_ifs <;> norm_num
    have hlin_e : ∀ i, ⟪θ, e i⟫ = θ i := fun i ↦ by
      rw [PiLp.inner_apply]; simp [e, Finset.sum_ite_eq']
    have hquad_e : ∀ i j, ⟪e i, (M : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (e j)⟫ =
        (M : Matrix (Fin d) (Fin d) ℝ) i j := fun i j ↦ by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, e]
      rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    have heval : ∀ (i : Fin d) (t : ℝ), 0 ≤ t →
        t * θ i - t * (t * (M : Matrix (Fin d) (Fin d) ℝ) i i) = 0 := fun i t ht ↦ by
      have hv := hnonneg (t • e i) (mem_nonnegOrthant_iff.mpr fun k ↦
        mul_nonneg ht (mem_nonnegOrthant_iff.mp (he_nn i) k))
      rw [natLinearForm_def, map_smul, inner_smul_right, inner_smul_left, inner_smul_right,
        conj_trivial, hlin_e, hquad_e] at hv; exact hv
    have hθ0 : θ = 0 := by
      ext i; change θ i = 0; linarith [heval i 1 zero_le_one, heval i 2 (by norm_num)]
    have hdiag0 : ∀ i, (M : Matrix (Fin d) (Fin d) ℝ) i i = 0 := fun i ↦ by
      linarith [heval i 1 zero_le_one, heval i 2 (by norm_num)]
    refine ⟨hθ0, ?_⟩
    subst hθ0; apply Subtype.ext; ext i j
    have hv := hnonneg (e i + e j) (mem_nonnegOrthant_iff.mpr fun k ↦
      add_nonneg (mem_nonnegOrthant_iff.mp (he_nn i) k) (mem_nonnegOrthant_iff.mp (he_nn j) k))
    rw [natLinearForm_def, inner_zero_left, zero_sub, map_add, inner_add_left, inner_add_right,
      inner_add_right, hquad_e, hquad_e, hquad_e, hquad_e, hdiag0 i, hdiag0 j,
      (symMat_isSymm M).apply i j] at hv
    simp only [ZeroMemClass.coe_zero, Matrix.zero_apply]; linarith
  · rintro ⟨rfl, rfl⟩
    exact ⟨0, ae_of_all _ fun w ↦ by rw [natLinearForm_eq_sum]; simp⟩

/-- Minimality of the truncated multivariate normal exponential family on its natural domain. -/
theorem isMinimalExpFamily_truncNorm (d : ℕ) :
    ProbabilityTheory.IsMinimalExpFamily (orthantLebesgue d) (fun _ ↦ 1) (truncNormStat d)
      (ProbabilityTheory.naturalParamDomain (orthantLebesgue d) (fun _ ↦ 1) (truncNormStat d)) := by
  rw [ProbabilityTheory.isMinimalExpFamily_iff]
  intro η _ y ⟨c, hae⟩
  rw [ProbabilityTheory.expFamilyMeasure_def, MeasureTheory.ae_withDensity_iff
    ((ProbabilityTheory.measurable_expFamilyPDFReal _ measurable_const
      (measurable_truncNormStat d) η).ennreal_ofReal)] at hae
  obtain ⟨⟨θ, M⟩, hθM⟩ := dualParamOfNat_surjective d y
  have hae_nat : ∀ᵐ x ∂(orthantLebesgue d), natLinearForm d θ M x = c := by
    filter_upwards [hae] with x hx
    rw [← dualParamOfNat_inner_eq_natLinearForm, hθM]
    exact hx (by
      rw [ProbabilityTheory.expFamilyPDFReal_apply, one_mul]
      exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
  obtain ⟨rfl, rfl⟩ := natLinearForm_ae_const_iff.mp ⟨c, hae_nat⟩
  rw [← hθM]; funext k; simp only [dualParamOfNat_apply, Pi.zero_apply]
  cases (sufficientStatIdxEquiv d).symm k with
  | inl i => rfl
  | inr q => dsimp only; split_ifs <;> simp

/-- Fullness of the canonical parametrization: `dualParamOfNat d` maps $\mathcal{D}$ onto the
entire canonical natural parameter domain of the exponential family. -/
theorem dualParamOfNat_image_naturalParamSpace (d : ℕ) :
    dualParamOfNat d '' naturalParamSpace d =
      ProbabilityTheory.naturalParamDomain (orthantLebesgue d) (fun _ ↦ 1) (truncNormStat d) := by
  ext η
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact mem_naturalParamSpace_iff_mem_naturalParamDomain.mp hp
  · intro hη
    obtain ⟨p, rfl⟩ := dualParamOfNat_surjective d η
    exact ⟨p, mem_naturalParamSpace_iff_mem_naturalParamDomain.mpr hη, rfl⟩

/-- Full affine dimension: the affine span of the natural parameter space $\mathcal{D}$ is the
entire ambient space $\mathbb{R}^d \times \mathcal{S}^{d \times d}$. -/
theorem affineSpan_naturalParamSpace_eq_top (d : ℕ) :
    affineSpan ℝ (naturalParamSpace d) = ⊤ := by
  let p₀ : EuclideanSpace ℝ (Fin d) × SymMat d := (0, mkSymMat 1 Matrix.isSymm_one)
  have hp₀_full : p₀ ∈ omegaFull d := by
    rw [mem_omegaFull_iff]; simpa [p₀] using Matrix.PosDef.one (n := Fin d) (R := ℝ)
  have hp₀_span : p₀ ∈ affineSpan ℝ (naturalParamSpace d) :=
    subset_affineSpan ℝ (naturalParamSpace d) (omegaFull_subset_naturalParamSpace d hp₀_full)
  refine eq_top_iff.mpr fun p _ ↦ ?_
  let v : EuclideanSpace ℝ (Fin d) × SymMat d := p - p₀
  let f : ℝ → SymMat d := fun t ↦ mkSymMat 1 Matrix.isSymm_one + t • v.2
  have hf_cont : Continuous f := by
    rw [continuous_induced_rng]
    have hval : ((↑) ∘ f : ℝ → Matrix (Fin d) (Fin d) ℝ) =
        fun t ↦ (1 : Matrix (Fin d) (Fin d) ℝ) + t • (v.2 : Matrix (Fin d) (Fin d) ℝ) := by
      funext t; simp [f]
    rw [hval]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hU_open : IsOpen (f ⁻¹' {A : SymMat d | (A : Matrix (Fin d) (Fin d) ℝ).PosDef}) :=
    (Matrix.isOpen_setOfPred_posDef_selfAdjoint (n := Fin d) (𝕜 := ℝ)).preimage hf_cont
  have h0_mem : (0 : ℝ) ∈ f ⁻¹' {A : SymMat d | (A : Matrix (Fin d) (Fin d) ℝ).PosDef} := by
    simpa [f] using Matrix.PosDef.one (n := Fin d) (R := ℝ)
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp hU_open 0 h0_mem
  let t : ℝ := ε / 2
  have ht_pos : 0 < t := half_pos hε_pos
  have ht_mem : f t ∈ {A : SymMat d | (A : Matrix (Fin d) (Fin d) ℝ).PosDef} :=
    hε_ball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact half_lt_self hε_pos)
  have hpt_full : p₀ + t • v ∈ omegaFull d := by
    rw [mem_omegaFull_iff]; exact ht_mem
  have hpt_span : p₀ + t • v ∈ affineSpan ℝ (naturalParamSpace d) :=
    subset_affineSpan ℝ (naturalParamSpace d) (omegaFull_subset_naturalParamSpace d hpt_full)
  have htv_dir : t • v ∈ (affineSpan ℝ (naturalParamSpace d)).direction := by
    have hsub := AffineSubspace.vsub_mem_direction hpt_span hp₀_span
    simpa [vsub_eq_sub] using hsub
  have hv_dir : v ∈ (affineSpan ℝ (naturalParamSpace d)).direction := by
    have hsmul := (affineSpan ℝ (naturalParamSpace d)).direction.smul_mem t⁻¹ htv_dir
    rwa [inv_smul_smul₀ ht_pos.ne'] at hsmul
  have hmem := AffineSubspace.vadd_mem_of_mem_direction hv_dir hp₀_span
  simpa [v, vadd_eq_add] using hmem

/-! ### Convexity of $\mathcal{D}$ and Strict Convexity of $K_T$ -/

/-- The natural parameter space $\mathcal{D}$ is convex. -/
theorem convex_naturalParamSpace (d : ℕ) : Convex ℝ (naturalParamSpace d) := by
  intro p hp q hq a b ha hb hab
  rw [mem_naturalParamSpace_iff_mem_naturalParamDomain] at hp hq ⊢
  rw [dualParamOfNat_smul_add]
  exact ProbabilityTheory.convex_naturalParamDomain (orthantLebesgue d) measurable_const
    (fun _ ↦ zero_le_one) (measurable_truncNormStat d) hp hq ha hb hab

private lemma natLinearForm_smul_add {d : ℕ} (a b : ℝ)
    (p q : EuclideanSpace ℝ (Fin d) × SymMat d) (w : EuclideanSpace ℝ (Fin d)) :
    natLinearForm d (a • p + b • q).1 (a • p + b • q).2 w =
      a * natLinearForm d p.1 p.2 w + b * natLinearForm d q.1 q.2 w := by
  rw [← dualParamOfNat_inner_eq_natLinearForm, ← dualParamOfNat_inner_eq_natLinearForm,
    ← dualParamOfNat_inner_eq_natLinearForm]
  have hpair : ((a • p + b • q).1, (a • p + b • q).2) = a • p + b • q := Prod.mk.eta
  rw [hpair, dualParamOfNat_smul_add]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- The cumulant-generating function $K_T$ is strictly convex on $\mathcal{D}$. -/
theorem strictConvexOn_cgf (d : ℕ) :
    StrictConvexOn ℝ (naturalParamSpace d) (fun p ↦ cgf d p.1 p.2) := by
  refine ⟨convex_naturalParamSpace d, fun p hp q hq hpq a b ha hb hab ↦ ?_⟩
  set r : EuclideanSpace ℝ (Fin d) × SymMat d := a • p + b • q
  have hr : r ∈ naturalParamSpace d := convex_naturalParamSpace d hp hq ha.le hb.le hab
  have hLr : 0 < laplaceTransform d r.1 r.2 := laplaceTransform_pos_of_mem hr
  let A : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ natLinearForm d p.1 p.2 w - cgf d p.1 p.2
  let B : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ natLinearForm d q.1 q.2 w - cgf d q.1 q.2
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦
    a * Real.exp (A w) + b * Real.exp (B w) - Real.exp (a * A w + b * B w)
  have hg_nonneg : ∀ w, 0 ≤ g w := fun w ↦ by
    have hle := convexOn_exp.2 (mem_univ (A w)) (mem_univ (B w)) ha.le hb.le hab
    simp only [smul_eq_mul] at hle; dsimp only [g]; linarith
  have hg_cont : Continuous g := by
    have hA : Continuous A := (continuous_natLinearForm p.1 p.2).sub continuous_const
    have hB : Continuous B := (continuous_natLinearForm q.1 q.2).sub continuous_const
    exact ((continuous_const.mul (Real.continuous_exp.comp hA)).add
      (continuous_const.mul (Real.continuous_exp.comp hB))).sub
      (Real.continuous_exp.comp ((continuous_const.mul hA).add (continuous_const.mul hB)))
  have hnorm : ∀ s ∈ naturalParamSpace d,
      Integrable (fun w ↦ Real.exp (natLinearForm d s.1 s.2 w - cgf d s.1 s.2))
        (orthantLebesgue d) ∧
      ∫ w, Real.exp (natLinearForm d s.1 s.2 w - cgf d s.1 s.2) ∂(orthantLebesgue d) = 1 := by
    intro s hs; have hLs := laplaceTransform_pos_of_mem hs
    have hfun : (fun w ↦ Real.exp (natLinearForm d s.1 s.2 w - cgf d s.1 s.2)) =
        fun w ↦ Real.exp (natLinearForm d s.1 s.2 w) * (laplaceTransform d s.1 s.2)⁻¹ := by
      funext w; rw [Real.exp_sub, div_eq_mul_inv, cgf_def, Real.exp_log hLs]
    rw [hfun]; exact ⟨(mem_naturalParamSpace_iff.mp hs).mul_const _,
      by rw [integral_mul_const, ← laplaceTransform_def, mul_inv_cancel₀ hLs.ne']⟩
  have hcomb : (fun w ↦ Real.exp (a * A w + b * B w)) = fun w ↦
      Real.exp (natLinearForm d r.1 r.2 w) * Real.exp (-(a * cgf d p.1 p.2 + b * cgf d q.1 q.2)) :=
    funext fun w ↦ by
      rw [← Real.exp_add]; congr 1; dsimp only [A, B]; rw [natLinearForm_smul_add a b p q w]; ring
  have hIntA := (hnorm p hp).1; have hIntB := (hnorm q hq).1
  have hIntAB : Integrable (fun w ↦ Real.exp (a * A w + b * B w)) (orthantLebesgue d) :=
    hcomb ▸ (mem_naturalParamSpace_iff.mp hr).mul_const _
  have hadd : Integrable (fun w ↦ a * Real.exp (A w) + b * Real.exp (B w)) (orthantLebesgue d) :=
    (hIntA.const_mul a).add (hIntB.const_mul b)
  have hexists_pos : ∃ w₀ ∈ posOrthant d, 0 < g w₀ := by
    by_contra hno; push Not at hno
    have hAB_eq : ∀ w ∈ posOrthant d, A w = B w := fun w hw ↦ by
      by_contra hne
      have hlt := strictConvexOn_exp.2 (mem_univ (A w)) (mem_univ (B w)) hne ha hb hab
      simp only [smul_eq_mul] at hlt; exact not_lt_of_ge (hno w hw) (by dsimp only [g]; linarith)
    have hae_diff : ∀ᵐ w ∂(orthantLebesgue d),
        natLinearForm d (p.1 - q.1) (p.2 - q.2) w = cgf d p.1 p.2 - cgf d q.1 q.2 := by
      rw [orthantLebesgue_def]
      refine ae_restrict_of_forall_mem (measurableSet_posOrthant d) fun w hw ↦ ?_
      have h1 : (p.1 - q.1, p.2 - q.2) = (1 : ℝ) • p + (-1 : ℝ) • q := by
        ext <;> simp [sub_eq_add_neg]
      have hlin := natLinearForm_smul_add 1 (-1) p q w; rw [← h1] at hlin
      have hw' := hAB_eq w hw; dsimp only [A, B] at hw'; linarith
    obtain ⟨h1, h2⟩ := natLinearForm_ae_const_iff.mp ⟨_, hae_diff⟩
    exact hpq (Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2))
  have hg_int_pos : 0 < ∫ w, g w ∂(orthantLebesgue d) := by
    refine lt_of_le_of_ne (integral_nonneg hg_nonneg) fun h0 ↦ ?_
    have hae0 : ∀ᵐ w ∂(orthantLebesgue d), g w = 0 :=
      (integral_eq_zero_iff_of_nonneg hg_nonneg (hadd.sub hIntAB)).mp h0.symm
    obtain ⟨w₀, hw₀, hgw₀⟩ := hexists_pos
    let U : Set (EuclideanSpace ℝ (Fin d)) := posOrthant d ∩ {w | 0 < g w}
    have hU_open : IsOpen U := (isOpen_posOrthant d).inter (isOpen_lt continuous_const hg_cont)
    rw [orthantLebesgue_def, ae_iff, Measure.restrict_apply' (measurableSet_posOrthant d)] at hae0
    have hsub : U ⊆ {w | g w ≠ 0} ∩ posOrthant d := fun w ⟨h1, h2⟩ ↦ ⟨ne_of_gt h2, h1⟩
    exact hU_open.measure_ne_zero volume ⟨w₀, hw₀, hgw₀⟩ (measure_mono_null hsub hae0)
  have hcalc : ∫ w, g w ∂(orthantLebesgue d) =
      1 - laplaceTransform d r.1 r.2 * Real.exp (-(a * cgf d p.1 p.2 + b * cgf d q.1 q.2)) := by
    have hsub := integral_sub hadd hIntAB
    change ∫ w, g w ∂(orthantLebesgue d) = _ at hsub
    rw [hsub, integral_add (hIntA.const_mul a) (hIntB.const_mul b), integral_const_mul,
      integral_const_mul, (hnorm p hp).2, (hnorm q hq).2, hcomb, integral_mul_const,
      ← laplaceTransform_def]; linarith
  rw [hcalc] at hg_int_pos
  have hlt_exp : laplaceTransform d r.1 r.2 < Real.exp (a * cgf d p.1 p.2 + b * cgf d q.1 q.2) := by
    have hmul : laplaceTransform d r.1 r.2 *
        Real.exp (-(a * cgf d p.1 p.2 + b * cgf d q.1 q.2)) < 1 := by linarith
    rwa [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)] at hmul
  dsimp only; rw [cgf_def]; simpa only [smul_eq_mul] using (Real.log_lt_iff_lt_exp hLr).mpr hlt_exp

/-- The cumulant-generating function $K_T$ is convex on $\mathcal{D}$. -/
theorem convexOn_cgf (d : ℕ) : ConvexOn ℝ (naturalParamSpace d) (fun p ↦ cgf d p.1 p.2) :=
  (strictConvexOn_cgf d).convexOn

/-! ### Exact Rank-$r$ Characterization and Positive Semidefinite Decomposition -/

private lemma exists_orthogonal_diag_of_symPosSemidefRank {d r : ℕ} (hr : r ≤ d) {M : SymMat d}
    (hM : M ∈ symPosSemidefRank d r) :
    ∃ (H : Matrix.orthogonalGroup (Fin d) ℝ) (lam : Fin r → ℝ),
      (∀ k, 0 < lam k) ∧
      Matrix.transpose (H : Matrix (Fin d) (Fin d) ℝ) * (M : Matrix (Fin d) (Fin d) ℝ) *
        (H : Matrix (Fin d) (Fin d) ℝ) =
        Matrix.diagonal (fun idx : Fin d ↦
          Sum.elim lam 0 ((finSumFinEquiv (m := r) (n := d - r)).symm
            (idx.cast (Nat.add_sub_of_le hr).symm))) := by
  classical
  rcases mem_symPosSemidefRank_iff.mp hM with ⟨hpsd, hrank⟩
  have hH_herm := hpsd.isHermitian
  let eigs : Fin d → ℝ := hH_herm.eigenvalues
  have hcard_pos : Fintype.card {j : Fin d // eigs j ≠ 0} = r := by
    rw [← hrank]; exact hH_herm.rank_eq_card_non_zero_eigs.symm
  have hcard_zero : Fintype.card {j : Fin d // ¬ eigs j ≠ 0} = d - r := by
    have hsum := Fintype.card_subtype_compl (p := fun j : Fin d ↦ eigs j ≠ 0)
    rw [Fintype.card_fin, hcard_pos] at hsum; omega
  let ePos : {j : Fin d // eigs j ≠ 0} ≃ Fin r := Fintype.equivFinOfCardEq hcard_pos
  let eZero : {j : Fin d // ¬ eigs j ≠ 0} ≃ Fin (d - r) := Fintype.equivFinOfCardEq hcard_zero
  let eSplit : Fin r ⊕ Fin (d - r) ≃ Fin d :=
    (finSumFinEquiv (m := r) (n := d - r)).trans (finCongr (Nat.add_sub_of_le hr))
  let σ : Equiv.Perm (Fin d) :=
    ((Equiv.sumCompl (fun j : Fin d ↦ eigs j ≠ 0)).symm.trans
      (Equiv.sumCongr ePos eZero)).trans eSplit
  let Pmat : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ if i = σ.symm j then 1 else 0
  have hPtP : Pmat.transpose * Pmat = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Pmat, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm i) (fun k _ hk ↦ by simp [hk])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [σ.symm.injective.eq_iff]
  let P : Matrix.orthogonalGroup (Fin d) ℝ := ⟨Pmat, by
    rw [Matrix.mem_unitaryGroup_iff']
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hPtP⟩
  let H : Matrix.orthogonalGroup (Fin d) ℝ := hH_herm.eigenvectorUnitary * P
  let lam : Fin r → ℝ := fun k ↦ eigs (ePos.symm k).1
  refine ⟨H, lam, fun k ↦ lt_of_le_of_ne (hpsd.eigenvalues_nonneg _) (Ne.symm (ePos.symm k).2), ?_⟩
  have hU_diag :
      Matrix.transpose (hH_herm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
        (M : Matrix (Fin d) (Fin d) ℝ) *
        (hH_herm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) = Matrix.diagonal eigs := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, eigs, Function.comp_def] using
      hH_herm.conjStarAlgAut_star_eigenvectorUnitary
  have hPD : Pmat.transpose * Matrix.diagonal eigs =
      Matrix.of fun i k ↦ if k = σ.symm i then eigs (σ.symm i) else 0 := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.of_apply,
      Pmat]
    rw [Finset.sum_eq_single (σ.symm i) (fun l _ hl ↦ by simp [hl])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [eq_comm]
  have hH_coe : (H : Matrix (Fin d) (Fin d) ℝ) =
      (hH_herm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) * Pmat := rfl
  rw [hH_coe, Matrix.transpose_mul]
  have hassoc : Pmat.transpose * (hH_herm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ).transpose *
      (M : Matrix (Fin d) (Fin d) ℝ) *
      ((hH_herm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) * Pmat) =
      Pmat.transpose * Matrix.diagonal eigs * Pmat := by
    rw [← hU_diag]; simp only [Matrix.mul_assoc]
  rw [hassoc, hPD]; ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply, Pmat]
  rw [Finset.sum_eq_single (σ.symm i) (fun k _ hk ↦ by simp [hk])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte, σ.symm.injective.eq_iff]
  split_ifs with hij
  · subst hij
    have hσ_symm : σ.symm i = (Equiv.sumCompl (fun j : Fin d ↦ eigs j ≠ 0))
        ((Equiv.sumCongr ePos.symm eZero.symm) ((finSumFinEquiv (m := r) (n := d - r)).symm
          (i.cast (Nat.add_sub_of_le hr).symm))) := rfl
    rw [mul_one, hσ_symm]
    cases (finSumFinEquiv (m := r) (n := d - r)).symm (i.cast (Nat.add_sub_of_le hr).symm) with
    | inl k => rfl
    | inr l =>
      simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr, Sum.elim_inr,
        Pi.zero_apply]
      exact not_not.mp (eZero.symm l).2
  · simp

private lemma measurePreserving_toLin'_orth {d : ℕ} (H : Matrix.orthogonalGroup (Fin d) ℝ) :
    MeasurePreserving (Matrix.toLin' (H : Matrix (Fin d) (Fin d) ℝ)) volume volume where
  measurable := LinearMap.continuous_of_finiteDimensional _ |>.measurable
  map_eq := by
    have hH : (H : Matrix (Fin d) (Fin d) ℝ) *
        Matrix.transpose (H : Matrix (Fin d) (Fin d) ℝ) = 1 := Unitary.coe_mul_star_self H
    have hdet_sq : (H : Matrix (Fin d) (Fin d) ℝ).det * (H : Matrix (Fin d) (Fin d) ℝ).det = 1 := by
      calc (H : Matrix (Fin d) (Fin d) ℝ).det * (H : Matrix (Fin d) (Fin d) ℝ).det
          = (H : Matrix (Fin d) (Fin d) ℝ).det *
              (Matrix.transpose (H : Matrix (Fin d) (Fin d) ℝ)).det := by rw [Matrix.det_transpose]
        _ = ((H : Matrix (Fin d) (Fin d) ℝ) *
              Matrix.transpose (H : Matrix (Fin d) (Fin d) ℝ)).det := by rw [← Matrix.det_mul]
        _ = 1 := by rw [hH, Matrix.det_one]
    have habs : |(H : Matrix (Fin d) (Fin d) ℝ).det| = 1 := by
      have : |(H : Matrix (Fin d) (Fin d) ℝ).det| ^ 2 = 1 := by rw [sq, ← abs_mul, hdet_sq, abs_one]
      nlinarith [abs_nonneg (H : Matrix (Fin d) (Fin d) ℝ).det]
    have hne : (H : Matrix (Fin d) (Fin d) ℝ).det ≠ 0 := fun h0 ↦ by
      rw [h0, abs_zero] at habs; exact zero_ne_one habs
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hne, abs_inv, habs, inv_one,
      ENNReal.ofReal_one, one_smul]

private noncomputable def splitEquiv {d r : ℕ} (hr : r ≤ d) :
    (Fin r → ℝ) × (Fin (d - r) → ℝ) ≃ᵐ (Fin d → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin r ⊕ Fin (d - r) ↦ ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ ℝ)
      ((finSumFinEquiv (m := r) (n := d - r)).trans (finCongr (Nat.add_sub_of_le hr))))

private lemma mulVec_orth_splitEquiv {d r : ℕ} (hr : r ≤ d)
    (H : Matrix.orthogonalGroup (Fin d) ℝ) (w1 : Fin r → ℝ) (w2 : Fin (d - r) → ℝ) :
    Matrix.mulVec (H : Matrix (Fin d) (Fin d) ℝ) (splitEquiv hr (w1, w2)) =
      Matrix.mulVec (orthBlockLeft hr H) w1 + Matrix.mulVec (orthBlockRight hr H) w2 := by
  ext i; simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  let e : Fin r ⊕ Fin (d - r) ≃ Fin d :=
    (finSumFinEquiv (m := r) (n := d - r)).trans (finCongr (Nat.add_sub_of_le hr))
  rw [← e.sum_comp, Fintype.sum_sum_type]; congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : splitEquiv hr (w1, w2) (e (Sum.inl k)) = w1 k := by
      dsimp only [splitEquiv]; rw [MeasurableEquiv.trans_apply]
      erw [MeasurableEquiv.piCongrLeft_apply_apply]; rfl
    rw [h1, show e (Sum.inl k) = Fin.castLE hr k from Fin.ext rfl, orthBlockLeft_apply]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    have h1 : splitEquiv hr (w1, w2) (e (Sum.inr l)) = w2 l := by
      dsimp only [splitEquiv]; rw [MeasurableEquiv.trans_apply]
      erw [MeasurableEquiv.piCongrLeft_apply_apply]; rfl
    rw [h1, orthBlockRight_apply]; rfl

private lemma natLinearForm_orth_splitEquiv {d r : ℕ} (hr : r ≤ d)
    (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) (H : Matrix.orthogonalGroup (Fin d) ℝ)
    (lam : Fin r → ℝ) (hlam : ∀ k, 0 < lam k)
    (hdiag : Matrix.transpose (H : Matrix (Fin d) (Fin d) ℝ) * (M : Matrix (Fin d) (Fin d) ℝ) *
      (H : Matrix (Fin d) (Fin d) ℝ) = Matrix.diagonal (fun idx : Fin d ↦
        Sum.elim lam 0 ((finSumFinEquiv (m := r) (n := d - r)).symm
          (idx.cast (Nat.add_sub_of_le hr).symm))))
    (w1 : Fin r → ℝ) (w2 : Fin (d - r) → ℝ) :
    natLinearForm d θ M (WithLp.toLp 2 (Matrix.mulVec (H : Matrix (Fin d) (Fin d) ℝ)
        (splitEquiv hr (w1, w2)))) =
      (∑ k : Fin r, ((Matrix.mulVec (Matrix.transpose (orthBlockLeft hr H)) θ.ofLp) k ^ 2 /
        (4 * lam k) - lam k * (w1 k -
          (Matrix.mulVec (Matrix.transpose (orthBlockLeft hr H)) θ.ofLp) k / (2 * lam k)) ^ 2)) +
      θ.ofLp ⬝ᵥ Matrix.mulVec (orthBlockRight hr H) w2 := by
  set u := splitEquiv hr (w1, w2)
  set Hmat := (H : Matrix (Fin d) (Fin d) ℝ); set Mmat := (M : Matrix (Fin d) (Fin d) ℝ)
  have hlin : ⟪θ, WithLp.toLp 2 (Matrix.mulVec Hmat u)⟫ =
      (∑ k : Fin r, (Matrix.mulVec (Matrix.transpose (orthBlockLeft hr H)) θ.ofLp) k * w1 k) +
        θ.ofLp ⬝ᵥ Matrix.mulVec (orthBlockRight hr H) w2 := by
    rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
    have hdot : (∑ i : Fin d, (Hmat.mulVec u) i * θ.ofLp i) = θ.ofLp ⬝ᵥ Hmat.mulVec u := by
      simp only [dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hdot, mulVec_orth_splitEquiv hr H w1 w2, dotProduct_add]
    congr 1; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]; rfl
  have hquad : ⟪WithLp.toLp 2 (Matrix.mulVec Hmat u),
      Mmat.toEuclideanLin (WithLp.toLp 2 (Matrix.mulVec Hmat u))⟫ =
        ∑ k : Fin r, lam k * (w1 k) ^ 2 := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      WithLp.ofLp_toLp]
    have h1 : (∑ i : Fin d, (Mmat.mulVec (Hmat.mulVec u)) i * (Hmat.mulVec u) i) =
        (Hmat.mulVec u) ⬝ᵥ (Mmat.mulVec (Hmat.mulVec u)) := by
      simp only [dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [h1, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
      ← Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hdiag]
    let e : Fin r ⊕ Fin (d - r) ≃ Fin d :=
      (finSumFinEquiv (m := r) (n := d - r)).trans (finCongr (Nat.add_sub_of_le hr))
    simp only [dotProduct, Matrix.mulVec_diagonal]; rw [← e.sum_comp, Fintype.sum_sum_type]
    have hright : (∑ l : Fin (d - r), u (e (Sum.inr l)) *
        (Sum.elim lam 0 ((finSumFinEquiv (m := r) (n := d - r)).symm
          ((e (Sum.inr l)).cast (Nat.add_sub_of_le hr).symm)) * u (e (Sum.inr l)))) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by
        rw [show ((e (Sum.inr l)).cast (Nat.add_sub_of_le hr).symm) =
          finSumFinEquiv (m := r) (n := d - r) (Sum.inr l) from Fin.ext rfl,
          Equiv.symm_apply_apply, Sum.elim_inr, Pi.zero_apply]; ring
    rw [hright, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hu_inl : u (e (Sum.inl k)) = w1 k := by
      dsimp only [u, splitEquiv]; rw [MeasurableEquiv.trans_apply]
      erw [MeasurableEquiv.piCongrLeft_apply_apply]; rfl
    rw [show ((e (Sum.inl k)).cast (Nat.add_sub_of_le hr).symm) =
      finSumFinEquiv (m := r) (n := d - r) (Sum.inl k) from Fin.ext rfl,
      Equiv.symm_apply_apply, Sum.elim_inl, hu_inl]; ring
  rw [natLinearForm_def, hlin, hquad, add_sub_right_comm, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; field_simp [(hlam k).ne']; ring

/-- For any rank-$r$ positive semidefinite matrix $\boldsymbol{\Theta} \in \mathcal{S}_r^{d \times
d}$ ($1 \le r \le d - 1$), $(\boldsymbol{\theta}, \boldsymbol{\Theta}) \in \mathcal{D}$ if and
only if $(\boldsymbol{\theta}, \boldsymbol{\Theta}) \in \Omega_r$. -/
theorem mem_naturalParamSpace_iff_mem_omegaRank_of_mem_symPosSemidefRank {d r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ d - 1) {θ : EuclideanSpace ℝ (Fin d)} {M : SymMat d}
    (hM : M ∈ symPosSemidefRank d r) :
    (θ, M) ∈ naturalParamSpace d ↔ (θ, M) ∈ omegaRank d r := by
  refine ⟨fun hp ↦ ?_, fun h ↦ omegaRank_subset_naturalParamSpace d r h⟩
  have hr : r ≤ d := by omega
  obtain ⟨H, lam, hlam, hdiag⟩ := exists_orthogonal_diag_of_symPosSemidefRank hr hM
  rw [mem_omegaRank_iff]; refine ⟨hr1, hr2, hM, hr, H, lam, hlam, hdiag, ?_⟩
  rw [rankSliceIntegrable_iff]
  set H1 := orthBlockLeft hr H; set H2 := orthBlockRight hr H
  set μ1 := Matrix.mulVec (Matrix.transpose H1) θ.ofLp
  let innerFn : (Fin r → ℝ) → (Fin (d - r) → ℝ) → ℝ := fun w1 w2 ↦
    ({v : Fin (d - r) →
      ℝ | ∀ i : Fin d, 0 < (Matrix.mulVec H1 w1 + Matrix.mulVec H2 v) i}).indicator
      (fun v ↦ Real.exp (θ.ofLp ⬝ᵥ Matrix.mulVec H2 v)) w2
  let gaussWeight : (Fin r → ℝ) → ℝ := fun w1 ↦
    ∏ k : Fin r, Real.exp (-(lam k) * (w1 k - μ1 k / (2 * lam k)) ^ 2)
  let c : ℝ := Real.exp (∑ k : Fin r, μ1 k ^ 2 / (4 * lam k))
  rw [mem_naturalParamSpace_iff, orthantLebesgue_def] at hp
  change IntegrableOn (fun w ↦ Real.exp (natLinearForm d θ M w)) (posOrthant d) volume at hp
  rw [← integrable_indicator_iff (measurableSet_posOrthant d)] at hp
  have hmp1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin d)
  have hmp3 : MeasurePreserving (splitEquiv hr) volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin d ↦ ℝ) _).comp
      (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin r ⊕ Fin (d - r) ↦ ℝ))
  have h1 : (H : Matrix (Fin d) (Fin d) ℝ).transpose * (H : Matrix (Fin d) (Fin d) ℝ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self H
  have h2 : (H : Matrix (Fin d) (Fin d) ℝ) * (H : Matrix (Fin d) (Fin d) ℝ).transpose = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self H
  let hH : (Fin d → ℝ) ≃ₜ (Fin d → ℝ) :=
    { toFun := Matrix.toLin' (H : Matrix (Fin d) (Fin d) ℝ)
      invFun := Matrix.toLin' (Matrix.transpose (H : Matrix (Fin d) (Fin d) ℝ))
      left_inv := fun u ↦ by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, h1]
      right_inv := fun u ↦ by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, h2]
      continuous_toFun := LinearMap.continuous_of_finiteDimensional _
      continuous_invFun := LinearMap.continuous_of_finiteDimensional _ }
  have hmp2 : MeasurePreserving hH.toMeasurableEquiv volume volume :=
    measurePreserving_toLin'_orth H
  rw [← hmp1.symm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _),
    ← hmp2.integrable_comp_emb hH.toMeasurableEquiv.measurableEmbedding,
    ← hmp3.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)] at hp
  have hcF_int : Integrable (fun p : (Fin r → ℝ) × (Fin (d - r) → ℝ) ↦
      c * (gaussWeight p.1 * innerFn p.1 p.2)) volume := by
    refine hp.congr (ae_of_all _ fun ⟨w1, w2⟩ ↦ ?_)
    have hcoe : (hH.toMeasurableEquiv : (Fin d → ℝ) → (Fin d → ℝ)) =
        Matrix.toLin' (H : Matrix (Fin d) (Fin d) ℝ) := rfl
    simp only [Function.comp_def, hcoe, MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp,
      Matrix.toLin'_apply]
    have hmem_iff :
        WithLp.toLp 2 (Matrix.mulVec (H : Matrix (Fin d) (Fin d) ℝ) (splitEquiv hr (w1, w2))) ∈
          posOrthant d ↔ w2 ∈ {v : Fin (d - r) → ℝ |
            ∀ i : Fin d, 0 < (Matrix.mulVec H1 w1 + Matrix.mulVec H2 v) i} := by
      rw [mem_posOrthant_iff, mem_ofPred_eq, mulVec_orth_splitEquiv hr H w1 w2]
    by_cases hw : w2 ∈ {v : Fin (d - r) → ℝ |
        ∀ i : Fin d, 0 < (Matrix.mulVec H1 w1 + Matrix.mulVec H2 v) i}
    · rw [indicator_of_mem (hmem_iff.mpr hw),
        natLinearForm_orth_splitEquiv hr θ M H lam hlam hdiag w1 w2]
      simp only [innerFn, indicator_of_mem hw, gaussWeight, c, H1, H2, μ1]
      rw [Real.exp_add, Real.exp_sum, Real.exp_sum]
      have hprod :
          (∏ k : Fin r, Real.exp (μ1 k ^ 2 / (4 * lam k) -
            lam k * (w1 k - μ1 k / (2 * lam k)) ^ 2)) =
          (∏ k : Fin r, Real.exp (μ1 k ^ 2 / (4 * lam k))) *
          (∏ k : Fin r, Real.exp (-(lam k) * (w1 k - μ1 k / (2 * lam k)) ^ 2)) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun k _ ↦ by rw [← Real.exp_add]; congr 1; ring
      rw [hprod]; ring
    · simp only [innerFn, indicator_of_notMem (fun h ↦ hw (hmem_iff.mp h)),
        indicator_of_notMem hw, mul_zero]
  have hF_int : Integrable (fun p : (Fin r → ℝ) × (Fin (d - r) → ℝ) ↦
      gaussWeight p.1 * innerFn p.1 p.2) volume :=
    (hcF_int.const_mul c⁻¹).congr (ae_of_all _ fun ⟨_, _⟩ ↦
      inv_mul_cancel_left₀ (Real.exp_pos _).ne' _)
  rw [Measure.volume_eq_prod] at hF_int
  rcases (integrable_prod_iff hF_int.aestronglyMeasurable).mp hF_int with ⟨hinner, houter⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [hinner] with w1 hw1
    exact (hw1.const_mul (gaussWeight w1)⁻¹).congr (ae_of_all _ fun _ ↦
      inv_mul_cancel_left₀ (Finset.prod_pos fun _ _ ↦ Real.exp_pos _).ne' _)
  · refine houter.congr (ae_of_all _ fun w1 ↦ ?_)
    have hnorm : ∀ w2, ‖gaussWeight w1 * innerFn w1 w2‖ = gaussWeight w1 * innerFn w1 w2 :=
      fun w2 ↦ Real.norm_of_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _)
        (indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) w2))
    simp_rw [hnorm]; exact integral_const_mul (gaussWeight w1) (innerFn w1)

/-- Sharp positive semidefinite stratification:
$\mathcal{D} \cap \{(\boldsymbol{\theta}, \boldsymbol{\Theta}) : \boldsymbol{\Theta} \succeq 0\} =
\Omega_0 \cup \bigcup_{r=1}^{d-1} \Omega_r \cup \Omega_d$. -/
theorem naturalParamSpace_inter_posSemidef_eq (d : ℕ) :
    naturalParamSpace d ∩ {p | (p.2 : Matrix (Fin d) (Fin d) ℝ).PosSemidef} =
      omegaZero d ∪ (⋃ r ∈ Set.Icc 1 (d - 1), omegaRank d r) ∪ omegaFull d := by
  refine Subset.antisymm ?_ (subset_inter (union_omega_subset_naturalParamSpace d) ?_)
  · rintro ⟨θ, M⟩ ⟨hp, hpsd⟩
    set r : ℕ := (M : Matrix (Fin d) (Fin d) ℝ).rank
    have hr_le : r ≤ d := by
      classical
      rw [show r = Fintype.card {j : Fin d // hpsd.isHermitian.eigenvalues j ≠ 0} from
        hpsd.isHermitian.rank_eq_card_non_zero_eigs]
      exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin d)
    by_cases hr0 : r = 0
    · left; left
      have hM0 : M = 0 := by
        have hmem : M ∈ symPosSemidefRank d 0 := mem_symPosSemidefRank_iff.mpr ⟨hpsd, hr0⟩
        rwa [symPosSemidefRank_zero_eq, mem_singleton_iff] at hmem
      subst hM0; rw [mem_omegaZero_iff, symPosSemidefRank_zero_eq, mem_singleton_iff]
      exact ⟨rfl, mem_naturalParamSpace_zero_iff.mp hp⟩
    · by_cases hrd : r = d
      · right; rw [mem_omegaFull_iff, ← mem_symPosSemidefRank_full_iff, mem_symPosSemidefRank_iff]
        exact ⟨hpsd, hrd⟩
      · left; right
        have hr1 : 1 ≤ r := by omega
        have hr2 : r ≤ d - 1 := by omega
        exact mem_biUnion ⟨hr1, hr2⟩
          ((mem_naturalParamSpace_iff_mem_omegaRank_of_mem_symPosSemidefRank hr1 hr2
            (mem_symPosSemidefRank_iff.mpr ⟨hpsd, rfl⟩)).mp hp)
  · refine union_subset (union_subset ?_ ?_) ?_
    · rintro p hp; exact (mem_symPosSemidefRank_iff.mp (mem_omegaZero_iff.mp hp).1).1
    · exact iUnion₂_subset fun r _ p hp ↦
        (mem_symPosSemidefRank_iff.mp (mem_omegaRank_iff.mp hp).2.2.1).1
    · rintro p hp; exact (mem_omegaFull_iff.mp hp).posSemidef

end Papers.arxiv_2303_10287
