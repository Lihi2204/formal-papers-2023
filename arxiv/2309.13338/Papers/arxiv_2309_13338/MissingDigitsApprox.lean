module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, Benjamin Ward, "Liminf
   approximation sets for abstract rationals", arXiv:2309.13338,
   https://arxiv.org/abs/2309.13338, DOI: https://doi.org/10.1007/s00209-025-03841-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.OpenSetCondition.StoppingWords
public import Papers.arxiv_2309_13338.MainTheorems

/-!
# Liminf Diophantine Approximation on Missing-Digit Fractals

Formalization of Section 2.4 of Hussain--Ward (arXiv:2309.13338): the missing-digit IFS
`missingDigitIFS b J` on `[0, 1]`, Open Set Condition via `(0, 1)`, attractor
`missingDigitSet b J`, similarity dimension `missingDigitDim b J`, open-ball Ahlfors regularity of
`missingDigitMeasure b J`, weakly maximal `b⁻ᵏ`-separated sets `missingDigitRatSet b J z k`, a
sharp nesting lemma bypassing generic `hnested` failure, Theorem 2.7
(`dimH_missingDigitLiminfApproxSet_eq` and `dimH_image_missingDigitLiminfApproxSet_eq`),
eventual/convergent extensions, and a middle-third Cantor witness.

## Main declarations

- **Missing-digit IFS and Open Set Condition**:
  `Papers.arxiv_2309_13338.missingDigitRatio`, `Papers.arxiv_2309_13338.missingDigitTrans`,
  `Papers.arxiv_2309_13338.missingDigitIFS`,
  `Papers.arxiv_2309_13338.isContractingSimilarity_missingDigitIFS`,
  `Papers.arxiv_2309_13338.mapsTo_missingDigitIFS`,
  `Papers.arxiv_2309_13338.satisfiesOSC_missingDigitIFS`.
- **Attractor, dimension, and Ahlfors regularity**:
  `Papers.arxiv_2309_13338.missingDigitSet`,
  `Papers.arxiv_2309_13338.missingDigitSet_eq_attractor`,
  `Papers.arxiv_2309_13338.missingDigitDim`, `Papers.arxiv_2309_13338.missingDigitMeasure`,
  `Papers.arxiv_2309_13338.isOpenBallAhlforsRegularWith_missingDigitMeasure`.
- **Weakly maximal separated sets and sharp nesting**:
  `Papers.arxiv_2309_13338.missingDigitRatSet`,
  `Papers.arxiv_2309_13338.isWeakMaximalSeparatedSet_missingDigitRatSet`,
  `Papers.arxiv_2309_13338.isWeakAbstractRationalSystem_missingDigitRatSet`,
  `Papers.arxiv_2309_13338.missingDigit_nested_ball_step`,
  `Papers.arxiv_2309_13338.forall_seed_missingDigitRatSet`.
- **Hausdorff dimension formulas (Theorem 2.7 and extensions)**:
  `Papers.arxiv_2309_13338.missingDigitLiminfApproxSet`,
  `Papers.arxiv_2309_13338.eventuallyMissingDigitLiminfApproxSet`,
  `Papers.arxiv_2309_13338.dimH_missingDigitLiminfApproxSet_eq`,
  `Papers.arxiv_2309_13338.dimH_image_missingDigitLiminfApproxSet_eq`,
  `Papers.arxiv_2309_13338.dimH_eventuallyMissingDigitLiminfApproxSet_eq`,
  `Papers.arxiv_2309_13338.dimH_image_eventuallyMissingDigitLiminfApproxSet_eq`,
  `Papers.arxiv_2309_13338.dimH_cantor_missingDigitLiminfApproxSet_pow_two_witness`.

## Source correspondence

- `liminf_approximation.tex`: Section 2.4 (lines 530--588) and
  Theorem 2.7 (lines 582--587).

## Formalization Notes

- `missingDigitRatSet b J z k` satisfies weak maximality `dist p x ≤ (b ^ k)⁻¹`
  (`IsWeakMaximalSeparatedSet`), whereas strict maximality `< (b ^ k)⁻¹` fails at boundary points
  (for instance `x = 1` in the middle-third Cantor set when `z = 0, k = 1`).
- In Theorem 2.7, `α_S` uses `Filter.limsup` in place of `Filter.liminf`, and `1 ≤ S 0` is
  required for positive initial scales (`0 < Real.log (b ^ S 0)`). Moreover, the formula holds for
  all `2 ≤ J.card` without requiring `J` to be a proper subset (`J.card < b`).
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2309_13338

/-! ### Missing-Digit Iterated Function System and Open Set Condition -/

section MissingDigitIFS

/-- Uniform contraction ratio `b⁻¹` on the missing-digit branch index `{d : Fin b // d ∈ J}`. -/
@[expose] noncomputable def missingDigitRatio (b : ℕ) {J : Finset (Fin b)} :
    {d : Fin b // d ∈ J} → ℝ :=
  fun _ ↦ (b : ℝ)⁻¹

/-- Definitional unfolding of `missingDigitRatio`. -/
theorem missingDigitRatio_def (b : ℕ) {J : Finset (Fin b)} :
    missingDigitRatio b (J := J) = fun _ ↦ (b : ℝ)⁻¹ := rfl

/-- Evaluation of `missingDigitRatio`. -/
@[simp, grind =]
theorem missingDigitRatio_apply (b : ℕ) {J : Finset (Fin b)} (d : {d : Fin b // d ∈ J}) :
    missingDigitRatio b d = (b : ℝ)⁻¹ := rfl

/-- Translation `d / b` associated with digit `d ∈ J` for base `b`. -/
@[expose] noncomputable def missingDigitTrans (b : ℕ) (J : Finset (Fin b)) :
    {d : Fin b // d ∈ J} → ℝ :=
  fun d ↦ ((d.1 : ℕ) : ℝ) / (b : ℝ)

/-- Definitional unfolding of `missingDigitTrans`. -/
theorem missingDigitTrans_def (b : ℕ) (J : Finset (Fin b)) :
    missingDigitTrans b J = fun d ↦ ((d.1 : ℕ) : ℝ) / (b : ℝ) := rfl

/-- Evaluation of `missingDigitTrans`. -/
@[simp, grind =]
theorem missingDigitTrans_apply (b : ℕ) (J : Finset (Fin b)) (d : {d : Fin b // d ∈ J}) :
    missingDigitTrans b J d = ((d.1 : ℕ) : ℝ) / (b : ℝ) := rfl

/-- The missing-digit affine similarity IFS `f_d(x) = (x + d) / b` for `d ∈ J`. -/
@[expose] noncomputable def missingDigitIFS (b : ℕ) (J : Finset (Fin b)) :
    {d : Fin b // d ∈ J} → ℝ → ℝ :=
  Dynamics.affineSimIFS (missingDigitRatio b) (missingDigitTrans b J)

/-- Definitional unfolding of `missingDigitIFS`. -/
theorem missingDigitIFS_def (b : ℕ) (J : Finset (Fin b)) :
    missingDigitIFS b J =
      Dynamics.affineSimIFS (missingDigitRatio b) (missingDigitTrans b J) := rfl

/-- Pointwise evaluation of `missingDigitIFS`. -/
@[simp, grind =]
theorem missingDigitIFS_apply (b : ℕ) (J : Finset (Fin b)) (d : {d : Fin b // d ∈ J}) (x : ℝ) :
    missingDigitIFS b J d x = (b : ℝ)⁻¹ * x + ((d.1 : ℕ) : ℝ) / (b : ℝ) := rfl

/-- Fraction form `(x + d) / b` of `missingDigitIFS b J d x`. -/
theorem missingDigitIFS_eq_add_div (b : ℕ) (J : Finset (Fin b))
    (d : {d : Fin b // d ∈ J}) (x : ℝ) :
    missingDigitIFS b J d x = (x + ((d.1 : ℕ) : ℝ)) / (b : ℝ) := by
  rw [missingDigitIFS_apply, inv_mul_eq_div, add_div]

/-- Each branch of `missingDigitIFS b J` is a contracting similarity with ratio `b⁻¹` when
`3 ≤ b`. -/
theorem isContractingSimilarity_missingDigitIFS {b : ℕ} (hb : 3 ≤ b) {J : Finset (Fin b)}
    (d : {d : Fin b // d ∈ J}) :
    Dynamics.IsContractingSimilarity (missingDigitRatio b d) (missingDigitIFS b J d) := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hr0 : ∀ i : {d : Fin b // d ∈ J}, 0 < missingDigitRatio b i := fun _ ↦
    inv_pos.mpr (zero_lt_one.trans hb1)
  have hr1 : ∀ i : {d : Fin b // d ∈ J}, missingDigitRatio b i < 1 := fun _ ↦
    inv_lt_one_of_one_lt₀ hb1
  exact Dynamics.isContractingSimilarity_affineSimIFS hr0 hr1 d

/-- Every branch of `missingDigitIFS b J` maps `[0, 1]` into `[0, 1]` when `3 ≤ b`. -/
theorem mapsTo_missingDigitIFS {b : ℕ} (hb : 3 ≤ b) {J : Finset (Fin b)}
    (d : {d : Fin b // d ∈ J}) :
    MapsTo (missingDigitIFS b J d) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) := by
  intro x hx
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hd_nn : (0 : ℝ) ≤ ((d.1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hd_le : ((d.1 : ℕ) : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast d.1.isLt
  rw [Set.mem_Icc, missingDigitIFS_eq_add_div]
  exact ⟨div_nonneg (add_nonneg hx.1 hd_nn) hb_pos.le,
    (div_le_one hb_pos).mpr (by linarith [hx.2])⟩

/-- Every branch of `missingDigitIFS b J` maps `(0, 1)` into `(0, 1)` when `3 ≤ b`. -/
theorem mapsTo_Ioo_missingDigitIFS {b : ℕ} (hb : 3 ≤ b) {J : Finset (Fin b)}
    (d : {d : Fin b // d ∈ J}) :
    MapsTo (missingDigitIFS b J d) (Set.Ioo (0 : ℝ) 1) (Set.Ioo (0 : ℝ) 1) := by
  intro x hx
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hd_nn : (0 : ℝ) ≤ ((d.1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hd_le : ((d.1 : ℕ) : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast d.1.isLt
  rw [Set.mem_Ioo, missingDigitIFS_eq_add_div]
  exact ⟨div_pos (by linarith [hx.1]) hb_pos,
    (div_lt_one hb_pos).mpr (by linarith [hx.2])⟩

/-- `missingDigitIFS b J` satisfies the Open Set Condition witnessed by `(0, 1)` when `3 ≤ b`. -/
theorem satisfiesOSC_missingDigitIFS {b : ℕ} (hb : 3 ≤ b) (J : Finset (Fin b)) :
    Dynamics.SatisfiesOSC (missingDigitIFS b J) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  refine ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo,
    isCompact_Icc.isBounded.subset Set.Ioo_subset_Icc_self,
    ⟨1 / 2, by norm_num, by norm_num⟩,
    fun d ↦ (mapsTo_Ioo_missingDigitIFS hb d).image_subset, fun d₁ d₂ hne ↦ ?_⟩
  dsimp only
  rw [Set.disjoint_left]
  rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
  rw [missingDigitIFS_eq_add_div, missingDigitIFS_eq_add_div] at heq
  have hsum_eq : x₁ + ((d₁.1 : ℕ) : ℝ) = x₂ + ((d₂.1 : ℕ) : ℝ) :=
    mul_right_cancel₀ (inv_ne_zero hb_pos.ne') (by simpa only [div_eq_mul_inv] using heq.symm)
  have hval_ne : (d₁.1 : ℕ) ≠ (d₂.1 : ℕ) := fun h ↦ hne (Subtype.ext (Fin.ext h))
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · have hstep : ((d₁.1 : ℕ) : ℝ) + 1 ≤ ((d₂.1 : ℕ) : ℝ) := by exact_mod_cast hlt
    linarith [hx₁.2, hx₂.1]
  · have hstep : ((d₂.1 : ℕ) : ℝ) + 1 ≤ ((d₁.1 : ℕ) : ℝ) := by exact_mod_cast hgt
    linarith [hx₁.1, hx₂.2]

end MissingDigitIFS

/-! ### Attractor, Similarity Dimension, and Open-Ball Ahlfors Regularity -/

section AttractorAndAhlfors

/-- The missing-digit fractal `C(b, J) ⊆ [0, 1]`, realized as the range of the symbolic coding map
for `missingDigitIFS b J`. -/
@[expose] noncomputable def missingDigitSet (b : ℕ) (J : Finset (Fin b)) : Set ℝ :=
  Set.range (Dynamics.simCodingMap (missingDigitIFS b J))

/-- Definitional unfolding of `missingDigitSet`. -/
theorem missingDigitSet_def (b : ℕ) (J : Finset (Fin b)) :
    missingDigitSet b J = Set.range (Dynamics.simCodingMap (missingDigitIFS b J)) := rfl

/-- Membership characterization for `missingDigitSet`. -/
@[simp, grind =]
theorem mem_missingDigitSet_iff {b : ℕ} {J : Finset (Fin b)} {x : ℝ} :
    x ∈ missingDigitSet b J ↔
      ∃ ω : ℕ → {d : Fin b // d ∈ J}, Dynamics.simCodingMap (missingDigitIFS b J) ω = x :=
  Iff.rfl

/-- Agreement between `missingDigitSet b J` and the Hutchinson--Barnsley attractor of
`missingDigitIFS b J` whenever `3 ≤ b` and `J.Nonempty`. -/
theorem missingDigitSet_eq_attractor {b : ℕ} (hb : 3 ≤ b) {J : Finset (Fin b)} (hJ : J.Nonempty) :
    let _ : Nonempty {d : Fin b // d ∈ J} := hJ.to_subtype
    missingDigitSet b J =
      ((Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity
        (isContractingSimilarity_missingDigitIFS (J := J) hb)).attractor : Set ℝ) := by
  let _ : Nonempty {d : Fin b // d ∈ J} := hJ.to_subtype
  exact Dynamics.range_simCodingMap_eq_attractor
    (isContractingSimilarity_missingDigitIFS (J := J) hb)

/-- `missingDigitSet b J` is compact whenever `3 ≤ b` and `J.Nonempty`. -/
theorem isCompact_missingDigitSet {b : ℕ} (hb : 3 ≤ b) {J : Finset (Fin b)} (hJ : J.Nonempty) :
    IsCompact (missingDigitSet b J) := by
  let _ : Nonempty {d : Fin b // d ∈ J} := hJ.to_subtype
  rw [missingDigitSet_eq_attractor hb hJ]
  exact (Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity
    (isContractingSimilarity_missingDigitIFS (J := J) hb)).attractor.isCompact

/-- `missingDigitSet b J` is closed in `ℝ` whenever `3 ≤ b` and `J.Nonempty`. -/
theorem isClosed_missingDigitSet {b : ℕ} (hb : 3 ≤ b) {J : Finset (Fin b)} (hJ : J.Nonempty) :
    IsClosed (missingDigitSet b J) :=
  (isCompact_missingDigitSet hb hJ).isClosed

/-- `missingDigitSet b J` is Borel measurable whenever `3 ≤ b` and `J.Nonempty`. -/
theorem measurableSet_missingDigitSet {b : ℕ} (hb : 3 ≤ b) {J : Finset (Fin b)}
    (hJ : J.Nonempty) : MeasurableSet (missingDigitSet b J) :=
  (isClosed_missingDigitSet hb hJ).measurableSet

/-- As a closed subspace of `ℝ`, `missingDigitSet b J` is complete. -/
theorem completeSpace_missingDigitSet {b : ℕ} (hb : 3 ≤ b) {J : Finset (Fin b)}
    (hJ : J.Nonempty) : CompleteSpace (missingDigitSet b J) :=
  (isClosed_missingDigitSet hb hJ).completeSpace_coe

/-- As a compact metric space, `Set.univ : Set (missingDigitSet b J)` is totally bounded. -/
theorem totallyBounded_missingDigitSet {b : ℕ} (hb : 3 ≤ b) {J : Finset (Fin b)}
    (hJ : J.Nonempty) : TotallyBounded (Set.univ : Set (missingDigitSet b J)) := by
  have _ : CompactSpace (missingDigitSet b J) :=
    isCompact_iff_compactSpace.mp (isCompact_missingDigitSet hb hJ)
  exact isCompact_univ.totallyBounded

/-- `missingDigitSet b J` is nonempty whenever `J.Nonempty`. -/
theorem nonempty_missingDigitSet {b : ℕ} {J : Finset (Fin b)} (hJ : J.Nonempty) :
    Nonempty (missingDigitSet b J) :=
  let _ : Nonempty {d : Fin b // d ∈ J} := hJ.to_subtype
  ⟨⟨_, ⟨fun _ ↦ Classical.arbitrary _, rfl⟩⟩⟩

/-- Every element of `missingDigitSet b J` lies in `[0, 1]` when `3 ≤ b`. -/
theorem missingDigitSet_subset_Icc {b : ℕ} (hb : 3 ≤ b) (J : Finset (Fin b)) :
    missingDigitSet b J ⊆ Set.Icc (0 : ℝ) 1 := by
  by_cases hJ : J.Nonempty
  · let _ : Nonempty {d : Fin b // d ∈ J} := hJ.to_subtype
    rw [missingDigitSet_eq_attractor hb hJ, Dynamics.IsHyperbolicIFSWith.attractor_eq]
    exact Dynamics.attractor_subset_of_mapsTo
      (Dynamics.isHyperbolicIFS_of_isContractingSimilarity
        (isContractingSimilarity_missingDigitIFS (J := J) hb))
      isClosed_Icc (nonempty_Icc.mpr zero_le_one)
      (mapsTo_missingDigitIFS (J := J) hb)
  · rintro _ ⟨ω, _⟩
    exact (hJ ⟨(ω 0).1, (ω 0).2⟩).elim

/-- Self-similarity equation `⋃ d, f_d(C(b, J)) = C(b, J)` whenever `3 ≤ b` and `J.Nonempty`. -/
theorem iUnion_image_missingDigitSet {b : ℕ} (hb : 3 ≤ b) {J : Finset (Fin b)}
    (hJ : J.Nonempty) :
    (⋃ d : {d : Fin b // d ∈ J}, missingDigitIFS b J d '' missingDigitSet b J) =
      missingDigitSet b J := by
  let _ : Nonempty {d : Fin b // d ∈ J} := hJ.to_subtype
  rw [missingDigitSet_eq_attractor hb hJ, Dynamics.IsHyperbolicIFSWith.attractor_eq]
  exact Dynamics.iUnion_image_attractor
    (Dynamics.isHyperbolicIFS_of_isContractingSimilarity
      (isContractingSimilarity_missingDigitIFS (J := J) hb))

/-- Each branch `missingDigitIFS b J d` maps `missingDigitSet b J` into itself when `3 ≤ b`. -/
theorem wordMap_missingDigitIFS_mem {b : ℕ} (hb : 3 ≤ b) {J : Finset (Fin b)}
    (w : Dynamics.Word {d : Fin b // d ∈ J}) {x : ℝ} (hx : x ∈ missingDigitSet b J) :
    Dynamics.wordMap (missingDigitIFS b J) w x ∈ missingDigitSet b J := by
  obtain ⟨ω, rfl⟩ := hx
  have _ : Nonempty {d : Fin b // d ∈ J} := ⟨ω 0⟩
  exact ⟨Dynamics.seqAppendWord w ω,
    Dynamics.simCodingMap_seqAppendWord
      (isContractingSimilarity_missingDigitIFS (J := J) hb) w ω⟩

/-- Similarity / Hausdorff dimension `γ(b, J) = log (#J) / log b` of `missingDigitSet b J`. -/
@[expose] noncomputable def missingDigitDim (b : ℕ) (J : Finset (Fin b)) : ℝ :=
  Real.log (J.card : ℝ) / Real.log (b : ℝ)

/-- Definitional unfolding of `missingDigitDim`. -/
theorem missingDigitDim_def (b : ℕ) (J : Finset (Fin b)) :
    missingDigitDim b J = Real.log (J.card : ℝ) / Real.log (b : ℝ) := rfl

/-- Strict positivity `0 < missingDigitDim b J` when `3 ≤ b` and `2 ≤ J.card`. -/
theorem missingDigitDim_pos {b : ℕ} (hb : 3 ≤ b) {J : Finset (Fin b)} (hJ2 : 2 ≤ J.card) :
    0 < missingDigitDim b J := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hJ1 : (1 : ℝ) < (J.card : ℝ) := by exact_mod_cast (by omega : 1 < J.card)
  exact div_pos (Real.log_pos hJ1) (Real.log_pos hb1)

/-- Upper bound `missingDigitDim b J < 1` when `3 ≤ b`, `2 ≤ J.card`, and `J.card < b`. -/
theorem missingDigitDim_lt_one {b : ℕ} (hb : 3 ≤ b) {J : Finset (Fin b)}
    (hJ2 : 2 ≤ J.card) (hJ_lt : J.card < b) :
    missingDigitDim b J < 1 := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hJ_pos : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast (by omega : 0 < J.card)
  rw [missingDigitDim_def, div_lt_one (Real.log_pos hb1)]
  exact Real.log_lt_log hJ_pos (by exact_mod_cast hJ_lt)

/-- Partition-of-unity identity `∑ d, (b⁻¹) ^ γ(b, J) = 1` when `3 ≤ b` and `2 ≤ J.card`. -/
theorem sum_missingDigitRatio_rpow_eq_one {b : ℕ} (hb : 3 ≤ b) {J : Finset (Fin b)}
    (hJ2 : 2 ≤ J.card) :
    ∑ d : {d : Fin b // d ∈ J}, (missingDigitRatio b d) ^ (missingDigitDim b J) = 1 := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hlogb : Real.log (b : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < b))).ne'
  have hJ_pos : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast (by omega : 0 < J.card)
  have hpow : ((b : ℝ)⁻¹) ^ (missingDigitDim b J) = (J.card : ℝ)⁻¹ := by
    rw [missingDigitDim_def, Real.inv_rpow hb_pos.le, Real.rpow_def_of_pos hb_pos,
      mul_div_cancel₀ _ hlogb, Real.exp_log hJ_pos]
  simp only [missingDigitRatio_apply, hpow, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, nsmul_eq_mul, mul_inv_cancel₀ hJ_pos.ne']

/-- Pullback of the natural self-similar measure on `missingDigitSet b J` to the subtype
`missingDigitSet b J`. -/
@[expose] noncomputable def missingDigitMeasure (b : ℕ) (J : Finset (Fin b)) :
    Measure (missingDigitSet b J) :=
  (Dynamics.naturalSelfSimilarMeasure (missingDigitIFS b J) (missingDigitRatio b)
    (missingDigitDim b J)).comap Subtype.val

/-- Definitional unfolding of `missingDigitMeasure`. -/
theorem missingDigitMeasure_def (b : ℕ) (J : Finset (Fin b)) :
    missingDigitMeasure b J =
      (Dynamics.naturalSelfSimilarMeasure (missingDigitIFS b J) (missingDigitRatio b)
        (missingDigitDim b J)).comap Subtype.val := rfl

/-- Evaluation of `missingDigitMeasure b J` via image under `Subtype.val`. -/
theorem missingDigitMeasure_apply {b : ℕ} (hb : 3 ≤ b) {J : Finset (Fin b)} (hJ : J.Nonempty)
    (s : Set (missingDigitSet b J)) :
    missingDigitMeasure b J s =
      Dynamics.naturalSelfSimilarMeasure (missingDigitIFS b J) (missingDigitRatio b)
        (missingDigitDim b J) (Subtype.val '' s) :=
  (MeasurableEmbedding.subtype_coe (measurableSet_missingDigitSet hb hJ)).comap_apply _ s

private lemma val_image_ball_missingDigitSet {b : ℕ} {J : Finset (Fin b)}
    (x : missingDigitSet b J) (r : ℝ) :
    Subtype.val '' Metric.ball x r = Metric.ball (x : ℝ) r ∩ missingDigitSet b J := by
  ext y
  simp only [Set.mem_image, Metric.mem_ball, Subtype.dist_eq, Set.mem_inter_iff]
  exact ⟨fun ⟨z, hz, hy⟩ ↦ hy ▸ ⟨hz, z.2⟩, fun ⟨hy, hmem⟩ ↦ ⟨⟨y, hmem⟩, hy, rfl⟩⟩

/-- `missingDigitMeasure b J` is open-ball Ahlfors `(missingDigitDim b J, C)`-regular up to
scale `1` for some `C ≥ 1` whenever `3 ≤ b` and `2 ≤ J.card`. -/
theorem isOpenBallAhlforsRegularWith_missingDigitMeasure {b : ℕ} (hb : 3 ≤ b)
    {J : Finset (Fin b)} (hJ2 : 2 ≤ J.card) :
    ∃ C : ℝ,
      IsOpenBallAhlforsRegularWith (missingDigitMeasure b J) (missingDigitDim b J) C 1 := by
  have hJ : J.Nonempty := Finset.card_pos.mp (by omega)
  let _ : Nonempty {d : Fin b // d ∈ J} := hJ.to_subtype
  have hsim := isContractingSimilarity_missingDigitIFS (J := J) hb
  have hmap := mapsTo_missingDigitIFS (J := J) hb
  have hs_pos := missingDigitDim_pos hb hJ2
  have hdim := sum_missingDigitRatio_rpow_eq_one hb hJ2
  have hosc := satisfiesOSC_missingDigitIFS hb J
  obtain ⟨A, hA1, hA_reg⟩ :=
    Dynamics.isUpperAhlforsRegularWith_naturalSelfSimilarMeasure hsim hmap hs_pos hdim hosc
  obtain ⟨c, hc_pos, hc_low⟩ :=
    Dynamics.exists_lower_ahlfors_bound_of_naturalSelfSimilarMeasure hsim hmap hs_pos hdim
  let μ₀ := Dynamics.naturalSelfSimilarMeasure (missingDigitIFS b J) (missingDigitRatio b)
    (missingDigitDim b J)
  have _ : IsProbabilityMeasure μ₀ :=
    Dynamics.isProbabilityMeasure_naturalSelfSimilarMeasure hsim hdim
  have hnull : μ₀ (missingDigitSet b J)ᶜ = 0 := by
    rw [missingDigitSet_eq_attractor hb hJ]
    exact Dynamics.naturalSelfSimilarMeasure_attractor_compl hsim (missingDigitDim b J)
  refine ⟨max (A : ℝ) c⁻¹, hs_pos.le,
    (by exact_mod_cast hA1 : (1 : ℝ) ≤ (A : ℝ)).trans (le_max_left _ _), zero_lt_one,
    fun x r hr_pos hr_lt ↦ ?_⟩
  have hC_pos : 0 < max (A : ℝ) c⁻¹ :=
    lt_of_lt_of_le (inv_pos.mpr hc_pos) (le_max_right _ _)
  have hC_inv_le : (max (A : ℝ) c⁻¹)⁻¹ ≤ c := by
    rw [inv_le_comm₀ hC_pos hc_pos]
    exact le_max_right _ _
  have hA_le : (A : ℝ) ≤ max (A : ℝ) c⁻¹ := le_max_left _ _
  have hmeas_eq : missingDigitMeasure b J (Metric.ball x r) = μ₀ (Metric.ball (x : ℝ) r) := by
    rw [missingDigitMeasure_apply hb hJ, val_image_ball_missingDigitSet]
    change μ₀ (Metric.ball (x : ℝ) r ∩ missingDigitSet b J) = μ₀ (Metric.ball (x : ℝ) r)
    rw [show Metric.ball (x : ℝ) r ∩ missingDigitSet b J =
        Metric.ball (x : ℝ) r \ (missingDigitSet b J)ᶜ from (Set.sdiff_compl).symm,
      measure_sdiff_null hnull]
  rw [hmeas_eq]
  have hx_att : (x : ℝ) ∈ ((Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity
      hsim).attractor : Set ℝ) := by
    rw [← missingDigitSet_eq_attractor hb hJ]
    exact x.2
  have hr_pow_nn : 0 ≤ r ^ (missingDigitDim b J) := Real.rpow_nonneg hr_pos.le _
  refine ⟨?_, ?_⟩
  · have hlow_real := hc_low (x : ℝ) hx_att r ⟨hr_pos, hr_lt.le⟩
    have hlow_enn : ENNReal.ofReal (c * r ^ (missingDigitDim b J)) ≤
        μ₀ (Metric.ball (x : ℝ) r) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ₀ _), ← Measure.real_def]
      exact ENNReal.ofReal_le_ofReal hlow_real
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC_inv_le hr_pow_nn)).trans
      hlow_enn
  · have hup := hA_reg.measure_ball_le (x : ℝ) hr_pos
    have hup_eq : (A : ℝ≥0∞) * ENNReal.ofReal r ^ (missingDigitDim b J) =
        ENNReal.ofReal ((A : ℝ) * r ^ (missingDigitDim b J)) := by
      rw [ENNReal.ofReal_rpow_of_pos hr_pos, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul A.coe_nonneg]
    exact (hup.trans_eq hup_eq).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hA_le hr_pow_nn))

end AttractorAndAhlfors

/-! ### Weakly Maximal `b⁻ᵏ`-Separated Abstract Rationals on `missingDigitSet` -/

section MissingDigitRationals

/-- Level-`k` abstract rational set `P(k) = {f_w(z) : w ∈ J^k} ⊆ C(b, J)` anchored at `z`. -/
@[expose] noncomputable def missingDigitRatSet (b : ℕ) (J : Finset (Fin b))
    (z : missingDigitSet b J) (k : ℕ) : Set (missingDigitSet b J) :=
  {x | ∃ w : Dynamics.Word {d : Fin b // d ∈ J}, w.length = k ∧
    (x : ℝ) = Dynamics.wordMap (missingDigitIFS b J) w (z : ℝ)}

/-- Definitional unfolding of `missingDigitRatSet`. -/
theorem missingDigitRatSet_def (b : ℕ) (J : Finset (Fin b)) (z : missingDigitSet b J) (k : ℕ) :
    missingDigitRatSet b J z k =
      {x : missingDigitSet b J |
        ∃ w : Dynamics.Word {d : Fin b // d ∈ J}, w.length = k ∧
          (x : ℝ) = Dynamics.wordMap (missingDigitIFS b J) w (z : ℝ)} := rfl

/-- Membership characterization for `missingDigitRatSet`. -/
@[simp, grind =]
theorem mem_missingDigitRatSet_iff {b : ℕ} {J : Finset (Fin b)} {z : missingDigitSet b J}
    {k : ℕ} {x : missingDigitSet b J} :
    x ∈ missingDigitRatSet b J z k ↔
      ∃ w : Dynamics.Word {d : Fin b // d ∈ J}, w.length = k ∧
        (x : ℝ) = Dynamics.wordMap (missingDigitIFS b J) w (z : ℝ) := Iff.rfl

private lemma wordProd_missingDigitRatio (b : ℕ) {J : Finset (Fin b)}
    (w : Dynamics.Word {d : Fin b // d ∈ J}) :
    Dynamics.wordProd (missingDigitRatio b) w = ((b : ℝ)⁻¹) ^ w.length :=
  Dynamics.wordProd_const ((b : ℝ)⁻¹) w

private lemma wordMap_missingDigitIFS_mem_Icc {b : ℕ} (hb : 3 ≤ b) {J : Finset (Fin b)}
    (w : Dynamics.Word {d : Fin b // d ∈ J}) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Dynamics.wordMap (missingDigitIFS b J) w x ∈ Set.Icc (0 : ℝ) 1 := by
  induction w with
  | nil => simpa using hx
  | cons d u ih =>
    rw [Dynamics.wordMap_cons, Function.comp_apply]
    exact mapsTo_missingDigitIFS hb d ih

private lemma wordMap_missingDigitIFS_zero_bounds {b : ℕ} (hb : 3 ≤ b) {J : Finset (Fin b)}
    (w : Dynamics.Word {d : Fin b // d ∈ J}) :
    0 ≤ Dynamics.wordMap (missingDigitIFS b J) w 0 ∧
      Dynamics.wordMap (missingDigitIFS b J) w 0 ≤ 1 - ((b : ℝ)⁻¹) ^ w.length := by
  have h0 : Dynamics.wordMap (missingDigitIFS b J) w 0 ∈ Set.Icc (0 : ℝ) 1 :=
    wordMap_missingDigitIFS_mem_Icc hb w (Set.left_mem_Icc.mpr zero_le_one)
  have h1 : Dynamics.wordMap (missingDigitIFS b J) w 1 ∈ Set.Icc (0 : ℝ) 1 :=
    wordMap_missingDigitIFS_mem_Icc hb w (Set.right_mem_Icc.mpr zero_le_one)
  have haff := Dynamics.wordMap_affineSimIFS (missingDigitRatio b) (missingDigitTrans b J) w 1
  rw [← missingDigitIFS_def, wordProd_missingDigitRatio, mul_one] at haff
  exact ⟨h0.1, by linarith [h1.2]⟩

private lemma abs_wordMap_missingDigitIFS_zero_sub_le {b : ℕ} (hb : 3 ≤ b) {J : Finset (Fin b)}
    {u₁ u₂ : Dynamics.Word {d : Fin b // d ∈ J}} (hlen : u₁.length = u₂.length) :
    |Dynamics.wordMap (missingDigitIFS b J) u₁ 0 -
        Dynamics.wordMap (missingDigitIFS b J) u₂ 0| ≤
      1 - ((b : ℝ)⁻¹) ^ u₁.length := by
  obtain ⟨h1_lo, h1_hi⟩ := wordMap_missingDigitIFS_zero_bounds hb u₁
  obtain ⟨h2_lo, h2_hi⟩ := wordMap_missingDigitIFS_zero_bounds hb u₂
  rw [← hlen] at h2_hi
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma missingDigit_wordMap_sep {b : ℕ} (hb : 3 ≤ b) {J : Finset (Fin b)} (z : ℝ)
    (w₁ w₂ : Dynamics.Word {d : Fin b // d ∈ J}) (hlen : w₁.length = w₂.length)
    (hne : w₁ ≠ w₂) :
    ((b : ℝ) ^ w₁.length)⁻¹ ≤
      |Dynamics.wordMap (missingDigitIFS b J) w₁ z -
        Dynamics.wordMap (missingDigitIFS b J) w₂ z| := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => exact (hne rfl).elim
    | cons _ _ => simp at hlen
  | cons d₁ u₁ ih =>
    cases w₂ with
    | nil => simp at hlen
    | cons d₂ u₂ =>
      have hulen : u₁.length = u₂.length := Nat.succ.inj hlen
      by_cases hd : d₁ = d₂
      · subst hd
        have hune : u₁ ≠ u₂ := fun h ↦ hne (congrArg (d₁ :: ·) h)
        have hrec := ih u₂ hulen hune
        have hdist :
            |Dynamics.wordMap (missingDigitIFS b J) (d₁ :: u₁) z -
                Dynamics.wordMap (missingDigitIFS b J) (d₁ :: u₂) z| =
              (b : ℝ)⁻¹ * |Dynamics.wordMap (missingDigitIFS b J) u₁ z -
                Dynamics.wordMap (missingDigitIFS b J) u₂ z| := by
          simpa only [Dynamics.wordMap_cons, Function.comp_apply, Real.dist_eq,
            missingDigitRatio_apply] using
            (isContractingSimilarity_missingDigitIFS (J := J) hb d₁).dist_eq
              (Dynamics.wordMap (missingDigitIFS b J) u₁ z)
              (Dynamics.wordMap (missingDigitIFS b J) u₂ z)
        rw [hdist, List.length_cons, pow_succ', mul_inv]
        exact mul_le_mul_of_nonneg_left hrec (inv_nonneg.mpr hb_pos.le)
      · have hcancel :
            Dynamics.wordMap (missingDigitIFS b J) u₁ z -
              Dynamics.wordMap (missingDigitIFS b J) u₂ z =
            Dynamics.wordMap (missingDigitIFS b J) u₁ 0 -
              Dynamics.wordMap (missingDigitIFS b J) u₂ 0 := by
          have ha₁ := Dynamics.wordMap_affineSimIFS
            (missingDigitRatio b) (missingDigitTrans b J) u₁ z
          have ha₂ := Dynamics.wordMap_affineSimIFS
            (missingDigitRatio b) (missingDigitTrans b J) u₂ z
          rw [← missingDigitIFS_def, wordProd_missingDigitRatio] at ha₁ ha₂
          rw [ha₁, ha₂, hulen]
          ring
        have hdiff :
            Dynamics.wordMap (missingDigitIFS b J) (d₁ :: u₁) z -
              Dynamics.wordMap (missingDigitIFS b J) (d₂ :: u₂) z =
            (b : ℝ)⁻¹ * ((((d₁.1 : ℕ) : ℝ) - ((d₂.1 : ℕ) : ℝ)) +
              (Dynamics.wordMap (missingDigitIFS b J) u₁ 0 -
                Dynamics.wordMap (missingDigitIFS b J) u₂ 0)) := by
          rw [Dynamics.wordMap_cons, Dynamics.wordMap_cons, Function.comp_apply,
            Function.comp_apply, missingDigitIFS_apply, missingDigitIFS_apply,
            ← hcancel, div_eq_mul_inv, div_eq_mul_inv]
          ring
        have hd_val_ne : ((d₁.1 : ℕ) : ℤ) - ((d₂.1 : ℕ) : ℤ) ≠ 0 := by
          intro hsub
          exact hd (Subtype.ext (Fin.ext (by omega)))
        have hd_abs : (1 : ℝ) ≤ |((d₁.1 : ℕ) : ℝ) - ((d₂.1 : ℕ) : ℝ)| := by
          exact_mod_cast Int.one_le_abs hd_val_ne
        have hu_abs := abs_wordMap_missingDigitIFS_zero_sub_le hb hulen
        have htri :
            ((b : ℝ)⁻¹) ^ u₁.length ≤
              |(((d₁.1 : ℕ) : ℝ) - ((d₂.1 : ℕ) : ℝ)) +
                (Dynamics.wordMap (missingDigitIFS b J) u₁ 0 -
                  Dynamics.wordMap (missingDigitIFS b J) u₂ 0)| := by
          have hsub_le := abs_sub_abs_le_abs_add
            (((d₁.1 : ℕ) : ℝ) - ((d₂.1 : ℕ) : ℝ))
            (Dynamics.wordMap (missingDigitIFS b J) u₁ 0 -
              Dynamics.wordMap (missingDigitIFS b J) u₂ 0)
          linarith
        rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hb_pos), List.length_cons, pow_succ',
          mul_inv, ← inv_pow]
        exact mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hb_pos.le)

/-- For every `k : ℕ`, `missingDigitRatSet b J z k` is a weakly maximal `(b ^ k)⁻¹`-separated set
on `missingDigitSet b J` when `3 ≤ b`. -/
theorem isWeakMaximalSeparatedSet_missingDigitRatSet {b : ℕ} (hb : 3 ≤ b)
    {J : Finset (Fin b)} (z : missingDigitSet b J) (k : ℕ) :
    IsWeakMaximalSeparatedSet (((b : ℝ) ^ k)⁻¹) (missingDigitRatSet b J z k) := by
  refine ⟨?_, ?_⟩
  · rintro x₁ ⟨w₁, hw₁, hx₁⟩ x₂ ⟨w₂, hw₂, hx₂⟩ hne
    have hne_w : w₁ ≠ w₂ := fun heq ↦
      hne (Subtype.ext (by rw [hx₁, hx₂, heq]))
    rw [Subtype.dist_eq, Real.dist_eq, hx₁, hx₂, ← hw₁]
    exact missingDigit_wordMap_sep hb (z : ℝ) w₁ w₂ (hw₁.trans hw₂.symm) hne_w
  · intro x
    obtain ⟨ω, hxω⟩ := x.2
    have _ : Nonempty {d : Fin b // d ∈ J} := ⟨ω 0⟩
    let w := Dynamics.seqRestrict ω k
    let p_val := Dynamics.wordMap (missingDigitIFS b J) w (z : ℝ)
    have hp_mem : p_val ∈ missingDigitSet b J :=
      wordMap_missingDigitIFS_mem hb w z.2
    refine ⟨⟨p_val, hp_mem⟩, ⟨w, Dynamics.length_seqRestrict ω k, rfl⟩, ?_⟩
    have hx_eq : (x : ℝ) =
        Dynamics.wordMap (missingDigitIFS b J) w
          (Dynamics.simCodingMap (missingDigitIFS b J) (Dynamics.seqShift^[k] ω)) := by
      rw [← hxω, ← Dynamics.simCodingMap_seqAppendWord
        (isContractingSimilarity_missingDigitIFS (J := J) hb) w (Dynamics.seqShift^[k] ω),
        Dynamics.seqAppendWord_seqRestrict_seqShift]
    have hdist : dist p_val (x : ℝ) =
        ((b : ℝ)⁻¹) ^ k * dist (z : ℝ)
          (Dynamics.simCodingMap (missingDigitIFS b J) (Dynamics.seqShift^[k] ω)) := by
      dsimp only [p_val]
      rw [hx_eq, Dynamics.IsContractingSimilarity.dist_wordMap
        (isContractingSimilarity_missingDigitIFS (J := J) hb),
        wordProd_missingDigitRatio, Dynamics.length_seqRestrict]
    have hz_Icc : (z : ℝ) ∈ Set.Icc (0 : ℝ) 1 := missingDigitSet_subset_Icc hb J z.2
    have hy_Icc : Dynamics.simCodingMap (missingDigitIFS b J) (Dynamics.seqShift^[k] ω) ∈
        Set.Icc (0 : ℝ) 1 :=
      missingDigitSet_subset_Icc hb J ⟨Dynamics.seqShift^[k] ω, rfl⟩
    have hdist_le1 :
        dist (z : ℝ) (Dynamics.simCodingMap (missingDigitIFS b J) (Dynamics.seqShift^[k] ω)) ≤
          1 := by
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [hz_Icc.1, hy_Icc.2], by linarith [hz_Icc.2, hy_Icc.1]⟩
    rw [Subtype.dist_eq, hdist, ← inv_pow]
    exact mul_le_of_le_one_right (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg b)) k) hdist_le1

/-- `missingDigitRatSet b J z` with weights `β k = b ^ k` is a weak abstract rational system on
`missingDigitSet b J` whenever `3 ≤ b`. -/
theorem isWeakAbstractRationalSystem_missingDigitRatSet {b : ℕ} (hb : 3 ≤ b)
    {J : Finset (Fin b)} (z : missingDigitSet b J) :
    IsWeakAbstractRationalSystem (fun k : ℕ ↦ (b : ℝ) ^ k) (missingDigitRatSet b J z) :=
  ⟨fun k ↦ pow_pos (by exact_mod_cast (by omega : 0 < b)) k,
    fun k ↦ isWeakMaximalSeparatedSet_missingDigitRatSet hb z k⟩

end MissingDigitRationals

/-! ### Missing-Digit Liminf Approximation Sets and Sharp Nesting Lemma -/

section MissingDigitLiminfSets

/-- Missing-digit liminf approximation set `W_{C(b, J)}^S(τ, z)` on `missingDigitSet b J`. -/
@[expose] noncomputable def missingDigitLiminfApproxSet (b : ℕ) (J : Finset (Fin b))
    (S : ℕ → ℕ) (τ : ℝ) (z : missingDigitSet b J) : Set (missingDigitSet b J) :=
  {x | ∀ j : ℕ, ∃ w : Dynamics.Word {d : Fin b // d ∈ J}, w.length = S j ∧
    dist (x : ℝ) (Dynamics.wordMap (missingDigitIFS b J) w (z : ℝ)) < ((b : ℝ) ^ S j) ^ (-τ)}

/-- Definitional unfolding of `missingDigitLiminfApproxSet`. -/
theorem missingDigitLiminfApproxSet_def (b : ℕ) (J : Finset (Fin b)) (S : ℕ → ℕ)
    (τ : ℝ) (z : missingDigitSet b J) :
    missingDigitLiminfApproxSet b J S τ z =
      {x : missingDigitSet b J |
        ∀ j : ℕ, ∃ w : Dynamics.Word {d : Fin b // d ∈ J}, w.length = S j ∧
          dist (x : ℝ) (Dynamics.wordMap (missingDigitIFS b J) w (z : ℝ)) <
            ((b : ℝ) ^ S j) ^ (-τ)} := rfl

/-- Membership characterization for `missingDigitLiminfApproxSet`. -/
@[simp, grind =]
theorem mem_missingDigitLiminfApproxSet_iff {b : ℕ} {J : Finset (Fin b)} {S : ℕ → ℕ}
    {τ : ℝ} {z x : missingDigitSet b J} :
    x ∈ missingDigitLiminfApproxSet b J S τ z ↔
      ∀ j : ℕ, ∃ w : Dynamics.Word {d : Fin b // d ∈ J}, w.length = S j ∧
        dist (x : ℝ) (Dynamics.wordMap (missingDigitIFS b J) w (z : ℝ)) <
          ((b : ℝ) ^ S j) ^ (-τ) := Iff.rfl

/-- Eventually-liminf missing-digit approximation set on `missingDigitSet b J`. -/
@[expose] noncomputable def eventuallyMissingDigitLiminfApproxSet (b : ℕ) (J : Finset (Fin b))
    (S : ℕ → ℕ) (τ : ℝ) (z : missingDigitSet b J) : Set (missingDigitSet b J) :=
  {x | ∀ᶠ j in Filter.atTop, ∃ w : Dynamics.Word {d : Fin b // d ∈ J}, w.length = S j ∧
    dist (x : ℝ) (Dynamics.wordMap (missingDigitIFS b J) w (z : ℝ)) < ((b : ℝ) ^ S j) ^ (-τ)}

/-- Definitional unfolding of `eventuallyMissingDigitLiminfApproxSet`. -/
theorem eventuallyMissingDigitLiminfApproxSet_def (b : ℕ) (J : Finset (Fin b)) (S : ℕ → ℕ)
    (τ : ℝ) (z : missingDigitSet b J) :
    eventuallyMissingDigitLiminfApproxSet b J S τ z =
      {x : missingDigitSet b J |
        ∀ᶠ j in Filter.atTop, ∃ w : Dynamics.Word {d : Fin b // d ∈ J}, w.length = S j ∧
          dist (x : ℝ) (Dynamics.wordMap (missingDigitIFS b J) w (z : ℝ)) <
            ((b : ℝ) ^ S j) ^ (-τ)} := rfl

/-- Membership characterization for `eventuallyMissingDigitLiminfApproxSet`. -/
@[simp, grind =]
theorem mem_eventuallyMissingDigitLiminfApproxSet_iff {b : ℕ} {J : Finset (Fin b)}
    {S : ℕ → ℕ} {τ : ℝ} {z x : missingDigitSet b J} :
    x ∈ eventuallyMissingDigitLiminfApproxSet b J S τ z ↔
      ∀ᶠ j in Filter.atTop, ∃ w : Dynamics.Word {d : Fin b // d ∈ J}, w.length = S j ∧
        dist (x : ℝ) (Dynamics.wordMap (missingDigitIFS b J) w (z : ℝ)) <
          ((b : ℝ) ^ S j) ^ (-τ) := Iff.rfl

/-- Inclusion `missingDigitLiminfApproxSet ⊆ eventuallyMissingDigitLiminfApproxSet`. -/
theorem missingDigitLiminfApproxSet_subset_eventuallyMissingDigitLiminfApproxSet
    (b : ℕ) (J : Finset (Fin b)) (S : ℕ → ℕ) (τ : ℝ) (z : missingDigitSet b J) :
    missingDigitLiminfApproxSet b J S τ z ⊆
      eventuallyMissingDigitLiminfApproxSet b J S τ z :=
  fun _ hx ↦ Filter.Eventually.of_forall (mem_missingDigitLiminfApproxSet_iff.mp hx)

private lemma isometry_constUnit_missingDigitSet (b : ℕ) (J : Finset (Fin b)) :
    Isometry (fun x : missingDigitSet b J ↦ fun _ : Unit ↦ x) :=
  Isometry.of_dist_eq fun x₁ x₂ ↦
    le_antisymm ((dist_pi_le_iff dist_nonneg).mpr fun _ ↦ le_rfl)
      (dist_le_pi_dist (fun _ : Unit ↦ x₁) (fun _ : Unit ↦ x₂) ())

private lemma mem_coordLayer_missingDigitRatSet_iff {b : ℕ} (hb : 3 ≤ b)
    {J : Finset (Fin b)} {z x : missingDigitSet b J} {k : ℕ} {τ : ℝ} :
    x ∈ coordLayer (fun m : ℕ ↦ (b : ℝ) ^ m) (missingDigitRatSet b J z) k τ ↔
      ∃ w : Dynamics.Word {d : Fin b // d ∈ J}, w.length = k ∧
        dist (x : ℝ) (Dynamics.wordMap (missingDigitIFS b J) w (z : ℝ)) <
          ((b : ℝ) ^ k) ^ (-τ) := by
  rw [mem_coordLayer_iff]
  constructor
  · rintro ⟨p, ⟨w, hw, hp⟩, hdist⟩
    rw [Subtype.dist_eq, hp] at hdist
    exact ⟨w, hw, hdist⟩
  · rintro ⟨w, hw, hdist⟩
    refine ⟨⟨Dynamics.wordMap (missingDigitIFS b J) w (z : ℝ),
        wordMap_missingDigitIFS_mem hb w z.2⟩,
      ⟨w, hw, rfl⟩, ?_⟩
    rwa [Subtype.dist_eq]

/-- Isometric identification of `missingDigitLiminfApproxSet` with the `Unit`-indexed
`liminfApproxSet` for `missingDigitRatSet`. -/
theorem image_missingDigitLiminfApproxSet_eq_liminfApproxSet {b : ℕ} (hb : 3 ≤ b)
    (J : Finset (Fin b)) (S : ℕ → ℕ) (τ : ℝ) (z : missingDigitSet b J) :
    (fun x : missingDigitSet b J ↦ fun _ : Unit ↦ x) ''
        missingDigitLiminfApproxSet b J S τ z =
      liminfApproxSet (fun m : ℕ ↦ (b : ℝ) ^ m) (fun _ : Unit ↦ missingDigitRatSet b J z)
        S (fun _ : Unit ↦ τ) := by
  ext y
  simp only [Set.mem_image, mem_missingDigitLiminfApproxSet_iff, mem_liminfApproxSet_iff,
    mem_prodLayer_iff, mem_coordLayer_missingDigitRatSet_iff hb]
  constructor
  · rintro ⟨x, hx, rfl⟩ j _
    exact hx j
  · intro hy
    refine ⟨y (), fun j ↦ hy j (), ?_⟩
    ext u
    cases u
    rfl

/-- Isometric identification of `eventuallyMissingDigitLiminfApproxSet` with the `Unit`-indexed
`eventuallyLiminfApproxSet` for `missingDigitRatSet`. -/
theorem image_eventuallyMissingDigitLiminfApproxSet_eq_eventuallyLiminfApproxSet
    {b : ℕ} (hb : 3 ≤ b) (J : Finset (Fin b)) (S : ℕ → ℕ) (τ : ℝ)
    (z : missingDigitSet b J) :
    (fun x : missingDigitSet b J ↦ fun _ : Unit ↦ x) ''
        eventuallyMissingDigitLiminfApproxSet b J S τ z =
      eventuallyLiminfApproxSet (fun m : ℕ ↦ (b : ℝ) ^ m)
        (fun _ : Unit ↦ missingDigitRatSet b J z) S (fun _ : Unit ↦ τ) := by
  ext y
  simp only [Set.mem_image, mem_eventuallyMissingDigitLiminfApproxSet_iff,
    mem_eventuallyLiminfApproxSet_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    filter_upwards [hx] with j hj
    exact mem_prodLayer_iff.mpr fun _ ↦ (mem_coordLayer_missingDigitRatSet_iff hb).mpr hj
  · intro hy
    refine ⟨y (), ?_, by ext u; cases u; rfl⟩
    filter_upwards [hy] with j hj
    exact (mem_coordLayer_missingDigitRatSet_iff hb).mp ((mem_prodLayer_iff.mp hj) ())

private lemma missingDigit_nested_radius_lt {b m s₁ s₂ : ℕ} {τ : ℝ} (hb : 3 ≤ b)
    (hm : 1 ≤ m) (hs₂ : s₂ = s₁ + m) (hτ : 1 < τ) (hstep : (s₁ : ℝ) * τ < (s₂ : ℝ)) :
    ((b : ℝ) ^ s₂)⁻¹ * (1 - ((b : ℝ) ^ m)⁻¹) + ((b : ℝ) ^ s₂) ^ (-τ) <
      ((b : ℝ) ^ s₁) ^ (-τ) := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hb_pos : (0 : ℝ) < (b : ℝ) := zero_lt_one.trans hb1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let δ : ℝ := (s₂ : ℝ) - (s₁ : ℝ) * τ
  have hδ_pos : 0 < δ := sub_pos.mpr hstep
  have hs₂_real : (s₂ : ℝ) = (s₁ : ℝ) + (m : ℝ) := by exact_mod_cast hs₂
  have hbase_pos : 0 < (b : ℝ) ^ (-((s₁ : ℝ) * τ)) := Real.rpow_pos_of_pos hb_pos _
  have hb_neg_δ_lt : (b : ℝ) ^ (-δ) < 1 := by
    rw [Real.rpow_neg hb_pos.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hb1 hδ_pos)
  have hb_neg_m_lt : (b : ℝ) ^ (-(m : ℝ)) < 1 := by
    rw [Real.rpow_neg hb_pos.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hb1 hm_pos)
  have hb_neg_δ_pos : 0 < (b : ℝ) ^ (-δ) := Real.rpow_pos_of_pos hb_pos _
  have hmτ_le : (b : ℝ) ^ (-(m : ℝ) * τ) ≤ (b : ℝ) ^ (-(m : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hb1.le (by nlinarith)
  have hfact_lt :
      ((b : ℝ) ^ (-δ) - (b : ℝ) ^ (-δ) * (b : ℝ) ^ (-(m : ℝ))) +
        (b : ℝ) ^ (-(m : ℝ) * τ) < 1 := by
    have h1 : (b : ℝ) ^ (-δ) - (b : ℝ) ^ (-δ) * (b : ℝ) ^ (-(m : ℝ)) + (b : ℝ) ^ (-(m : ℝ)) =
        1 - (1 - (b : ℝ) ^ (-δ)) * (1 - (b : ℝ) ^ (-(m : ℝ))) := by ring
    have hprod_pos : 0 < (1 - (b : ℝ) ^ (-δ)) * (1 - (b : ℝ) ^ (-(m : ℝ))) :=
      mul_pos (sub_pos.mpr hb_neg_δ_lt) (sub_pos.mpr hb_neg_m_lt)
    linarith
  have hterm1 :
      ((b : ℝ) ^ s₂)⁻¹ * (1 - ((b : ℝ) ^ m)⁻¹) =
        (b : ℝ) ^ (-((s₁ : ℝ) * τ)) *
          ((b : ℝ) ^ (-δ) - (b : ℝ) ^ (-δ) * (b : ℝ) ^ (-(m : ℝ))) := by
    have heq1 : (b : ℝ) ^ (-(s₂ : ℝ)) = (b : ℝ) ^ (-((s₁ : ℝ) * τ)) * (b : ℝ) ^ (-δ) := by
      rw [← Real.rpow_add hb_pos]
      congr 1
      dsimp only [δ]
      ring
    rw [← Real.rpow_natCast (b : ℝ) s₂, ← Real.rpow_neg hb_pos.le,
      ← Real.rpow_natCast (b : ℝ) m, ← Real.rpow_neg hb_pos.le,
      mul_sub, mul_one, heq1]
    ring
  have hterm2 :
      ((b : ℝ) ^ s₂) ^ (-τ) = (b : ℝ) ^ (-((s₁ : ℝ) * τ)) * (b : ℝ) ^ (-(m : ℝ) * τ) := by
    rw [← Real.rpow_natCast (b : ℝ) s₂, ← Real.rpow_mul hb_pos.le, ← Real.rpow_add hb_pos]
    congr 1
    rw [hs₂_real]
    ring
  have hrhs :
      ((b : ℝ) ^ s₁) ^ (-τ) = (b : ℝ) ^ (-((s₁ : ℝ) * τ)) * 1 := by
    rw [mul_one, ← Real.rpow_natCast (b : ℝ) s₁, ← Real.rpow_mul hb_pos.le]
    congr 1
    ring
  rw [hterm1, hterm2, hrhs, ← mul_add]
  exact mul_lt_mul_of_pos_left hfact_lt hbase_pos

/-- **Sharp Nesting Lemma**: given a coding sequence `ω` for `z`, appending the prefix
`seqRestrict ω (s₂ - s₁)` to any word `w₁` of length `s₁` yields a word `w₂` of length `s₂`
whose `b^{-s₂ τ}`-ball around `f_{w₂}(z)` is strictly contained inside the `b^{-s₁ τ}`-ball
around `f_{w₁}(z)`, unconditionally whenever `s₁ < s₂`, `1 < τ`, and `s₁ * τ < s₂`. -/
theorem missingDigit_nested_ball_step {b : ℕ} (hb : 3 ≤ b) {J : Finset (Fin b)}
    {z : missingDigitSet b J} {ω : ℕ → {d : Fin b // d ∈ J}}
    (hzω : Dynamics.simCodingMap (missingDigitIFS b J) ω = (z : ℝ))
    {s₁ s₂ : ℕ} (hs : s₁ < s₂) {τ : ℝ} (hτ : 1 < τ) (hstep : (s₁ : ℝ) * τ < (s₂ : ℝ))
    (w₁ : Dynamics.Word {d : Fin b // d ∈ J}) (hw₁ : w₁.length = s₁) :
    let m := s₂ - s₁
    let w₂ := w₁ ++ Dynamics.seqRestrict ω m
    let p₁ : missingDigitSet b J :=
      ⟨Dynamics.wordMap (missingDigitIFS b J) w₁ (z : ℝ),
        wordMap_missingDigitIFS_mem hb w₁ z.2⟩
    let p₂ : missingDigitSet b J :=
      ⟨Dynamics.wordMap (missingDigitIFS b J) w₂ (z : ℝ),
        wordMap_missingDigitIFS_mem hb w₂ z.2⟩
    w₂.length = s₂ ∧
      p₂ ∈ missingDigitRatSet b J z s₂ ∧
      Metric.ball p₂ (((b : ℝ) ^ s₂) ^ (-τ)) ⊆ Metric.ball p₁ (((b : ℝ) ^ s₁) ^ (-τ)) := by
  intro m w₂ p₁ p₂
  have hm_pos : 1 ≤ m := Nat.sub_pos_of_lt hs
  have hs₂_eq : s₂ = s₁ + m := (Nat.add_sub_of_le hs.le).symm
  have hw₂_len : w₂.length = s₂ := by
    dsimp only [w₂, m]
    rw [List.length_append, hw₁, Dynamics.length_seqRestrict]
    omega
  refine ⟨hw₂_len, ⟨w₂, hw₂_len, rfl⟩, fun x hx ↦ ?_⟩
  rw [Metric.mem_ball] at hx ⊢
  let v := Dynamics.seqRestrict ω m
  have _ : Nonempty {d : Fin b // d ∈ J} := ⟨ω 0⟩
  let y := Dynamics.simCodingMap (missingDigitIFS b J) (Dynamics.seqShift^[m] ω)
  have hy_Icc : y ∈ Set.Icc (0 : ℝ) 1 :=
    missingDigitSet_subset_Icc hb J ⟨Dynamics.seqShift^[m] ω, rfl⟩
  have hz_eq_v : (z : ℝ) = Dynamics.wordMap (missingDigitIFS b J) v y := by
    rw [← hzω, ← Dynamics.simCodingMap_seqAppendWord
      (isContractingSimilarity_missingDigitIFS (J := J) hb) v (Dynamics.seqShift^[m] ω),
      Dynamics.seqAppendWord_seqRestrict_seqShift]
  have hyz_sub : y - (z : ℝ) =
      (1 - ((b : ℝ)⁻¹) ^ m) * y - Dynamics.wordMap (missingDigitIFS b J) v 0 := by
    have haff := Dynamics.wordMap_affineSimIFS (missingDigitRatio b) (missingDigitTrans b J) v y
    rw [← missingDigitIFS_def, wordProd_missingDigitRatio,
      Dynamics.length_seqRestrict] at haff
    rw [hz_eq_v, haff]
    ring
  have h1m_nn : 0 ≤ 1 - ((b : ℝ)⁻¹) ^ m := by
    have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
    have hinv_le1 : (b : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb_ge1
    have hpow_le1 : ((b : ℝ)⁻¹) ^ m ≤ 1 :=
      pow_le_one₀ (inv_nonneg.mpr (Nat.cast_nonneg b)) hinv_le1
    linarith
  have hv0 := wordMap_missingDigitIFS_zero_bounds hb v
  rw [Dynamics.length_seqRestrict] at hv0
  have hyz_dist : dist y (z : ℝ) ≤ 1 - ((b : ℝ)⁻¹) ^ m := by
    rw [Real.dist_eq, hyz_sub, abs_le]
    have hprod_le : (1 - ((b : ℝ)⁻¹) ^ m) * y ≤ 1 - ((b : ℝ)⁻¹) ^ m :=
      mul_le_of_le_one_right h1m_nn hy_Icc.2
    have hprod_nn : 0 ≤ (1 - ((b : ℝ)⁻¹) ^ m) * y := mul_nonneg h1m_nn hy_Icc.1
    exact ⟨by linarith [hv0.2], by linarith [hv0.1]⟩
  have hp₁_eq : (p₁ : ℝ) = Dynamics.wordMap (missingDigitIFS b J) w₂ y := by
    dsimp only [p₁, w₂]
    rw [hz_eq_v, Dynamics.wordMap_append, Function.comp_apply]
  have hp_dist : dist p₂ p₁ ≤ ((b : ℝ) ^ s₂)⁻¹ * (1 - ((b : ℝ) ^ m)⁻¹) := by
    rw [Subtype.dist_eq, hp₁_eq]
    dsimp only [p₂]
    rw [Dynamics.IsContractingSimilarity.dist_wordMap
      (isContractingSimilarity_missingDigitIFS (J := J) hb),
      wordProd_missingDigitRatio, hw₂_len, inv_pow, ← inv_pow (b : ℝ) m]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [dist_comm] using hyz_dist)
      (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg b) s₂))
  have hrad_lt := missingDigit_nested_radius_lt hb hm_pos hs₂_eq hτ hstep
  linarith [dist_triangle x p₂ p₁]

/-- Existence of a nested seed ball at every level `j₁ : ℕ` contained in all preceding layers
`0 ≤ j < j₁`, assuming `S j < S (j + 1)`, `1 < τ`, and `(S j : ℝ) * τ < (S (j + 1) : ℝ)` for
all `j : ℕ`. -/
theorem forall_seed_missingDigitRatSet {b : ℕ} (hb : 3 ≤ b) {J : Finset (Fin b)}
    (hJ : J.Nonempty) (z : missingDigitSet b J) {S : ℕ → ℕ} {τ : ℝ} (hτ : 1 < τ)
    (hS_mono : ∀ j, S j < S (j + 1)) (hstep : ∀ j, (S j : ℝ) * τ < (S (j + 1) : ℝ)) :
    ∀ j₁ : ℕ, ∃ p₀ : missingDigitSet b J, p₀ ∈ missingDigitRatSet b J z (S j₁) ∧
      Metric.ball p₀ (((b : ℝ) ^ S j₁) ^ (-τ)) ⊆
        ⋂ j ∈ Finset.range j₁,
          coordLayer (fun k : ℕ ↦ (b : ℝ) ^ k) (missingDigitRatSet b J z) (S j) τ := by
  obtain ⟨ω, hzω⟩ := z.2
  have hchain : ∀ j₁ : ℕ, ∃ w : Dynamics.Word {d : Fin b // d ∈ J},
      w.length = S j₁ ∧
      Metric.ball
          (⟨Dynamics.wordMap (missingDigitIFS b J) w (z : ℝ),
            wordMap_missingDigitIFS_mem hb w z.2⟩ : missingDigitSet b J)
          (((b : ℝ) ^ S j₁) ^ (-τ)) ⊆
        ⋂ j ∈ Finset.range j₁,
          coordLayer (fun k : ℕ ↦ (b : ℝ) ^ k) (missingDigitRatSet b J z) (S j) τ := by
    intro j₁
    induction j₁ with
    | zero =>
      let d₀ : {d : Fin b // d ∈ J} := ⟨hJ.choose, hJ.choose_spec⟩
      refine ⟨List.replicate (S 0) d₀, List.length_replicate, fun x _ ↦ ?_⟩
      simp
    | succ j ih =>
      obtain ⟨w, hw_len, hw_ball⟩ := ih
      have hnest := missingDigit_nested_ball_step hb hzω (hS_mono j) hτ (hstep j) w hw_len
      refine ⟨w ++ Dynamics.seqRestrict ω (S (j + 1) - S j), hnest.1, fun x hx ↦ ?_⟩
      rw [Set.mem_iInter₂]
      intro k hk
      have hx_prev := hnest.2.2 hx
      rw [Finset.mem_range, Nat.lt_succ_iff_lt_or_eq] at hk
      rcases hk with hk_lt | rfl
      · exact Set.mem_iInter₂.mp (hw_ball hx_prev) k (Finset.mem_range.mpr hk_lt)
      · exact mem_coordLayer_iff.mpr
          ⟨⟨Dynamics.wordMap (missingDigitIFS b J) w (z : ℝ),
            wordMap_missingDigitIFS_mem hb w z.2⟩,
          ⟨w, hw_len, rfl⟩, Metric.mem_ball.mp hx_prev⟩
  intro j₁
  obtain ⟨w, hw_len, hw_ball⟩ := hchain j₁
  exact ⟨⟨Dynamics.wordMap (missingDigitIFS b J) w (z : ℝ),
    wordMap_missingDigitIFS_mem hb w z.2⟩, ⟨w, hw_len, rfl⟩, hw_ball⟩

end MissingDigitLiminfSets

/-! ### Exact Hausdorff Dimension Theorems for Missing-Digit Sets -/

section MissingDigitDimensionTheorems

private lemma growthRatio_missingDigitPow_eq {b : ℕ} (hb : 3 ≤ b) (S : ℕ → ℕ) (j : ℕ) :
    growthRatio (fun k ↦ (b : ℝ) ^ S k) j = (S (j + 1) : ℝ) / (S j : ℝ) := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hlogb : Real.log (b : ℝ) ≠ 0 := (Real.log_pos hb1).ne'
  rw [growthRatio_def, Real.log_pow, Real.log_pow, mul_div_mul_right _ _ hlogb]

/-- Simplification of `cumLogRatio (fun j ↦ (b : ℝ) ^ S j)` to the exponent ratio
`(∑ i ∈ Finset.range j, (S i : ℝ)) / (S j : ℝ)` whenever `3 ≤ b`. -/
theorem cumLogRatio_missingDigitPow_eq {b : ℕ} (hb : 3 ≤ b) (S : ℕ → ℕ) (j : ℕ) :
    cumLogRatio (fun k ↦ (b : ℝ) ^ S k) j =
      (∑ i ∈ Finset.range j, (S i : ℝ)) / (S j : ℝ) := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hlogb : Real.log (b : ℝ) ≠ 0 := (Real.log_pos hb1).ne'
  rw [cumLogRatio_def]
  simp_rw [Real.log_pow]
  rw [← Finset.sum_mul, mul_div_mul_right _ _ hlogb]

/-- Equality of `Filter.limsup` between `cumLogRatio (fun j ↦ (b : ℝ) ^ S j)` and the
exponent cumulative ratio `(∑ i ∈ Finset.range j, (S i : ℝ)) / (S j : ℝ)` whenever `3 ≤ b`. -/
theorem limsup_cumLogRatio_missingDigitPow_eq {b : ℕ} (hb : 3 ≤ b) (S : ℕ → ℕ) :
    Filter.limsup (cumLogRatio (fun j ↦ (b : ℝ) ^ S j)) Filter.atTop =
      Filter.limsup (fun j ↦ (∑ i ∈ Finset.range j, (S i : ℝ)) / (S j : ℝ)) Filter.atTop :=
  Filter.limsup_congr (Filter.Eventually.of_forall (cumLogRatio_missingDigitPow_eq hb S))

private lemma seq_pos_and_step_of_ratio_ge {S : ℕ → ℕ} {h_S τ : ℝ}
    (hS₀ : 1 ≤ S 0) (hh_gt : 1 < h_S) (hτ_lt : τ < h_S)
    (hgrow : ∀ j, h_S ≤ (S (j + 1) : ℝ) / (S j : ℝ)) :
    ∀ j : ℕ, 1 ≤ S j ∧ S j < S (j + 1) ∧ (S j : ℝ) * τ < (S (j + 1) : ℝ) := by
  have hpos : ∀ j : ℕ, 1 ≤ S j := fun j ↦ by
    induction j with
    | zero => exact hS₀
    | succ j ih =>
      have hj_pos : (0 : ℝ) < (S j : ℝ) := Nat.cast_pos.mpr ih
      have hmul : h_S * (S j : ℝ) ≤ (S (j + 1) : ℝ) := (le_div_iff₀ hj_pos).mp (hgrow j)
      have hlt : (S j : ℝ) < (S (j + 1) : ℝ) := by nlinarith
      exact_mod_cast (by linarith [(by exact_mod_cast ih : (1 : ℝ) ≤ (S j : ℝ))] :
        (1 : ℝ) < (S (j + 1) : ℝ)).le
  intro j
  have hj_pos : (0 : ℝ) < (S j : ℝ) := Nat.cast_pos.mpr (hpos j)
  have hmul : h_S * (S j : ℝ) ≤ (S (j + 1) : ℝ) := (le_div_iff₀ hj_pos).mp (hgrow j)
  have hstep : (S j : ℝ) * τ < (S (j + 1) : ℝ) := by nlinarith
  have hlt_nat : S j < S (j + 1) := by
    exact_mod_cast (by nlinarith : (S j : ℝ) < (S (j + 1) : ℝ))
  exact ⟨hpos j, hlt_nat, hstep⟩

/-- Exact Hausdorff dimension of `missingDigitLiminfApproxSet b J S τ z` in `missingDigitSet b J`
for `3 ≤ b`, `2 ≤ J.card`, `z : missingDigitSet b J`, `1 ≤ S 0`, `1 < τ < h_S`, and
`h_S ≤ S (j + 1) / S j` for all `j`, where
`α_S = Filter.limsup (cumLogRatio (fun j ↦ (b : ℝ) ^ (S j))) Filter.atTop`. -/
theorem dimH_missingDigitLiminfApproxSet_eq
    {b : ℕ} (hb : 3 ≤ b) {J : Finset (Fin b)} (hJ2 : 2 ≤ J.card)
    (z : missingDigitSet b J) {S : ℕ → ℕ} {τ h_S : ℝ}
    (hS₀ : 1 ≤ S 0) (hτ_gt : 1 < τ) (hτ_lt : τ < h_S)
    (hgrow : ∀ j, h_S ≤ (S (j + 1) : ℝ) / (S j : ℝ)) :
    dimH (missingDigitLiminfApproxSet b J S τ z) =
      ENNReal.ofReal ((missingDigitDim b J / τ) *
        (1 - Filter.limsup (cumLogRatio (fun j ↦ (b : ℝ) ^ (S j))) Filter.atTop *
          (τ - 1))) := by
  have hJ : J.Nonempty := Finset.card_pos.mp (by omega)
  have _ : CompleteSpace (missingDigitSet b J) := completeSpace_missingDigitSet hb hJ
  obtain ⟨C, hreg⟩ := isOpenBallAhlforsRegularWith_missingDigitMeasure hb hJ2
  have hh_gt : 1 < h_S := hτ_gt.trans hτ_lt
  have hseq := seq_pos_and_step_of_ratio_ge hS₀ hh_gt hτ_lt hgrow
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  let β : ℕ → ℝ := fun k ↦ (b : ℝ) ^ k
  let P : Unit → ℕ → Set (missingDigitSet b J) := fun _ ↦ missingDigitRatSet b J z
  have hβ_one : ∀ᶠ j in Filter.atTop, 1 < β (S j) := Filter.Eventually.of_forall fun j ↦
    one_lt_pow₀ hb1 (Nat.pos_iff_ne_zero.mp (hseq j).1)
  have hP_weak : ∀ᶠ j in Filter.atTop, ∀ i : Unit,
      IsWeakMaximalSeparatedSet (β (S j))⁻¹ (P i (S j)) :=
    Filter.Eventually.of_forall fun j _ ↦ isWeakMaximalSeparatedSet_missingDigitRatSet hb z (S j)
  have hgrowth : ∀ h' < h_S, 1 < h' → ∀ᶠ j in Filter.atTop, h' ≤ growthRatio (β ∘ S) j :=
    fun h' hh' _ ↦ Filter.Eventually.of_forall fun j ↦ by
      change h' ≤ growthRatio (fun k ↦ (b : ℝ) ^ S k) j
      rw [growthRatio_missingDigitPow_eq hb S j]
      exact hh'.le.trans (hgrow j)
  have hseed : ∃ᶠ j₁ in Filter.atTop, ∃ p₀ : Unit → missingDigitSet b J,
      (∀ i, p₀ i ∈ P i (S j₁)) ∧
        Set.univ.pi (fun i ↦ Metric.ball (p₀ i) ((β (S j₁)) ^ (-τ))) ⊆
          ⋂ j ∈ Finset.range j₁, prodLayer β P (S j) (fun _ ↦ τ) := by
    refine Filter.Frequently.of_forall fun j₁ ↦ ?_
    obtain ⟨p₀, hp₀_mem, hp₀_ball⟩ := forall_seed_missingDigitRatSet hb hJ z hτ_gt
      (fun j ↦ (hseq j).2.1) (fun j ↦ (hseq j).2.2) j₁
    refine ⟨fun _ ↦ p₀, fun _ ↦ hp₀_mem, fun x hx ↦ Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
    rw [mem_prodLayer_iff]
    intro _
    exact Set.mem_iInter₂.mp (hp₀_ball (hx () (Set.mem_univ ()))) j hj
  have hmain := dimH_liminfApproxSet_eq_of_isWeakMaximal_of_seed
    (ι := Unit) (𝒩 := ℕ) (F := fun _ ↦ missingDigitSet b J)
    (fun _ ↦ totallyBounded_missingDigitSet hb hJ)
    (μ := fun _ ↦ missingDigitMeasure b J) (δ := fun _ ↦ missingDigitDim b J)
    (C := fun _ ↦ C) (r₀ := fun _ ↦ 1) (fun _ ↦ hreg)
    hβ_one hP_weak (fun _ ↦ hτ_gt) (fun _ ↦ hτ_lt) hgrowth hseed
  rw [← (isometry_constUnit_missingDigitSet b J).dimH_image
      (missingDigitLiminfApproxSet b J S τ z),
    image_missingDigitLiminfApproxSet_eq_liminfApproxSet hb J S τ z, hmain,
    liminfDimFormula_unique]
  rfl

/-- Ambient `ℝ` Hausdorff dimension of `Subtype.val '' missingDigitLiminfApproxSet b J S τ z`
equals `ENNReal.ofReal ((missingDigitDim b J / τ) * (1 - α_S * (τ - 1)))`. -/
theorem dimH_image_missingDigitLiminfApproxSet_eq
    {b : ℕ} (hb : 3 ≤ b) {J : Finset (Fin b)} (hJ2 : 2 ≤ J.card)
    (z : missingDigitSet b J) {S : ℕ → ℕ} {τ h_S : ℝ}
    (hS₀ : 1 ≤ S 0) (hτ_gt : 1 < τ) (hτ_lt : τ < h_S)
    (hgrow : ∀ j, h_S ≤ (S (j + 1) : ℝ) / (S j : ℝ)) :
    dimH (Subtype.val '' missingDigitLiminfApproxSet b J S τ z) =
      ENNReal.ofReal ((missingDigitDim b J / τ) *
        (1 - Filter.limsup (cumLogRatio (fun j ↦ (b : ℝ) ^ (S j))) Filter.atTop *
          (τ - 1))) := by
  have hisom : Isometry (Subtype.val : missingDigitSet b J → ℝ) :=
    Isometry.of_dist_eq fun _ _ ↦ rfl
  rw [hisom.dimH_image]
  exact dimH_missingDigitLiminfApproxSet_eq hb hJ2 z hS₀ hτ_gt hτ_lt hgrow

/-- Eventual missing-digit Hausdorff dimension equality under `∀ᶠ j in Filter.atTop, 1 ≤ S j`
and `h_S ≤ Filter.liminf (fun j ↦ (S (j + 1) : ℝ) / (S j : ℝ)) Filter.atTop`. -/
theorem dimH_eventuallyMissingDigitLiminfApproxSet_eq
    {b : ℕ} (hb : 3 ≤ b) {J : Finset (Fin b)} (hJ2 : 2 ≤ J.card)
    (z : missingDigitSet b J) {S : ℕ → ℕ} {τ h_S : ℝ}
    (hS_pos : ∀ᶠ j in Filter.atTop, 1 ≤ S j)
    (hτ_gt : 1 < τ) (hτ_lt : τ < h_S)
    (hlim : h_S ≤ Filter.liminf (fun j ↦ (S (j + 1) : ℝ) / (S j : ℝ)) Filter.atTop) :
    dimH (eventuallyMissingDigitLiminfApproxSet b J S τ z) =
      ENNReal.ofReal ((missingDigitDim b J / τ) *
        (1 - Filter.limsup (cumLogRatio (fun j ↦ (b : ℝ) ^ (S j))) Filter.atTop *
          (τ - 1))) := by
  have hJ : J.Nonempty := Finset.card_pos.mp (by omega)
  have _ : CompleteSpace (missingDigitSet b J) := completeSpace_missingDigitSet hb hJ
  have _ : Nonempty (missingDigitSet b J) := ⟨z⟩
  obtain ⟨C, hreg⟩ := isOpenBallAhlforsRegularWith_missingDigitMeasure hb hJ2
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  let β : ℕ → ℝ := fun k ↦ (b : ℝ) ^ k
  let P : Unit → ℕ → Set (missingDigitSet b J) := fun _ ↦ missingDigitRatSet b J z
  have hβ_one : ∀ᶠ j in Filter.atTop, 1 < β (S j) :=
    hS_pos.mono fun _ hj ↦ one_lt_pow₀ hb1 (Nat.pos_iff_ne_zero.mp hj)
  have hP_weak : ∀ᶠ j in Filter.atTop, ∀ i : Unit,
      IsWeakMaximalSeparatedSet (β (S j))⁻¹ (P i (S j)) :=
    Filter.Eventually.of_forall fun j _ ↦ isWeakMaximalSeparatedSet_missingDigitRatSet hb z (S j)
  have hbdd_ratio :
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun j ↦ (S (j + 1) : ℝ) / (S j : ℝ)) :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun j ↦
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))⟩
  have hgrowth : ∀ h' < h_S, 1 < h' → ∀ᶠ j in Filter.atTop, h' ≤ growthRatio (β ∘ S) j := by
    intro h' hh' _
    have hlt := Filter.eventually_lt_of_lt_liminf (hh'.trans_le hlim) hbdd_ratio
    filter_upwards [hS_pos, hlt] with j hj hr
    change h' ≤ growthRatio (fun k ↦ (b : ℝ) ^ S k) j
    rw [growthRatio_missingDigitPow_eq hb S j]
    exact hr.le
  have hmain := dimH_eventuallyLiminfApproxSet_eq_of_isWeakMaximal
    (ι := Unit) (𝒩 := ℕ) (F := fun _ ↦ missingDigitSet b J)
    (fun _ ↦ totallyBounded_missingDigitSet hb hJ)
    (μ := fun _ ↦ missingDigitMeasure b J) (δ := fun _ ↦ missingDigitDim b J)
    (C := fun _ ↦ C) (r₀ := fun _ ↦ 1) (fun _ ↦ hreg)
    hβ_one hP_weak (fun _ ↦ hτ_gt) (fun _ ↦ hτ_lt) hgrowth
  rw [← (isometry_constUnit_missingDigitSet b J).dimH_image
      (eventuallyMissingDigitLiminfApproxSet b J S τ z),
    image_eventuallyMissingDigitLiminfApproxSet_eq_eventuallyLiminfApproxSet hb J S τ z,
    hmain, liminfDimFormula_unique]
  rfl

/-- Ambient `ℝ` version of `dimH_eventuallyMissingDigitLiminfApproxSet_eq`. -/
theorem dimH_image_eventuallyMissingDigitLiminfApproxSet_eq
    {b : ℕ} (hb : 3 ≤ b) {J : Finset (Fin b)} (hJ2 : 2 ≤ J.card)
    (z : missingDigitSet b J) {S : ℕ → ℕ} {τ h_S : ℝ}
    (hS_pos : ∀ᶠ j in Filter.atTop, 1 ≤ S j)
    (hτ_gt : 1 < τ) (hτ_lt : τ < h_S)
    (hlim : h_S ≤ Filter.liminf (fun j ↦ (S (j + 1) : ℝ) / (S j : ℝ)) Filter.atTop) :
    dimH (Subtype.val '' eventuallyMissingDigitLiminfApproxSet b J S τ z) =
      ENNReal.ofReal ((missingDigitDim b J / τ) *
        (1 - Filter.limsup (cumLogRatio (fun j ↦ (b : ℝ) ^ (S j))) Filter.atTop *
          (τ - 1))) := by
  have hisom : Isometry (Subtype.val : missingDigitSet b J → ℝ) :=
    Isometry.of_dist_eq fun _ _ ↦ rfl
  rw [hisom.dimH_image]
  exact dimH_eventuallyMissingDigitLiminfApproxSet_eq hb hJ2 z hS_pos hτ_gt hτ_lt hlim

/-- Convergent-ratio specialization of `dimH_missingDigitLiminfApproxSet_eq` when
`(S (j + 1) : ℝ) / (S j : ℝ) → k` (`α_S = 1 / (k - 1)`). -/
theorem dimH_missingDigitLiminfApproxSet_eq_of_tendsto
    {b : ℕ} (hb : 3 ≤ b) {J : Finset (Fin b)} (hJ2 : 2 ≤ J.card)
    (z : missingDigitSet b J) {S : ℕ → ℕ} {τ k h_S : ℝ}
    (hS₀ : 1 ≤ S 0) (hτ_gt : 1 < τ) (hτ_lt : τ < h_S)
    (hgrow : ∀ j, h_S ≤ (S (j + 1) : ℝ) / (S j : ℝ))
    (htend : Filter.Tendsto (fun j ↦ (S (j + 1) : ℝ) / (S j : ℝ)) Filter.atTop (𝓝 k)) :
    dimH (missingDigitLiminfApproxSet b J S τ z) =
      ENNReal.ofReal ((missingDigitDim b J / τ) * (1 - (1 / (k - 1)) * (τ - 1))) := by
  have hh_gt : 1 < h_S := hτ_gt.trans hτ_lt
  have hseq := seq_pos_and_step_of_ratio_ge hS₀ hh_gt hτ_lt hgrow
  have hk_ge : h_S ≤ k := ge_of_tendsto htend (Filter.Eventually.of_forall hgrow)
  have hk_gt : 1 < k := hh_gt.trans_le hk_ge
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hβ_one : ∀ᶠ j in Filter.atTop, 1 < (b : ℝ) ^ S j := Filter.Eventually.of_forall fun j ↦
    one_lt_pow₀ hb1 (Nat.pos_iff_ne_zero.mp (hseq j).1)
  have hgrowth_tend : Filter.Tendsto (growthRatio (fun j ↦ (b : ℝ) ^ S j)) Filter.atTop (𝓝 k) :=
    htend.congr fun j ↦ (growthRatio_missingDigitPow_eq hb S j).symm
  rw [dimH_missingDigitLiminfApproxSet_eq hb hJ2 z hS₀ hτ_gt hτ_lt hgrow,
    limsup_cumLogRatio_eq_of_tendsto_growthRatio hk_gt hβ_one hgrowth_tend]

/-- Explicit joint non-vacuity witness on the middle-third Cantor set (`b = 3`, `J = {0, 2}`,
`z = 0`, `S j = 2 ^ j`, `τ = 3 / 2`): all hypotheses of `dimH_missingDigitLiminfApproxSet_eq`
hold, yielding `dimH (missingDigitLiminfApproxSet ...) = ENNReal.ofReal ((Real.log 2 / Real.log 3)
/ 3) > 0` and nonemptiness. -/
theorem dimH_cantor_missingDigitLiminfApproxSet_pow_two_witness :
    let J : Finset (Fin 3) := {0, 2}
    let S : ℕ → ℕ := fun j ↦ 2 ^ j
    ∃ z : missingDigitSet 3 J, (z : ℝ) = 0 ∧
      J.card = 2 ∧
      (∀ j, (2 : ℝ) ≤ (S (j + 1) : ℝ) / (S j : ℝ)) ∧
      Filter.limsup (cumLogRatio (fun j ↦ (3 : ℝ) ^ (S j))) Filter.atTop = 1 ∧
      dimH (missingDigitLiminfApproxSet 3 J S (3 / 2) z) =
        ENNReal.ofReal ((Real.log 2 / Real.log 3) / 3) ∧
      0 < dimH (missingDigitLiminfApproxSet 3 J S (3 / 2) z) ∧
      (missingDigitLiminfApproxSet 3 J S (3 / 2) z).Nonempty := by
  intro J S
  have hJ_card : J.card = 2 := by decide
  have hb3 : 3 ≤ (3 : ℕ) := le_rfl
  let d₀ : {d : Fin 3 // d ∈ J} := ⟨0, by simp [J]⟩
  have _ : Nonempty {d : Fin 3 // d ∈ J} := ⟨d₀⟩
  have hz0 : Dynamics.simCodingMap (missingDigitIFS 3 J) (fun _ ↦ d₀) = 0 := by
    refine tendsto_nhds_unique
      (Dynamics.tendsto_wordMap_zero_simCodingMap
        (isContractingSimilarity_missingDigitIFS (J := J) hb3) (fun _ ↦ d₀)) ?_
    have hzero : ∀ n : ℕ,
        Dynamics.wordMap (missingDigitIFS 3 J) (Dynamics.seqRestrict (fun _ ↦ d₀) n) 0 = 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Dynamics.seqRestrict_succ, Dynamics.wordMap_cons, Function.comp_apply]
        change missingDigitIFS 3 J d₀
          (Dynamics.wordMap (missingDigitIFS 3 J) (Dynamics.seqRestrict (fun _ ↦ d₀) n) 0) = 0
        rw [ih, missingDigitIFS_apply]
        simp [d₀]
    simp_rw [hzero]
    exact tendsto_const_nhds
  let z : missingDigitSet 3 J := ⟨0, ⟨fun _ ↦ d₀, hz0⟩⟩
  have hgrow_eq : ∀ j : ℕ, (S (j + 1) : ℝ) / (S j : ℝ) = 2 := fun j ↦ by
    dsimp only [S]
    rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat]
    have h2 : ((2 ^ j : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [h2]
  have hS_pos : ∀ j : ℕ, 1 ≤ S j := fun j ↦ Nat.one_le_pow j 2 (by norm_num)
  have hβ_one : ∀ᶠ j in Filter.atTop, 1 < (3 : ℝ) ^ S j := Filter.Eventually.of_forall fun j ↦
    one_lt_pow₀ (by norm_num) (Nat.pos_iff_ne_zero.mp (hS_pos j))
  have hgrowth_tend :
      Filter.Tendsto (growthRatio (fun j ↦ (3 : ℝ) ^ S j)) Filter.atTop (𝓝 2) :=
    tendsto_const_nhds.congr fun j ↦ by
      change 2 = growthRatio (fun k ↦ ((3 : ℕ) : ℝ) ^ S k) j
      rw [growthRatio_missingDigitPow_eq hb3 S j, hgrow_eq j]
  have hlimsup : Filter.limsup (cumLogRatio (fun j ↦ (3 : ℝ) ^ S j)) Filter.atTop = 1 := by
    simpa only [show (1 : ℝ) / (2 - 1) = 1 by norm_num] using
      limsup_cumLogRatio_eq_of_tendsto_growthRatio one_lt_two hβ_one hgrowth_tend
  have hdim_eq :
      dimH (missingDigitLiminfApproxSet 3 J S (3 / 2) z) =
        ENNReal.ofReal ((Real.log 2 / Real.log 3) / 3) := by
    rw [dimH_missingDigitLiminfApproxSet_eq_of_tendsto hb3 (by omega) z
      (by simp [S]) (by norm_num) (by norm_num) (fun j ↦ (hgrow_eq j).ge)
      (tendsto_const_nhds.congr fun j ↦ (hgrow_eq j).symm)]
    rw [missingDigitDim_def, hJ_card]
    congr 1
    norm_num
    ring
  have hdim_pos : 0 < dimH (missingDigitLiminfApproxSet 3 J S (3 / 2) z) := by
    rw [hdim_eq, ENNReal.ofReal_pos]
    exact div_pos (div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num)))
      (by norm_num)
  have hne : (missingDigitLiminfApproxSet 3 J S (3 / 2) z).Nonempty := by
    refine ⟨z, mem_missingDigitLiminfApproxSet_iff.mpr fun j ↦ ?_⟩
    refine ⟨List.replicate (S j) d₀, List.length_replicate, ?_⟩
    have hfix : ∀ n : ℕ, Dynamics.wordMap (missingDigitIFS 3 J) (List.replicate n d₀) 0 = 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.replicate_succ, Dynamics.wordMap_cons, Function.comp_apply, ih,
          missingDigitIFS_apply]
        simp [d₀]
    change dist (0 : ℝ) (Dynamics.wordMap (missingDigitIFS 3 J) (List.replicate (S j) d₀) 0) <
      ((3 : ℝ) ^ S j) ^ (-(3 / 2 : ℝ))
    rw [hfix, dist_self]
    exact Real.rpow_pos_of_pos (pow_pos (by norm_num) (S j)) _
  exact ⟨z, rfl, hJ_card, fun j ↦ (hgrow_eq j).ge, hlimsup, hdim_eq, hdim_pos, hne⟩

end MissingDigitDimensionTheorems

end Papers.arxiv_2309_13338
