module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abel Douzal and Ferdinand Jacobé de
   Naurois, "Continuous Convexity Measures", arXiv:2306.02041 (v1),
   https://arxiv.org/abs/2306.02041. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02041.InvariancesAndStability

import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Separated-Cube Evaluations and Measure-Zero Domain Degeneracy Contrasts

Positive-volume two-cube evaluations (`euclidean_separatedCubes_two_eval`) and measure-zero domain
degeneracy contrasts (`volume_eq_zero_of_subset_segment`, `euclidean_segment_degeneracy`,
`euclidean_segment_domain_contrast`, `not_isStandardisedTwo*_{prob,env,ci}`) from Abel Douzal
and Ferdinand Jacobé de Naurois, *Continuous Convexity Measures* (arXiv:2306.02041v1).

## Main declarations

- `Papers.arxiv_2306_02041.ConvexityMeasure.euclidean_separatedCubes_two_eval`
- `Papers.arxiv_2306_02041.ConvexityMeasure.volume_eq_zero_of_subset_segment`,
  `Papers.arxiv_2306_02041.ConvexityMeasure.euclidean_segment_degeneracy`,
  `Papers.arxiv_2306_02041.ConvexityMeasure.euclidean_segment_domain_contrast`
- `Papers.arxiv_2306_02041.ConvexityMeasure.not_isStandardisedTwo_prob`,
  `Papers.arxiv_2306_02041.ConvexityMeasure.not_isStandardisedTwo_env`,
  `Papers.arxiv_2306_02041.ConvexityMeasure.not_isStandardisedTwo_ci`,
  `Papers.arxiv_2306_02041.ConvexityMeasure.not_isStandardisedTwoNontrivial_prob`,
  `Papers.arxiv_2306_02041.ConvexityMeasure.not_isStandardisedTwoNontrivial_env`,
  `Papers.arxiv_2306_02041.ConvexityMeasure.not_isStandardisedTwoNontrivial_ci`

## Source correspondence

`main_eng.tex`: Section 4.1 (lines 304–313), Section 4.3 items 2–6
(lines 396–415), and Table 1 (lines 417–431).

## Formalization Notes

- Section 4.1 item 5 / Section 4.3 line 425: Table 1 restricts only $m_{\mathrm{CI}}$ on domain
  size, whereas all four volume-ratio measures (`ci`, `prob`, `env`, `ce`) vanish via $0/0 = 0$ on
  measure-zero subsets such as line segments in $\mathbb{R}^n$ ($n \ge 2$).
-/

@[expose] public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology
open scoped TopologicalSpace.NonemptyCompacts

namespace Papers.arxiv_2306_02041

namespace ConvexityMeasure

section SeparatedCubes

private def boxSet {n : ℕ} (a b : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i ∈ Set.Icc (a i) (b i)}

private def boxUpper {n : ℕ} (hn : 1 ≤ n) (hi lo : ℝ) : Fin n → ℝ :=
  fun i ↦ if i = idx0 hn then hi else lo

private lemma mem_boxSet_iff {n : ℕ} {hn : 1 ≤ n} {a₀ b₀ a₁ b₁ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ boxSet (boxUpper hn a₀ a₁) (boxUpper hn b₀ b₁) ↔
      x (idx0 hn) ∈ Set.Icc a₀ b₀ ∧ ∀ i, i ≠ idx0 hn → x i ∈ Set.Icc a₁ b₁ := by
  refine ⟨fun hx ↦ ⟨by simpa [boxUpper] using hx (idx0 hn), fun i hi ↦ ?_⟩, ?_⟩
  · simpa [boxUpper, hi] using hx i
  · rintro ⟨hx0, hx_rest⟩ i
    by_cases hi : i = idx0 hn
    · subst hi; simpa [boxUpper] using hx0
    · simpa [boxUpper, hi] using hx_rest i hi

private lemma isCompact_boxSet {n : ℕ} (a b : Fin n → ℝ) : IsCompact (boxSet a b) := by
  have heq : boxSet a b = (PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)) ⁻¹'
      (Set.univ.pi fun i ↦ Set.Icc (a i) (b i)) := by
    ext x; simp only [boxSet, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left]; rfl
  rw [heq]
  exact (PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)).isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

private lemma convex_boxSet {n : ℕ} (a b : Fin n → ℝ) : Convex ℝ (boxSet a b) :=
  fun _ hx _ hy _ _ ha hb hab i ↦ convex_Icc (a i) (b i) (hx i) (hy i) ha hb hab

private lemma volumeReal_boxSet {n : ℕ} (a b : Fin n → ℝ) (hab : a ≤ b) :
    volume.real (boxSet a b) = ∏ i : Fin n, (b i - a i) := by
  let φ := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have hpre : boxSet a b = φ ⁻¹' Set.Icc a b := by
    ext x; simp only [boxSet, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, Pi.le_def]
    exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun h i ↦ ⟨h.1 i, h.2 i⟩⟩
  rw [hpre, measureReal_def,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage
      measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi_toReal hab]

private lemma volumeReal_openBoxSet {n : ℕ} (a b : Fin n → ℝ) (hab : a ≤ b) :
    volume.real {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Ioo (a i) (b i)} =
      ∏ i : Fin n, (b i - a i) := by
  let φ := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have hpre : {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Ioo (a i) (b i)} =
      φ ⁻¹' (Set.univ.pi fun i ↦ Set.Ioo (a i) (b i)) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left]; rfl
  rw [hpre, measureReal_def,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet,
    Real.volume_pi_Ioo_toReal hab]

private lemma volumeReal_slabBox {n : ℕ} (hn : 1 ≤ n) {a₀ b₀ : ℝ} (h₀ : a₀ ≤ b₀) :
    volume.real (boxSet (boxUpper hn a₀ 0) (boxUpper hn b₀ 1)) = b₀ - a₀ := by
  have hle : boxUpper hn a₀ 0 ≤ boxUpper hn b₀ 1 := fun i ↦ by
    by_cases hi : i = idx0 hn <;> simp [boxUpper, hi, h₀, zero_le_one]
  rw [volumeReal_boxSet _ _ hle]
  calc (∏ i : Fin n, (boxUpper hn b₀ 1 i - boxUpper hn a₀ 0 i))
      = ∏ i : Fin n, boxUpper hn (b₀ - a₀) 1 i := Finset.prod_congr rfl fun i _ ↦ by
          by_cases hi : i = idx0 hn <;> simp [boxUpper, hi]
    _ = b₀ - a₀ := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (idx0 hn))]
          have h1 : ∏ i ∈ Finset.univ.erase (idx0 hn), boxUpper hn (b₀ - a₀) 1 i = 1 :=
            Finset.prod_eq_one fun i hi ↦ by simp [boxUpper, Finset.ne_of_mem_erase hi]
          rw [h1, mul_one]; simp [boxUpper]

private noncomputable def unitCube (n : ℕ) : NonemptyCompacts (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨boxSet (fun _ ↦ 0) (fun _ ↦ 1), isCompact_boxSet _ _⟩, ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩⟩

private lemma convex_unitCube (n : ℕ) : Convex ℝ (unitCube n : Set (EuclideanSpace ℝ (Fin n))) :=
  convex_boxSet _ _

private lemma isConnected_unitCube (n : ℕ) :
    IsConnected (unitCube n : Set (EuclideanSpace ℝ (Fin n))) :=
  (convex_unitCube n).isConnected (unitCube n).nonempty

private lemma volumeReal_unitCube (n : ℕ) :
    volume.real (unitCube n : Set (EuclideanSpace ℝ (Fin n))) = 1 := by
  change volume.real (boxSet (fun _ ↦ 0) (fun _ ↦ 1)) = 1
  rw [volumeReal_boxSet _ _ (fun _ ↦ zero_le_one)]; simp

private noncomputable def separatedCubes {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    NonemptyCompacts (EuclideanSpace ℝ (Fin n)) :=
  CompactsOps.unionFin fun i : Fin 2 ↦ CompactsOps.vadd (if i = 0 then 0 else t • unitVec hn)
      (unitCube n)

private lemma mem_separatedCubes_iff {n : ℕ} (hn : 1 ≤ n) (t : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ separatedCubes hn t ↔ x ∈ unitCube n ∨ x ∈ CompactsOps.vadd (t • unitVec hn) (unitCube n)
        := by
  rw [separatedCubes, CompactsOps.mem_unionFin, Fin.exists_fin_two]; simp

private lemma separatedCubes_nontrivial {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    (separatedCubes hn t : Set (EuclideanSpace ℝ (Fin n))).Nontrivial := by
  refine ⟨0, (mem_separatedCubes_iff hn t).mpr (Or.inl fun _ ↦ ⟨le_rfl, zero_le_one⟩),
    (t + 1) • unitVec hn, (mem_separatedCubes_iff hn t).mpr (Or.inr ?_), ?_⟩
  · refine CompactsOps.mem_vadd.mpr ⟨unitVec hn, fun i ↦ ?_, ?_⟩
    · by_cases hi : i = idx0 hn <;> simp [unitVec_def, hi]
    · ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x (idx0 hn)) h
    simp only [PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, unitVec_def, PiLp.single_eq_same,
      mul_one] at h0
    linarith

private lemma add_smul_unitVec_zero {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n))
    (r : ℝ) : (x + r • unitVec hn) (idx0 hn) = x (idx0 hn) + r := by
  simp [unitVec_def]

private lemma add_smul_unitVec_ne {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n))
    (r : ℝ) {i : Fin n} (hi : i ≠ idx0 hn) : (x + r • unitVec hn) i = x i := by
  simp [unitVec_def, hi]

private lemma mem_vadd_unitCube_iff {n : ℕ} (hn : 1 ≤ n) (t : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ CompactsOps.vadd (t • unitVec hn) (unitCube n) ↔
      x (idx0 hn) ∈ Set.Icc t (t + 1) ∧ ∀ i : Fin n, i ≠ idx0 hn → x i ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · rintro hx; rcases CompactsOps.mem_vadd.mp hx with ⟨y, hy, rfl⟩
    exact ⟨by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitVec_def,
        PiLp.single_eq_same, mul_one]; exact ⟨by linarith [(hy (idx0 hn)).1],
        by linarith [(hy (idx0 hn)).2]⟩,
      fun i hi ↦ by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitVec_def,
        PiLp.single_eq_of_ne (p := 2) hi, mul_zero, zero_add]; exact hy i⟩
  · rintro ⟨hx0, hx_rest⟩
    refine CompactsOps.mem_vadd.mpr ⟨x - t • unitVec hn, fun i ↦ ?_, by abel⟩
    by_cases hi : i = idx0 hn
    · subst hi; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, unitVec_def,
        PiLp.single_eq_same, mul_one]; exact ⟨by linarith [hx0.1], by linarith [hx0.2]⟩
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, unitVec_def,
        PiLp.single_eq_of_ne (p := 2) hi, mul_zero, sub_zero]; exact hx_rest i hi

private lemma disjoint_unitCube_vadd {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 1 < t) :
    Disjoint (unitCube n : Set (EuclideanSpace ℝ (Fin n)))
      (CompactsOps.vadd (t • unitVec hn) (unitCube n) : Set _) :=
  Set.disjoint_left.mpr fun x hx0 hxt ↦
    by linarith [(hx0 (idx0 hn)).2, ((mem_vadd_unitCube_iff hn t).mp hxt).1.1]

private lemma volumeReal_separatedCubes {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 1 < t) :
    volume.real (separatedCubes hn t : Set (EuclideanSpace ℝ (Fin n))) = 2 := by
  have hunion : (separatedCubes hn t : Set (EuclideanSpace ℝ (Fin n))) =
      (unitCube n : Set _) ∪ (CompactsOps.vadd (t • unitVec hn) (unitCube n) : Set _) := by
    ext x; exact mem_separatedCubes_iff hn t
  rw [hunion, measureReal_union (disjoint_unitCube_vadd hn ht)
      (CompactsOps.vadd (t • unitVec hn) (unitCube n)).isCompact.isClosed.measurableSet
      (unitCube n).isCompact.measure_lt_top.ne
      (CompactsOps.vadd (t • unitVec hn) (unitCube n)).isCompact.measure_lt_top.ne,
    volumeReal_unitCube,
    show (CompactsOps.vadd (t • unitVec hn) (unitCube n) : Set _) = (t • unitVec hn + ·) ''
        (unitCube n : Set _)
      from rfl, volumeReal_vadd, volumeReal_unitCube]
  norm_num

private noncomputable def hullBox {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  boxSet (boxUpper hn 0 0) (boxUpper hn (t + 1) 1)

private lemma convexHull_separatedCubes {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 2 ≤ t) :
    convexHull ℝ (separatedCubes hn t : Set (EuclideanSpace ℝ (Fin n))) = hullBox hn t := by
  refine Set.Subset.antisymm (convexHull_min (fun x hx ↦ ?_) (convex_boxSet _ _)) fun x hx ↦ ?_
  · rw [hullBox, mem_boxSet_iff]
    rcases (mem_separatedCubes_iff hn t).mp hx with hx0 | hxt
    · exact ⟨⟨(hx0 (idx0 hn)).1, by linarith [(hx0 (idx0 hn)).2]⟩, fun i _ ↦ hx0 i⟩
    · obtain ⟨hx0, hx_rest⟩ := (mem_vadd_unitCube_iff hn t).mp hxt
      exact ⟨⟨by linarith [hx0.1], hx0.2⟩, hx_rest⟩
  · rw [hullBox, mem_boxSet_iff] at hx; rcases hx with ⟨hx0, hx_rest⟩
    by_cases hlo : x (idx0 hn) ≤ 1
    · exact subset_convexHull ℝ _ ((mem_separatedCubes_iff hn t).mpr (Or.inl fun i ↦
        if hi : i = idx0 hn then hi ▸ ⟨hx0.1, hlo⟩ else hx_rest i hi))
    · by_cases hhi : t ≤ x (idx0 hn)
      · exact subset_convexHull ℝ _ ((mem_separatedCubes_iff hn t).mpr (Or.inr
          ((mem_vadd_unitCube_iff hn t).mpr ⟨⟨hhi, hx0.2⟩, hx_rest⟩)))
      · push Not at hlo hhi
        let a : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ if i = idx0 hn then 1 else x i
        let b : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ if i = idx0 hn then t else x i
        have ha_mem : a ∈ (separatedCubes hn t : Set _) := (mem_separatedCubes_iff hn t).mpr
          (Or.inl fun i ↦ by by_cases hi : i = idx0 hn <;> simp [a, hi, hx_rest])
        have hb_mem : b ∈ (separatedCubes hn t : Set _) := (mem_separatedCubes_iff hn t).mpr
          (Or.inr ((mem_vadd_unitCube_iff hn t).mpr ⟨by simp [b], fun i hi ↦ by
            simp [b, hi, hx_rest]⟩))
        let θ : ℝ := (x (idx0 hn) - 1) / (t - 1)
        have hden : 0 < t - 1 := by linarith
        have hx_comb : (1 - θ) • a + θ • b = x := by
          ext i; by_cases hi : i = idx0 hn
          · subst hi; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, a, b, ↓reduceIte,
              θ]; field_simp [hden.ne']; ring
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, a, b, hi, ↓reduceIte]; ring
        rw [← hx_comb]
        exact segment_subset_convexHull ha_mem hb_mem ⟨1 - θ, θ,
          sub_nonneg.mpr ((div_le_one hden).mpr (by linarith)), div_nonneg (by linarith) hden.le,
          sub_add_cancel 1 θ, rfl⟩

private lemma env_separatedCubes {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 2 ≤ t) :
    env (separatedCubes hn t) = 2 / (t + 1) := by
  rw [env_def, volumeReal_separatedCubes hn (by linarith), convexHull_separatedCubes hn ht,
    hullBox, volumeReal_slabBox hn (by linarith : (0 : ℝ) ≤ t + 1), sub_zero]

private lemma dist_separatedCubes_convexHull {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 2 ≤ t) :
    dist (separatedCubes hn t) (CompactsOps.convexHullCompacts (separatedCubes hn t)) = (t - 1) / 2
        := by
  have he₀_norm : ‖unitVec hn‖ = 1 := unitVec_norm hn
  have hco : (CompactsOps.convexHullCompacts (separatedCubes hn t) : Set (EuclideanSpace ℝ (Fin
      n))) =
      hullBox hn t := by
    rw [CompactsOps.coe_convexHullCompacts, convexHull_separatedCubes hn ht]
  refine le_antisymm ?_ ?_
  · refine (NonemptyCompacts.dist_le_iff_exists (by linarith)).mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · exact ⟨a, CompactsOps.subset_convexHullCompacts (separatedCubes hn t) ha,
        by rw [dist_self]; linarith⟩
    · rw [← SetLike.mem_coe, hco, hullBox, mem_boxSet_iff] at hb; rcases hb with ⟨hb0, hb_rest⟩
      by_cases hlo : b (idx0 hn) ≤ 1
      · exact ⟨b, (mem_separatedCubes_iff hn t).mpr (Or.inl fun i ↦
          if hi : i = idx0 hn then hi ▸ ⟨hb0.1, hlo⟩ else hb_rest i hi),
          by rw [dist_self]; linarith⟩
      · by_cases hhi : t ≤ b (idx0 hn)
        · exact ⟨b, (mem_separatedCubes_iff hn t).mpr (Or.inr
            ((mem_vadd_unitCube_iff hn t).mpr ⟨⟨hhi, hb0.2⟩, hb_rest⟩)),
            by rw [dist_self]; linarith⟩
        · push Not at hlo hhi
          let c : ℝ := if b (idx0 hn) ≤ (t + 1) / 2 then 1 else t
          let a : EuclideanSpace ℝ (Fin n) := b + (c - b (idx0 hn)) • unitVec hn
          have ha_mem : a ∈ separatedCubes hn t := by
            by_cases hmid : b (idx0 hn) ≤ (t + 1) / 2
            · refine (mem_separatedCubes_iff hn t).mpr (Or.inl fun i ↦ ?_)
              by_cases hi : i = idx0 hn
              · subst hi; simp only [a, c, hmid, ↓reduceIte, add_smul_unitVec_zero]
                exact ⟨by linarith, by linarith⟩
              · rw [show a i = b i from add_smul_unitVec_ne hn b _ hi]; exact hb_rest i hi
            · refine (mem_separatedCubes_iff hn t).mpr (Or.inr ((mem_vadd_unitCube_iff hn t).mpr
                ⟨?_, fun i hi ↦ ?_⟩))
              · simp only [a, c, hmid, ↓reduceIte, add_smul_unitVec_zero, Set.mem_Icc]
                exact ⟨by linarith, by linarith⟩
              · rw [show a i = b i from add_smul_unitVec_ne hn b _ hi]; exact hb_rest i hi
          refine ⟨a, ha_mem, ?_⟩
          have hd : dist a b = |c - b (idx0 hn)| := by
            rw [dist_eq_norm, show a - b = (c - b (idx0 hn)) • unitVec hn by simp [a], norm_smul,
              Real.norm_eq_abs, he₀_norm, mul_one]
          rw [hd]; dsimp only [c]; split_ifs
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_nonneg (by linarith)]; linarith
  · let m : EuclideanSpace ℝ (Fin n) := ((t + 1) / 2) • unitVec hn
    have hm_co : m ∈ CompactsOps.convexHullCompacts (separatedCubes hn t) := by
      rw [← SetLike.mem_coe, hco, hullBox, mem_boxSet_iff]
      exact ⟨by simp only [m, PiLp.smul_apply, smul_eq_mul, unitVec_def, PiLp.single_eq_same,
          mul_one,
          Set.mem_Icc]; exact ⟨by linarith, by linarith⟩,
        fun i hi ↦ by simp only [m, PiLp.smul_apply, smul_eq_mul, unitVec_def,
          PiLp.single_eq_of_ne (p := 2) hi, mul_zero, Set.mem_Icc]; exact ⟨le_rfl, zero_le_one⟩⟩
    have hinf_le : Metric.infDist m (separatedCubes hn t : Set _) ≤
        dist (separatedCubes hn t) (CompactsOps.convexHullCompacts (separatedCubes hn t)) := by
      rw [dist_comm, TopologicalSpace.NonemptyCompacts.dist_eq]
      exact Metric.infDist_le_hausdorffDist_of_mem hm_co
        (NonemptyCompacts.hausdorffEDist_ne_top _ _)
    refine le_trans ((Metric.le_infDist (separatedCubes hn t).nonempty).mpr fun a ha ↦ ?_) hinf_le
    have hm0 : m (idx0 hn) = (t + 1) / 2 := by simp [m, unitVec_def]
    rcases (mem_separatedCubes_iff hn t).mp ha with ha0 | hat
    · have ha_le : a (idx0 hn) ≤ 1 := (ha0 (idx0 hn)).2
      exact le_trans (by rw [hm0, abs_of_nonneg (by linarith)]; linarith)
        (abs_coord_sub_le_dist m a (idx0 hn))
    · have ha_ge := ((mem_vadd_unitCube_iff hn t).mp hat).1.1
      exact le_trans (by rw [hm0, abs_of_nonpos (by linarith)]; linarith)
        (abs_coord_sub_le_dist m a (idx0 hn))

private lemma maxdist_separatedCubes {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 2 ≤ t) :
    maxdist (separatedCubes hn t) = 2 / (t + 1) := by
  rw [maxdist_def, dist_separatedCubes_convexHull hn ht,
    show (1 : ℝ) + (t - 1) / 2 = (t + 1) / 2 by ring, one_div_div]

private lemma ce_separatedCubes {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 2 ≤ t) :
    ce (separatedCubes hn t) = (t - 1) / (t + 1) := by
  let aOpen : Fin n → ℝ := boxUpper hn 1 0
  let bOpen : Fin n → ℝ := boxUpper hn t 1
  have hab : aOpen ≤ bOpen := fun i ↦ by
    by_cases hi : i = idx0 hn
    · simp [aOpen, bOpen, boxUpper, hi]; linarith
    · simp [aOpen, bOpen, boxUpper, hi]
  let S_open : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, x i ∈ Set.Ioo (aOpen i) (bOpen i)}
  have hS_open_conv : Convex ℝ S_open :=
    fun _ hx _ hy _ _ ha hb hab' i ↦ convex_Ioo (aOpen i) (bOpen i) (hx i) (hy i) ha hb hab'
  have hS_open_sub : S_open ⊆ convexHull ℝ (separatedCubes hn t : Set _) \
      (separatedCubes hn t : Set _) := by
    rw [convexHull_separatedCubes hn ht, hullBox]
    intro x hx; refine ⟨mem_boxSet_iff.mpr ⟨?_, fun i hi ↦ ?_⟩, fun hxA ↦ ?_⟩
    · have hx0 := hx (idx0 hn); simp only [aOpen, bOpen, boxUpper, ↓reduceIte, Set.mem_Ioo] at hx0
      exact ⟨by linarith [hx0.1], by linarith [hx0.2]⟩
    · have hxi := hx i; simp only [aOpen, bOpen, boxUpper, hi, ↓reduceIte, Set.mem_Ioo] at hxi
      exact ⟨hxi.1.le, hxi.2.le⟩
    · have hx0 := hx (idx0 hn); simp only [aOpen, bOpen, boxUpper, ↓reduceIte, Set.mem_Ioo] at hx0
      rcases (mem_separatedCubes_iff hn t).mp hxA with hx_lo | hx_hi
      · linarith [(hx_lo (idx0 hn)).2, hx0.1]
      · linarith [((mem_vadd_unitCube_iff hn t).mp hx_hi).1.1, hx0.2]
  have hS_open_vol : volume.real S_open = t - 1 := by
    rw [volumeReal_openBoxSet aOpen bOpen hab, ← volumeReal_boxSet aOpen bOpen hab]
    exact volumeReal_slabBox hn (by linarith : (1 : ℝ) ≤ t)
  have hnum_eq : sSup ((fun S : Set (EuclideanSpace ℝ (Fin n)) ↦ volume.real S) ''
      {S | Convex ℝ S ∧ S ⊆ convexHull ℝ (separatedCubes hn t : Set _) \
        (separatedCubes hn t : Set _)}) = t - 1 := by
    refine le_antisymm (csSup_le (ce_num_nonempty _) ?_) ?_
    · rintro _ ⟨S, ⟨-, hS_sub⟩, rfl⟩
      have hS_sub_cl : S ⊆ boxSet aOpen bOpen := fun x hxS ↦ by
        rcases hS_sub hxS with ⟨hx_in, hx_not⟩
        rw [convexHull_separatedCubes hn ht, hullBox, mem_boxSet_iff] at hx_in
        refine mem_boxSet_iff.mpr ⟨?_, hx_in.2⟩
        rw [Set.mem_Icc]; by_contra! hnot
        rcases lt_or_ge (x (idx0 hn)) 1 with hlt1 | hge1
        · exact hx_not ((mem_separatedCubes_iff hn t).mpr (Or.inl fun i ↦
            if hi : i = idx0 hn then hi ▸ ⟨hx_in.1.1, hlt1.le⟩ else hx_in.2 i hi))
        · exact hx_not ((mem_separatedCubes_iff hn t).mpr (Or.inr
            ((mem_vadd_unitCube_iff hn t).mpr ⟨⟨(hnot hge1).le, hx_in.1.2⟩, hx_in.2⟩)))
      exact (measureReal_mono hS_sub_cl (isCompact_boxSet aOpen bOpen).measure_lt_top.ne).trans
        (volumeReal_slabBox hn (by linarith : (1 : ℝ) ≤ t)).le
    · exact hS_open_vol ▸ le_csSup (ce_num_bddAbove _) ⟨S_open, ⟨hS_open_conv, hS_open_sub⟩, rfl⟩
  rw [ce_def, hnum_eq, convexHull_separatedCubes hn ht, hullBox,
    volumeReal_slabBox hn (by linarith : (0 : ℝ) ≤ t + 1), sub_zero]

private lemma separatedCubes_pairwise_disjoint {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 1 < t) :
    Pairwise fun i j : Fin 2 ↦
      Disjoint ((CompactsOps.vadd (if i = 0 then 0 else t • unitVec hn) (unitCube n)) :
          Set (EuclideanSpace ℝ (Fin n)))
        ((CompactsOps.vadd (if j = 0 then 0 else t • unitVec hn) (unitCube n)) :
          Set (EuclideanSpace ℝ (Fin n))) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> dsimp
  · exact absurd rfl hij
  · simpa using disjoint_unitCube_vadd hn ht
  · simpa using (disjoint_unitCube_vadd hn ht).symm
  · exact absurd rfl hij

private lemma ci_separatedCubes {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 2 ≤ t) :
    ci (separatedCubes hn t) = 1 / 2 := by
  let T : Fin 2 → Set (EuclideanSpace ℝ (Fin n)) :=
    fun i ↦ (CompactsOps.vadd (if i = 0 then 0 else t • unitVec hn) (unitCube n) : Set _)
  have hnum_eq : sSup ((fun S : Set (EuclideanSpace ℝ (Fin n)) ↦ volume.real S) ''
      {S | Convex ℝ S ∧ S ⊆ (separatedCubes hn t : Set _)}) = 1 := by
    refine le_antisymm (csSup_le (ci_num_nonempty _) ?_) ?_
    · rintro _ ⟨S, ⟨hS_conv, hS_sub⟩, rfl⟩
      rcases S.eq_empty_or_nonempty with rfl | hS_ne
      · simp
      · obtain ⟨i, hi⟩ := isConnected_subset_of_subset_iUnion_disjoint_closed
          (fun j ↦ (CompactsOps.vadd _ (unitCube n)).isCompact.isClosed)
          (separatedCubes_pairwise_disjoint hn (by linarith)) (hS_conv.isConnected hS_ne)
          (fun x hx ↦ Set.mem_iUnion.mpr (CompactsOps.mem_unionFin.mp (hS_sub hx)))
        have hvol : volume.real (T i) = 1 := by
          simpa [T, CompactsOps.coe_vadd] using
            (volumeReal_vadd (if i = 0 then (0 : EuclideanSpace ℝ (Fin n)) else t • unitVec hn)
              (unitCube n : Set _)).trans (volumeReal_unitCube n)
        exact (measureReal_mono hi (CompactsOps.vadd _ (unitCube
            n)).isCompact.measure_lt_top.ne).trans hvol.le
    · exact volumeReal_unitCube n ▸ le_csSup (ci_num_bddAbove _)
        ⟨(unitCube n : Set _), ⟨convex_unitCube n,
          fun x hx ↦ (mem_separatedCubes_iff hn t).mpr (Or.inl hx)⟩, rfl⟩
  rw [ci_def, hnum_eq, volumeReal_separatedCubes hn (by linarith)]

private lemma prob_separatedCubes {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 2 ≤ t) :
    prob (separatedCubes hn t) = 1 / 2 := by
  let C : Fin 2 → NonemptyCompacts (EuclideanSpace ℝ (Fin n)) := fun _ ↦ unitCube n
  let v : Fin 2 → EuclideanSpace ℝ (Fin n) := fun i ↦ if i = 0 then 0 else t • unitVec hn
  have hcube_prod :
      ((volume.restrict (unitCube n : Set (EuclideanSpace ℝ (Fin n)))).prod
          (volume.restrict (unitCube n : Set (EuclideanSpace ℝ (Fin n))))).real
        (segmentPairSet (unitCube n : Set (EuclideanSpace ℝ (Fin n)))) = 1 := by
    have hprob1 : prob (unitCube n) = 1 :=
      prob_eq_one_of_convex (convex_unitCube n) (by rw [volumeReal_unitCube]; norm_num)
    rwa [prob_def, volumeReal_unitCube, one_pow, div_one] at hprob1
  change prob (CompactsOps.unionFin fun i ↦ CompactsOps.vadd (v i) (C i)) = 1 / 2
  rw [prob_unionFin_vadd_eq_of_pairwise_disjoint C v
    (separatedCubes_pairwise_disjoint hn (by linarith))]
  simp [C, hcube_prod, volumeReal_unitCube]; norm_num

private lemma not_isRemotelyStable_separatedCubes {n : ℕ} (hn : 1 ≤ n)
    (m : NonemptyCompacts (EuclideanSpace ℝ (Fin n)) → ℝ)
    (hm : ∀ ⦃t₁ t₂ : ℝ⦄, 2 ≤ t₁ → t₁ < t₂ → m (separatedCubes hn t₁) ≠ m (separatedCubes hn t₂)) :
    ¬ IsRemotelyStable m ∧
      ¬ IsRemotelyStableNontrivial
          (fun A : NontrivialCompacts (EuclideanSpace ℝ (Fin n)) ↦ m A.1) := by
  let C : Fin 2 → NonemptyCompacts (EuclideanSpace ℝ (Fin n)) := fun _ ↦ unitCube n
  have hsep : ∀ t, 2 ≤ t → ∀ R, R ≤ t → ∀ i j : Fin 2, i ≠ j →
      R ≤ dist (if i = 0 then (0 : EuclideanSpace ℝ (Fin n)) else t • unitVec hn)
        (if j = 0 then (0 : EuclideanSpace ℝ (Fin n)) else t • unitVec hn) :=
      fun t ht2 R htR i j hij ↦ by
    have hnorm : dist (0 : EuclideanSpace ℝ (Fin n)) (t • unitVec hn) = t := by
      rw [dist_zero_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), unitVec_norm hn,
        mul_one]
    fin_cases i <;> fin_cases j <;> simp_all [dist_comm]
  refine ⟨fun hstab ↦ ?_, fun hstab ↦ ?_⟩
  · obtain ⟨R, -, c, hc⟩ := isRemotelyStable_iff.mp hstab C (fun _ ↦ isConnected_unitCube n)
    let t₁ : ℝ := max 2 R
    exact hm (le_max_left 2 R) (lt_add_one t₁)
      ((hc _ (hsep t₁ (le_max_left 2 R) R (le_max_right 2 R))).trans
        (hc _ (hsep (t₁ + 1) (by linarith [le_max_left 2 R]) R
          (by linarith [le_max_right 2 R]))).symm)
  · obtain ⟨R, -, c, hc⟩ := (isRemotelyStableNontrivial_iff
        (m := fun A : NontrivialCompacts (EuclideanSpace ℝ (Fin n)) ↦ m A.1)).mp
      hstab C (fun _ ↦ isConnected_unitCube n)
    let t₁ : ℝ := max 2 R
    exact hm (le_max_left 2 R) (lt_add_one t₁)
      ((hc _ (separatedCubes_nontrivial hn (by linarith [le_max_left 2 R]))
        (hsep t₁ (le_max_left 2 R) R (le_max_right 2 R))).trans
        (hc _ (separatedCubes_nontrivial hn (by linarith [le_max_left 2 R]))
          (hsep (t₁ + 1) (by linarith [le_max_left 2 R]) R
            (by linarith [le_max_right 2 R]))).symm)

private lemma env_separatedCubes_ne {n : ℕ} (hn : 1 ≤ n) {t₁ t₂ : ℝ} (ht₁ : 2 ≤ t₁) (h : t₁ < t₂) :
    env (separatedCubes hn t₁) ≠ env (separatedCubes hn t₂) := by
  rw [env_separatedCubes hn ht₁, env_separatedCubes hn (ht₁.trans h.le)]
  exact ne_of_gt (div_lt_div_of_pos_left two_pos (by linarith) (by linarith))

private lemma maxdist_separatedCubes_ne {n : ℕ} (hn : 1 ≤ n) {t₁ t₂ : ℝ} (ht₁ : 2 ≤ t₁)
    (h : t₁ < t₂) : maxdist (separatedCubes hn t₁) ≠ maxdist (separatedCubes hn t₂) := by
  rw [maxdist_separatedCubes hn ht₁, maxdist_separatedCubes hn (ht₁.trans h.le)]
  exact ne_of_gt (div_lt_div_of_pos_left two_pos (by linarith) (by linarith))

private lemma ce_separatedCubes_ne {n : ℕ} (hn : 1 ≤ n) {t₁ t₂ : ℝ} (ht₁ : 2 ≤ t₁) (h : t₁ < t₂) :
    ce (separatedCubes hn t₁) ≠ ce (separatedCubes hn t₂) := by
  rw [ce_separatedCubes hn ht₁, ce_separatedCubes hn (ht₁.trans h.le)]
  refine ne_of_lt ?_; rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- For `1 ≤ n`, `env` is not remotely stable on `NonemptyCompacts (EuclideanSpace ℝ (Fin n))`. -/
theorem not_isRemotelyStable_env {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsRemotelyStable (env (E := EuclideanSpace ℝ (Fin n))) :=
  (not_isRemotelyStable_separatedCubes hn env (fun _ _ ↦ env_separatedCubes_ne hn)).1

/-- For `1 ≤ n`, `env` is not remotely stable on
`NontrivialCompacts (EuclideanSpace ℝ (Fin n))`. -/
theorem not_isRemotelyStableNontrivial_env {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsRemotelyStableNontrivial
      (fun A : NontrivialCompacts (EuclideanSpace ℝ (Fin n)) ↦ env A.1) :=
  (not_isRemotelyStable_separatedCubes hn env (fun _ _ ↦ env_separatedCubes_ne hn)).2

/-- For `1 ≤ n`, `maxdist` is not remotely stable on `NonemptyCompacts (EuclideanSpace ℝ (Fin n))`.
-/
theorem not_isRemotelyStable_maxdist {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsRemotelyStable (maxdist (E := EuclideanSpace ℝ (Fin n))) :=
  (not_isRemotelyStable_separatedCubes hn maxdist (fun _ _ ↦ maxdist_separatedCubes_ne hn)).1

/-- For `1 ≤ n`, `maxdist` is not remotely stable on
`NontrivialCompacts (EuclideanSpace ℝ (Fin n))`. -/
theorem not_isRemotelyStableNontrivial_maxdist {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsRemotelyStableNontrivial
      (fun A : NontrivialCompacts (EuclideanSpace ℝ (Fin n)) ↦ maxdist A.1) :=
  (not_isRemotelyStable_separatedCubes hn maxdist (fun _ _ ↦ maxdist_separatedCubes_ne hn)).2

/-- For `1 ≤ n`, `ce` is not remotely stable on `NonemptyCompacts (EuclideanSpace ℝ (Fin n))`. -/
theorem not_isRemotelyStable_ce {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsRemotelyStable (ce (E := EuclideanSpace ℝ (Fin n))) :=
  (not_isRemotelyStable_separatedCubes hn ce (fun _ _ ↦ ce_separatedCubes_ne hn)).1

/-- For `1 ≤ n`, `ce` is not remotely stable on `NontrivialCompacts (EuclideanSpace ℝ (Fin n))`. -/
theorem not_isRemotelyStableNontrivial_ce {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsRemotelyStableNontrivial
      (fun A : NontrivialCompacts (EuclideanSpace ℝ (Fin n)) ↦ ce A.1) :=
  (not_isRemotelyStable_separatedCubes hn ce (fun _ _ ↦ ce_separatedCubes_ne hn)).2

/-- Intended-domain positive-volume non-vacuity evaluation on `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`):
the disjoint pair of unit cubes `[0, 1]^n` and `2 e₀ + [0, 1]^n` has strictly positive volume and
exact values `env = 2 / 3`, `maxdist = 2 / 3`, `ce = 1 / 3`, `ci = 1 / 2`, and `prob = 1 / 2`. -/
theorem euclidean_separatedCubes_two_eval {n : ℕ} (hn : 1 ≤ n) :
    ∃ A : NontrivialCompacts (EuclideanSpace ℝ (Fin n)),
      0 < volume.real (A.1 : Set (EuclideanSpace ℝ (Fin n))) ∧
        env A.1 = 2 / 3 ∧ maxdist A.1 = 2 / 3 ∧ ce A.1 = 1 / 3 ∧
          ci A.1 = 1 / 2 ∧ prob A.1 = 1 / 2 := by
  refine ⟨⟨separatedCubes hn 2, separatedCubes_nontrivial hn zero_le_two⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [volumeReal_separatedCubes hn one_lt_two]; norm_num
  · rw [env_separatedCubes hn le_rfl]; norm_num
  · rw [maxdist_separatedCubes hn le_rfl]; norm_num
  · rw [ce_separatedCubes hn le_rfl]; norm_num
  · exact ci_separatedCubes hn le_rfl
  · exact prob_separatedCubes hn le_rfl

end SeparatedCubes

/-! ### Part 6: Measure-Zero Domain Degeneracy and Contrast with `cihi` and `maxdist` -/

section DomainDegeneracy

/-- In any finite-dimensional real normed space of dimension at least `2` equipped with an additive
Haar measure, every subset `s` of a line segment `segment ℝ x y` and its convex hull have
volume `0`. -/
theorem volume_eq_zero_of_subset_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] (hdim : 2 ≤ Module.finrank ℝ E)
    {x y : E} {s : Set E} (hs : s ⊆ segment ℝ x y) :
    volume s = 0 ∧ volume (convexHull ℝ s) = 0 := by
  let L : AffineSubspace ℝ E := line[ℝ, x, y]
  have hseg_sub : segment ℝ x y ⊆ (L : Set E) :=
    L.convex.segment_subset (left_mem_affineSpan_pair ℝ x y) (right_mem_affineSpan_pair ℝ x y)
  have hco_sub : convexHull ℝ s ⊆ (L : Set E) := convexHull_min (hs.trans hseg_sub) L.convex
  have hL_ne_top : L ≠ ⊤ := fun htop ↦ by
    have hdir_top : L.direction = ⊤ :=
      htop ▸ AffineSubspace.direction_top (k := ℝ) (V := E) (P := E)
    have hfin_dir : Module.finrank ℝ L.direction ≤ 1 := by
      rw [_root_.direction_affineSpan, vectorSpan_pair]
      exact (finrank_span_le_card ({x -ᵥ y} : Set E)).trans (by simp)
    have hfin_top : Module.finrank ℝ L.direction = Module.finrank ℝ E := by
      rw [hdir_top, finrank_top]
    linarith
  have hvol_L : volume (L : Set E) = 0 := Measure.addHaar_affineSubspace volume L hL_ne_top
  exact ⟨measure_mono_null (hs.trans hseg_sub) hvol_L, measure_mono_null hco_sub hvol_L⟩

/-- On a compact subset `A` of a line segment in `EuclideanSpace ℝ (Fin n)` with `2 ≤ n`, the
volumes of `A` and `convexHull ℝ A` vanish, so `ci`, `prob`, `env`, and `ce` all degenerate to `0`
via totalized division `0 / 0 = 0`. -/
theorem euclidean_segment_degeneracy {n : ℕ} (hn : 2 ≤ n)
    {x y : EuclideanSpace ℝ (Fin n)} (A : NonemptyCompacts (EuclideanSpace ℝ (Fin n)))
    (hA : (A : Set (EuclideanSpace ℝ (Fin n))) ⊆ segment ℝ x y) :
    volume.real (A : Set (EuclideanSpace ℝ (Fin n))) = 0 ∧
      volume.real (convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin n)))) = 0 ∧
        ci A = 0 ∧ prob A = 0 ∧ env A = 0 ∧ ce A = 0 := by
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa [finrank_euclideanSpace_fin] using hn
  obtain ⟨hvolA, hvolco⟩ := volume_eq_zero_of_subset_segment hdim hA
  have hrA : volume.real (A : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
    simp [measureReal_def, hvolA]
  have hrco : volume.real (convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin n)))) = 0 := by
    simp [measureReal_def, hvolco]
  refine ⟨hrA, hrco, ?_, ?_, ?_, ?_⟩
  · rw [ci_def, hrA, div_zero]
  · rw [prob_def, hrA, sq, mul_zero, div_zero]
  · rw [env_def, hrco, div_zero]
  · rw [ce_def, hrco, div_zero]

private lemma diam_twoPointBasisPair {n : ℕ} (hn : 1 ≤ n) :
    Metric.diam (twoPointBasisPair hn : Set (EuclideanSpace ℝ (Fin n))) = 1 := by
  have he₀ : ‖unitVec hn‖ = 1 := unitVec_norm hn
  refine le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one fun a ha b hb ↦ ?_) ?_
  · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [dist_zero_left, dist_zero_right, he₀]
  · exact (by rw [dist_zero_left, he₀] : dist (0 : EuclideanSpace ℝ (Fin n)) (unitVec hn) = 1) ▸
      Metric.dist_le_diam_of_mem (twoPointBasisPair hn).isCompact.isBounded
        (Set.mem_insert 0 _) (Set.mem_insert_of_mem 0 rfl)

private lemma distToConvex_twoPointBasisPair {n : ℕ} (hn : 1 ≤ n) :
    distToConvex (twoPointBasisPair hn) = 1 / 2 := by
  refine le_antisymm ((distToConvex_le_diam_half _).trans (by rw [diam_twoPointBasisPair hn])) ?_
  refine (Metric.le_infDist ⟨{0}, by simp [convex_singleton]⟩).mpr fun C hC ↦ ?_
  by_contra! hlt
  obtain ⟨c₀, hc₀, hc₀_dist⟩ := (twoPointBasisPair hn).exists_mem_dist_le C (Set.mem_insert 0 _)
  obtain ⟨c₁, hc₁, hc₁_dist⟩ :=
    (twoPointBasisPair hn).exists_mem_dist_le C (Set.mem_insert_of_mem 0 rfl)
  have hc₀_lt : c₀ (idx0 hn) < 1 / 2 := by
    have h1 := abs_coord_sub_le_dist 0 c₀ (idx0 hn); rw [PiLp.zero_apply, zero_sub, abs_neg] at h1
    linarith [le_abs_self (c₀ (idx0 hn)), hc₀_dist.trans_lt hlt]
  have hc₁_gt : 1 / 2 < c₁ (idx0 hn) := by
    have h1 := abs_coord_sub_le_dist (unitVec hn) c₁ (idx0 hn)
    have h3 : unitVec hn (idx0 hn) = 1 := by simp [unitVec_def]
    linarith [le_abs_self (unitVec hn (idx0 hn) - c₁ (idx0 hn)), hc₁_dist.trans_lt hlt]
  let s : ℝ := (1 / 2 - c₀ (idx0 hn)) / (c₁ (idx0 hn) - c₀ (idx0 hn))
  have hden : 0 < c₁ (idx0 hn) - c₀ (idx0 hn) := by linarith
  let m : EuclideanSpace ℝ (Fin n) := (1 - s) • c₀ + s • c₁
  have hmC : m ∈ C := hC hc₀ hc₁ (sub_nonneg.mpr ((div_le_one hden).mpr (by linarith)))
    (div_nonneg (by linarith) hden.le) (by ring)
  have hm_coord : m (idx0 hn) = 1 / 2 := by
    simp only [m, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, s]; field_simp [hden.ne']; ring
  obtain ⟨a, haA, hma⟩ := C.exists_mem_dist_le (twoPointBasisPair hn) hmC
  have hma_lt : dist m a < 1 / 2 := hma.trans_lt (by rwa [dist_comm])
  have hma_ge : 1 / 2 ≤ dist m a := le_trans (by
    rcases haA with rfl | rfl
    · rw [hm_coord]; norm_num
    · rw [hm_coord, show unitVec hn (idx0 hn) = 1 by simp [unitVec_def]]; norm_num)
    (abs_coord_sub_le_dist m a (idx0 hn))
  linarith

/-- On `EuclideanSpace ℝ (Fin n)` with `2 ≤ n`, the segment `[0, e₀]` (convex) and `{0, e₀}`
(non-convex) are both nontrivial compact subsets of `segment ℝ 0 e₀` where `ci`, `prob`, `env`, and
`ce` all collapse to `0` via totalized division, whereas `cihi` and `maxdist` distinguish them
(`cihi = 1`, `maxdist = 1` on `[0, e₀]` vs `cihi = 2 / 3`, `maxdist = 2 / 3` on `{0, e₀}`). -/
theorem euclidean_segment_domain_contrast {n : ℕ} (hn : 2 ≤ n) :
    ∃ A_conv A_nonconv : NontrivialCompacts (EuclideanSpace ℝ (Fin n)),
      Convex ℝ (A_conv.1 : Set (EuclideanSpace ℝ (Fin n))) ∧
        ¬ Convex ℝ (A_nonconv.1 : Set (EuclideanSpace ℝ (Fin n))) ∧
        volume.real (A_conv.1 : Set (EuclideanSpace ℝ (Fin n))) = 0 ∧
        volume.real (A_nonconv.1 : Set (EuclideanSpace ℝ (Fin n))) = 0 ∧
        ci A_conv.1 = 0 ∧ prob A_conv.1 = 0 ∧ env A_conv.1 = 0 ∧ ce A_conv.1 = 0 ∧
        ci A_nonconv.1 = 0 ∧ prob A_nonconv.1 = 0 ∧ env A_nonconv.1 = 0 ∧ ce A_nonconv.1 = 0 ∧
        cihi A_conv = 1 ∧ maxdist A_conv.1 = 1 ∧
        cihi A_nonconv = 2 / 3 ∧ maxdist A_nonconv.1 = 2 / 3 := by
  have hn1 : 1 ≤ n := by omega
  let e₀ : EuclideanSpace ℝ (Fin n) := unitVec hn1
  have he₀_ne : e₀ ≠ 0 := unitVec_ne_zero hn1
  have hseg_comp : IsCompact (segment ℝ 0 e₀) := by
    rw [← convexHull_pair 0 e₀]; exact ((Set.finite_singleton e₀).insert 0).isCompact_convexHull ℝ
  let A_conv : NontrivialCompacts (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨⟨segment ℝ 0 e₀, hseg_comp⟩, ⟨0, left_mem_segment ℝ 0 e₀⟩⟩,
      ⟨0, left_mem_segment ℝ 0 e₀, e₀, right_mem_segment ℝ 0 e₀, he₀_ne.symm⟩⟩
  let A_nonconv : NontrivialCompacts (EuclideanSpace ℝ (Fin n)) :=
    ⟨twoPointBasisPair hn1, twoPointBasisPair_nontrivial hn1⟩
  have hconv_seg : Convex ℝ (A_conv.1 : Set (EuclideanSpace ℝ (Fin n))) := convex_segment 0 e₀
  have hnot_conv : ¬ Convex ℝ (A_nonconv.1 : Set (EuclideanSpace ℝ (Fin n))) := fun h ↦ by
    have hmid := h (Set.mem_insert 0 _) (Set.mem_insert_of_mem 0 rfl)
      (by positivity) (by positivity) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_zero, zero_add] at hmid
    rcases hmid with hh0 | hhe
    · exact he₀_ne ((smul_eq_zero.mp hh0).resolve_left (by norm_num))
    · exact he₀_ne ((smul_eq_zero.mp (show (1 / 2 - 1 : ℝ) • e₀ = 0 by
        rw [sub_smul, one_smul, hhe, sub_self])).resolve_left (by norm_num))
  obtain ⟨hvol_c, -, hci_c, hprob_c, henv_c, hce_c⟩ :=
    euclidean_segment_degeneracy hn A_conv.1 Set.Subset.rfl
  obtain ⟨hvol_nc, -, hci_nc, hprob_nc, henv_nc, hce_nc⟩ :=
    euclidean_segment_degeneracy hn A_nonconv.1 fun x hx ↦ by
      rcases hx with rfl | rfl <;> [exact left_mem_segment ℝ 0 e₀; exact right_mem_segment ℝ 0 e₀]
  have hcihi_nc : cihi A_nonconv = 2 / 3 := by
    rw [cihi_def, diam_twoPointBasisPair hn1, distToConvex_twoPointBasisPair hn1]; norm_num
  have hmax_nc : maxdist A_nonconv.1 = 2 / 3 := by
    rw [maxdist_def, dist_twoPointBasisPair_convexHull hn1]; norm_num
  exact ⟨A_conv, A_nonconv, hconv_seg, hnot_conv, hvol_c, hvol_nc, hci_c, hprob_c, henv_c, hce_c,
    hci_nc, hprob_nc, henv_nc, hce_nc, (cihi_eq_one_iff A_conv).mpr hconv_seg,
    (maxdist_eq_one_iff_convex A_conv.1).mpr hconv_seg, hcihi_nc, hmax_nc⟩

private lemma volumeReal_singleton_zero {n : ℕ} (hn : 1 ≤ n) :
    volume.real ({(0 : EuclideanSpace ℝ (Fin n))} : Set _) = 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨0, unitVec hn, (unitVec_ne_zero hn).symm⟩⟩
  simp [measureReal_def, measure_singleton]

private lemma not_isStandardisedTwo_singleton_zero {n : ℕ}
    {m : NonemptyCompacts (EuclideanSpace ℝ (Fin n)) → ℝ} (hm : m {0} = 0) :
    ¬ IsStandardisedTwo m := fun h ↦ by
  have h1 := (h {0}).mpr (by rw [NonemptyCompacts.coe_singleton]; exact convex_singleton 0)
  linarith

/-- On `EuclideanSpace ℝ (Fin n)` with `1 ≤ n`, `prob` fails Standardisation 2. -/
theorem not_isStandardisedTwo_prob {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsStandardisedTwo (prob (E := EuclideanSpace ℝ (Fin n))) :=
  not_isStandardisedTwo_singleton_zero (by
    rw [prob_def, NonemptyCompacts.coe_singleton, volumeReal_singleton_zero hn, sq, mul_zero,
      div_zero])

/-- On `EuclideanSpace ℝ (Fin n)` with `1 ≤ n`, `env` fails Standardisation 2. -/
theorem not_isStandardisedTwo_env {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsStandardisedTwo (env (E := EuclideanSpace ℝ (Fin n))) :=
  not_isStandardisedTwo_singleton_zero (by
    rw [env_def, NonemptyCompacts.coe_singleton, convexHull_singleton, volumeReal_singleton_zero hn,
      div_zero])

/-- On `EuclideanSpace ℝ (Fin n)` with `1 ≤ n`, `ci` fails Standardisation 2. -/
theorem not_isStandardisedTwo_ci {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsStandardisedTwo (ci (E := EuclideanSpace ℝ (Fin n))) :=
  not_isStandardisedTwo_singleton_zero (by
    rw [ci_def, NonemptyCompacts.coe_singleton, volumeReal_singleton_zero hn, div_zero])

/-- On `NontrivialCompacts (EuclideanSpace ℝ (Fin n))` with `2 ≤ n`, `prob` fails
Standardisation 2 (witnessed by the convex segment `[0, e₀]`). -/
theorem not_isStandardisedTwoNontrivial_prob {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsStandardisedTwoNontrivial
      (fun A : NontrivialCompacts (EuclideanSpace ℝ (Fin n)) ↦ prob A.1) := fun h ↦ by
  obtain ⟨A_conv, -, hconv, -, -, -, -, hprob, -⟩ := euclidean_segment_domain_contrast hn
  linarith [(h A_conv).mpr hconv]

/-- On `NontrivialCompacts (EuclideanSpace ℝ (Fin n))` with `2 ≤ n`, `env` fails
Standardisation 2. -/
theorem not_isStandardisedTwoNontrivial_env {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsStandardisedTwoNontrivial
      (fun A : NontrivialCompacts (EuclideanSpace ℝ (Fin n)) ↦ env A.1) := fun h ↦ by
  obtain ⟨A_conv, -, hconv, -, -, -, -, -, henv, -⟩ := euclidean_segment_domain_contrast hn
  linarith [(h A_conv).mpr hconv]

/-- On `NontrivialCompacts (EuclideanSpace ℝ (Fin n))` with `2 ≤ n`, `ci` fails
Standardisation 2. -/
theorem not_isStandardisedTwoNontrivial_ci {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsStandardisedTwoNontrivial
      (fun A : NontrivialCompacts (EuclideanSpace ℝ (Fin n)) ↦ ci A.1) := fun h ↦ by
  obtain ⟨A_conv, -, hconv, -, -, -, hci, -⟩ := euclidean_segment_domain_contrast hn
  linarith [(h A_conv).mpr hconv]

end DomainDegeneracy

end ConvexityMeasure

end Papers.arxiv_2306_02041

end
