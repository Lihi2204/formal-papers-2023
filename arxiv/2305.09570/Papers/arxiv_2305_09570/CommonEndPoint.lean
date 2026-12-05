module

/- Source paper attribution (adapted work):
   Adapted from: Talat Nazir and Sergei Silvestrov, "Common end points of multivalued mappings
   in ordered metric spaces", arXiv:2305.09570 (v1), https://arxiv.org/abs/2305.09570v1.
   Copyright (c) 2023 Talat Nazir and Sergei Silvestrov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2305_09570.WeakContraction

/-!
# Common End-Point Theorems in Ordered Metric Spaces

Section 2 main existence and uniqueness theorems (`\label{TheoremNazSe:1}` and
`\label{TheoremNazSe:2}`) for multivalued generalized $(\psi, \varphi)$-weak contractions in
complete ordered $L_\downarrow$ and $L_\uparrow$ metric spaces
(`main.tex`, `arXiv:2305.09570v1`, lines 375–617 and 685–698)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Downward-ordered metric spaces**:
   - `exists_commonEndPt_of_isPartiallyDominated`: existence of a common end point $u \in X$ with
     $S(u) = T(u) = \{u\}$ for two partially dominated mappings $S, T : X \to B(X)$ satisfying a
     generalized $(\psi, \varphi)$-weak contractive condition on a complete ordered
     $L_\downarrow$ metric space.
   - `existsUnique_commonEndPt_of_isPartiallyDominated`: uniqueness (`∃! u, IsCommonEndPt S T u`)
     when any two common end points of $S$ and $T$ are comparable.
2. **Upward-ordered metric spaces**:
   - `exists_commonEndPt_of_isPartiallyDominating`: existence of a common end point for two
     partially dominating mappings on a complete ordered $L_\uparrow$ metric space via `OrderDual`.
   - `existsUnique_commonEndPt_of_isPartiallyDominating`: uniqueness under comparability of common
     end points.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_09570

open scoped Metric NNReal

section OrbitHelpers

private noncomputable def domOrbitStep {X : Type*} [LE X] {S T : X → Set X}
    (hS : IsPartiallyDominated S) (hT : IsPartiallyDominated T) (n : ℕ) (y : X) : X :=
  if Even n then Classical.choose ((isPartiallyDominated_iff.mp hS) y)
  else Classical.choose ((isPartiallyDominated_iff.mp hT) y)

private lemma domOrbitStep_mem_even {X : Type*} [LE X] {S T : X → Set X}
    (hS : IsPartiallyDominated S) (hT : IsPartiallyDominated T) {n : ℕ} (hn : Even n) (y : X) :
    domOrbitStep hS hT n y ∈ S y := by
  rw [domOrbitStep, ite_eq_left_iff.mpr fun h ↦ (h hn).elim]
  exact (Classical.choose_spec ((isPartiallyDominated_iff.mp hS) y)).1

private lemma domOrbitStep_mem_odd {X : Type*} [LE X] {S T : X → Set X}
    (hS : IsPartiallyDominated S) (hT : IsPartiallyDominated T) {n : ℕ} (hn : ¬ Even n) (y : X) :
    domOrbitStep hS hT n y ∈ T y := by
  rw [domOrbitStep, ite_eq_right_iff.mpr fun h ↦ (hn h).elim]
  exact (Classical.choose_spec ((isPartiallyDominated_iff.mp hT) y)).1

private lemma domOrbitStep_le {X : Type*} [LE X] {S T : X → Set X}
    (hS : IsPartiallyDominated S) (hT : IsPartiallyDominated T) (n : ℕ) (y : X) :
    domOrbitStep hS hT n y ≤ y := by
  by_cases hn : Even n
  · rw [domOrbitStep, ite_eq_left_iff.mpr fun h ↦ (h hn).elim]
    exact (Classical.choose_spec ((isPartiallyDominated_iff.mp hS) y)).2
  · rw [domOrbitStep, ite_eq_right_iff.mpr fun h ↦ (hn h).elim]
    exact (Classical.choose_spec ((isPartiallyDominated_iff.mp hT) y)).2

private noncomputable def domOrbit {X : Type*} [LE X] {S T : X → Set X}
    (hS : IsPartiallyDominated S) (hT : IsPartiallyDominated T) (x₀ : X) : ℕ → X
  | 0 => x₀
  | n + 1 => domOrbitStep hS hT n (domOrbit hS hT x₀ n)

private def orbitSet {X : Type*} (S T : X → Set X) (x : ℕ → X) (n : ℕ) : Set X :=
  if Even n then S (x n) else T (x n)

private lemma orbitSet_even {X : Type*} (S T : X → Set X) (x : ℕ → X) {n : ℕ} (hn : Even n) :
    orbitSet S T x n = S (x n) := ite_eq_left_iff.mpr fun h ↦ (h hn).elim

private lemma orbitSet_odd {X : Type*} (S T : X → Set X) (x : ℕ → X) {n : ℕ} (hn : ¬ Even n) :
    orbitSet S T x n = T (x n) := ite_eq_right_iff.mpr fun h ↦ (hn h).elim

private lemma domOrbit_succ_mem_orbitSet {X : Type*} [LE X] {S T : X → Set X}
    (hS : IsPartiallyDominated S) (hT : IsPartiallyDominated T) (x₀ : X) (n : ℕ) :
    domOrbit hS hT x₀ (n + 1) ∈ orbitSet S T (domOrbit hS hT x₀) n := by
  by_cases hn : Even n
  · rw [orbitSet_even S T _ hn]; exact domOrbitStep_mem_even hS hT hn _
  · rw [orbitSet_odd S T _ hn]; exact domOrbitStep_mem_odd hS hT hn _

private lemma domOrbit_antitone {X : Type*} [Preorder X] {S T : X → Set X}
    (hS : IsPartiallyDominated S) (hT : IsPartiallyDominated T) (x₀ : X) :
    Antitone (domOrbit hS hT x₀) := antitone_nat_of_succ_le fun n ↦ domOrbitStep_le hS hT n _

private lemma orbitSet_isBoundedNonempty {X : Type*} [PseudoMetricSpace X]
    {S T : X → Set X} (hS : Metric.IsBoundedNonemptyValued S)
    (hT : Metric.IsBoundedNonemptyValued T) (x : ℕ → X) (n : ℕ) :
    Metric.IsBoundedNonempty (orbitSet S T x n) := by
  by_cases hn : Even n
  · rw [orbitSet_even S T _ hn]; exact hS.isBoundedNonempty _
  · rw [orbitSet_odd S T _ hn]; exact hT.isBoundedNonempty _

private noncomputable def orbitStepDist {X : Type*} [PseudoMetricSpace X]
    (S T : X → Set X) (x : ℕ → X) (n : ℕ) : ℝ≥0 :=
  NNReal.mk (Metric.subsetSupDist (orbitSet S T x n) (orbitSet S T x (n + 1)))
    Metric.subsetSupDist_nonneg

private noncomputable def orbitGauge {X : Type*} [PseudoMetricSpace X]
    (S T : X → Set X) (x : ℕ → X) (n : ℕ) : ℝ≥0 :=
  if Even n then genContractionMax S T (x n) (x (n + 1))
  else genContractionMax S T (x (n + 1)) (x n)

private lemma orbitGauge_even {X : Type*} [PseudoMetricSpace X]
    (S T : X → Set X) (x : ℕ → X) {n : ℕ} (hn : Even n) :
    orbitGauge S T x n = genContractionMax S T (x n) (x (n + 1)) :=
  ite_eq_left_iff.mpr fun h ↦ (h hn).elim

private lemma orbitGauge_odd {X : Type*} [PseudoMetricSpace X]
    (S T : X → Set X) (x : ℕ → X) {n : ℕ} (hn : ¬ Even n) :
    orbitGauge S T x n = genContractionMax S T (x (n + 1)) (x n) :=
  ite_eq_right_iff.mpr fun h ↦ (hn h).elim

private lemma genContractionMax_step_le {X : Type*} [PseudoMetricSpace X]
    {F G : X → Set X} (hF : Metric.IsBoundedNonemptyValued F)
    (hG : Metric.IsBoundedNonemptyValued G) {u v w : X} (hv : v ∈ F u) (hw : w ∈ G v) :
    genContractionMax F G w v ≤
      max (NNReal.mk (Metric.subsetSupDist (F u) (G v)) Metric.subsetSupDist_nonneg)
        (NNReal.mk (Metric.subsetSupDist (G v) (F w)) Metric.subsetSupDist_nonneg) := by
  rw [genContractionMax_le_iff]
  have hFu := hF.isBoundedNonempty u; have hGv := hG.isBoundedNonempty v
  have hFw := hF.isBoundedNonempty w
  have hd : dist w v ≤ Metric.subsetSupDist (F u) (G v) := by
    rw [dist_comm]; exact Metric.dist_le_subsetSupDist_of_mem hFu.isBounded hGv.isBounded hv hw
  have hs1 := Metric.subsetSupDist_mono (Set.singleton_subset_iff.mpr hw) Set.Subset.rfl
    hGv.isBounded hFw.isBounded
  have hs2 := Metric.subsetSupDist_mono (Set.singleton_subset_iff.mpr hv) Set.Subset.rfl
    hFu.isBounded hGv.isBounded
  have hinf1 : Metric.subsetInfDist {w} (G v) = 0 :=
    Metric.subsetInfDist_eq_zero_of_not_disjoint
      (Set.not_disjoint_iff.mpr ⟨w, Set.mem_singleton w, hw⟩)
  have hinf2 : Metric.subsetInfDist {v} (F w) ≤
      Metric.subsetSupDist (F u) (G v) + Metric.subsetSupDist (G v) (F w) :=
    (Metric.subsetInfDist_le_subsetSupDist (Metric.isBoundedNonempty_singleton v) hFw).trans
      ((Metric.subsetSupDist_mono (Set.singleton_subset_iff.mpr hv) Set.Subset.rfl
        hFu.isBounded hFw.isBounded).trans (subsetSupDist_triangle hFu hGv hFw))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← NNReal.coe_le_coe]
    simpa only [coe_nndist, NNReal.coe_max, NNReal.coe_mk] using le_max_of_le_left hd
  · rw [← NNReal.coe_le_coe]
    simpa only [NNReal.coe_max, NNReal.coe_mk] using le_max_of_le_right hs1
  · rw [← NNReal.coe_le_coe]
    simpa only [NNReal.coe_max, NNReal.coe_mk] using le_max_of_le_left hs2
  · rw [← NNReal.coe_le_coe]
    simp only [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_ofNat, NNReal.coe_add, NNReal.coe_mk,
      NNReal.coe_max, hinf1, zero_add]
    have hm1 := le_max_left (Metric.subsetSupDist (F u) (G v)) (Metric.subsetSupDist (G v) (F w))
    have hm2 := le_max_right (Metric.subsetSupDist (F u) (G v)) (Metric.subsetSupDist (G v) (F w))
    linarith

private lemma orbitStepDist_le_orbitGauge {X : Type*} [MetricSpace X] [Preorder X]
    {S T : X → Set X} {ψ φ : ℝ≥0 → ℝ≥0} (hST : IsGenWeakContraction S T ψ φ)
    (hψ_mono : Monotone ψ) (hφ0 : ∀ r : ℝ≥0, φ r = 0 → r = 0)
    {x : ℕ → X} (hx : Antitone x) (n : ℕ) : orbitStepDist S T x n ≤ orbitGauge S T x n := by
  have hcomp := isComparablePair_of_antitone hx n (n + 1)
  by_cases hn : Even n
  · have hn1 : ¬ Even (n + 1) := by simpa [Nat.even_add_one] using hn
    simp only [orbitStepDist, orbitGauge_even S T x hn, orbitSet_even S T x hn,
      orbitSet_odd S T x hn1]
    exact subsetSupDist_le_genContractionMax hST hψ_mono hφ0 hcomp
  · have hn1 : Even (n + 1) := Nat.even_add_one.mpr hn
    simp only [orbitStepDist, orbitGauge_odd S T x hn, orbitSet_odd S T x hn,
      orbitSet_even S T x hn1]
    have hcomm : NNReal.mk (Metric.subsetSupDist (T (x n)) (S (x (n + 1))))
        Metric.subsetSupDist_nonneg = NNReal.mk (Metric.subsetSupDist (S (x (n + 1))) (T (x n)))
        Metric.subsetSupDist_nonneg := by ext; exact Metric.subsetSupDist_comm _ _
    rw [hcomm]; exact subsetSupDist_le_genContractionMax hST hψ_mono hφ0 hcomp.symm

private lemma orbitStepDist_contraction_ineq {X : Type*} [PseudoMetricSpace X] [Preorder X]
    {S T : X → Set X} {ψ φ : ℝ≥0 → ℝ≥0} (hST : IsGenWeakContraction S T ψ φ)
    {x : ℕ → X} (hx : Antitone x) (n : ℕ) :
    (ψ (orbitStepDist S T x n) : ℝ) ≤
      (ψ (orbitGauge S T x n) : ℝ) - (φ (orbitGauge S T x n) : ℝ) := by
  have hcomp := isComparablePair_of_antitone hx n (n + 1)
  by_cases hn : Even n
  · have hn1 : ¬ Even (n + 1) := by simpa [Nat.even_add_one] using hn
    simp only [orbitStepDist, orbitGauge_even S T x hn, orbitSet_even S T x hn,
      orbitSet_odd S T x hn1]; exact hST.apply_le hcomp
  · have hn1 : Even (n + 1) := Nat.even_add_one.mpr hn
    simp only [orbitStepDist, orbitGauge_odd S T x hn, orbitSet_odd S T x hn,
      orbitSet_even S T x hn1]; exact hST.apply_real_le hcomp.symm (Metric.subsetSupDist_comm _ _)

private lemma orbitGauge_succ_le_max {X : Type*} [PseudoMetricSpace X] [LE X]
    {S T : X → Set X} {ψ φ : ℝ≥0 → ℝ≥0} (hS : IsPartiallyDominated S)
    (hT : IsPartiallyDominated T) (hST : IsGenWeakContraction S T ψ φ) (x₀ : X) (k : ℕ) :
    orbitGauge S T (domOrbit hS hT x₀) (k + 1) ≤
      max (orbitStepDist S T (domOrbit hS hT x₀) k)
        (orbitStepDist S T (domOrbit hS hT x₀) (k + 1)) := by
  set x := domOrbit hS hT x₀
  by_cases hk : Even k
  · have hk1 : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
    have hk2 : Even (k + 2) := Nat.even_add_one.mpr hk1
    simp only [orbitGauge_odd S T x hk1, orbitStepDist, orbitSet_even S T x hk,
      orbitSet_odd S T x hk1, orbitSet_even S T x hk2]
    exact genContractionMax_step_le hST.isBoundedNonemptyValued_left
      hST.isBoundedNonemptyValued_right (domOrbitStep_mem_even hS hT hk _)
      (domOrbitStep_mem_odd hS hT hk1 _)
  · have hk1 : Even (k + 1) := Nat.even_add_one.mpr hk
    have hk2 : ¬ Even (k + 2) := by simpa [Nat.even_add_one] using hk1
    simp only [orbitGauge_even S T x hk1, orbitStepDist, orbitSet_odd S T x hk,
      orbitSet_even S T x hk1, orbitSet_odd S T x hk2]
    rw [genContractionMax_swap T S (x (k + 2)) (x (k + 1))]
    exact genContractionMax_step_le hST.isBoundedNonemptyValued_right
      hST.isBoundedNonemptyValued_left (domOrbitStep_mem_odd hS hT hk _)
      (domOrbitStep_mem_even hS hT hk1 _)

private lemma orbitStepDist_antitone {X : Type*} [MetricSpace X] [Preorder X]
    {S T : X → Set X} {ψ φ : ℝ≥0 → ℝ≥0} (hS : IsPartiallyDominated S)
    (hT : IsPartiallyDominated T) (hST : IsGenWeakContraction S T ψ φ) (hψ_mono : Monotone ψ)
    (hφ0 : ∀ r : ℝ≥0, φ r = 0 → r = 0) (x₀ : X) :
    Antitone (orbitStepDist S T (domOrbit hS hT x₀)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  set x := domOrbit hS hT x₀; have hx := domOrbit_antitone hS hT x₀
  by_contra! hlt
  have hM_eq : orbitGauge S T x (k + 1) = orbitStepDist S T x (k + 1) :=
    le_antisymm ((orbitGauge_succ_le_max hS hT hST x₀ k).trans (max_le hlt.le le_rfl))
      (orbitStepDist_le_orbitGauge hST hψ_mono hφ0 hx (k + 1))
  have hineq := orbitStepDist_contraction_ineq hST hx (k + 1); rw [hM_eq] at hineq
  have hφ_eq : φ (orbitStepDist S T x (k + 1)) = 0 := by
    rw [← NNReal.coe_eq_zero]; linarith [NNReal.coe_nonneg (φ (orbitStepDist S T x (k + 1)))]
  rw [hφ0 _ hφ_eq] at hlt; exact absurd hlt (not_lt_of_ge bot_le)

private lemma orbitStepDist_tendsto_zero {X : Type*} [MetricSpace X] [Preorder X]
    {S T : X → Set X} {ψ φ : ℝ≥0 → ℝ≥0} (hS : IsPartiallyDominated S)
    (hT : IsPartiallyDominated T) (hST : IsGenWeakContraction S T ψ φ) (hψ : ψ ∈ Upsilon)
    (hφ : ∀ t : ℕ → ℝ≥0, Filter.Tendsto (φ ∘ t) Filter.atTop (nhds 0) →
      Filter.Tendsto t Filter.atTop (nhds 0)) (x₀ : X) :
    Filter.Tendsto (orbitStepDist S T (domOrbit hS hT x₀)) Filter.atTop (nhds 0) := by
  set x := domOrbit hS hT x₀; set a := orbitStepDist S T x
  have hx := domOrbit_antitone hS hT x₀
  have hφ0 : ∀ r : ℝ≥0, φ r = 0 → r = 0 := fun _ hr ↦ eq_zero_of_apply_eq_zero hφ hr
  have ha_anti := orbitStepDist_antitone hS hT hST (monotone_of_mem_upsilon hψ) hφ0 x₀
  let L : ℝ≥0 := NNReal.mk (⨅ n : ℕ, (a n : ℝ)) (le_ciInf fun n ↦ NNReal.coe_nonneg (a n))
  have ha_lim : Filter.Tendsto a Filter.atTop (nhds L) := NNReal.tendsto_coe.mp <|
    tendsto_atTop_ciInf (fun _ _ hmn ↦ NNReal.coe_le_coe.mpr (ha_anti hmn))
      ⟨0, by rintro _ ⟨n, rfl⟩; exact NNReal.coe_nonneg _⟩
  have ha_succ : Filter.Tendsto (fun k ↦ a (k + 1)) Filter.atTop (nhds L) :=
    ha_lim.comp (Filter.tendsto_add_atTop_nat 1)
  have hM_lim : Filter.Tendsto (fun k ↦ orbitGauge S T x (k + 1)) Filter.atTop (nhds L) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le ha_succ ha_lim
      (fun k ↦ orbitStepDist_le_orbitGauge hST (monotone_of_mem_upsilon hψ) hφ0 hx (k + 1))
      fun k ↦ (orbitGauge_succ_le_max hS hT hST x₀ k).trans
        (max_le le_rfl (ha_anti (Nat.le_succ k)))
  have hφR : Filter.Tendsto (fun k ↦ (φ (orbitGauge S T x (k + 1)) : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_sub_coe_of_mem_upsilon hψ hM_lim ha_succ) (fun _ ↦ NNReal.coe_nonneg _)
      fun k ↦ by linarith [orbitStepDist_contraction_ineq hST hx (k + 1)]
  exact (tendsto_nhds_unique hM_lim (hφ _ (NNReal.tendsto_coe.mp hφR))) ▸ ha_lim

private lemma dist_domOrbit_succ_le {X : Type*} [PseudoMetricSpace X] [LE X]
    {S T : X → Set X} (hS : IsPartiallyDominated S) (hT : IsPartiallyDominated T)
    (hSb : Metric.IsBoundedNonemptyValued S) (hTb : Metric.IsBoundedNonemptyValued T)
    (x₀ : X) (n : ℕ) :
    dist (domOrbit hS hT x₀ (n + 1)) (domOrbit hS hT x₀ (n + 2)) ≤
      (orbitStepDist S T (domOrbit hS hT x₀) n : ℝ) :=
  Metric.dist_le_subsetSupDist_of_mem (orbitSet_isBoundedNonempty hSb hTb _ n).isBounded
    (orbitSet_isBoundedNonempty hSb hTb _ (n + 1)).isBounded
    (domOrbit_succ_mem_orbitSet hS hT x₀ n) (domOrbit_succ_mem_orbitSet hS hT x₀ (n + 1))

private lemma subsetSupDist_singleton_orbitSet_succ_le {X : Type*} [PseudoMetricSpace X]
    {S T : X → Set X} (hS : Metric.IsBoundedNonemptyValued S)
    (hT : Metric.IsBoundedNonemptyValued T) {x : ℕ → X}
    (hx : ∀ n : ℕ, x (n + 1) ∈ orbitSet S T x n) (n : ℕ) :
    Metric.subsetSupDist {x (n + 1)} (orbitSet S T x (n + 1)) ≤ (orbitStepDist S T x n : ℝ) :=
  Metric.subsetSupDist_mono (Set.singleton_subset_iff.mpr (hx n)) Set.Subset.rfl
    (orbitSet_isBoundedNonempty hS hT x n).isBounded
    (orbitSet_isBoundedNonempty hS hT x (n + 1)).isBounded

private lemma domOrbit_dist_succ_tendsto_zero {X : Type*} [MetricSpace X] [Preorder X]
    {S T : X → Set X} {ψ φ : ℝ≥0 → ℝ≥0} (hS : IsPartiallyDominated S)
    (hT : IsPartiallyDominated T) (hST : IsGenWeakContraction S T ψ φ) (hψ : ψ ∈ Upsilon)
    (hφ : ∀ t : ℕ → ℝ≥0, Filter.Tendsto (φ ∘ t) Filter.atTop (nhds 0) →
      Filter.Tendsto t Filter.atTop (nhds 0)) (x₀ : X) :
    Filter.Tendsto (fun n ↦ dist (domOrbit hS hT x₀ n) (domOrbit hS hT x₀ (n + 1)))
      Filter.atTop (nhds 0) :=
  (Filter.tendsto_add_atTop_iff_nat 1).mp <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (NNReal.continuous_coe.continuousAt.tendsto.comp
        (orbitStepDist_tendsto_zero hS hT hST hψ hφ x₀))
      (fun _ ↦ dist_nonneg) (fun n ↦ dist_domOrbit_succ_le hS hT hST.isBoundedNonemptyValued_left
        hST.isBoundedNonemptyValued_right x₀ n)

private lemma limit_eq_zero_of_contraction {X : Type*} [PseudoMetricSpace X] [LE X]
    {S T : X → Set X} {ψ φ : ℝ≥0 → ℝ≥0} (hST : IsGenWeakContraction S T ψ φ)
    (hψ : ψ ∈ Upsilon) (hφ : ∀ t : ℕ → ℝ≥0, Filter.Tendsto (φ ∘ t) Filter.atTop (nhds 0) →
      Filter.Tendsto t Filter.atTop (nhds 0))
    {y z : ℕ → X} (hcomp : ∀ k, IsComparablePair (y k) (z k)) {L : ℝ≥0}
    (hM : Filter.Tendsto (fun k ↦ (genContractionMax S T (y k) (z k) : ℝ))
      Filter.atTop (nhds (L : ℝ)))
    (hD : Filter.Tendsto (fun k ↦ Metric.subsetSupDist (S (y k)) (T (z k)))
      Filter.atTop (nhds (L : ℝ))) : L = 0 := by
  have hM_nn : Filter.Tendsto (fun k ↦ genContractionMax S T (y k) (z k)) Filter.atTop (nhds L) :=
    NNReal.tendsto_coe.mp hM
  have hD_nn : Filter.Tendsto (fun k ↦ NNReal.mk (Metric.subsetSupDist (S (y k)) (T (z k)))
      Metric.subsetSupDist_nonneg) Filter.atTop (nhds L) := NNReal.tendsto_coe.mp hD
  have hsub := tendsto_sub_coe_of_mem_upsilon hψ hM_nn hD_nn
  have hφR : Filter.Tendsto (fun k ↦ (φ (genContractionMax S T (y k) (z k)) : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsub
      (fun _ ↦ NNReal.coe_nonneg _) (fun k ↦ by linarith [hST.apply_le (hcomp k)])
  exact tendsto_nhds_unique hM_nn (hφ _ (NNReal.tendsto_coe.mp hφR))

private lemma not_cauchySeq_exists_even_pair {X : Type*} [MetricSpace X] [LE X]
    {S T : X → Set X} (hS : IsPartiallyDominated S) (hT : IsPartiallyDominated T)
    (hSb : Metric.IsBoundedNonemptyValued S) (hTb : Metric.IsBoundedNonemptyValued T) {x₀ : X}
    (hdist0 : Filter.Tendsto (fun n ↦ dist (domOrbit hS hT x₀ n) (domOrbit hS hT x₀ (n + 1)))
      Filter.atTop (nhds 0)) (hnc : ¬ CauchySeq (domOrbit hS hT x₀)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ m n : ℕ, N < m ∧ m < n ∧
      ε ≤ Metric.subsetSupDist (orbitSet S T (domOrbit hS hT x₀) (2 * m))
        (orbitSet S T (domOrbit hS hT x₀) (2 * n)) := by
  set x := domOrbit hS hT x₀; rw [Metric.cauchySeq_iff] at hnc; push Not at hnc
  obtain ⟨ε₀, hε₀, hfail⟩ := hnc; refine ⟨ε₀ / 2, half_pos hε₀, fun N ↦ ?_⟩
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hdist0) (ε₀ / 4) (by linarith)
  obtain ⟨p, hp, q, hq, hpq⟩ := hfail (max (2 * (N + 1)) M₀)
  have hstep : ∀ r, M₀ ≤ r → dist (x r) (x (2 * (r / 2) + 1)) < ε₀ / 4 := by
    intro r hr; rcases Nat.even_or_odd' r with ⟨m, rfl | rfl⟩
    · simpa [Real.dist_eq, abs_zero] using hM₀ (2 * m) (by simpa using hr)
    · rw [show (2 * m + 1) / 2 = m by omega, dist_self]; linarith
  have htri := dist_triangle4 (x p) (x (2 * (p / 2) + 1)) (x (2 * (q / 2) + 1)) (x q)
  have hmid : ε₀ / 2 < dist (x (2 * (p / 2) + 1)) (x (2 * (q / 2) + 1)) := by
    have := hstep p ((le_max_right _ _).trans hp); have := hstep q ((le_max_right _ _).trans hq)
    rw [dist_comm (x (2 * (q / 2) + 1)) (x q)] at htri; linarith
  have hm_lt : N < p / 2 := Nat.lt_of_succ_le (Nat.le_div_iff_mul_le (by norm_num) |>.mpr
    (by linarith [(le_max_left (2 * (N + 1)) M₀).trans hp]))
  have hn_lt : N < q / 2 := Nat.lt_of_succ_le (Nat.le_div_iff_mul_le (by norm_num) |>.mpr
    (by linarith [(le_max_left (2 * (N + 1)) M₀).trans hq]))
  have hne : p / 2 ≠ q / 2 := fun h ↦ by rw [h, dist_self] at hmid; linarith
  have hsub : ε₀ / 2 ≤ Metric.subsetSupDist (orbitSet S T x (2 * (p / 2)))
      (orbitSet S T x (2 * (q / 2))) := hmid.le.trans <| Metric.dist_le_subsetSupDist_of_mem
    (orbitSet_isBoundedNonempty hSb hTb x _).isBounded
    (orbitSet_isBoundedNonempty hSb hTb x _).isBounded
    (domOrbit_succ_mem_orbitSet hS hT x₀ _) (domOrbit_succ_mem_orbitSet hS hT x₀ _)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨p / 2, q / 2, hm_lt, hlt, hsub⟩
  · rw [Metric.subsetSupDist_comm] at hsub; exact ⟨q / 2, p / 2, hn_lt, hgt, hsub⟩

private lemma not_cauchySeq_exists_minimal_seq {X : Type*} [PseudoMetricSpace X]
    {S T : X → Set X} (hSb : Metric.IsBoundedNonemptyValued S)
    (hTb : Metric.IsBoundedNonemptyValued T) {x : ℕ → X} {ε : ℝ} (hε : 0 < ε)
    (ha0 : Filter.Tendsto (fun n ↦ (orbitStepDist S T x n : ℝ)) Filter.atTop (nhds 0))
    (hex : ∀ N : ℕ, ∃ m n : ℕ, N < m ∧ m < n ∧
      ε ≤ Metric.subsetSupDist (orbitSet S T x (2 * m)) (orbitSet S T x (2 * n))) :
    ∃ m n : ℕ → ℕ, (∀ k, k < m k ∧ m k < n k) ∧
      (∀ k, ε ≤ Metric.subsetSupDist (orbitSet S T x (2 * m k)) (orbitSet S T x (2 * n k))) ∧
      (∀ k, Metric.subsetSupDist (orbitSet S T x (2 * m k))
        (orbitSet S T x (2 * (n k - 1))) < ε) := by
  classical
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp ha0) (ε / 2) (half_pos hε)
  let P (k : ℕ) := hex (max k K₀); let m : ℕ → ℕ := fun k ↦ (P k).choose
  have hm_spec : ∀ k, max k K₀ < m k ∧ ∃ n, m k < n ∧
      ε ≤ Metric.subsetSupDist (orbitSet S T x (2 * m k)) (orbitSet S T x (2 * n)) :=
    fun k ↦ let ⟨n, hn1, hn2, hn3⟩ := (P k).choose_spec; ⟨hn1, n, hn2, hn3⟩
  let n : ℕ → ℕ := fun k ↦ Nat.find (hm_spec k).2
  refine ⟨m, n, fun k ↦ ⟨(le_max_left k K₀).trans_lt (hm_spec k).1,
      (Nat.find_spec (hm_spec k).2).1⟩, fun k ↦ (Nat.find_spec (hm_spec k).2).2, fun k ↦ ?_⟩
  have hm_gt : m k < n k := (Nat.find_spec (hm_spec k).2).1
  by_cases hpred : n k - 1 = m k
  · rw [hpred]
    have hself := subsetSupDist_self_le_two_mul
      (orbitSet_isBoundedNonempty hSb hTb x (2 * m k))
      (orbitSet_isBoundedNonempty hSb hTb x (2 * m k + 1))
    have hK : K₀ ≤ 2 * m k := by have := (le_max_right k K₀).trans_lt (hm_spec k).1; omega
    have hstep : (orbitStepDist S T x (2 * m k) : ℝ) < ε / 2 := by
      simpa [Real.dist_eq] using hK₀ (2 * m k) hK
    have hstep' : Metric.subsetSupDist (orbitSet S T x (2 * m k))
        (orbitSet S T x (2 * m k + 1)) < ε / 2 := hstep
    linarith
  · have hm_lt_pred : m k < n k - 1 := by omega
    have hnot := Nat.find_min (hm_spec k).2 (show n k - 1 < n k by omega)
    push Not at hnot; exact hnot hm_lt_pred

private lemma domOrbit_cauchySeq {X : Type*} [MetricSpace X] [Preorder X]
    {S T : X → Set X} {ψ φ : ℝ≥0 → ℝ≥0} (hS : IsPartiallyDominated S)
    (hT : IsPartiallyDominated T) (hST : IsGenWeakContraction S T ψ φ) (hψ : ψ ∈ Upsilon)
    (hφ : ∀ t : ℕ → ℝ≥0, Filter.Tendsto (φ ∘ t) Filter.atTop (nhds 0) →
      Filter.Tendsto t Filter.atTop (nhds 0)) (x₀ : X) : CauchySeq (domOrbit hS hT x₀) := by
  set x := domOrbit hS hT x₀; set A := orbitSet S T x; set a := orbitStepDist S T x
  have hSb := hST.isBoundedNonemptyValued_left; have hTb := hST.isBoundedNonemptyValued_right
  have hx_anti := domOrbit_antitone hS hT x₀
  have hφ0 : ∀ r : ℝ≥0, φ r = 0 → r = 0 := fun _ hr ↦ eq_zero_of_apply_eq_zero hφ hr
  have ha0 : Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (nhds 0) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp (orbitStepDist_tendsto_zero hS hT hST hψ hφ x₀)
  by_contra hnc
  obtain ⟨ε, hε, hex⟩ := not_cauchySeq_exists_even_pair hS hT hSb hTb
    (domOrbit_dist_succ_tendsto_zero hS hT hST hψ hφ x₀) hnc
  obtain ⟨m, n, hmn, hge, hlt⟩ := not_cauchySeq_exists_minimal_seq hSb hTb hε ha0 hex
  have ha_sub : ∀ (f : ℕ → ℕ), (∀ k, k ≤ f k) →
      Filter.Tendsto (fun k ↦ (a (f k) : ℝ)) Filter.atTop (nhds 0) := fun f hf ↦
    ha0.comp (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ hk.trans (hf k)⟩)
  have h_even_lim : Filter.Tendsto (fun k ↦ Metric.subsetSupDist (A (2 * m k)) (A (2 * n k)))
      Filter.atTop (nhds ε) := by
    have ha1 := ha_sub (fun k ↦ 2 * (n k - 1)) fun k ↦ by
      have := (hmn k).1; have := (hmn k).2; omega
    have ha2 := ha_sub (fun k ↦ 2 * n k - 1) fun k ↦ by
      have := (hmn k).1; have := (hmn k).2; omega
    have hupper : Filter.Tendsto (fun k ↦ ε + (a (2 * (n k - 1)) : ℝ) + (a (2 * n k - 1) : ℝ))
        Filter.atTop (nhds ε) := by simpa only [add_zero] using (tendsto_const_nhds.add ha1).add ha2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper hge fun k ↦ ?_
    have h1 := (hmn k).2
    have ht1 := subsetSupDist_triangle (orbitSet_isBoundedNonempty hSb hTb x (2 * m k))
      (orbitSet_isBoundedNonempty hSb hTb x (2 * (n k - 1)))
      (orbitSet_isBoundedNonempty hSb hTb x (2 * n k))
    have ht2 := subsetSupDist_triangle (orbitSet_isBoundedNonempty hSb hTb x (2 * (n k - 1)))
      (orbitSet_isBoundedNonempty hSb hTb x (2 * n k - 1))
      (orbitSet_isBoundedNonempty hSb hTb x (2 * n k))
    have he1 : 2 * (n k - 1) + 1 = 2 * n k - 1 := by omega
    have he2 : (2 * n k - 1) + 1 = 2 * n k := by omega
    have ha1_eq : (a (2 * (n k - 1)) : ℝ) =
        Metric.subsetSupDist (A (2 * (n k - 1))) (A (2 * n k - 1)) := by
      simp [a, orbitStepDist, A, he1]
    have ha2_eq : (a (2 * n k - 1) : ℝ) =
        Metric.subsetSupDist (A (2 * n k - 1)) (A (2 * n k)) := by
      simp [a, orbitStepDist, A, he2]
    linarith [hlt k]
  have ha2n := ha_sub (fun k ↦ 2 * n k) fun k ↦ by have := (hmn k).1; have := (hmn k).2; omega
  have ha2m1 := ha_sub (fun k ↦ 2 * m k - 1) fun k ↦ by have := (hmn k).1; omega
  have h_odd_lim : Filter.Tendsto
      (fun k ↦ Metric.subsetSupDist (A (2 * m k)) (A (2 * n k + 1))) Filter.atTop (nhds ε) := by
    have ha2n_neg : Filter.Tendsto (fun k ↦ -(a (2 * n k) : ℝ)) Filter.atTop (nhds 0) := by
      simpa only [neg_zero] using ha2n.neg
    have hdiff0 : Filter.Tendsto (fun k ↦ Metric.subsetSupDist (A (2 * m k)) (A (2 * n k + 1)) -
        Metric.subsetSupDist (A (2 * m k)) (A (2 * n k))) Filter.atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le ha2n_neg ha2n (fun k ↦ ?_) (fun k ↦ ?_)
      all_goals
        have hle := abs_subsetSupDist_sub_le (orbitSet_isBoundedNonempty hSb hTb x (2 * m k))
          (orbitSet_isBoundedNonempty hSb hTb x (2 * n k + 1))
          (orbitSet_isBoundedNonempty hSb hTb x (2 * n k))
        have haeq : Metric.subsetSupDist (A (2 * n k + 1)) (A (2 * n k)) = (a (2 * n k) : ℝ) := by
          rw [Metric.subsetSupDist_comm]; rfl
        rw [haeq, abs_le] at hle; linarith [hle.1, hle.2]
    simpa using hdiff0.add h_even_lim
  have hAe : ∀ k, A (2 * m k) = S (x (2 * m k)) := fun k ↦ orbitSet_even S T x (even_two_mul _)
  have hAo : ∀ k, A (2 * n k + 1) = T (x (2 * n k + 1)) :=
    fun k ↦ orbitSet_odd S T x (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one _))
  have hM_lim : Filter.Tendsto
      (fun k ↦ (genContractionMax S T (x (2 * m k)) (x (2 * n k + 1)) : ℝ))
      Filter.atTop (nhds ε) := by
    have hupper : Filter.Tendsto (fun k ↦ Metric.subsetSupDist (A (2 * m k)) (A (2 * n k)) +
        (a (2 * m k - 1) : ℝ) + (a (2 * n k) : ℝ)) Filter.atTop (nhds ε) := by
      simpa only [add_zero] using (h_even_lim.add ha2m1).add ha2n
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h_odd_lim hupper (fun k ↦ ?_) (fun k ↦ ?_)
    · have hsub := subsetSupDist_le_genContractionMax hST (monotone_of_mem_upsilon hψ) hφ0
        (isComparablePair_of_antitone hx_anti (2 * m k) (2 * n k + 1))
      simpa [hAe k, hAo k] using NNReal.coe_le_coe.mpr hsub
    · have hm_pos : 0 < m k := Nat.zero_lt_of_lt (hmn k).1
      have hm1 : (2 * m k - 1) + 1 = 2 * m k := by omega
      have hx_m : x (2 * m k) ∈ A (2 * m k - 1) := by
        simpa [hm1] using domOrbit_succ_mem_orbitSet hS hT x₀ (2 * m k - 1)
      have hx_n : x (2 * n k + 1) ∈ A (2 * n k) := domOrbit_succ_mem_orbitSet hS hT x₀ (2 * n k)
      have hA_m1 := orbitSet_isBoundedNonempty hSb hTb x (2 * m k - 1)
      have hA_m := orbitSet_isBoundedNonempty hSb hTb x (2 * m k)
      have hA_n := orbitSet_isBoundedNonempty hSb hTb x (2 * n k)
      have hA_n1 := orbitSet_isBoundedNonempty hSb hTb x (2 * n k + 1)
      have ha1_eq : (a (2 * m k - 1) : ℝ) =
          Metric.subsetSupDist (A (2 * m k - 1)) (A (2 * m k)) := by simp [a, orbitStepDist, A, hm1]
      have ha2_eq : (a (2 * n k) : ℝ) = Metric.subsetSupDist (A (2 * n k)) (A (2 * n k + 1)) := rfl
      have hd1 : dist (x (2 * m k)) (x (2 * n k + 1)) ≤
          Metric.subsetSupDist (A (2 * m k)) (A (2 * n k)) + (a (2 * m k - 1) : ℝ) := by
        have hdm := Metric.dist_le_subsetSupDist_of_mem hA_m1.isBounded hA_n.isBounded hx_m hx_n
        linarith [subsetSupDist_triangle hA_m1 hA_m hA_n]
      have hd2 : Metric.subsetSupDist {x (2 * m k)} (S (x (2 * m k))) ≤ (a (2 * m k - 1) : ℝ) := by
        simpa [hm1, ← hAe k] using subsetSupDist_singleton_orbitSet_succ_le hSb hTb
          (domOrbit_succ_mem_orbitSet hS hT x₀) (2 * m k - 1)
      have hd3 : Metric.subsetSupDist {x (2 * n k + 1)} (T (x (2 * n k + 1))) ≤
          (a (2 * n k) : ℝ) := by
        simpa [← hAo k] using subsetSupDist_singleton_orbitSet_succ_le hSb hTb
          (domOrbit_succ_mem_orbitSet hS hT x₀) (2 * n k)
      have hd4a : Metric.subsetInfDist {x (2 * m k)} (T (x (2 * n k + 1))) ≤
          Metric.subsetSupDist (A (2 * m k)) (A (2 * n k)) + (a (2 * m k - 1) : ℝ) +
            (a (2 * n k) : ℝ) := by
        have hinf := Metric.subsetInfDist_le_subsetSupDist
          (Metric.isBoundedNonempty_singleton (x (2 * m k))) hA_n1
        have hmono := Metric.subsetSupDist_mono (Set.singleton_subset_iff.mpr hx_m) Set.Subset.rfl
          hA_m1.isBounded hA_n1.isBounded
        rw [← hAo k]; linarith [subsetSupDist_triangle hA_m1 hA_m hA_n1,
          subsetSupDist_triangle hA_m hA_n hA_n1]
      have hd4b : Metric.subsetInfDist {x (2 * n k + 1)} (S (x (2 * m k))) ≤
          Metric.subsetSupDist (A (2 * m k)) (A (2 * n k)) := by
        have hinf := Metric.subsetInfDist_le_subsetSupDist
          (Metric.isBoundedNonempty_singleton (x (2 * n k + 1))) hA_m
        have hmono := Metric.subsetSupDist_mono (Set.singleton_subset_iff.mpr hx_n) Set.Subset.rfl
          hA_n.isBounded hA_m.isBounded
        rw [← hAe k, Metric.subsetSupDist_comm (A (2 * m k)) (A (2 * n k))]; exact hinf.trans hmono
      rw [coe_genContractionMax]
      have hnn : 0 ≤ Metric.subsetSupDist (A (2 * m k)) (A (2 * n k)) ∧ 0 ≤ (a (2 * m k - 1) : ℝ) ∧
          0 ≤ (a (2 * n k) : ℝ) :=
            ⟨Metric.subsetSupDist_nonneg, NNReal.coe_nonneg _, NNReal.coe_nonneg _⟩
      exact max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))
  have hodd_eq : (fun k ↦ Metric.subsetSupDist (S (x (2 * m k))) (T (x (2 * n k + 1)))) =
      (fun k ↦ Metric.subsetSupDist (A (2 * m k)) (A (2 * n k + 1))) := by
    ext k; simp only [A, hAe k, hAo k]
  have hε0 := limit_eq_zero_of_contraction hST hψ hφ
    (fun k ↦ isComparablePair_of_antitone hx_anti (2 * m k) (2 * n k + 1))
    (L := NNReal.mk ε hε.le) hM_lim (hodd_eq ▸ h_odd_lim)
  have hε_zero : ε = 0 := congrArg NNReal.toReal hε0
  linarith

private lemma completeSpace_orderDual {X : Type*} [MetricSpace X] [CompleteSpace X] :
    CompleteSpace Xᵒᵈ := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu' : CauchySeq (fun n ↦ OrderDual.ofDual (u n)) := by
    rw [Metric.cauchySeq_iff] at hu ⊢; exact hu
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hu'
  refine ⟨OrderDual.toDual a, ?_⟩; rw [Metric.tendsto_atTop] at ha ⊢; exact ha

end OrbitHelpers

/-! ### Main Common End-Point Theorems -/

section MainTheorems

/-- **Theorem (`\label{TheoremNazSe:1}`, existence)**: In a complete ordered $L_\downarrow$
metric space $X$, two partially dominated mappings $S, T : X \to B(X)$ satisfying a generalized
$(\psi, \varphi)$-weak contractive condition with $\psi \in \Upsilon$ and sequential
zero-detecting $\varphi$ admit a common end point $u \in X$ ($S(u) = T(u) = \{u\}$). -/
theorem exists_commonEndPt_of_isPartiallyDominated {X : Type*} [MetricSpace X] [CompleteSpace X]
    [PartialOrder X] [IsOrderedLDownMetricSpace X] {S T : X → Set X} {ψ φ : ℝ≥0 → ℝ≥0}
    (hS : IsPartiallyDominated S) (hT : IsPartiallyDominated T)
    (hST : IsGenWeakContraction S T ψ φ) (hψ : ψ ∈ Upsilon)
    (hφ : ∀ t : ℕ → ℝ≥0,
      Filter.Tendsto (φ ∘ t) Filter.atTop (nhds 0) →
        Filter.Tendsto t Filter.atTop (nhds 0)) :
    ∃ u : X, IsCommonEndPt S T u := by
  obtain ⟨x₀⟩ := Metric.IsOrderedLDownMetricSpace.nonempty' X
  set x := domOrbit hS hT x₀; set A := orbitSet S T x; set a := orbitStepDist S T x
  have hSb := hST.isBoundedNonemptyValued_left; have hTb := hST.isBoundedNonemptyValued_right
  have hx_anti := domOrbit_antitone hS hT x₀
  have hφ0 : ∀ r : ℝ≥0, φ r = 0 → r = 0 := fun _ hr ↦ eq_zero_of_apply_eq_zero hφ hr
  obtain ⟨u, hu_lim⟩ := cauchySeq_tendsto_of_complete (domOrbit_cauchySeq hS hT hST hψ hφ x₀)
  have hu_le : ∀ n : ℕ, u ≤ x n :=
    Metric.IsOrderedLDownMetricSpace.le_of_tendsto_antitone hx_anti hu_lim
  have ha0 : Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (nhds 0) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp (orbitStepDist_tendsto_zero hS hT hST hψ hφ x₀)
  have mul2 : ∀ c : ℕ, Filter.Tendsto (fun n : ℕ ↦ 2 * n + c) Filter.atTop Filter.atTop :=
    fun c ↦ Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by omega⟩
  have hx_odd : Filter.Tendsto (fun n ↦ dist u (x (2 * n + 1))) Filter.atTop (nhds 0) := by
    simpa [dist_comm] using tendsto_iff_dist_tendsto_zero.mp (hu_lim.comp (mul2 1))
  have hx_succ2 : Filter.Tendsto (fun n ↦ dist u (x (2 * n + 2))) Filter.atTop (nhds 0) := by
    simpa [dist_comm] using tendsto_iff_dist_tendsto_zero.mp (hu_lim.comp (mul2 2))
  have hAo : ∀ n, A (2 * n + 1) = T (x (2 * n + 1)) :=
    fun n ↦ orbitSet_odd S T x (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one n))
  have hTu_lim : Filter.Tendsto (fun n ↦ Metric.subsetSupDist {u} (T (x (2 * n + 1))))
      Filter.atTop (nhds 0) := by
    have hupper : Filter.Tendsto (fun n ↦ dist u (x (2 * n + 2)) + 2 * (a (2 * n + 1) : ℝ))
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_apply, mul_zero, add_zero] using
        hx_succ2.add ((ha0.comp (mul2 1)).const_mul 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ ↦ Metric.subsetSupDist_nonneg) (fun n ↦ ?_)
    have hT_bnd := hTb.isBoundedNonempty (x (2 * n + 1))
    have hAe : A (2 * n + 2) = S (x (2 * n + 2)) := orbitSet_even S T x ⟨n + 1, by ring⟩
    have hx2_mem : x (2 * n + 2) ∈ T (x (2 * n + 1)) := by
      rw [← hAo n]; exact domOrbit_succ_mem_orbitSet hS hT x₀ (2 * n + 1)
    have htri := subsetSupDist_triangle (Metric.isBoundedNonempty_singleton u)
      (Metric.isBoundedNonempty_singleton (x (2 * n + 2))) hT_bnd
    have hmono := Metric.subsetSupDist_mono (Set.singleton_subset_iff.mpr hx2_mem) Set.Subset.rfl
      hT_bnd.isBounded hT_bnd.isBounded
    have hself := subsetSupDist_self_le_two_mul hT_bnd (hSb.isBoundedNonempty (x (2 * n + 2)))
    have ha_eq : (a (2 * n + 1) : ℝ) = Metric.subsetSupDist (T (x (2 * n + 1)))
        (S (x (2 * n + 2))) := by simp [a, orbitStepDist, A, hAo n, hAe]
    rw [Metric.subsetSupDist_singleton_singleton] at htri; linarith
  have hSu_bnd := hSb.isBoundedNonempty u
  let δu : ℝ≥0 := NNReal.mk (Metric.subsetSupDist {u} (S u)) Metric.subsetSupDist_nonneg
  have hδ_eq : (δu : ℝ) = Metric.subsetSupDist {u} (S u) := rfl
  have hST_lim : Filter.Tendsto (fun n ↦ Metric.subsetSupDist (S u) (T (x (2 * n + 1))))
      Filter.atTop (nhds (δu : ℝ)) := by
    have hTu_neg : Filter.Tendsto (fun n ↦ -Metric.subsetSupDist {u} (T (x (2 * n + 1))))
        Filter.atTop (nhds 0) := by simpa only [neg_zero] using hTu_lim.neg
    have hdiff0 : Filter.Tendsto
        (fun n ↦ Metric.subsetSupDist (S u) (T (x (2 * n + 1))) - Metric.subsetSupDist {u} (S u))
        Filter.atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hTu_neg hTu_lim (fun n ↦ ?_) (fun n ↦ ?_)
      all_goals
        have hle := abs_subsetSupDist_sub_le hSu_bnd (hTb.isBoundedNonempty (x (2 * n + 1)))
          (Metric.isBoundedNonempty_singleton u)
        rw [Metric.subsetSupDist_comm (S u) {u}, Metric.subsetSupDist_comm (T (x (2 * n + 1))) {u},
          abs_le] at hle; linarith [hle.1, hle.2]
    rw [hδ_eq]; simpa using hdiff0.add_const (Metric.subsetSupDist {u} (S u))
  have hM_lim : Filter.Tendsto (fun n ↦ (genContractionMax S T u (x (2 * n + 1)) : ℝ))
      Filter.atTop (nhds (δu : ℝ)) := by
    have hupper : Filter.Tendsto (fun n ↦ (δu : ℝ) + dist u (x (2 * n + 1)) + (a (2 * n) : ℝ) +
        Metric.subsetSupDist {u} (T (x (2 * n + 1)))) Filter.atTop (nhds (δu : ℝ)) := by
      simpa only [Function.comp_apply, add_zero] using
        ((tendsto_const_nhds.add hx_odd).add (ha0.comp (mul2 0))).add hTu_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun n ↦ ?_)
      (fun n ↦ ?_)
    · exact NNReal.coe_le_coe.mpr (subsetSupDist_left_le_genContractionMax S T u (x (2 * n + 1)))
    · have hd3 : Metric.subsetSupDist {x (2 * n + 1)} (T (x (2 * n + 1))) ≤ (a (2 * n) : ℝ) := by
        simpa [← hAo n] using subsetSupDist_singleton_orbitSet_succ_le hSb hTb
          (domOrbit_succ_mem_orbitSet hS hT x₀) (2 * n)
      have hd4a := Metric.subsetInfDist_le_subsetSupDist (Metric.isBoundedNonempty_singleton u)
        (hTb.isBoundedNonempty (x (2 * n + 1)))
      have hd4b : Metric.subsetInfDist {x (2 * n + 1)} (S u) ≤
          dist u (x (2 * n + 1)) + Metric.subsetSupDist {u} (S u) := by
        have h1 := Metric.subsetInfDist_le_subsetSupDist
          (Metric.isBoundedNonempty_singleton (x (2 * n + 1))) hSu_bnd
        have h2 := subsetSupDist_triangle (Metric.isBoundedNonempty_singleton (x (2 * n + 1)))
          (Metric.isBoundedNonempty_singleton u) hSu_bnd
        rw [Metric.subsetSupDist_singleton_singleton, dist_comm] at h2; exact h1.trans h2
      rw [coe_genContractionMax]
      have hnn : 0 ≤ (δu : ℝ) ∧ 0 ≤ dist u (x (2 * n + 1)) ∧ 0 ≤ (a (2 * n) : ℝ) ∧
          0 ≤ Metric.subsetSupDist {u} (T (x (2 * n + 1))) :=
        ⟨NNReal.coe_nonneg _, dist_nonneg, NNReal.coe_nonneg _, Metric.subsetSupDist_nonneg⟩
      exact max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))
  have hδ0 := limit_eq_zero_of_contraction hST hψ hφ
    (fun n ↦ isComparablePair_of_le (hu_le (2 * n + 1))) hM_lim hST_lim
  have huS : IsMultivaluedEndPt S u := isMultivaluedEndPt_iff.mpr
    ((subsetSupDist_singleton_left_eq_zero_iff hSu_bnd).mp (congrArg NNReal.toReal hδ0))
  exact ⟨u, isCommonEndPt_iff_isMultivaluedEndPt.mpr
    ⟨huS, (isMultivaluedEndPt_left_iff_right hST hφ0).mp huS⟩⟩

/-- **Theorem (`\label{TheoremNazSe:1}`, uniqueness)**: Under the hypotheses of
`exists_commonEndPt_of_isPartiallyDominated`, if every pair of common end points of $S$ and $T$ is
comparable, then $S$ and $T$ admit a unique common end point. -/
theorem existsUnique_commonEndPt_of_isPartiallyDominated {X : Type*} [MetricSpace X]
    [CompleteSpace X] [PartialOrder X] [IsOrderedLDownMetricSpace X]
    {S T : X → Set X} {ψ φ : ℝ≥0 → ℝ≥0}
    (hS : IsPartiallyDominated S) (hT : IsPartiallyDominated T)
    (hST : IsGenWeakContraction S T ψ φ) (hψ : ψ ∈ Upsilon)
    (hφ : ∀ t : ℕ → ℝ≥0,
      Filter.Tendsto (φ ∘ t) Filter.atTop (nhds 0) →
        Filter.Tendsto t Filter.atTop (nhds 0))
    (hcomp : ∀ ⦃u v : X⦄, IsCommonEndPt S T u → IsCommonEndPt S T v → IsComparablePair u v) :
    ∃! u : X, IsCommonEndPt S T u := by
  obtain ⟨u, hu⟩ := exists_commonEndPt_of_isPartiallyDominated hS hT hST hψ hφ
  have hφ0 : ∀ r : ℝ≥0, φ r = 0 → r = 0 := fun _ hr ↦ eq_zero_of_apply_eq_zero hφ hr
  exact ⟨u, hu, fun v hv ↦ eq_of_isCommonEndPt_of_isComparablePair hST hφ0 hv hu (hcomp hv hu)⟩

/-- **Theorem (`\label{TheoremNazSe:2}`, existence)**: In a complete ordered $L_\uparrow$ metric
space $X$, two partially dominating mappings $S, T : X \to B(X)$ satisfying a generalized
$(\psi, \varphi)$-weak contractive condition with $\psi \in \Upsilon$ and sequential
zero-detecting $\varphi$ admit a common end point $u \in X$ ($S(u) = T(u) = \{u\}$). -/
theorem exists_commonEndPt_of_isPartiallyDominating {X : Type*} [MetricSpace X] [CompleteSpace X]
    [PartialOrder X] [IsOrderedLUpMetricSpace X] {S T : X → Set X} {ψ φ : ℝ≥0 → ℝ≥0}
    (hS : IsPartiallyDominating S) (hT : IsPartiallyDominating T)
    (hST : IsGenWeakContraction S T ψ φ) (hψ : ψ ∈ Upsilon)
    (hφ : ∀ t : ℕ → ℝ≥0,
      Filter.Tendsto (φ ∘ t) Filter.atTop (nhds 0) →
        Filter.Tendsto t Filter.atTop (nhds 0)) :
    ∃ u : X, IsCommonEndPt S T u := by
  have : CompleteSpace Xᵒᵈ := completeSpace_orderDual
  obtain ⟨u, hu⟩ := exists_commonEndPt_of_isPartiallyDominated
    hS.isPartiallyDominated_orderDual hT.isPartiallyDominated_orderDual hST.orderDual hψ hφ
  exact ⟨OrderDual.ofDual u, isCommonEndPt_orderDual_iff.mp hu⟩

/-- **Theorem (`\label{TheoremNazSe:2}`, uniqueness)**: Under the hypotheses of
`exists_commonEndPt_of_isPartiallyDominating`, if every pair of common end points of $S$ and $T$ is
comparable, then $S$ and $T$ admit a unique common end point. -/
theorem existsUnique_commonEndPt_of_isPartiallyDominating {X : Type*} [MetricSpace X]
    [CompleteSpace X] [PartialOrder X] [IsOrderedLUpMetricSpace X]
    {S T : X → Set X} {ψ φ : ℝ≥0 → ℝ≥0}
    (hS : IsPartiallyDominating S) (hT : IsPartiallyDominating T)
    (hST : IsGenWeakContraction S T ψ φ) (hψ : ψ ∈ Upsilon)
    (hφ : ∀ t : ℕ → ℝ≥0,
      Filter.Tendsto (φ ∘ t) Filter.atTop (nhds 0) →
        Filter.Tendsto t Filter.atTop (nhds 0))
    (hcomp : ∀ ⦃u v : X⦄, IsCommonEndPt S T u → IsCommonEndPt S T v → IsComparablePair u v) :
    ∃! u : X, IsCommonEndPt S T u := by
  obtain ⟨u, hu⟩ := exists_commonEndPt_of_isPartiallyDominating hS hT hST hψ hφ
  have hφ0 : ∀ r : ℝ≥0, φ r = 0 → r = 0 := fun _ hr ↦ eq_zero_of_apply_eq_zero hφ hr
  exact ⟨u, hu, fun v hv ↦ eq_of_isCommonEndPt_of_isComparablePair hST hφ0 hv hu (hcomp hv hu)⟩

end MainTheorems

end Papers.arxiv_2305_09570
