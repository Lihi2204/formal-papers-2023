module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Bobrowski, Primoz Skraba,
   "Cluster-Persistence for Weighted Graphs", arXiv:2310.00350v1,
   https://arxiv.org/abs/2310.00350v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00350.LimitingDiagram.Windowed

import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Empirical and Expected $k$-Cluster Persistence Diagram Measures

Defines the discrete counting measure `kClusterWindowDiagramMeasure` ($\xi^{(k)}(\omega \cap Q)$),
its rescaled empirical version `scaledKClusterDiagramMeasure` ($L^{-d}\xi^{(k)}(\omega \cap Q_L)$),
and its rescaled expected version `expectedKClusterDiagramMeasure`
($L^{-d}\mathbb{E}[\xi^{(k)}(\mathcal{P} \cap Q_L)]$) as `LocallyFiniteMeasure`s on
`PersistenceHalfPlane`.

Proves exact rectangle bar-counting identities via `windowKClusterBetti`, full Borel measurability
via Dynkin's $\pi$-$\lambda$ theorem on off-diagonal rectangles, uniform total-mass bounds, and
exact Lebesgue and Bochner expectation-integral identities.

## Main declarations

- `Papers.arxiv_2310_00350.kClusterWindowDiagramMeasure`,
  `Papers.arxiv_2310_00350.kClusterWindowDiagramMeasure_apply`,
  `Papers.arxiv_2310_00350.kClusterWindowDiagramMeasure_univ`:
  discrete diagram counting measure and basic evaluation properties.
- `Papers.arxiv_2310_00350.kClusterWindowDiagramMeasure_Ioc_Ioc`,
  `Papers.arxiv_2310_00350.kClusterWindowDiagramMeasure_Iic_Ioc`:
  exact rectangle bar-counting formulas in terms of `windowKClusterBetti`.
- `Papers.arxiv_2310_00350.scaledKClusterDiagramMeasure`,
  `Papers.arxiv_2310_00350.integral_scaledKClusterDiagramMeasure`:
  rescaled empirical diagram measure.
- `Papers.arxiv_2310_00350.measurable_kClusterWindowDiagramMeasure_apply`,
  `Papers.arxiv_2310_00350.measurable_integral_kClusterWindowDiagramMeasure`:
  Borel measurability of diagram measures and compactly supported test integrals.
- `Papers.arxiv_2310_00350.expectedKClusterDiagramRawMeasure`,
  `Papers.arxiv_2310_00350.expectedKClusterDiagramMeasure`,
  `Papers.arxiv_2310_00350.integral_expectedKClusterDiagramMeasure`:
  rescaled expected diagram measure and exact expectation-integral identity.

## Source correspondence

- `main.tex` Section 6.2 (lines 536–550): $\xi^{(k)}(\mathcal{P} \cap Q_L)$ and
  $L^{-d} \mathbb{E}\{\xi^{(k)}(\mathcal{P} \cap Q_L)\}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_00350

open Bornology Filter MeasureTheory Metric ProbabilityTheory Set SimpleGraph TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Pointwise Topology

section DiagramMeasures

/-- Helper lemma: `countP` on a `Multiset.pmap` equals `countP` on the underlying multiset when
the predicate matches pointwise on all members. -/
private lemma countP_pmap_eq {α β : Type*} {p : α → Prop} (f : ∀ a, p a → β)
    (s : Multiset α) (H : ∀ a ∈ s, p a) (q : β → Prop) (r : α → Prop)
    [DecidablePred q] [DecidablePred r]
    (hqr : ∀ a (ha : a ∈ s), q (f a (H a ha)) ↔ r a) :
    (s.pmap f H).countP q = s.countP r := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.pmap_cons, Multiset.countP_cons, Multiset.countP_cons,
      ih (fun b hb ↦ H b (Multiset.mem_cons_of_mem hb))
        (fun b hb ↦ hqr b (Multiset.mem_cons_of_mem hb))]
    have ha := hqr a (Multiset.mem_cons_self a t)
    by_cases hr : r a <;> simp [ha, hr]

/-- The discrete persistence diagram measure $\xi^{(k)}(\omega \cap Q) :=
\sum_{(b, d) \in \mathrm{Dgm}^{(k)}(\omega \cap Q)} \delta_{(b, d)}$ on `PersistenceHalfPlane`
(`main.tex:538`). -/
noncomputable def kClusterWindowDiagramMeasure {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQb : IsBounded Q) (k : ℕ) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    LocallyFiniteMeasure PersistenceHalfPlane :=
  ((windowKClusterDiagram hQb k ω).pmap mkHalfPlanePt
    (fun _ hp ↦ lt_of_mem_windowKClusterDiagram hQb k ω hp)).map LocallyFiniteMeasure.dirac |>.sum

/-- Underlying measure evaluation of `kClusterWindowDiagramMeasure` on a measurable set `s`. -/
theorem kClusterWindowDiagramMeasure_apply {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQb : IsBounded Q) (k : ℕ) (ω : PointConfig (EuclideanSpace ℝ (Fin d)))
    {s : Set PersistenceHalfPlane} [DecidablePred (· ∈ s)] (hs : MeasurableSet s) :
    (kClusterWindowDiagramMeasure hQb k ω : Measure PersistenceHalfPlane) s =
      (((windowKClusterDiagram hQb k ω).pmap mkHalfPlanePt
        (fun _ hp ↦ lt_of_mem_windowKClusterDiagram hQb k ω hp)).countP (· ∈ s) : ℝ≥0∞) := by
  let M : Multiset PersistenceHalfPlane :=
    (windowKClusterDiagram hQb k ω).pmap mkHalfPlanePt
      (fun _ hp ↦ lt_of_mem_windowKClusterDiagram hQb k ω hp)
  change ((M.map LocallyFiniteMeasure.dirac).sum : Measure PersistenceHalfPlane) s =
    (M.countP (· ∈ s) : ℝ≥0∞)
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, LocallyFiniteMeasure.toMeasure_add,
      add_apply, LocallyFiniteMeasure.toMeasure_dirac, Measure.dirac_apply' a hs, ih,
      Multiset.countP_cons]
    by_cases ha : a ∈ s <;> simp [ha, add_comm]

/-- Total mass of `kClusterWindowDiagramMeasure hQb k ω` equals the diagram cardinality. -/
theorem kClusterWindowDiagramMeasure_univ {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQb : IsBounded Q) (k : ℕ) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    (kClusterWindowDiagramMeasure hQb k ω : Measure PersistenceHalfPlane) Set.univ =
      ((windowKClusterDiagram hQb k ω).card : ℝ≥0∞) := by
  classical
  rw [kClusterWindowDiagramMeasure_apply hQb k ω MeasurableSet.univ]
  have h1 : (((windowKClusterDiagram hQb k ω).pmap mkHalfPlanePt
      (fun _ hp ↦ lt_of_mem_windowKClusterDiagram hQb k ω hp)).countP (· ∈ Set.univ)) =
      (windowKClusterDiagram hQb k ω).card := by
    rw [Multiset.countP_eq_card.mpr (fun _ _ ↦ Set.mem_univ _), Multiset.card_pmap]
  exact congrArg (Nat.cast : ℕ → ℝ≥0∞) h1

/-- `kClusterWindowDiagramMeasure hQb k ω` is a finite measure. -/
scoped instance isFiniteMeasure_kClusterWindowDiagramMeasure {d : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQb : IsBounded Q) (k : ℕ)
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    IsFiniteMeasure (kClusterWindowDiagramMeasure hQb k ω : Measure PersistenceHalfPlane) :=
  ⟨by rw [kClusterWindowDiagramMeasure_univ]; exact ENNReal.natCast_lt_top _⟩

/-- Every bar point in `kClusterWindowDiagramMeasure hQb k ω` lies in `{p | 0 ≤ p.1.1}`. -/
theorem kClusterWindowDiagramMeasure_neg_birth_eq_zero {d : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQb : IsBounded Q) (k : ℕ)
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    (kClusterWindowDiagramMeasure hQb k ω : Measure PersistenceHalfPlane)
      {p : PersistenceHalfPlane | p.1.1 < 0} = 0 := by
  classical
  have hm : MeasurableSet {p : PersistenceHalfPlane | p.1.1 < 0} :=
    measurableSet_lt (continuous_fst.comp continuous_subtype_val).measurable measurable_const
  rw [kClusterWindowDiagramMeasure_apply hQb k ω hm]
  have hzero : ((windowKClusterDiagram hQb k ω).pmap mkHalfPlanePt
      (fun _ hp ↦ lt_of_mem_windowKClusterDiagram hQb k ω hp)).countP
      (· ∈ {p : PersistenceHalfPlane | p.1.1 < 0}) = 0 := by
    rw [Multiset.countP_eq_zero]
    intro x hx
    rw [Multiset.mem_pmap] at hx
    obtain ⟨p, _, rfl⟩ := hx
    simp only [Set.mem_ofPred_eq, mkHalfPlanePt_val, not_lt.mpr p.1.coe_nonneg, not_false_eq_true]
  exact (congrArg (Nat.cast : ℕ → ℝ≥0∞) hzero).trans Nat.cast_zero

/-- Integration against `kClusterWindowDiagramMeasure hQb k ω` is the exact finite multiset sum
over bars `(b, d) ∈ windowKClusterDiagram hQb k ω`. -/
theorem integral_kClusterWindowDiagramMeasure {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQb : IsBounded Q) (k : ℕ) (ω : PointConfig (EuclideanSpace ℝ (Fin d)))
    (f : PersistenceHalfPlane → ℝ) (hf : Measurable f) :
    ∫ x, f x ∂(kClusterWindowDiagramMeasure hQb k ω : Measure PersistenceHalfPlane) =
      (((windowKClusterDiagram hQb k ω).pmap mkHalfPlanePt
        (fun _ hp ↦ lt_of_mem_windowKClusterDiagram hQb k ω hp)).map f).sum := by
  let M : Multiset PersistenceHalfPlane :=
    (windowKClusterDiagram hQb k ω).pmap mkHalfPlanePt
      (fun _ hp ↦ lt_of_mem_windowKClusterDiagram hQb k ω hp)
  change ∫ x, f x ∂((M.map LocallyFiniteMeasure.dirac).sum : Measure PersistenceHalfPlane) =
    (M.map f).sum
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, LocallyFiniteMeasure.toMeasure_add,
      Multiset.map_cons, Multiset.sum_cons]
    have hdir : Integrable f (LocallyFiniteMeasure.dirac a : Measure PersistenceHalfPlane) := by
      rw [LocallyFiniteMeasure.toMeasure_dirac]
      exact integrable_dirac' hf.stronglyMeasurable (by simp)
    have htail : Integrable f
        (((t.map LocallyFiniteMeasure.dirac).sum : LocallyFiniteMeasure PersistenceHalfPlane) :
          Measure PersistenceHalfPlane) := by
      clear ih
      induction t using Multiset.induction_on with
      | empty => simp
      | cons b s ihs =>
        rw [Multiset.map_cons, Multiset.sum_cons, LocallyFiniteMeasure.toMeasure_add]
        have hb : Integrable f (LocallyFiniteMeasure.dirac b : Measure PersistenceHalfPlane) := by
          rw [LocallyFiniteMeasure.toMeasure_dirac]
          exact integrable_dirac' hf.stronglyMeasurable (by simp)
        exact hb.add_measure ihs
    rw [integral_add_measure hdir htail, LocallyFiniteMeasure.toMeasure_dirac,
      integral_dirac' _ a hf.stronglyMeasurable, ih]

/-- In dimension `d = 0`, `kClusterWindowDiagramMeasure hQb k ω = 0`. -/
theorem kClusterWindowDiagramMeasure_dim_zero {Q : Set (EuclideanSpace ℝ (Fin 0))}
    (hQb : IsBounded Q) (k : ℕ) (ω : PointConfig (EuclideanSpace ℝ (Fin 0))) :
    kClusterWindowDiagramMeasure hQb k ω = 0 := by
  simp [kClusterWindowDiagramMeasure, windowKClusterDiagram_dim_zero]

/-- Exact measure of an off-diagonal half-open rectangle `(r₁, r₂] × (s₁, s₂]`
(`0 ≤ r₁ ≤ r₂ ≤ s₁ ≤ s₂`) under `kClusterWindowDiagramMeasure hQb k ω`. -/
theorem kClusterWindowDiagramMeasure_Ioc_Ioc {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQb : IsBounded Q) (k : ℕ) (ω : PointConfig (EuclideanSpace ℝ (Fin d)))
    {r₁ r₂ s₁ s₂ : ℝ≥0} (hr : r₁ ≤ r₂) (hmid : r₂ ≤ s₁) (hs : s₁ ≤ s₂) :
    ((kClusterWindowDiagramMeasure hQb k ω : Measure PersistenceHalfPlane).real
        {p : PersistenceHalfPlane | (r₁ : ℝ) < p.1.1 ∧ p.1.1 ≤ (r₂ : ℝ) ∧
          (s₁ : ℝ) < p.1.2 ∧ p.1.2 ≤ (s₂ : ℝ)} : ℝ) =
      ((windowKClusterBetti hQb k r₂ s₁ hmid ω : ℝ) -
        (windowKClusterBetti hQb k r₁ s₁ (hr.trans hmid) ω : ℝ)) -
      ((windowKClusterBetti hQb k r₂ s₂ (hmid.trans hs) ω : ℝ) -
        (windowKClusterBetti hQb k r₁ s₂ ((hr.trans hmid).trans hs) ω : ℝ)) := by
  classical
  let R : Set PersistenceHalfPlane :=
    {p : PersistenceHalfPlane | (r₁ : ℝ) < p.1.1 ∧ p.1.1 ≤ (r₂ : ℝ) ∧
      (s₁ : ℝ) < p.1.2 ∧ p.1.2 ≤ (s₂ : ℝ)}
  have hRm : MeasurableSet R := by
    have hf1 : Measurable fun p : PersistenceHalfPlane ↦ p.1.1 :=
      (continuous_fst.comp continuous_subtype_val).measurable
    have hf2 : Measurable fun p : PersistenceHalfPlane ↦ p.1.2 :=
      (continuous_snd.comp continuous_subtype_val).measurable
    exact (measurableSet_lt measurable_const hf1).inter
      ((measurableSet_le hf1 measurable_const).inter
        ((measurableSet_lt measurable_const hf2).inter (measurableSet_le hf2 measurable_const)))
  rw [Measure.real_def, kClusterWindowDiagramMeasure_apply hQb k ω hRm, ENNReal.toReal_natCast]
  have hcnt :
      ((windowKClusterDiagram hQb k ω).pmap mkHalfPlanePt
          (fun _ hp ↦ lt_of_mem_windowKClusterDiagram hQb k ω hp)).countP (· ∈ R) =
        (windowKClusterDiagram hQb k ω).countP
          (fun p ↦ r₁ < p.1 ∧ p.1 ≤ r₂ ∧ s₁ < p.2 ∧ p.2 ≤ s₂) :=
    countP_pmap_eq mkHalfPlanePt (windowKClusterDiagram hQb k ω) _ _ _ fun p _ ↦ by
      simp [R]
  rw [hcnt]
  have hint := intCast_card_kClusterDiagram_Ioc_Ioc (⊤ : SimpleGraph (ω.windowFinset hQb))
    (euclidDistWeight (Subtype.val : ω.windowFinset hQb → EuclideanSpace ℝ (Fin d)))
    k hr hmid hs
  have hreal := congrArg (Int.cast : ℤ → ℝ) hint
  simpa [windowKClusterDiagram_def, windowKClusterBetti_def] using hreal

/-- Exact measure of a left-closed off-diagonal rectangle `(-∞, r] × (s₁, s₂]` (`0 ≤ r ≤ s₁ ≤ s₂`)
under `kClusterWindowDiagramMeasure hQb k ω`: the infinite-bar term cancels identically. -/
theorem kClusterWindowDiagramMeasure_Iic_Ioc {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQb : IsBounded Q) (k : ℕ) (ω : PointConfig (EuclideanSpace ℝ (Fin d)))
    {r s₁ s₂ : ℝ≥0} (hmid : r ≤ s₁) (hs : s₁ ≤ s₂) :
    ((kClusterWindowDiagramMeasure hQb k ω : Measure PersistenceHalfPlane).real
        {p : PersistenceHalfPlane | p.1.1 ≤ (r : ℝ) ∧
          (s₁ : ℝ) < p.1.2 ∧ p.1.2 ≤ (s₂ : ℝ)} : ℝ) =
      (windowKClusterBetti hQb k r s₁ hmid ω : ℝ) -
        (windowKClusterBetti hQb k r s₂ (hmid.trans hs) ω : ℝ) := by
  classical
  let R : Set PersistenceHalfPlane :=
    {p : PersistenceHalfPlane | p.1.1 ≤ (r : ℝ) ∧ (s₁ : ℝ) < p.1.2 ∧ p.1.2 ≤ (s₂ : ℝ)}
  have hRm : MeasurableSet R := by
    have hf1 : Measurable fun p : PersistenceHalfPlane ↦ p.1.1 :=
      (continuous_fst.comp continuous_subtype_val).measurable
    have hf2 : Measurable fun p : PersistenceHalfPlane ↦ p.1.2 :=
      (continuous_snd.comp continuous_subtype_val).measurable
    exact (measurableSet_le hf1 measurable_const).inter
      ((measurableSet_lt measurable_const hf2).inter (measurableSet_le hf2 measurable_const))
  rw [Measure.real_def, kClusterWindowDiagramMeasure_apply hQb k ω hRm, ENNReal.toReal_natCast]
  have hcnt :
      ((windowKClusterDiagram hQb k ω).pmap mkHalfPlanePt
          (fun _ hp ↦ lt_of_mem_windowKClusterDiagram hQb k ω hp)).countP (· ∈ R) =
        (windowKClusterDiagram hQb k ω).countP (fun p ↦ p.1 ≤ r ∧ s₁ < p.2 ∧ p.2 ≤ s₂) :=
    countP_pmap_eq mkHalfPlanePt (windowKClusterDiagram hQb k ω) _ _ _ fun p _ ↦ by
      simp [R]
  rw [hcnt]
  have h1 := card_kClusterDiagram_Iic_Ioi_add_infiniteBars
    (⊤ : SimpleGraph (ω.windowFinset hQb))
    (euclidDistWeight (Subtype.val : ω.windowFinset hQb → EuclideanSpace ℝ (Fin d))) k hmid
  have h2 := card_kClusterDiagram_Iic_Ioi_add_infiniteBars
    (⊤ : SimpleGraph (ω.windowFinset hQb))
    (euclidDistWeight (Subtype.val : ω.windowFinset hQb → EuclideanSpace ℝ (Fin d))) k
    (hmid.trans hs)
  have hsplit :
      (windowKClusterDiagram hQb k ω).countP (fun p ↦ p.1 ≤ r ∧ s₁ < p.2) =
        (windowKClusterDiagram hQb k ω).countP (fun p ↦ p.1 ≤ r ∧ s₁ < p.2 ∧ p.2 ≤ s₂) +
          (windowKClusterDiagram hQb k ω).countP (fun p ↦ p.1 ≤ r ∧ s₂ < p.2) := by
    generalize windowKClusterDiagram hQb k ω = D
    induction D using Multiset.induction_on with
    | empty => simp
    | cons p t ih =>
      simp only [Multiset.countP_cons, ih]
      by_cases hp1 : p.1 ≤ r <;> by_cases hs1 : s₁ < p.2 <;> by_cases hs2 : p.2 ≤ s₂
      · have hnot : ¬ s₂ < p.2 := not_lt.mpr hs2
        simp [hp1, hs1, hs2, hnot]; omega
      · have hgt : s₂ < p.2 := lt_of_not_ge hs2
        simp [hp1, hs1, hs2, hgt]; omega
      · have hnot : ¬ s₂ < p.2 := not_lt.mpr hs2
        simp [hp1, hs1, hs2, hnot]
      · exact absurd (hs.trans_lt (lt_of_not_ge hs2)) hs1
      · simp [hp1]
      · simp [hp1]
      · simp [hp1]
      · simp [hp1]
  have hnat :
      (windowKClusterDiagram hQb k ω).countP (fun p ↦ p.1 ≤ r ∧ s₁ < p.2 ∧ p.2 ≤ s₂) +
        windowKClusterBetti hQb k r s₂ (hmid.trans hs) ω =
      windowKClusterBetti hQb k r s₁ hmid ω := by
    rw [windowKClusterBetti_def, windowKClusterBetti_def, windowKClusterDiagram_def, ← h1, ← h2]
    rw [windowKClusterDiagram_def] at hsplit
    omega
  have hreal := congrArg (Nat.cast : ℕ → ℝ) hnat
  push_cast at hreal
  linarith

/-- Rescaled empirical $k$-cluster persistence diagram measure
$L^{-d} \xi^{(k)}(\omega \cap Q_L)$ on `PersistenceHalfPlane` (`main.tex:549`). -/
noncomputable def scaledKClusterDiagramMeasure (d k : ℕ) (L : ℝ)
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) : LocallyFiniteMeasure PersistenceHalfPlane :=
  (L ^ d)⁻¹.toNNReal • kClusterWindowDiagramMeasure (isBounded_centeredBox d L) k ω

/-- Integral against `scaledKClusterDiagramMeasure d k L ω` for `0 < L`. -/
theorem integral_scaledKClusterDiagramMeasure {d k : ℕ} {L : ℝ} (hL : 0 < L)
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (f : PersistenceHalfPlane → ℝ) :
    ∫ x, f x ∂(scaledKClusterDiagramMeasure d k L ω : Measure PersistenceHalfPlane) =
      (L ^ d)⁻¹ *
        ∫ x, f x ∂(kClusterWindowDiagramMeasure (isBounded_centeredBox d L) k ω :
          Measure PersistenceHalfPlane) := by
  rw [scaledKClusterDiagramMeasure, LocallyFiniteMeasure.toMeasure_smul,
    integral_smul_nnreal_measure]
  have hcoe : (((L ^ d)⁻¹.toNNReal : ℝ≥0) : ℝ) = (L ^ d)⁻¹ :=
    Real.coe_toNNReal _ (inv_nonneg.mpr (pow_nonneg hL.le d))
  rw [NNReal.smul_def, smul_eq_mul, hcoe]

/-! ### Measurability of Diagram Measures via Dynkin's $\pi$-$\lambda$ Theorem -/

/-- Off-diagonal half-open rectangle `(a, b] × (c, e]` inside `PersistenceHalfPlane`. -/
private def hpRect (a b c e : ℝ) : Set PersistenceHalfPlane :=
  {p : PersistenceHalfPlane | a < p.1.1 ∧ p.1.1 ≤ b ∧ c < p.1.2 ∧ p.1.2 ≤ e}

private lemma measurableSet_hpRect (a b c e : ℝ) : MeasurableSet (hpRect a b c e) := by
  have hf1 : Measurable fun p : PersistenceHalfPlane ↦ p.1.1 :=
    (continuous_fst.comp continuous_subtype_val).measurable
  have hf2 : Measurable fun p : PersistenceHalfPlane ↦ p.1.2 :=
    (continuous_snd.comp continuous_subtype_val).measurable
  exact (measurableSet_lt measurable_const hf1).inter
    ((measurableSet_le hf1 measurable_const).inter
      ((measurableSet_lt measurable_const hf2).inter (measurableSet_le hf2 measurable_const)))

private lemma borel_eq_generateFrom_hpRect :
    (inferInstance : MeasurableSpace PersistenceHalfPlane) =
      MeasurableSpace.generateFrom {U | ∃ a b c e : ℝ, b ≤ c ∧ U = hpRect a b c e} := by
  rw [BorelSpace.measurable_eq (α := PersistenceHalfPlane)]
  refine le_antisymm ?_ ?_
  · refine MeasurableSpace.generateFrom_le fun O hO ↦ ?_
    have hO' : IsOpen O := hO
    let I : Set (ℚ × ℚ × ℚ × ℚ) :=
      {q | q.2.1 ≤ q.2.2.1 ∧ hpRect (q.1 : ℝ) (q.2.1 : ℝ) (q.2.2.1 : ℝ) (q.2.2.2 : ℝ) ⊆ O}
    have hO_eq : O = ⋃ q ∈ I, hpRect (q.1 : ℝ) (q.2.1 : ℝ) (q.2.2.1 : ℝ) (q.2.2.2 : ℝ) := by
      ext p
      simp only [mem_iUnion, exists_prop]
      constructor
      · intro hpO
        rw [Metric.isOpen_iff] at hO'
        obtain ⟨ε, hε, hball⟩ := hO' p hpO
        let δ : ℝ := min (ε / 2) ((p.1.2 - p.1.1) / 4)
        have hδ : 0 < δ := lt_min (half_pos hε) (by linarith [p.2])
        obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (sub_lt_self p.1.1 hδ)
        obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (lt_add_of_pos_right p.1.1 hδ)
        obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (sub_lt_self p.1.2 hδ)
        obtain ⟨e, he1, he2⟩ := exists_rat_btwn (lt_add_of_pos_right p.1.2 hδ)
        have hbc_real : (b : ℝ) ≤ (c : ℝ) := by
          have hδ2 : δ ≤ (p.1.2 - p.1.1) / 4 := min_le_right _ _
          linarith
        have hbc : b ≤ c := by exact_mod_cast hbc_real
        refine ⟨(a, b, c, e), ⟨hbc, fun q hq ↦ hball ?_⟩, ha2, hb1.le, hc2, he1.le⟩
        have hδ1 : δ ≤ ε / 2 := min_le_left _ _
        have hd1 : |q.1.1 - p.1.1| < ε := by
          rw [abs_lt]; constructor <;> linarith [hq.1, hq.2.1]
        have hd2 : |q.1.2 - p.1.2| < ε := by
          rw [abs_lt]; constructor <;> linarith [hq.2.2.1, hq.2.2.2]
        rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt hd1 hd2
      · rintro ⟨q, ⟨_, hsub⟩, hpq⟩
        exact hsub hpq
    rw [hO_eq]
    refine MeasurableSet.biUnion (Set.to_countable I) fun q hq ↦ ?_
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨(q.1 : ℝ), (q.2.1 : ℝ), (q.2.2.1 : ℝ), (q.2.2.2 : ℝ), by exact_mod_cast hq.1, rfl⟩
  · refine MeasurableSpace.generateFrom_le ?_
    rintro U ⟨a, b, c, e, _, rfl⟩
    rw [← BorelSpace.measurable_eq (α := PersistenceHalfPlane)]
    exact measurableSet_hpRect a b c e

/-- Measurability of `fun ω ↦ (kClusterWindowDiagramMeasure hQb k ω : Measure ...) s`
for every Borel set `s ⊆ PersistenceHalfPlane`. -/
theorem measurable_kClusterWindowDiagramMeasure_apply {d : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQb : IsBounded Q) (hQm : MeasurableSet Q) (k : ℕ)
    {s : Set PersistenceHalfPlane} (hs : MeasurableSet s) :
    Measurable fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦
      (kClusterWindowDiagramMeasure hQb k ω : Measure PersistenceHalfPlane) s := by
  classical
  refine measurable_of_finGraphInvariant_box hQb hQm fun m ↦ ?_
  let tupleDiag (x : Fin m → EuclideanSpace ℝ (Fin d)) : Multiset (ℝ≥0 × ℝ≥0) :=
    kClusterDiagram (⊤ : SimpleGraph (Fin m)) (euclidDistWeight x) k
  let μ (x : Fin m → EuclideanSpace ℝ (Fin d)) : Measure PersistenceHalfPlane :=
    (((tupleDiag x).pmap mkHalfPlanePt
      (fun _ hp ↦ lt_of_mem_kClusterDiagram hp)).map LocallyFiniteMeasure.dirac).sum
  have hμ_apply (x : Fin m → EuclideanSpace ℝ (Fin d)) {A : Set PersistenceHalfPlane}
      [DecidablePred (· ∈ A)] (hA : MeasurableSet A) :
      μ x A = (((tupleDiag x).pmap mkHalfPlanePt
        (fun _ hp ↦ lt_of_mem_kClusterDiagram hp)).countP (· ∈ A) : ℝ≥0∞) := by
    let M : Multiset PersistenceHalfPlane :=
      (tupleDiag x).pmap mkHalfPlanePt (fun _ hp ↦ lt_of_mem_kClusterDiagram hp)
    change ((M.map LocallyFiniteMeasure.dirac).sum : Measure PersistenceHalfPlane) A =
      (M.countP (· ∈ A) : ℝ≥0∞)
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, LocallyFiniteMeasure.toMeasure_add,
        add_apply, LocallyFiniteMeasure.toMeasure_dirac, Measure.dirac_apply' a hA, ih,
        Multiset.countP_cons]
      by_cases ha : a ∈ A <;> simp [ha, add_comm]
  have hμ_finite (x : Fin m → EuclideanSpace ℝ (Fin d)) : IsFiniteMeasure (μ x) := by
    refine ⟨?_⟩
    rw [hμ_apply x MeasurableSet.univ]
    exact ENNReal.natCast_lt_top _
  have hfeq : ∀ (ω : PointConfig (EuclideanSpace ℝ (Fin d)))
      (x : Fin m → EuclideanSpace ℝ (Fin d)),
      (ω.pts ∩ Q).ncard = m → Function.Injective x → Set.range x = ω.pts ∩ Q →
      (kClusterWindowDiagramMeasure hQb k ω : Measure PersistenceHalfPlane) s = μ x s := by
    intro ω x _ hinj hrange
    have hx_mem (i : Fin m) : x i ∈ ω.windowFinset hQb := by
      rw [PointConfig.mem_windowFinset]
      have hm : x i ∈ ω.pts ∩ Q := hrange ▸ mem_range_self i
      exact hm
    have hinv_ex (u : ω.windowFinset hQb) : ∃ i : Fin m, x i = u.1 :=
      mem_range.mp (hrange.symm ▸ (PointConfig.mem_windowFinset ω hQb).mp u.2)
    let e : ω.windowFinset hQb ≃ Fin m :=
      { toFun := fun u ↦ (hinv_ex u).choose
        invFun := fun i ↦ ⟨x i, hx_mem i⟩
        left_inv := fun u ↦ Subtype.ext (hinv_ex u).choose_spec
        right_inv := fun i ↦ hinj (hinv_ex ⟨x i, hx_mem i⟩).choose_spec }
    have hdiag : windowKClusterDiagram hQb k ω = tupleDiag x := by
      rw [windowKClusterDiagram_def]
      refine kClusterDiagram_congr_equiv e (fun u v ↦ ?_) (fun u v _ ↦ ?_) k
      · simp [e.injective.ne_iff]
      · apply NNReal.eq
        rw [euclidDistWeight_mk, euclidDistWeight_mk]
        change dist u.1 v.1 = dist (x (hinv_ex u).choose) (x (hinv_ex v).choose)
        rw [(hinv_ex u).choose_spec, (hinv_ex v).choose_spec]
    rw [kClusterWindowDiagramMeasure_apply hQb k ω hs, hμ_apply x hs]
    congr 2
    simp_rw [hdiag]
  refine ⟨fun x ↦ μ x s, ?_, hfeq⟩
  let 𝒞 : Set (Set PersistenceHalfPlane) :=
    {U | ∃ a b c e : ℝ, b ≤ c ∧ U = hpRect a b c e}
  have h𝒞_pi : IsPiSystem 𝒞 := by
    rintro U₁ ⟨a₁, b₁, c₁, e₁, hbc₁, rfl⟩ U₂ ⟨a₂, b₂, c₂, e₂, hbc₂, rfl⟩ _
    refine ⟨max a₁ a₂, min b₁ b₂, max c₁ c₂, min e₁ e₂,
      (min_le_left b₁ b₂).trans (hbc₁.trans (le_max_left c₁ c₂)), ?_⟩
    ext p
    simp only [hpRect, mem_inter_iff, mem_ofPred_eq, max_lt_iff, le_min_iff]
    tauto
  have hμ_neg (x : Fin m → EuclideanSpace ℝ (Fin d)) :
      μ x {p : PersistenceHalfPlane | p.1.1 < 0} = 0 := by
    have hm : MeasurableSet {p : PersistenceHalfPlane | p.1.1 < 0} :=
      measurableSet_lt (continuous_fst.comp continuous_subtype_val).measurable measurable_const
    rw [hμ_apply x hm]
    have hzero : ((tupleDiag x).pmap mkHalfPlanePt
        (fun _ hp ↦ lt_of_mem_kClusterDiagram hp)).countP
        (· ∈ {p : PersistenceHalfPlane | p.1.1 < 0}) = 0 := by
      rw [Multiset.countP_eq_zero]
      intro q hq
      rw [Multiset.mem_pmap] at hq
      obtain ⟨p, _, rfl⟩ := hq
      simp only [Set.mem_ofPred_eq, mkHalfPlanePt_val, not_lt.mpr p.1.coe_nonneg, not_false_eq_true]
    exact (congrArg (Nat.cast : ℕ → ℝ≥0∞) hzero).trans Nat.cast_zero
  have hrect_meas : ∀ U ∈ 𝒞, Measurable fun x : Fin m → EuclideanSpace ℝ (Fin d) ↦ μ x U := by
    rintro U ⟨a, b, c, e, hbc, rfl⟩
    have hrect_m := measurableSet_hpRect a b c e
    by_cases hne : b < 0 ∨ b ≤ a ∨ e ≤ c
    · have hzero : ∀ x, μ x (hpRect a b c e) = 0 := fun x ↦ by
        rcases hne with hb0 | hba | hec
        · refine measure_mono_null (fun p hp ↦ hp.2.1.trans_lt hb0) (hμ_neg x)
        · have hempty : hpRect a b c e = ∅ := by
            ext p; simp only [hpRect, mem_ofPred_eq, mem_empty_iff_false, iff_false]
            intro hp; linarith [hp.1, hp.2.1]
          rw [hempty, measure_empty]
        · have hempty : hpRect a b c e = ∅ := by
            ext p; simp only [hpRect, mem_ofPred_eq, mem_empty_iff_false, iff_false]
            intro hp; linarith [hp.2.2.1, hp.2.2.2]
          rw [hempty, measure_empty]
      simp_rw [hzero]
      exact measurable_const
    · push Not at hne
      obtain ⟨hb0, hab, hce⟩ := hne
      have hc0 : 0 ≤ c := hb0.trans hbc
      have he0 : 0 ≤ e := hc0.trans hce.le
      let r₂ : ℝ≥0 := ⟨b, hb0⟩
      let s₁ : ℝ≥0 := ⟨c, hc0⟩
      let s₂ : ℝ≥0 := ⟨e, he0⟩
      have hmid : r₂ ≤ s₁ := hbc
      have hs12 : s₁ ≤ s₂ := hce.le
      by_cases ha0 : 0 ≤ a
      · let r₁ : ℝ≥0 := ⟨a, ha0⟩
        have hr12 : r₁ ≤ r₂ := hab.le
        have heq : (fun x ↦ μ x (hpRect a b c e)) = fun x ↦
            (((tupleKClusterBetti m k r₂ s₁ hmid x -
                tupleKClusterBetti m k r₁ s₁ (hr12.trans hmid) x) -
              (tupleKClusterBetti m k r₂ s₂ (hmid.trans hs12) x -
                tupleKClusterBetti m k r₁ s₂ ((hr12.trans hmid).trans hs12) x) : ℕ) : ℝ≥0∞) := by
          funext x
          rw [hμ_apply x hrect_m]
          refine congrArg (Nat.cast : ℕ → ℝ≥0∞) ?_
          rw [countP_pmap_eq mkHalfPlanePt (tupleDiag x) _ (· ∈ hpRect a b c e)
            (fun p ↦ r₁ < p.1 ∧ p.1 ≤ r₂ ∧ s₁ < p.2 ∧ p.2 ≤ s₂) (fun p _ ↦ by
              simp only [hpRect, mem_ofPred_eq, mkHalfPlanePt_val]; rfl)]
          rw [tupleKClusterBetti_def, tupleKClusterBetti_def, tupleKClusterBetti_def,
            tupleKClusterBetti_def]
          exact card_kClusterDiagram_Ioc_Ioc (⊤ : SimpleGraph (Fin m)) (euclidDistWeight x)
            k hr12 hmid hs12
        rw [heq]
        have hm1 := measurable_tupleKClusterBetti (d := d) m k r₂ s₁ hmid
        have hm2 := measurable_tupleKClusterBetti (d := d) m k r₁ s₁ (hr12.trans hmid)
        have hm3 := measurable_tupleKClusterBetti (d := d) m k r₂ s₂ (hmid.trans hs12)
        have hm4 := measurable_tupleKClusterBetti (d := d) m k r₁ s₂ ((hr12.trans hmid).trans hs12)
        exact (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ≥0∞))).comp
          ((hm1.sub hm2).sub (hm3.sub hm4))
      · push Not at ha0
        have heq : (fun x ↦ μ x (hpRect a b c e)) = fun x ↦
            (((tupleKClusterBetti m k r₂ s₁ hmid x -
                tupleKClusterBetti m k r₂ s₂ (hmid.trans hs12) x : ℕ) : ℝ≥0∞)) := by
          funext x
          rw [hμ_apply x hrect_m]
          refine congrArg (Nat.cast : ℕ → ℝ≥0∞) ?_
          rw [countP_pmap_eq mkHalfPlanePt (tupleDiag x) _ (· ∈ hpRect a b c e)
            (fun p ↦ p.1 ≤ r₂ ∧ s₁ < p.2 ∧ p.2 ≤ s₂) (fun p _ ↦ by
              have hpa : a < (p.1 : ℝ) := ha0.trans_le p.1.coe_nonneg
              simp only [hpRect, mem_ofPred_eq, mkHalfPlanePt_val, hpa, true_and]; rfl)]
          have h1 := card_kClusterDiagram_Iic_Ioi_add_infiniteBars
            (⊤ : SimpleGraph (Fin m)) (euclidDistWeight x) k hmid
          have h2 := card_kClusterDiagram_Iic_Ioi_add_infiniteBars
            (⊤ : SimpleGraph (Fin m)) (euclidDistWeight x) k (hmid.trans hs12)
          have hsplit :
              (tupleDiag x).countP (fun p ↦ p.1 ≤ r₂ ∧ s₁ < p.2) =
                (tupleDiag x).countP (fun p ↦ p.1 ≤ r₂ ∧ s₁ < p.2 ∧ p.2 ≤ s₂) +
                  (tupleDiag x).countP (fun p ↦ p.1 ≤ r₂ ∧ s₂ < p.2) := by
            generalize tupleDiag x = D
            induction D using Multiset.induction_on with
            | empty => simp
            | cons p t ih =>
              simp only [Multiset.countP_cons, ih]
              by_cases hp1 : p.1 ≤ r₂ <;> by_cases hs1 : s₁ < p.2 <;> by_cases hs2 : p.2 ≤ s₂
              · have hnot : ¬ s₂ < p.2 := not_lt.mpr hs2
                simp [hp1, hs1, hs2, hnot]; omega
              · have hgt : s₂ < p.2 := lt_of_not_ge hs2
                simp [hp1, hs1, hs2, hgt]; omega
              · have hnot : ¬ s₂ < p.2 := not_lt.mpr hs2
                simp [hp1, hs1, hs2, hnot]
              · exact absurd (hs12.trans_lt (lt_of_not_ge hs2)) hs1
              · simp [hp1]
              · simp [hp1]
              · simp [hp1]
              · simp [hp1]
          rw [tupleKClusterBetti_def, tupleKClusterBetti_def]
          dsimp only [tupleDiag] at hsplit ⊢
          omega
        rw [heq]
        have hm1 := measurable_tupleKClusterBetti (d := d) m k r₂ s₁ hmid
        have hm2 := measurable_tupleKClusterBetti (d := d) m k r₂ s₂ (hmid.trans hs12)
        exact (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ≥0∞))).comp (hm1.sub hm2)
  have huniv_meas : Measurable fun x : Fin m → EuclideanSpace ℝ (Fin d) ↦ μ x Set.univ := by
    let δ (n : ℕ) : ℝ := (1 : ℝ) / (2 ^ n : ℝ)
    let cell (n i j : ℕ) : Set PersistenceHalfPlane :=
      hpRect (if i = 0 then -(2 ^ n : ℝ) else (i : ℝ) * δ n)
             (((i + 1 : ℕ) : ℝ) * δ n)
             ((j : ℝ) * δ n)
             (((j + 1 : ℕ) : ℝ) * δ n)
    have hcell_mem (n i j : ℕ) (hij : i + 2 ≤ j) : cell n i j ∈ 𝒞 := by
      refine ⟨_, _, _, _, ?_, rfl⟩
      have hδ : (0 : ℝ) ≤ δ n := by positivity
      have hle : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ j)
      exact mul_le_mul_of_nonneg_right hle hδ
    let idx (n : ℕ) : Finset (ℕ × ℕ) :=
      ((Finset.range (4 ^ n)).product (Finset.range (4 ^ n))).filter fun p ↦ p.1 + 2 ≤ p.2
    let S (n : ℕ) : Set PersistenceHalfPlane := ⋃ p ∈ idx n, cell n p.1 p.2
    have hdisj (n : ℕ) : (idx n : Set (ℕ × ℕ)).PairwiseDisjoint (fun p ↦ cell n p.1 p.2) := by
      rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ hne
      change Disjoint (cell n i₁ j₁) (cell n i₂ j₂)
      rw [Set.disjoint_left]
      intro q hq1 hq2
      have hδpos : (0 : ℝ) < δ n := by positivity
      by_cases hi : i₁ = i₂
      · subst hi
        have hj : j₁ ≠ j₂ := fun h ↦ hne (Prod.ext rfl h)
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · have hle : ((j₁ + 1 : ℕ) : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast hlt
          have hmul := mul_le_mul_of_nonneg_right hle hδpos.le
          linarith [hq1.2.2.2, hq2.2.2.1]
        · have hle : ((j₂ + 1 : ℕ) : ℝ) ≤ (j₁ : ℝ) := by exact_mod_cast hgt
          have hmul := mul_le_mul_of_nonneg_right hle hδpos.le
          linarith [hq2.2.2.2, hq1.2.2.1]
      · rcases lt_or_gt_of_ne hi with hlt | hgt
        · have hi2_ne : i₂ ≠ 0 := by omega
          have hle : ((i₁ + 1 : ℕ) : ℝ) ≤ (i₂ : ℝ) := by exact_mod_cast hlt
          have hmul := mul_le_mul_of_nonneg_right hle hδpos.le
          simp only [cell, hpRect, mem_ofPred_eq, hi2_ne, ↓reduceIte] at hq2
          linarith [hq1.2.1, hq2.1]
        · have hi1_ne : i₁ ≠ 0 := by omega
          have hle : ((i₂ + 1 : ℕ) : ℝ) ≤ (i₁ : ℝ) := by exact_mod_cast hgt
          have hmul := mul_le_mul_of_nonneg_right hle hδpos.le
          simp only [cell, hpRect, mem_ofPred_eq, hi1_ne, ↓reduceIte] at hq1
          linarith [hq2.2.1, hq1.1]
    have hS_meas (n : ℕ) : Measurable fun x : Fin m → EuclideanSpace ℝ (Fin d) ↦ μ x (S n) := by
      have hS_eq (x : Fin m → EuclideanSpace ℝ (Fin d)) :
          μ x (S n) = ∑ p ∈ idx n, μ x (cell n p.1 p.2) :=
        measure_biUnion_finset (hdisj n) fun p _ ↦ measurableSet_hpRect _ _ _ _
      simp_rw [hS_eq]
      exact Finset.measurable_sum _ fun p hp ↦
        hrect_meas _ (hcell_mem n p.1 p.2 (Finset.mem_filter.mp hp).2)
    have hev_mem (p : PersistenceHalfPlane) (hp0 : 0 ≤ p.1.1) :
        ∀ᶠ n : ℕ in atTop, p ∈ S n := by
      have hgap : 0 < p.1.2 - p.1.1 := sub_pos.mpr p.2
      have ht1 : Tendsto (fun n : ℕ ↦ 4 * δ n) atTop (𝓝 0) := by
        have : (fun n : ℕ ↦ 4 * δ n) = fun n ↦ 4 * ((1 / 2 : ℝ) ^ n) := by
          ext n; simp [δ, one_div, inv_pow]
        rw [this]
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
          (by norm_num)).const_mul 4
      have ht2 : Tendsto (fun n : ℕ ↦ (2 ^ n : ℝ)) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      filter_upwards [ht1.eventually (gt_mem_nhds hgap),
        ht2.eventually_gt_atTop (p.1.2 + 2)] with n hn1 hn2
      have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
      let i : ℕ := if p.1.1 = 0 then 0 else Nat.ceil (p.1.1 * (2 ^ n : ℝ)) - 1
      let j : ℕ := Nat.ceil (p.1.2 * (2 ^ n : ℝ)) - 1
      have hi_le : (i : ℝ) ≤ p.1.1 * (2 ^ n : ℝ) := by
        by_cases hpz : p.1.1 = 0
        · simp [i, hpz]
        · have hp1_pos : 0 < p.1.1 * (2 ^ n : ℝ) :=
            mul_pos (lt_of_le_of_ne hp0 (Ne.symm hpz)) h2n_pos
          have h1 : 1 ≤ Nat.ceil (p.1.1 * (2 ^ n : ℝ)) :=
            Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hp1_pos).ne'
          simp only [i, hpz, ↓reduceIte]
          rw [Nat.cast_sub h1]; simp
          linarith [Nat.ceil_lt_add_one hp1_pos.le]
      have hi_ge : p.1.1 * (2 ^ n : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by
        by_cases hpz : p.1.1 = 0
        · simp [i, hpz]
        · have hp1_pos : 0 < p.1.1 * (2 ^ n : ℝ) :=
            mul_pos (lt_of_le_of_ne hp0 (Ne.symm hpz)) h2n_pos
          have h1 : 1 ≤ Nat.ceil (p.1.1 * (2 ^ n : ℝ)) :=
            Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hp1_pos).ne'
          have hadd : Nat.ceil (p.1.1 * (2 ^ n : ℝ)) - 1 + 1 = Nat.ceil (p.1.1 * (2 ^ n : ℝ)) :=
            Nat.sub_add_cancel h1
          simp only [i, hpz, ↓reduceIte, hadd]
          exact Nat.le_ceil _
      have hp2_pos : 0 < p.1.2 * (2 ^ n : ℝ) := mul_pos (hp0.trans_lt p.2) h2n_pos
      have hj_pos : 1 ≤ Nat.ceil (p.1.2 * (2 ^ n : ℝ)) :=
        Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hp2_pos).ne'
      have hj_lt : (j : ℝ) < p.1.2 * (2 ^ n : ℝ) := by
        have h1 : ((j : ℕ) : ℝ) = (Nat.ceil (p.1.2 * (2 ^ n : ℝ)) : ℝ) - 1 := by
          dsimp [j]; rw [Nat.cast_sub hj_pos]; simp
        rw [h1]
        linarith [Nat.ceil_lt_add_one hp2_pos.le]
      have hj_ge : p.1.2 * (2 ^ n : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
        have h1 : j + 1 = Nat.ceil (p.1.2 * (2 ^ n : ℝ)) := Nat.sub_add_cancel hj_pos
        rw [h1]
        exact Nat.le_ceil _
      have hgap2 : (4 : ℝ) < (p.1.2 - p.1.1) * (2 ^ n : ℝ) := by
        dsimp [δ] at hn1
        rw [mul_one_div, div_lt_iff₀ h2n_pos] at hn1
        linarith
      have hij : i + 2 ≤ j := by
        have hreal : ((i + 2 : ℕ) : ℝ) < ((j + 1 : ℕ) : ℝ) := by
          push_cast at hi_ge hj_ge ⊢
          linarith
        have hnat : i + 2 < j + 1 := by exact_mod_cast hreal
        omega
      have hj_lt_4n : j < 4 ^ n := by
        have h2 : (j : ℝ) < (4 ^ n : ℝ) := by
          have h4 : (2 ^ n : ℝ) * (2 ^ n : ℝ) = (4 ^ n : ℝ) := by rw [← mul_pow]; norm_num
          nlinarith [hn2]
        exact_mod_cast h2
      have hi_lt_4n : i < 4 ^ n := by omega
      refine mem_iUnion₂.mpr ⟨(i, j), ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr hi_lt_4n, Finset.mem_range.mpr hj_lt_4n⟩, hij⟩
      · refine ⟨?_, ?_, ?_, ?_⟩
        · by_cases hi0 : i = 0
          · simp only [hi0, ↓reduceIte]; linarith
          · simp only [hi0, ↓reduceIte, δ]
            have hpz : p.1.1 ≠ 0 := by intro h0; simp [i, h0] at hi0
            have hp1_pos : 0 < p.1.1 * (2 ^ n : ℝ) :=
              mul_pos (lt_of_le_of_ne hp0 (Ne.symm hpz)) h2n_pos
            have h1 : 1 ≤ Nat.ceil (p.1.1 * (2 ^ n : ℝ)) :=
              Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hp1_pos).ne'
            have hilt : (i : ℝ) < p.1.1 * (2 ^ n : ℝ) := by
              simp only [i, hpz, ↓reduceIte]
              rw [Nat.cast_sub h1]; simp
              linarith [Nat.ceil_lt_add_one hp1_pos.le]
            rw [mul_one_div, div_lt_iff₀ h2n_pos]
            exact hilt
        · dsimp [δ]; rw [mul_one_div, le_div_iff₀ h2n_pos]; exact hi_ge
        · dsimp [δ]; rw [mul_one_div, div_lt_iff₀ h2n_pos]; exact hj_lt
        · dsimp [δ]; rw [mul_one_div, le_div_iff₀ h2n_pos]; exact hj_ge
    have heq_iSup : (fun x : Fin m → EuclideanSpace ℝ (Fin d) ↦ μ x Set.univ) =
        fun x ↦ ⨆ n : ℕ, μ x (S n) := by
      funext x
      refine le_antisymm ?_ (iSup_le fun n ↦ measure_mono (Set.subset_univ _))
      let M : Multiset PersistenceHalfPlane :=
        (tupleDiag x).pmap mkHalfPlanePt (fun _ hp ↦ lt_of_mem_kClusterDiagram hp)
      have hall_ev : ∀ᶠ n : ℕ in atTop, ∀ p ∈ M.toFinset, p ∈ S n := by
        rw [Filter.eventually_all_finset]
        intro p hp
        have hpM : p ∈ M := Multiset.mem_toFinset.mp hp
        rw [Multiset.mem_pmap] at hpM
        obtain ⟨q, _, rfl⟩ := hpM
        exact hev_mem (mkHalfPlanePt q _) (by simp)
      obtain ⟨n, hn⟩ := hall_ev.exists
      refine le_iSup_of_le n ?_
      have hSn_m : MeasurableSet (S n) := MeasurableSet.biUnion (idx n).countable_toSet
        fun p _ ↦ measurableSet_hpRect _ _ _ _
      rw [hμ_apply x MeasurableSet.univ, hμ_apply x hSn_m]
      refine le_of_eq (congrArg (Nat.cast : ℕ → ℝ≥0∞) ?_)
      have hcnt1 : M.countP (fun p ↦ p ∈ (Set.univ : Set PersistenceHalfPlane)) =
          M.countP (fun p ↦ p ∈ S n) := by
        refine Multiset.countP_congr rfl fun p hp ↦ ?_
        simp [hn p (Multiset.mem_toFinset.mpr hp)]
      exact hcnt1
    rw [heq_iSup]
    exact Measurable.iSup hS_meas
  have hall : ∀ A : Set PersistenceHalfPlane, MeasurableSet A →
      Measurable fun x : Fin m → EuclideanSpace ℝ (Fin d) ↦ μ x A := by
    refine MeasurableSpace.induction_on_inter borel_eq_generateFrom_hpRect h𝒞_pi ?_ ?_ ?_ ?_
    · simp only [measure_empty]; exact measurable_const
    · intro U hU; exact hrect_meas U hU
    · intro A hA hAm
      have heq : (fun x ↦ μ x Aᶜ) = fun x ↦ μ x Set.univ - μ x A := funext fun x ↦ by
        rw [measure_compl hA (measure_ne_top (μ x) A)]
      rw [heq]
      exact huniv_meas.sub hAm
    · intro F hFdisj hFm hFmeas
      have heq : (fun x ↦ μ x (⋃ i, F i)) = fun x ↦ ∑' i, μ x (F i) := funext fun x ↦
        measure_iUnion hFdisj hFm
      rw [heq]
      exact Measurable.tsum hFmeas
  exact hall s hs

/-- Measurability of `fun ω ↦ ∫ x, f x ∂(kClusterWindowDiagramMeasure hQb k ω)` for any bounded
Borel window `Q` and continuous compactly supported `f : C_c(PersistenceHalfPlane, ℝ)`. -/
theorem measurable_integral_kClusterWindowDiagramMeasure {d : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQb : IsBounded Q) (hQm : MeasurableSet Q) (k : ℕ)
    (f : C_c(PersistenceHalfPlane, ℝ)) :
    Measurable fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦
      ∫ x, f x ∂(kClusterWindowDiagramMeasure hQb k ω : Measure PersistenceHalfPlane) := by
  have hmeas_to : Measurable fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦
      (kClusterWindowDiagramMeasure hQb k ω : Measure PersistenceHalfPlane) :=
    Measure.measurable_of_measurable_coe _ fun s hs ↦
      measurable_kClusterWindowDiagramMeasure_apply hQb hQm k hs
  have hmeas_lf : Measurable (kClusterWindowDiagramMeasure hQb k) :=
    LocallyFiniteMeasure.measurable_iff_toMeasure.mpr hmeas_to
  exact (LocallyFiniteMeasure.continuous_integral f).measurable.comp hmeas_lf

/-! ### Expected Persistence Diagram Measures -/

/-- The expected rescaled $k$-cluster persistence diagram measure
$L^{-d} \mathbb{E}[\xi^{(k)}(\mathcal{P} \cap Q_L)]$ as a `Measure PersistenceHalfPlane`
(`main.tex:545`). -/
noncomputable def expectedKClusterDiagramRawMeasure {d : ℕ}
    (P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))) (k : ℕ) (L : ℝ) :
    Measure PersistenceHalfPlane :=
  Measure.ofMeasurable
    (fun s _ ↦ ENNReal.ofReal (L ^ d)⁻¹ *
      ∫⁻ ω, (kClusterWindowDiagramMeasure (isBounded_centeredBox d L) k ω :
        Measure PersistenceHalfPlane) s ∂P)
    (by simp)
    (fun f hfm hfd ↦ by
      have hsum : ∀ ω : PointConfig (EuclideanSpace ℝ (Fin d)),
          (kClusterWindowDiagramMeasure (isBounded_centeredBox d L) k ω :
            Measure PersistenceHalfPlane) (⋃ i, f i) =
            ∑' i, (kClusterWindowDiagramMeasure (isBounded_centeredBox d L) k ω :
              Measure PersistenceHalfPlane) (f i) :=
        fun ω ↦ measure_iUnion hfd hfm
      simp_rw [hsum]
      rw [lintegral_tsum fun i ↦
        (measurable_kClusterWindowDiagramMeasure_apply (isBounded_centeredBox d L)
          (measurableSet_centeredBox d L) k (hfm i)).aemeasurable,
        ENNReal.tsum_mul_left])

/-- Evaluation of `expectedKClusterDiagramRawMeasure P k L` on a Borel set `s`. -/
theorem expectedKClusterDiagramRawMeasure_apply {d : ℕ}
    (P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))) (k : ℕ) (L : ℝ)
    {s : Set PersistenceHalfPlane} (hs : MeasurableSet s) :
    expectedKClusterDiagramRawMeasure P k L s =
      ENNReal.ofReal (L ^ d)⁻¹ *
        ∫⁻ ω, (kClusterWindowDiagramMeasure (isBounded_centeredBox d L) k ω :
          Measure PersistenceHalfPlane) s ∂P :=
  Measure.ofMeasurable_apply s hs

/-- Total mass bound for `expectedKClusterDiagramRawMeasure P k L`: for stationary `P` with finite
intensity `λ = ∫⁻ ω, |ω ∩ [0, 1)^d| ∂P < ∞` and `0 < L`, the total mass is at most `λ`. -/
theorem expectedKClusterDiagramRawMeasure_univ_le {d : ℕ}
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P]
    (hstat : IsStationaryConfigLaw P)
    (hfin : ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P ≠ ∞)
    (k : ℕ) {L : ℝ} (hL : 0 < L) :
    expectedKClusterDiagramRawMeasure P k L Set.univ ≤
      ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P := by
  rw [expectedKClusterDiagramRawMeasure_apply P k L MeasurableSet.univ]
  have hle : ∀ ω : PointConfig (EuclideanSpace ℝ (Fin d)),
      (kClusterWindowDiagramMeasure (isBounded_centeredBox d L) k ω :
        Measure PersistenceHalfPlane) Set.univ ≤ ((ω.pts ∩ centeredBox d L).encard : ℝ≥0∞) := by
    intro ω
    rw [kClusterWindowDiagramMeasure_univ,
      ← (ω.finite_inter (isBounded_centeredBox d L)).cast_ncard_eq, ENat.toENNReal_coe]
    exact_mod_cast card_windowKClusterDiagram_le_ncard (isBounded_centeredBox d L) k ω
  calc
    ENNReal.ofReal (L ^ d)⁻¹ *
        ∫⁻ ω, (kClusterWindowDiagramMeasure (isBounded_centeredBox d L) k ω :
          Measure PersistenceHalfPlane) Set.univ ∂P
        ≤ ENNReal.ofReal (L ^ d)⁻¹ *
            ∫⁻ ω, ((ω.pts ∩ centeredBox d L).encard : ℝ≥0∞) ∂P :=
      mul_le_mul_right (lintegral_mono hle) _
    _ = ENNReal.ofReal (L ^ d)⁻¹ *
          ((∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P) *
            ENNReal.ofReal (L ^ d)) := by
      rw [lintegral_encard_window_eq_mul_volume hstat hfin (measurableSet_centeredBox d L),
        volume_centeredBox d hL.le]
    _ = (∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P) *
          (ENNReal.ofReal (L ^ d)⁻¹ * ENNReal.ofReal (L ^ d)) := by ring
    _ = ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hL.le d)),
        inv_mul_cancel₀ (pow_pos hL d).ne', ENNReal.ofReal_one, mul_one]

/-- `expectedKClusterDiagramRawMeasure P k L` is a finite measure whenever `P` is stationary with
finite first moment and `0 < L`. -/
theorem isFiniteMeasure_expectedKClusterDiagramRawMeasure {d : ℕ}
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P]
    (hstat : IsStationaryConfigLaw P)
    (hfin : ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P ≠ ∞)
    (k : ℕ) {L : ℝ} (hL : 0 < L) :
    IsFiniteMeasure (expectedKClusterDiagramRawMeasure P k L) :=
  ⟨(expectedKClusterDiagramRawMeasure_univ_le hstat hfin k hL).trans_lt hfin.lt_top⟩

/-- The scaled expected persistence diagram measure
$L^{-d} \mathbb{E}[\xi^{(k)}(\mathcal{P} \cap Q_L)]$ as a
`LocallyFiniteMeasure PersistenceHalfPlane`. -/
noncomputable def expectedKClusterDiagramMeasure {d : ℕ}
    (P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))) (k : ℕ) (L : ℝ) :
    LocallyFiniteMeasure PersistenceHalfPlane := by
  classical
  exact if h : IsLocallyFiniteMeasure (expectedKClusterDiagramRawMeasure P k L) then
    ⟨expectedKClusterDiagramRawMeasure P k L, h⟩
  else 0

/-- Under stationarity, finite intensity, and `0 < L`, `expectedKClusterDiagramMeasure P k L` has
underlying measure `expectedKClusterDiagramRawMeasure P k L`. -/
theorem toMeasure_expectedKClusterDiagramMeasure {d : ℕ}
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P]
    (hstat : IsStationaryConfigLaw P)
    (hfin : ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P ≠ ∞)
    (k : ℕ) {L : ℝ} (hL : 0 < L) :
    (expectedKClusterDiagramMeasure P k L : Measure PersistenceHalfPlane) =
      expectedKClusterDiagramRawMeasure P k L := by
  have hfinM : IsFiniteMeasure (expectedKClusterDiagramRawMeasure P k L) :=
    isFiniteMeasure_expectedKClusterDiagramRawMeasure hstat hfin k hL
  have hlf : IsLocallyFiniteMeasure (expectedKClusterDiagramRawMeasure P k L) := inferInstance
  simp only [expectedKClusterDiagramMeasure, hlf, ↓reduceDIte]
  exact LocallyFiniteMeasure.toMeasure_mk _ _

/-- Exact Lebesgue expectation-integral identity for every measurable
`g : PersistenceHalfPlane → ℝ≥0∞`. -/
theorem lintegral_expectedKClusterDiagramRawMeasure {d : ℕ}
    (P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))) (k : ℕ) (L : ℝ)
    {g : PersistenceHalfPlane → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂(expectedKClusterDiagramRawMeasure P k L) =
      ENNReal.ofReal (L ^ d)⁻¹ *
        ∫⁻ ω, (∫⁻ x, g x ∂(kClusterWindowDiagramMeasure (isBounded_centeredBox d L) k ω :
          Measure PersistenceHalfPlane)) ∂P := by
  have hto : Measurable fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦
      (kClusterWindowDiagramMeasure (isBounded_centeredBox d L) k ω :
        Measure PersistenceHalfPlane) :=
    Measure.measurable_of_measurable_coe _ fun A hA ↦
      measurable_kClusterWindowDiagramMeasure_apply (isBounded_centeredBox d L)
        (measurableSet_centeredBox d L) k hA
  refine Measurable.ennreal_induction (motive := fun g ↦
    ∫⁻ x, g x ∂(expectedKClusterDiagramRawMeasure P k L) =
      ENNReal.ofReal (L ^ d)⁻¹ *
        ∫⁻ ω, (∫⁻ x, g x ∂(kClusterWindowDiagramMeasure (isBounded_centeredBox d L) k ω :
          Measure PersistenceHalfPlane)) ∂P) ?_ ?_ ?_ hg
  · intro c s hs
    simp_rw [lintegral_indicator_const hs]
    rw [expectedKClusterDiagramRawMeasure_apply P k L hs,
      lintegral_const_mul _ (measurable_kClusterWindowDiagramMeasure_apply
        (isBounded_centeredBox d L) (measurableSet_centeredBox d L) k hs)]
    ring
  · intro f₁ f₂ _ hf₁ _ ih₁ ih₂
    simp_rw [Pi.add_apply, lintegral_add_left hf₁]
    rw [ih₁, ih₂, ← mul_add]
    congr 1
    exact (lintegral_add_left ((Measure.measurable_lintegral hf₁).comp hto) _).symm
  · intro f hfm hmono ih
    have hmeas_int (n : ℕ) :
        Measurable fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦
          ∫⁻ x, f n x ∂(kClusterWindowDiagramMeasure (isBounded_centeredBox d L) k ω :
            Measure PersistenceHalfPlane) :=
      (Measure.measurable_lintegral (hfm n)).comp hto
    have hmono_int : Monotone fun n ω ↦
        ∫⁻ x, f n x ∂(kClusterWindowDiagramMeasure (isBounded_centeredBox d L) k ω :
          Measure PersistenceHalfPlane) :=
      fun _ _ hle ω ↦ lintegral_mono fun x ↦ hmono hle x
    rw [lintegral_iSup hfm hmono]
    simp_rw [ih, ← ENNReal.mul_iSup, ← lintegral_iSup hmeas_int hmono_int]
    congr 1
    refine lintegral_congr fun ω ↦ ?_
    exact (lintegral_iSup hfm hmono).symm

/-- Exact Bochner expectation-integral identity for every `f : C_c(PersistenceHalfPlane, ℝ)`:
`∫ x, f x ∂(expectedKClusterDiagramMeasure P k L) = (L ^ d)⁻¹ * ∫ ω, ∫ x, f x ∂ξ_L(ω) ∂P`. -/
theorem integral_expectedKClusterDiagramMeasure {d : ℕ}
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P]
    (hstat : IsStationaryConfigLaw P)
    (hfin : ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P ≠ ∞)
    (k : ℕ) {L : ℝ} (hL : 0 < L) (f : C_c(PersistenceHalfPlane, ℝ)) :
    ∫ x, f x ∂(expectedKClusterDiagramMeasure P k L : Measure PersistenceHalfPlane) =
      (L ^ d)⁻¹ *
        ∫ ω, (∫ x, f x ∂(kClusterWindowDiagramMeasure (isBounded_centeredBox d L) k ω :
          Measure PersistenceHalfPlane)) ∂P := by
  rw [toMeasure_expectedKClusterDiagramMeasure hstat hfin k hL]
  have hfinM : IsFiniteMeasure (expectedKClusterDiagramRawMeasure P k L) :=
    isFiniteMeasure_expectedKClusterDiagramRawMeasure hstat hfin k hL
  let C : ℝ := ‖f.toBoundedContinuousFunction‖
  have hC : ∀ x : PersistenceHalfPlane, ‖f x‖ ≤ C :=
    fun x ↦ f.toBoundedContinuousFunction.norm_coe_le_norm x
  have hbound_pos (x : PersistenceHalfPlane) : ENNReal.ofReal (f x) ≤ ENNReal.ofReal C :=
    ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC x))
  have hbound_neg (x : PersistenceHalfPlane) : ENNReal.ofReal (-f x) ≤ ENNReal.ofReal C :=
    ENNReal.ofReal_le_ofReal ((neg_le_abs _).trans (by simpa [Real.norm_eq_abs] using hC x))
  have hf_meas : Measurable f := f.continuous.measurable
  have hpos_meas : Measurable fun x : PersistenceHalfPlane ↦ ENNReal.ofReal (f x) :=
    hf_meas.ennreal_ofReal
  have hneg_meas : Measurable fun x : PersistenceHalfPlane ↦ ENNReal.ofReal (-f x) :=
    hf_meas.neg.ennreal_ofReal
  have hpos_int_ω (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
      ∫⁻ x, ENNReal.ofReal (f x) ∂(kClusterWindowDiagramMeasure
        (isBounded_centeredBox d L) k ω : Measure PersistenceHalfPlane) ≠ ∞ :=
    (((lintegral_mono hbound_pos).trans_eq (lintegral_const _)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))).ne
  have hneg_int_ω (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
      ∫⁻ x, ENNReal.ofReal (-f x) ∂(kClusterWindowDiagramMeasure
        (isBounded_centeredBox d L) k ω : Measure PersistenceHalfPlane) ≠ ∞ :=
    (((lintegral_mono hbound_neg).trans_eq (lintegral_const _)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))).ne
  have hpos_raw :
      ∫⁻ x, ENNReal.ofReal (f x) ∂(expectedKClusterDiagramRawMeasure P k L) ≠ ∞ :=
    (((lintegral_mono hbound_pos).trans_eq (lintegral_const _)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))).ne
  have hneg_raw :
      ∫⁻ x, ENNReal.ofReal (-f x) ∂(expectedKClusterDiagramRawMeasure P k L) ≠ ∞ :=
    (((lintegral_mono hbound_neg).trans_eq (lintegral_const _)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))).ne
  have hLpos : 0 < (L ^ d)⁻¹ := inv_pos.mpr (pow_pos hL d)
  have hLne : ENNReal.ofReal (L ^ d)⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr hLpos).ne'
  have hpos_P_ne :
      ∫⁻ ω, (∫⁻ x, ENNReal.ofReal (f x) ∂(kClusterWindowDiagramMeasure
        (isBounded_centeredBox d L) k ω : Measure PersistenceHalfPlane)) ∂P ≠ ∞ := by
    intro htop
    apply hpos_raw
    rw [lintegral_expectedKClusterDiagramRawMeasure P k L hpos_meas, htop, ENNReal.mul_top hLne]
  have hneg_P_ne :
      ∫⁻ ω, (∫⁻ x, ENNReal.ofReal (-f x) ∂(kClusterWindowDiagramMeasure
        (isBounded_centeredBox d L) k ω : Measure PersistenceHalfPlane)) ∂P ≠ ∞ := by
    intro htop
    apply hneg_raw
    rw [lintegral_expectedKClusterDiagramRawMeasure P k L hneg_meas, htop, ENNReal.mul_top hLne]
  have hf_int_raw : Integrable f (expectedKClusterDiagramRawMeasure P k L) :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hf_int_ω (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
      Integrable f (kClusterWindowDiagramMeasure (isBounded_centeredBox d L) k ω :
        Measure PersistenceHalfPlane) :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hto_meas : Measurable fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦
      (kClusterWindowDiagramMeasure (isBounded_centeredBox d L) k ω :
        Measure PersistenceHalfPlane) :=
    Measure.measurable_of_measurable_coe _ fun s hs ↦
      measurable_kClusterWindowDiagramMeasure_apply (isBounded_centeredBox d L)
        (measurableSet_centeredBox d L) k hs
  let g_pos (ω : PointConfig (EuclideanSpace ℝ (Fin d))) : ℝ :=
    (∫⁻ x, ENNReal.ofReal (f x) ∂(kClusterWindowDiagramMeasure
      (isBounded_centeredBox d L) k ω : Measure PersistenceHalfPlane)).toReal
  let g_neg (ω : PointConfig (EuclideanSpace ℝ (Fin d))) : ℝ :=
    (∫⁻ x, ENNReal.ofReal (-f x) ∂(kClusterWindowDiagramMeasure
      (isBounded_centeredBox d L) k ω : Measure PersistenceHalfPlane)).toReal
  have hg_pos_meas : Measurable fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦
      ∫⁻ x, ENNReal.ofReal (f x) ∂(kClusterWindowDiagramMeasure
        (isBounded_centeredBox d L) k ω : Measure PersistenceHalfPlane) :=
    (Measure.measurable_lintegral hpos_meas).comp hto_meas
  have hg_neg_meas : Measurable fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦
      ∫⁻ x, ENNReal.ofReal (-f x) ∂(kClusterWindowDiagramMeasure
        (isBounded_centeredBox d L) k ω : Measure PersistenceHalfPlane) :=
    (Measure.measurable_lintegral hneg_meas).comp hto_meas
  have hg_pos_int : Integrable g_pos P :=
    integrable_toReal_of_lintegral_ne_top hg_pos_meas.aemeasurable hpos_P_ne
  have hg_neg_int : Integrable g_neg P :=
    integrable_toReal_of_lintegral_ne_top hg_neg_meas.aemeasurable hneg_P_ne
  have hsplit_ω (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
      ∫ x, f x ∂(kClusterWindowDiagramMeasure (isBounded_centeredBox d L) k ω :
        Measure PersistenceHalfPlane) = g_pos ω - g_neg ω :=
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hf_int_ω ω)
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf_int_raw]
  simp_rw [hsplit_ω]
  rw [integral_sub hg_pos_int hg_neg_int]
  dsimp only [g_pos, g_neg]
  rw [integral_toReal hg_pos_meas.aemeasurable
      (Eventually.of_forall fun ω ↦ (hpos_int_ω ω).lt_top),
    integral_toReal hg_neg_meas.aemeasurable
      (Eventually.of_forall fun ω ↦ (hneg_int_ω ω).lt_top),
    lintegral_expectedKClusterDiagramRawMeasure P k L hpos_meas,
    lintegral_expectedKClusterDiagramRawMeasure P k L hneg_meas,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hLpos.le, mul_sub]

end DiagramMeasures

end Papers.arxiv_2310_00350
