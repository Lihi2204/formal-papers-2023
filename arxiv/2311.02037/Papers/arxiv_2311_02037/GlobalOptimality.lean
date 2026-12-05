module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Tong Harris, Pierre-David
   Letourneau, Dalton Jones, M. Harper Langston, "An Efficient Framework for Global Non-Convex
   Polynomial Optimization with Algebraic Constraints", arXiv:2311.02037,
   https://arxiv.org/abs/2311.02037. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02037.MeasureExtension

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.LocalExtr

/-!
# Global Equivalence and Absence of Spurious Local Minima

Equivalence of global minimum values across the original constrained polynomial optimization
problem, the generalized sum-of-product-measures moment reformulation, the full-rank
Burer–Monteiro factorization formulation, and the slack-variable semi-algebraic formulation,
together with absence of spurious local minima for two-component moment representations and
explicit sum-of-product-measures realizations.

## Main declarations

* `reformulationFeasible_nonempty_iff_algebraicSubcube_nonempty`: nonemptiness equivalence
  between `ReformulationFeasible D d L J g` and `algebraicSubcube g`.
* `sInf_reformulationObj_eq_sInf_algebraicSubcube`, `isMinOn_reformulationObj_pointMomentLift`,
  and `exists_isMinOn_both_problems`: exact equality of global minimum values and joint
  attainment of global minima on `algebraicSubcube g` and `ReformulationFeasible D d L J g`.
* `sInf_burerMonteiro_eq_sInf_algebraicSubcube` and
  `sInf_semiAlgebraicSlack_eq_sInf_semiAlgebraic`: global minimum value equivalence for the
  Burer–Monteiro formulation and the slack-variable semi-algebraic formulation.
* `isLocalMinOn_normalizedComponent_iff_isMinOn`,
  `isMinOn_reformulationObj_iff_forall_isLocalMinOn_normalizedComponent`, and
  `reformulationObj_eq_sInf_algebraicSubcube_iff_forall_isLocalMinOn`: for `L = 2`, a feasible
  point `μ` attains the global minimum if and only if every positive-mass normalized component
  `normalizedComponent μ l` is a constrained local minimum.
* `exists_sum_product_measure_of_mem_reformulationFeasible` and
  `exists_convex_comb_measure_globalMin_of_forall_isLocalMinOn`: explicit realization of `μ` as
  a convex combination `∑ l, α^{(l)} • Measure.pi (π l)` of regular Borel product probability
  measures concentrated on `algebraicSubcube g`, matching all moments of `μ` up to coordinatewise
  degree `2 * d` and supported exclusively on global minimizers when `L = 2` and the local
  optimality condition holds.

## Source correspondence

Formalizes `arXiv:2311.02037v1` (`main.tex`), Sections 2.3, 2.4,
3.1, and Appendix A.1:
* Theorem 2 (`\label{thm:equivalence}`, Section 2.3 and Appendix A.1):
  `sInf_reformulationObj_eq_sInf_algebraicSubcube`, `isMinOn_reformulationObj_pointMomentLift`,
  and `exists_isMinOn_both_problems`.
* Theorem 3 (`\label{thm:globalmin}`, Section 2.3 and Appendix A.1):
  `isLocalMinOn_normalizedComponent_iff_isMinOn`,
  `isMinOn_reformulationObj_iff_forall_isLocalMinOn_normalizedComponent`,
  `reformulationObj_eq_sInf_algebraicSubcube_iff_forall_isLocalMinOn`, and
  `exists_convex_comb_measure_globalMin_of_forall_isLocalMinOn`.
* Appendix A.1 (`main.tex`, lines 732–740):
  `exists_sum_product_measure_of_mem_reformulationFeasible`.
* Section 2.4, Problems (22)–(23): `sInf_semiAlgebraicSlack_eq_sInf_semiAlgebraic`.
* Section 3.1, Problem (24):
  `sInf_burerMonteiro_eq_sInf_algebraicSubcube`.

## Formalization Notes

None.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2311_02037

open Filter MeasureTheory Set
open scoped Topology ENNReal

section Theorem1Equivalence

/-- Any lower bound `m` for `MvPolynomial.eval x p` on `algebraicSubcube g` is also a lower bound
for `reformulationObj p μ` at every feasible point `μ ∈ ReformulationFeasible D d L J g` when
`0 < D`, `p.totalDegree ≤ 2 * d`, and `∀ j, (g j).totalDegree ≤ d`. -/
theorem reformulationObj_lower_bound_of_mem_algebraicSubcube {D d L J : ℕ} [NeZero L]
    (hD : 0 < D) {p : MvPolynomial (Fin D) ℝ} (hp : p.totalDegree ≤ 2 * d)
    {g : Fin J → MvPolynomial (Fin D) ℝ} (hg : ∀ j, (g j).totalDegree ≤ d)
    {μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ}
    (hμ : μ ∈ ReformulationFeasible D d L J g) {m : ℝ}
    (hm : ∀ x ∈ algebraicSubcube g, m ≤ MvPolynomial.eval x p) :
    m ≤ reformulationObj p μ := by
  rw [reformulationObj_eq_sum_compMass_mul hD p hμ]
  have hcomp_ge : ∀ l : Fin L, compMass (μ l) ≠ 0 →
      m ≤ reformulationObj p (normalizedComponent μ l) := by
    intro l hα
    obtain ⟨ν, _, _, _, hsub_one, hsub_compl, _, _, hset_sub⟩ :=
      exists_component_measure_algebraicSubcube hD hg hμ hα
    rw [← hset_sub p hp]
    have hcube_compl : (Measure.pi ν) (unitHypercube D)ᶜ = 0 :=
      measure_mono_null
        (compl_subset_compl.mpr fun _ hx ↦ ((mem_algebraicSubcube_iff_unitHypercube g _).mp hx).1)
        hsub_compl
    have hint : IntegrableOn (fun x : Fin D → ℝ ↦ MvPolynomial.eval x p)
        (algebraicSubcube g) (Measure.pi ν) :=
      (integrable_of_continuous_of_unitHypercube hcube_compl
        (MvPolynomial.continuous_eval p)).integrableOn
    have hconst_int : IntegrableOn (fun _ : Fin D → ℝ ↦ m)
        (algebraicSubcube g) (Measure.pi ν) :=
      integrableOn_const (hs := measure_ne_top _ _)
    calc
      m = m * (Measure.pi ν).real (algebraicSubcube g) := by
        rw [Measure.real_def, hsub_one, ENNReal.toReal_one, mul_one]
      _ = ∫ _ in algebraicSubcube g, m ∂(Measure.pi ν) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in algebraicSubcube g, MvPolynomial.eval x p ∂(Measure.pi ν) := by
        refine setIntegral_mono_on hconst_int hint (measurableSet_algebraicSubcube g) fun x hx ↦ ?_
        exact hm x hx
  calc
    m = (∑ l : Fin L, compMass (μ l)) * m := by
      rw [sum_compMass_eq_one_of_mem_reformulationFeasible hμ, one_mul]
    _ = ∑ l : Fin L, compMass (μ l) * m := Finset.sum_mul Finset.univ _ m
    _ ≤ ∑ l : Fin L, if compMass (μ l) ≠ 0 then
          compMass (μ l) * reformulationObj p (normalizedComponent μ l) else 0 := by
      refine Finset.sum_le_sum fun l _ ↦ ?_
      split_ifs with hα
      · exact mul_le_mul_of_nonneg_left (hcomp_ge l hα)
          (compMass_nonneg_of_mem_reformulationFeasible hμ l)
      · push Not at hα
        rw [hα, zero_mul]

/-- The feasible set `ReformulationFeasible D d L J g` is nonempty if and only if
`algebraicSubcube g` is nonempty (for `0 < D`, `[NeZero L]`, and `∀ j, (g j).totalDegree ≤ d`). -/
theorem reformulationFeasible_nonempty_iff_algebraicSubcube_nonempty {D d L J : ℕ} [NeZero L]
    (hD : 0 < D) {g : Fin J → MvPolynomial (Fin D) ℝ} (hg : ∀ j, (g j).totalDegree ≤ d) :
    (ReformulationFeasible D d L J g).Nonempty ↔ (algebraicSubcube g).Nonempty := by
  constructor
  · rintro ⟨μ, hμ⟩
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h1 : (1 : ℝ) ≤ reformulationObj (0 : MvPolynomial (Fin D) ℝ) μ :=
      reformulationObj_lower_bound_of_mem_algebraicSubcube hD (by simp) hg hμ
        fun x hx ↦ by rw [hempty] at hx; exact False.elim (Set.notMem_empty x hx)
    simp at h1
    norm_num at h1
  · rintro ⟨x, hx⟩
    exact ⟨pointMomentLift x,
      pointMomentLift_mem_reformulationFeasible_of_mem_algebraicSubcube hD hg hx⟩

/-- The image of `algebraicSubcube g` under polynomial evaluation is bounded below. -/
theorem bddBelow_eval_algebraicSubcube {D J : ℕ} (p : MvPolynomial (Fin D) ℝ)
    (g : Fin J → MvPolynomial (Fin D) ℝ) :
    BddBelow ((fun x : Fin D → ℝ ↦ MvPolynomial.eval x p) '' algebraicSubcube g) := by
  by_cases hne : (algebraicSubcube g).Nonempty
  · exact ((isCompact_algebraicSubcube g).image (MvPolynomial.continuous_eval p)).bddBelow
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- The image of `ReformulationFeasible D d L J g` under `reformulationObj p` is bounded below. -/
theorem bddBelow_reformulationObj_image {D d L J : ℕ} [NeZero L] (hD : 0 < D)
    {p : MvPolynomial (Fin D) ℝ} (hp : p.totalDegree ≤ 2 * d)
    {g : Fin J → MvPolynomial (Fin D) ℝ} (hg : ∀ j, (g j).totalDegree ≤ d) :
    BddBelow (reformulationObj p '' ReformulationFeasible D d L J g) := by
  by_cases hne : (algebraicSubcube g).Nonempty
  · obtain ⟨m, hm⟩ := bddBelow_eval_algebraicSubcube p g
    refine ⟨m, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    exact reformulationObj_lower_bound_of_mem_algebraicSubcube hD hp hg hμ
      fun x hx ↦ hm ⟨x, hx, rfl⟩
  · have hF_empty : ReformulationFeasible D d L J g = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp
        (mt (reformulationFeasible_nonempty_iff_algebraicSubcube_nonempty hD hg).mp hne)
    simp [hF_empty]

/-- Exact global minimum value equivalence between polynomial minimization on `algebraicSubcube g`
and `reformulationObj p` on `ReformulationFeasible D d L J g`. -/
theorem sInf_reformulationObj_eq_sInf_algebraicSubcube {D d L J : ℕ} [NeZero L] (hD : 0 < D)
    {p : MvPolynomial (Fin D) ℝ} (hp : p.totalDegree ≤ 2 * d)
    {g : Fin J → MvPolynomial (Fin D) ℝ} (hg : ∀ j, (g j).totalDegree ≤ d)
    (hne : (algebraicSubcube g).Nonempty) :
    sInf (reformulationObj p '' ReformulationFeasible D d L J g) =
      sInf ((fun x : Fin D → ℝ ↦ MvPolynomial.eval x p) '' algebraicSubcube g) := by
  have hF_ne : (ReformulationFeasible D d L J g).Nonempty :=
    (reformulationFeasible_nonempty_iff_algebraicSubcube_nonempty hD hg).mpr hne
  apply le_antisymm
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hlift_mem : pointMomentLift (d := d) (L := L) x ∈ ReformulationFeasible D d L J g :=
      pointMomentLift_mem_reformulationFeasible_of_mem_algebraicSubcube hD hg hx
    calc
      sInf (reformulationObj p '' ReformulationFeasible D d L J g)
          ≤ reformulationObj p (pointMomentLift (d := d) (L := L) x) :=
        csInf_le (bddBelow_reformulationObj_image hD hp hg) ⟨pointMomentLift x, hlift_mem, rfl⟩
      _ = MvPolynomial.eval x p := reformulationObj_pointMomentLift hD hp x
  · refine le_csInf (hF_ne.image _) ?_
    rintro _ ⟨μ, hμ, rfl⟩
    exact reformulationObj_lower_bound_of_mem_algebraicSubcube hD hp hg hμ fun x hx ↦
      csInf_le (bddBelow_eval_algebraicSubcube p g) ⟨x, hx, rfl⟩

/-- Lifting any global minimizer `xStar` on `algebraicSubcube g` produces a global minimizer
`pointMomentLift xStar` on `ReformulationFeasible D d L J g` with the same objective value. -/
theorem isMinOn_reformulationObj_pointMomentLift {D d L J : ℕ} [NeZero L] (hD : 0 < D)
    {p : MvPolynomial (Fin D) ℝ} (hp : p.totalDegree ≤ 2 * d)
    {g : Fin J → MvPolynomial (Fin D) ℝ} (hg : ∀ j, (g j).totalDegree ≤ d)
    (xStar : Fin D → ℝ)
    (hmin : IsMinOn (fun x : Fin D → ℝ ↦ MvPolynomial.eval x p) (algebraicSubcube g) xStar) :
    IsMinOn (reformulationObj p) (ReformulationFeasible D d L J g)
      (pointMomentLift (d := d) (L := L) xStar) := by
  intro μ hμ
  change reformulationObj p (pointMomentLift (d := d) (L := L) xStar) ≤ reformulationObj p μ
  rw [reformulationObj_pointMomentLift hD hp xStar]
  exact reformulationObj_lower_bound_of_mem_algebraicSubcube hD hp hg hμ fun x hx ↦ hmin hx

/-- Both `algebraicSubcube g` and `ReformulationFeasible D d L J g` attain their common global
minimum value whenever `algebraicSubcube g` is nonempty. -/
theorem exists_isMinOn_both_problems {D d L J : ℕ} [NeZero L] (hD : 0 < D)
    {p : MvPolynomial (Fin D) ℝ} (hp : p.totalDegree ≤ 2 * d)
    {g : Fin J → MvPolynomial (Fin D) ℝ} (hg : ∀ j, (g j).totalDegree ≤ d)
    (hne : (algebraicSubcube g).Nonempty) :
    ∃ (xStar : Fin D → ℝ) (μStar : Fin L → Fin D → Fin (2 * d + 1) → ℝ),
      xStar ∈ algebraicSubcube g ∧
        μStar ∈ ReformulationFeasible D d L J g ∧
        IsMinOn (fun x : Fin D → ℝ ↦ MvPolynomial.eval x p) (algebraicSubcube g) xStar ∧
        IsMinOn (reformulationObj p) (ReformulationFeasible D d L J g) μStar ∧
        reformulationObj p μStar = MvPolynomial.eval xStar p := by
  obtain ⟨xStar, hxStar, hmin_x⟩ :=
    (isCompact_algebraicSubcube g).exists_isMinOn hne (MvPolynomial.continuous_eval p).continuousOn
  refine ⟨xStar, pointMomentLift (d := d) (L := L) xStar, hxStar,
    pointMomentLift_mem_reformulationFeasible_of_mem_algebraicSubcube hD hg hxStar,
    hmin_x, isMinOn_reformulationObj_pointMomentLift hD hp hg xStar hmin_x,
    reformulationObj_pointMomentLift hD hp xStar⟩

/-- Minimizing `reformulationObj p z.1` over `BurerMonteiroFeasible D d L J g` yields the exact
same global minimum value as minimizing `MvPolynomial.eval x p` over `algebraicSubcube g`. -/
theorem sInf_burerMonteiro_eq_sInf_algebraicSubcube
    {D d L J : ℕ} [NeZero L] (hD : 0 < D) {p : MvPolynomial (Fin D) ℝ} (hp : p.totalDegree ≤ 2 * d)
    {g : Fin J → MvPolynomial (Fin D) ℝ} (hg : ∀ j, (g j).totalDegree ≤ d)
    (hne : (algebraicSubcube g).Nonempty) :
    sInf ((fun z ↦ reformulationObj p z.1) '' BurerMonteiroFeasible D d L J g) =
      sInf ((fun x : Fin D → ℝ ↦ MvPolynomial.eval x p) '' algebraicSubcube g) := by
  have himg :
      ((fun z ↦ reformulationObj p z.1) '' BurerMonteiroFeasible D d L J g) =
        reformulationObj p '' ReformulationFeasible D d L J g := by
    rw [← fst_image_burerMonteiroFeasible D d L J hg, Set.image_image]
  rw [himg]
  exact sInf_reformulationObj_eq_sInf_algebraicSubcube hD hp hg hne

/-- Introducing slack variables `h k x - y k ^ 2 = 0` preserves the global infimum of
`MvPolynomial.eval x p` over `SemiAlgebraicFeasible g h`. -/
theorem sInf_semiAlgebraicSlack_eq_sInf_semiAlgebraic {D J K : ℕ} (p : MvPolynomial (Fin D) ℝ)
    (g : Fin J → MvPolynomial (Fin D) ℝ) (h : Fin K → MvPolynomial (Fin D) ℝ) :
    sInf ((fun xy : (Fin D → ℝ) × (Fin K → ℝ) ↦ MvPolynomial.eval xy.1 p) ''
        SemiAlgebraicSlackFeasible g h) =
      sInf ((fun x : Fin D → ℝ ↦ MvPolynomial.eval x p) '' SemiAlgebraicFeasible g h) := by
  have himg :
      ((fun xy : (Fin D → ℝ) × (Fin K → ℝ) ↦ MvPolynomial.eval xy.1 p) ''
          SemiAlgebraicSlackFeasible g h) =
        (fun x : Fin D → ℝ ↦ MvPolynomial.eval x p) '' SemiAlgebraicFeasible g h := by
    rw [← fst_image_semiAlgebraicSlackFeasible g h, Set.image_image]
  rw [himg]

end Theorem1Equivalence

section Theorem2GlobalMinimality

private noncomputable def twoCompSegment {D d : ℕ}
    (u₀ w₀ : Fin D → Fin (2 * d + 1) → ℝ) (t : ℝ) :
    Fin 2 → Fin D → Fin (2 * d + 1) → ℝ :=
  fun k ↦ if k = 0 then scaleAllCoords ((1 - t) ^ ((D : ℝ)⁻¹)) u₀
    else scaleAllCoords (t ^ ((D : ℝ)⁻¹)) w₀

private lemma twoCompSegment_zero_eq {D d : ℕ} (hD : 0 < D)
    (u₀ w₀ : Fin D → Fin (2 * d + 1) → ℝ) :
    twoCompSegment u₀ w₀ 0 = fun k ↦ if k = 0 then u₀ else 0 := by
  have hD_ne : (D : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hD.ne')
  ext k i m
  fin_cases k
  · simp [twoCompSegment, scaleAllCoords_apply]
  · simp [twoCompSegment, scaleAllCoords_apply, Real.zero_rpow hD_ne]

private lemma continuous_twoCompSegment {D d : ℕ}
    (u₀ w₀ : Fin D → Fin (2 * d + 1) → ℝ) :
    Continuous (twoCompSegment u₀ w₀) := by
  have hexp_nonneg : (0 : ℝ) ≤ (D : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg D)
  refine continuous_pi fun k ↦ continuous_pi fun i ↦ continuous_pi fun m ↦ ?_
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, twoCompSegment, ↓reduceIte, scaleAllCoords_apply,
      Pi.smul_apply, smul_eq_mul]
    exact ((Real.continuous_rpow_const hexp_nonneg).comp
      (continuous_const.sub continuous_id)).mul continuous_const
  · simp only [Fin.mk_one, Fin.isValue, twoCompSegment, one_ne_zero, ↓reduceIte,
      scaleAllCoords_apply, Pi.smul_apply, smul_eq_mul]
    exact (Real.continuous_rpow_const hexp_nonneg).mul continuous_const

private lemma twoCompSegment_mem_reformulationFeasible {D d J : ℕ} (hD : 0 < D)
    {g : Fin J → MvPolynomial (Fin D) ℝ} {u₀ w₀ : Fin D → Fin (2 * d + 1) → ℝ}
    (hu_feas : (fun k : Fin 2 ↦ if k = 0 then u₀ else 0) ∈ ReformulationFeasible D d 2 J g)
    (hw_feas : (fun k : Fin 2 ↦ if k = 0 then w₀ else 0) ∈ ReformulationFeasible D d 2 J g)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    twoCompSegment u₀ w₀ t ∈ ReformulationFeasible D d 2 J g := by
  rcases (mem_reformulationFeasible_iff g _).mp hu_feas with ⟨huM, huL, hug, husum⟩
  rcases (mem_reformulationFeasible_iff g _).mp hw_feas with ⟨hwM, hwL, hwg, hwsum⟩
  have huM' : ∀ i, (momentMatrix1D d (u₀ i)).PosSemidef := fun i ↦ by simpa using huM 0 i
  have hwM' : ∀ i, (momentMatrix1D d (w₀ i)).PosSemidef := fun i ↦ by simpa using hwM 0 i
  have huL' : ∀ i, (localizingMomentMatrix1D d (u₀ i) (1 - Polynomial.X ^ 2)).PosSemidef :=
    fun i ↦ by simpa using huL 0 i
  have hwL' : ∀ i, (localizingMomentMatrix1D d (w₀ i) (1 - Polynomial.X ^ 2)).PosSemidef :=
    fun i ↦ by simpa using hwL 0 i
  have hu_mass : compMass u₀ = 1 := by
    rw [sumProdMoment_def, Fin.sum_univ_two] at husum
    have h1 : prodMoment (0 : ProductMomentVec D d) 0 = 0 := prodMoment_zero_vec hD 0
    simpa [compMass_eq_prodMoment_zero, h1] using husum
  have hw_mass : compMass w₀ = 1 := by
    rw [sumProdMoment_def, Fin.sum_univ_two] at hwsum
    have h1 : prodMoment (0 : ProductMomentVec D d) 0 = 0 := prodMoment_zero_vec hD 0
    simpa [compMass_eq_prodMoment_zero, h1] using hwsum
  have hr1_nonneg : 0 ≤ (1 - t) ^ ((D : ℝ)⁻¹) := Real.rpow_nonneg (sub_nonneg.mpr ht1) _
  have hr2_nonneg : 0 ≤ t ^ ((D : ℝ)⁻¹) := Real.rpow_nonneg ht0 _
  rw [mem_reformulationFeasible_iff]
  refine ⟨fun k i ↦ ?_, fun k i ↦ ?_, fun k j ↦ ?_, ?_⟩
  · fin_cases k
    · change (momentMatrix1D d (scaleAllCoords ((1 - t) ^ ((D : ℝ)⁻¹)) u₀ i)).PosSemidef
      rw [scaleAllCoords_apply]
      exact posSemidef_momentMatrix1D_smul hr1_nonneg (huM' i)
    · change (momentMatrix1D d (scaleAllCoords (t ^ ((D : ℝ)⁻¹)) w₀ i)).PosSemidef
      rw [scaleAllCoords_apply]
      exact posSemidef_momentMatrix1D_smul hr2_nonneg (hwM' i)
  · fin_cases k
    · change
        (localizingMomentMatrix1D d (scaleAllCoords ((1 - t) ^ ((D : ℝ)⁻¹)) u₀ i)
          (1 - Polynomial.X ^ 2)).PosSemidef
      rw [scaleAllCoords_apply]
      exact posSemidef_localizingMomentMatrix1D_smul hr1_nonneg (huL' i)
    · change
        (localizingMomentMatrix1D d (scaleAllCoords (t ^ ((D : ℝ)⁻¹)) w₀ i)
          (1 - Polynomial.X ^ 2)).PosSemidef
      rw [scaleAllCoords_apply]
      exact posSemidef_localizingMomentMatrix1D_smul hr2_nonneg (hwL' i)
  · fin_cases k
    · have hg0 : singleMomentEval u₀ (g j ^ 2) = 0 := by simpa using hug 0 j
      simp [twoCompSegment, singleMomentEval_scaleAllCoords, hg0]
    · have hg0 : singleMomentEval w₀ (g j ^ 2) = 0 := by simpa using hwg 0 j
      simp [twoCompSegment, singleMomentEval_scaleAllCoords, hg0]
  · rw [sumProdMoment_def, Fin.sum_univ_two]
    simp only [twoCompSegment, ↓reduceIte, one_ne_zero, ← compMass_eq_prodMoment_zero,
      compMass_scaleAllCoords, hu_mass, hw_mass, mul_one,
      Real.rpow_inv_natCast_pow (sub_nonneg.mpr ht1) hD.ne',
      Real.rpow_inv_natCast_pow ht0 hD.ne', sub_add_cancel]

private lemma reformulationObj_twoCompSegment {D d : ℕ} (hD : 0 < D)
    (p : MvPolynomial (Fin D) ℝ) (u₀ w₀ : Fin D → Fin (2 * d + 1) → ℝ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    reformulationObj p (twoCompSegment u₀ w₀ t) =
      (1 - t) * reformulationObj p (fun k : Fin 2 ↦ if k = 0 then u₀ else 0) +
        t * reformulationObj p (fun k : Fin 2 ↦ if k = 0 then w₀ else 0) := by
  have hzero_eval : singleMomentEval (0 : ProductMomentVec D d) p = 0 := by
    rw [singleMomentEval_def]
    exact Finset.sum_eq_zero fun n _ ↦ by rw [prodMoment_zero_vec hD n, mul_zero]
  have hu_eval :
      reformulationObj p (fun k : Fin 2 ↦ if k = 0 then u₀ else 0) = singleMomentEval u₀ p := by
    rw [reformulationObj_apply, momentEval_eq_sum_singleMomentEval, Fin.sum_univ_two]
    simp [hzero_eval]
  have hw_eval :
      reformulationObj p (fun k : Fin 2 ↦ if k = 0 then w₀ else 0) = singleMomentEval w₀ p := by
    rw [reformulationObj_apply, momentEval_eq_sum_singleMomentEval, Fin.sum_univ_two]
    simp [hzero_eval]
  rw [hu_eval, hw_eval, reformulationObj_apply, momentEval_eq_sum_singleMomentEval,
    Fin.sum_univ_two]
  simp [twoCompSegment, singleMomentEval_scaleAllCoords,
    Real.rpow_inv_natCast_pow (sub_nonneg.mpr ht1) hD.ne',
    Real.rpow_inv_natCast_pow ht0 hD.ne']

/-- For `L = 2` and `0 < D`, a normalized single-component feasible point `normalizedComponent μ l`
is a constrained local minimum of `reformulationObj p` on `ReformulationFeasible D d 2 J g` if
and only if it is a constrained global minimum. -/
theorem isLocalMinOn_normalizedComponent_iff_isMinOn {D d J : ℕ} (hD : 0 < D)
    (p : MvPolynomial (Fin D) ℝ) {g : Fin J → MvPolynomial (Fin D) ℝ}
    {μ : Fin 2 → Fin D → Fin (2 * d + 1) → ℝ}
    (hμ : μ ∈ ReformulationFeasible D d 2 J g) {l : Fin 2} (hα : compMass (μ l) ≠ 0) :
    IsLocalMinOn (reformulationObj p) (ReformulationFeasible D d 2 J g)
        (normalizedComponent μ l) ↔
      IsMinOn (reformulationObj p) (ReformulationFeasible D d 2 J g)
        (normalizedComponent μ l) := by
  refine ⟨fun hloc ν hν ↦ ?_, fun hmin ↦ hmin.isLocalMinOn⟩
  change reformulationObj p (normalizedComponent μ l) ≤ reformulationObj p ν
  have hu_feas : normalizedComponent μ l ∈ ReformulationFeasible D d 2 J g :=
    normalizedComponent_mem_reformulationFeasible hD hμ hα
  have hcomp_le : ∀ m : Fin 2, compMass (ν m) ≠ 0 →
      reformulationObj p (normalizedComponent μ l) ≤
        reformulationObj p (normalizedComponent ν m) := by
    intro m hβ
    have hw_feas : normalizedComponent ν m ∈ ReformulationFeasible D d 2 J g :=
      normalizedComponent_mem_reformulationFeasible hD hν hβ
    let u₀ := normalizedComponent μ l 0
    let w₀ := normalizedComponent ν m 0
    have hu_eq : (fun k : Fin 2 ↦ if k = 0 then u₀ else 0) = normalizedComponent μ l := by
      ext k
      fin_cases k <;> simp [normalizedComponent_apply, u₀]
    have hw_eq : (fun k : Fin 2 ↦ if k = 0 then w₀ else 0) = normalizedComponent ν m := by
      ext k
      fin_cases k <;> simp [normalizedComponent_apply, w₀]
    have hu_feas' : (fun k : Fin 2 ↦ if k = 0 then u₀ else 0) ∈ ReformulationFeasible D d 2 J g :=
      hu_eq ▸ hu_feas
    have hw_feas' : (fun k : Fin 2 ↦ if k = 0 then w₀ else 0) ∈ ReformulationFeasible D d 2 J g :=
      hw_eq ▸ hw_feas
    have htend : Tendsto (twoCompSegment u₀ w₀) (𝓝[Set.Icc (0 : ℝ) 1] 0)
        (𝓝[ReformulationFeasible D d 2 J g] normalizedComponent μ l) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : twoCompSegment u₀ w₀ 0 = normalizedComponent μ l := by
          rw [twoCompSegment_zero_eq hD, hu_eq]
        rw [← h0]
        exact ((continuous_twoCompSegment u₀ w₀).tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact twoCompSegment_mem_reformulationFeasible hD hu_feas' hw_feas' ht.1 ht.2
    have hev_Icc : ∀ᶠ t in 𝓝[Set.Icc (0 : ℝ) 1] 0,
        reformulationObj p (normalizedComponent μ l) ≤
          reformulationObj p (twoCompSegment u₀ w₀ t) :=
      htend.eventually hloc
    have hev_Ioo : ∀ᶠ t in 𝓝[Set.Ioo (0 : ℝ) 1] 0,
        reformulationObj p (normalizedComponent μ l) ≤
          reformulationObj p (twoCompSegment u₀ w₀ t) :=
      hev_Icc.filter_mono (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
    have hne_bot : (𝓝[Set.Ioo (0 : ℝ) 1] 0).NeBot := left_nhdsWithin_Ioo_neBot zero_lt_one
    obtain ⟨t, ht_ineq, ht_mem⟩ := (hev_Ioo.and self_mem_nhdsWithin).exists
    rw [reformulationObj_twoCompSegment hD p u₀ w₀ ht_mem.1.le ht_mem.2.le, hu_eq, hw_eq]
      at ht_ineq
    have ht_mul :
        t * reformulationObj p (normalizedComponent μ l) ≤
          t * reformulationObj p (normalizedComponent ν m) := by
      linarith
    exact le_of_mul_le_mul_left ht_mul ht_mem.1
  rw [reformulationObj_eq_sum_compMass_mul hD p hν]
  calc
    reformulationObj p (normalizedComponent μ l)
        = (∑ m : Fin 2, compMass (ν m)) * reformulationObj p (normalizedComponent μ l) := by
          rw [sum_compMass_eq_one_of_mem_reformulationFeasible hν, one_mul]
    _ = ∑ m : Fin 2, compMass (ν m) * reformulationObj p (normalizedComponent μ l) :=
          Finset.sum_mul Finset.univ _ _
    _ ≤ ∑ m : Fin 2, if compMass (ν m) ≠ 0 then
          compMass (ν m) * reformulationObj p (normalizedComponent ν m) else 0 := by
      refine Finset.sum_le_sum fun m _ ↦ ?_
      split_ifs with hβ
      · exact mul_le_mul_of_nonneg_left (hcomp_le m hβ)
          (compMass_nonneg_of_mem_reformulationFeasible hν m)
      · push Not at hβ
        rw [hβ, zero_mul]

/-- For `L = 2` and `0 < D`, a feasible point `μ ∈ ReformulationFeasible D d 2 J g` is a global
minimum of `reformulationObj p` if and only if for every `l : Fin 2` with `compMass (μ l) ≠ 0`,
`normalizedComponent μ l` is a constrained local minimum on `ReformulationFeasible D d 2 J g`. -/
theorem isMinOn_reformulationObj_iff_forall_isLocalMinOn_normalizedComponent {D d J : ℕ}
    (hD : 0 < D) (p : MvPolynomial (Fin D) ℝ) {g : Fin J → MvPolynomial (Fin D) ℝ}
    {μ : Fin 2 → Fin D → Fin (2 * d + 1) → ℝ}
    (hμ : μ ∈ ReformulationFeasible D d 2 J g) :
    IsMinOn (reformulationObj p) (ReformulationFeasible D d 2 J g) μ ↔
      ∀ l : Fin 2, compMass (μ l) ≠ 0 →
        IsLocalMinOn (reformulationObj p) (ReformulationFeasible D d 2 J g)
          (normalizedComponent μ l) := by
  constructor
  · intro hmin l hα
    rw [isLocalMinOn_normalizedComponent_iff_isMinOn hD p hμ hα]
    by_contra hnot_min
    rw [IsMinOn, IsMinFilter, Filter.eventually_principal] at hnot_min
    push Not at hnot_min
    obtain ⟨ν, hν, hlt⟩ := hnot_min
    have hμ_lt : reformulationObj p μ < reformulationObj p (normalizedComponent μ l) :=
      lt_of_le_of_lt (hmin hν) hlt
    have hα_pos : 0 < compMass (μ l) :=
      lt_of_le_of_ne (compMass_nonneg_of_mem_reformulationFeasible hμ l) (Ne.symm hα)
    have hother_ge : ∀ m : Fin 2, compMass (μ m) ≠ 0 →
        reformulationObj p μ ≤ reformulationObj p (normalizedComponent μ m) := fun m hm ↦
      hmin (normalizedComponent_mem_reformulationFeasible hD hμ hm)
    have hself_lt : reformulationObj p μ < reformulationObj p μ := by
      conv_rhs => rw [reformulationObj_eq_sum_compMass_mul hD p hμ, Fin.sum_univ_two]
      have hsum_mass : compMass (μ 0) + compMass (μ 1) = 1 := by
        simpa [Fin.sum_univ_two] using sum_compMass_eq_one_of_mem_reformulationFeasible hμ
      fin_cases l
      · have h0 : compMass (μ 0) * reformulationObj p μ <
            compMass (μ 0) * reformulationObj p (normalizedComponent μ 0) :=
          mul_lt_mul_of_pos_left hμ_lt hα_pos
        split_ifs with h0ne h1ne h1ne
        · have h1 := mul_le_mul_of_nonneg_left (hother_ge 1 h1ne)
            (compMass_nonneg_of_mem_reformulationFeasible hμ 1)
          calc
            reformulationObj p μ
                = (compMass (μ 0) + compMass (μ 1)) * reformulationObj p μ := by
                  rw [hsum_mass, one_mul]
            _ = compMass (μ 0) * reformulationObj p μ + compMass (μ 1) * reformulationObj p μ := by
                  ring
            _ < compMass (μ 0) * reformulationObj p (normalizedComponent μ 0) +
                  compMass (μ 1) * reformulationObj p (normalizedComponent μ 1) := by linarith
        · push Not at h1ne
          rw [h1ne, add_zero] at hsum_mass
          rw [add_zero, ← one_mul (reformulationObj p μ), ← hsum_mass]
          exact h0
        · exact absurd hα h0ne
        · exact absurd hα h0ne
      · have h1 : compMass (μ 1) * reformulationObj p μ <
            compMass (μ 1) * reformulationObj p (normalizedComponent μ 1) :=
          mul_lt_mul_of_pos_left hμ_lt hα_pos
        split_ifs with h0ne h1ne h1ne
        · have h0 := mul_le_mul_of_nonneg_left (hother_ge 0 h0ne)
            (compMass_nonneg_of_mem_reformulationFeasible hμ 0)
          calc
            reformulationObj p μ
                = (compMass (μ 0) + compMass (μ 1)) * reformulationObj p μ := by
                  rw [hsum_mass, one_mul]
            _ = compMass (μ 0) * reformulationObj p μ + compMass (μ 1) * reformulationObj p μ := by
                  ring
            _ < compMass (μ 0) * reformulationObj p (normalizedComponent μ 0) +
                  compMass (μ 1) * reformulationObj p (normalizedComponent μ 1) := by linarith
        · exact absurd hα h1ne
        · push Not at h0ne
          rw [h0ne, zero_add] at hsum_mass
          rw [zero_add, ← one_mul (reformulationObj p μ), ← hsum_mass]
          exact h1
        · exact absurd hα h1ne
    exact lt_irrefl _ hself_lt
  · intro hloc ν hν
    change reformulationObj p μ ≤ reformulationObj p ν
    rw [reformulationObj_eq_sum_compMass_mul hD p hμ]
    have hcomp_ge : ∀ l : Fin 2, compMass (μ l) ≠ 0 →
        reformulationObj p (normalizedComponent μ l) ≤ reformulationObj p ν := by
      intro l hα
      exact ((isLocalMinOn_normalizedComponent_iff_isMinOn hD p hμ hα).mp (hloc l hα)) hν
    calc
      ∑ l : Fin 2, (if compMass (μ l) ≠ 0 then
          compMass (μ l) * reformulationObj p (normalizedComponent μ l) else 0)
          ≤ ∑ l : Fin 2, compMass (μ l) * reformulationObj p ν := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            split_ifs with hα
            · exact mul_le_mul_of_nonneg_left (hcomp_ge l hα)
                (compMass_nonneg_of_mem_reformulationFeasible hμ l)
            · push Not at hα
              rw [hα, zero_mul]
      _ = (∑ l : Fin 2, compMass (μ l)) * reformulationObj p ν :=
            (Finset.sum_mul Finset.univ _ _).symm
      _ = reformulationObj p ν := by
            rw [sum_compMass_eq_one_of_mem_reformulationFeasible hμ, one_mul]

/-- For `L = 2`, `0 < D`, `p.totalDegree ≤ 2 * d`, and `∀ j, (g j).totalDegree ≤ d`, a feasible
point `μ ∈ ReformulationFeasible D d 2 J g` attains the global infimum of `MvPolynomial.eval · p`
on `algebraicSubcube g` if and only if every positive-mass normalized component
`normalizedComponent μ l` is a constrained local minimum on `ReformulationFeasible D d 2 J g`. -/
theorem reformulationObj_eq_sInf_algebraicSubcube_iff_forall_isLocalMinOn {D d J : ℕ}
    (hD : 0 < D) {p : MvPolynomial (Fin D) ℝ} (hp : p.totalDegree ≤ 2 * d)
    {g : Fin J → MvPolynomial (Fin D) ℝ} (hg : ∀ j, (g j).totalDegree ≤ d)
    {μ : Fin 2 → Fin D → Fin (2 * d + 1) → ℝ}
    (hμ : μ ∈ ReformulationFeasible D d 2 J g) :
    reformulationObj p μ =
      sInf ((fun x : Fin D → ℝ ↦ MvPolynomial.eval x p) '' algebraicSubcube g) ↔
      ∀ l : Fin 2, compMass (μ l) ≠ 0 →
        IsLocalMinOn (reformulationObj p) (ReformulationFeasible D d 2 J g)
          (normalizedComponent μ l) := by
  have hne : (algebraicSubcube g).Nonempty :=
    (reformulationFeasible_nonempty_iff_algebraicSubcube_nonempty (L := 2) hD hg).mp ⟨μ, hμ⟩
  rw [← sInf_reformulationObj_eq_sInf_algebraicSubcube (L := 2) hD hp hg hne,
    ← isMinOn_reformulationObj_iff_forall_isLocalMinOn_normalizedComponent hD p hμ]
  constructor
  · intro heq ν hν
    change reformulationObj p μ ≤ reformulationObj p ν
    rw [heq]
    exact csInf_le (bddBelow_reformulationObj_image hD hp hg) ⟨ν, hν, rfl⟩
  · intro hmin
    have hF_ne : (ReformulationFeasible D d 2 J g).Nonempty := ⟨μ, hμ⟩
    exact le_antisymm
      (le_csInf (hF_ne.image (reformulationObj p)) (by rintro _ ⟨ν, hν, rfl⟩; exact hmin hν))
      (csInf_le (bddBelow_reformulationObj_image hD hp hg) ⟨μ, hμ, rfl⟩)

private lemma integrable_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) {f : α → ℝ}
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) {f : α → ℝ}
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, integral_add_measure]
    · rw [ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
    · exact hf a (Finset.mem_insert_self a s)
    · exact integrable_finset_sum_measure s μ fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (E : Set α) :
    (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Every feasible moment array `μ ∈ ReformulationFeasible D d L J g` (`[NeZero L]`, `0 < D`,
`∀ j, (g j).totalDegree ≤ d`) is realized by regular Borel 1D probability measures
`π : Fin L → Fin D → Measure ℝ` on `[-1, 1]` whose convex combination
`ν = ∑ l, ENNReal.ofReal (compMass (μ l)) • Measure.pi (π l)` is a regular Borel probability
measure concentrated on `algebraicSubcube g` matching all monomial and polynomial moments of `μ`
up to degree `2 * d`. -/
theorem exists_sum_product_measure_of_mem_reformulationFeasible {D d L J : ℕ} [NeZero L]
    (hD : 0 < D) {g : Fin J → MvPolynomial (Fin D) ℝ} (hg : ∀ j, (g j).totalDegree ≤ d)
    {μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ}
    (hμ : μ ∈ ReformulationFeasible D d L J g) :
    ∃ π : Fin L → Fin D → Measure ℝ,
      (∀ l i, IsProbabilityMeasure (π l i) ∧ (π l i).Regular ∧ π l i (Set.Icc (-1 : ℝ) 1)ᶜ = 0) ∧
        (∀ l : Fin L, compMass (μ l) ≠ 0 →
          Measure.pi (π l) (algebraicSubcube g) = 1 ∧
            (Measure.pi (π l)).support ⊆ algebraicSubcube g) ∧
        let ν : Measure (Fin D → ℝ) :=
          ∑ l : Fin L, ENNReal.ofReal (compMass (μ l)) • Measure.pi (π l)
        IsProbabilityMeasure ν ∧ ν.Regular ∧
          ν (algebraicSubcube g) = 1 ∧
          ν (algebraicSubcube g)ᶜ = 0 ∧
          ν.support ⊆ algebraicSubcube g ∧
          ν.support.Nonempty ∧
          (∀ n : Fin D → ℕ, (hn : ∀ i, n i ≤ 2 * d) →
            ∫ x : Fin D → ℝ, (∏ i, x i ^ n i) ∂ν =
              ∑ l : Fin L, ∏ i, μ l i ⟨n i, Nat.lt_succ_of_le (hn i)⟩) ∧
          (∀ q : MvPolynomial (Fin D) ℝ, q.totalDegree ≤ 2 * d →
            ∫ x in algebraicSubcube g, MvPolynomial.eval x q ∂ν = momentEval μ q) := by
  have hsub_ne : (algebraicSubcube g).Nonempty :=
    (reformulationFeasible_nonempty_iff_algebraicSubcube_nonempty hD hg).mp ⟨μ, hμ⟩
  obtain ⟨x₀, hx₀⟩ := hsub_ne
  have hcomp_ex : ∀ l : Fin L, ∃ πl : Fin D → Measure ℝ,
      (∀ i, IsProbabilityMeasure (πl i) ∧ (πl i).Regular ∧ πl i (Set.Icc (-1 : ℝ) 1)ᶜ = 0) ∧
        Measure.pi πl (unitHypercube D)ᶜ = 0 ∧
        (compMass (μ l) ≠ 0 →
          Measure.pi πl (algebraicSubcube g) = 1 ∧
            Measure.pi πl (algebraicSubcube g)ᶜ = 0 ∧
            (Measure.pi πl).support ⊆ algebraicSubcube g ∧
            (∀ n : Fin D → ℕ, (hn : ∀ i, n i ≤ 2 * d) →
              ∫ x : Fin D → ℝ, (∏ i, x i ^ n i) ∂(Measure.pi πl) =
                (compMass (μ l))⁻¹ * ∏ i, μ l i ⟨n i, Nat.lt_succ_of_le (hn i)⟩) ∧
            ∀ q : MvPolynomial (Fin D) ℝ, q.totalDegree ≤ 2 * d →
              ∫ x in algebraicSubcube g, MvPolynomial.eval x q ∂(Measure.pi πl) =
                reformulationObj q (normalizedComponent μ l)) := by
    intro l
    by_cases hα : compMass (μ l) = 0
    · have hx₀_cube : x₀ ∈ unitHypercube D :=
        ((mem_algebraicSubcube_iff_unitHypercube g x₀).mp hx₀).1
      refine ⟨fun i ↦ Measure.dirac (x₀ i), fun i ↦ ?_, ?_, fun hne ↦ absurd hα hne⟩
      · refine ⟨inferInstance, Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _, ?_⟩
        have hx₀_i : x₀ i ∈ Set.Icc (-1 : ℝ) 1 := (mem_unitHypercube_iff_Icc D x₀).mp hx₀_cube i
        rw [Measure.dirac_apply' (x₀ i) measurableSet_Icc.compl,
          Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx₀_i)]
      · have hprob_dirac : IsProbabilityMeasure (Measure.pi fun i : Fin D ↦ Measure.dirac (x₀ i)) :=
          @Measure.pi.instIsProbabilityMeasure _ _ _ _ (fun i ↦ Measure.dirac (x₀ i))
            fun _ ↦ inferInstance
        have huniv : Measure.pi (fun i : Fin D ↦ Measure.dirac (x₀ i)) Set.univ = 1 :=
          @measure_univ _ _ _ hprob_dirac
        have hcube1 : Measure.pi (fun i : Fin D ↦ Measure.dirac (x₀ i)) (unitHypercube D) = 1 := by
          rw [unitHypercube_def, Measure.pi_pi]
          refine Finset.prod_eq_one fun i _ ↦ ?_
          have hx₀_i : x₀ i ∈ Set.Icc (-1 : ℝ) 1 := (mem_unitHypercube_iff_Icc D x₀).mp hx₀_cube i
          rw [Measure.dirac_apply' (x₀ i) measurableSet_Icc, Set.indicator_of_mem hx₀_i,
            Pi.one_apply]
        have hcomp := @measure_compl _ _ (Measure.pi fun i : Fin D ↦ Measure.dirac (x₀ i))
          (unitHypercube D) (measurableSet_unitHypercube D)
          (by rw [hcube1]; exact ENNReal.one_ne_top)
        rw [huniv, hcube1, tsub_self] at hcomp
        exact hcomp
    · obtain ⟨νl, hνl_i, _, _, hsub_one, hsub_compl, hsub_supp, hmom_l, hset_sub⟩ :=
        exists_component_measure_algebraicSubcube hD hg hμ hα
      have hcube_compl : Measure.pi νl (unitHypercube D)ᶜ = 0 :=
        measure_mono_null (Set.compl_subset_compl.mpr fun (x : Fin D → ℝ)
          (hx : x ∈ algebraicSubcube g) ↦ ((mem_algebraicSubcube_iff_unitHypercube g x).mp hx).1)
          hsub_compl
      exact ⟨νl, hνl_i, hcube_compl, fun _ ↦ ⟨hsub_one, hsub_compl, hsub_supp, hmom_l, hset_sub⟩⟩
  choose π hπ_i hπ_cube hπ_pos using hcomp_ex
  let w : Fin L → ℝ := fun l ↦ compMass (μ l)
  have hw_nonneg : ∀ l, 0 ≤ w l := fun l ↦ compMass_nonneg_of_mem_reformulationFeasible hμ l
  have hw_sum : ∑ l : Fin L, w l = 1 := sum_compMass_eq_one_of_mem_reformulationFeasible hμ
  let ν : Measure (Fin D → ℝ) := ∑ l : Fin L, ENNReal.ofReal (w l) • Measure.pi (π l)
  have hpi_prob : ∀ l : Fin L, IsProbabilityMeasure (Measure.pi (π l)) := fun l ↦
    @Measure.pi.instIsProbabilityMeasure _ _ _ _ (π l) fun i ↦ (hπ_i l i).1
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν]
    rw [finset_sum_measure_apply]
    simp only [smul_apply, smul_eq_mul]
    have huniv : ∀ l : Fin L, Measure.pi (π l) Set.univ = 1 := fun l ↦
      @measure_univ _ _ (Measure.pi (π l)) (hpi_prob l)
    simp_rw [huniv, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun l _ ↦ hw_nonneg l, hw_sum, ENNReal.ofReal_one]⟩
  have hν_reg : ν.Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
  have hν_compl : ν (algebraicSubcube g)ᶜ = 0 := by
    simp only [ν]
    rw [finset_sum_measure_apply]
    simp only [smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hα : compMass (μ l) = 0
    · simp [w, hα]
    · rw [(hπ_pos l hα).2.1, mul_zero]
  have hν_one : ν (algebraicSubcube g) = 1 := by
    have hcomp := measure_compl (measurableSet_algebraicSubcube g) (measure_ne_top ν _)
    have hle : ν (algebraicSubcube g) ≤ 1 :=
      (measure_mono (subset_univ _)).trans_eq measure_univ
    rw [hν_compl, measure_univ, eq_comm, tsub_eq_zero_iff_le] at hcomp
    exact le_antisymm hle hcomp
  have hν_supp : ν.support ⊆ algebraicSubcube g :=
    Measure.support_subset_of_isClosed (isClosed_algebraicSubcube g) (mem_ae_iff.mpr hν_compl)
  have hν_supp_ne : ν.support.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hae : ν (ν.support)ᶜ = 0 := Measure.support_mem_ae
    rw [hemp, Set.compl_empty, measure_univ] at hae
    exact one_ne_zero hae
  have hpi_cont_int : ∀ (l : Fin L) {f : (Fin D → ℝ) → ℝ}, Continuous f →
      Integrable f (ENNReal.ofReal (w l) • Measure.pi (π l)) := by
    intro l f hf
    have := hpi_prob l
    exact (integrable_of_continuous_of_unitHypercube (hπ_cube l) hf).smul_measure
      ENNReal.ofReal_ne_top
  rcases (mem_reformulationFeasible_iff g μ).mp hμ with ⟨hM, hL, _, _⟩
  refine ⟨π, hπ_i, fun l hα ↦ ⟨(hπ_pos l hα).1, (hπ_pos l hα).2.2.1⟩,
    hν_prob, hν_reg, hν_one, hν_compl, hν_supp, hν_supp_ne, ?_, ?_⟩
  · intro n hn
    have hcont : Continuous (fun x : Fin D → ℝ ↦ ∏ i : Fin D, x i ^ n i) := by
      induction (Finset.univ : Finset (Fin D)) using Finset.induction_on with
      | empty => simp [continuous_const]
      | insert a s ha ih =>
        simp only [Finset.prod_insert ha]
        exact ((continuous_apply a).pow _).mul ih
    rw [integral_finset_sum_measure Finset.univ _ fun l _ ↦ hpi_cont_int l hcont]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw_nonneg l), smul_eq_mul]
    by_cases hα : compMass (μ l) = 0
    · have hprod0 : ∏ i : Fin D, μ l i ⟨n i, Nat.lt_succ_of_le (hn i)⟩ = 0 := by
        have hpm := prodMoment_eq_zero_of_compMass_eq_zero (hM l) (hL l) hα
          (Finsupp.equivFunOnFinite.symm n)
        rwa [prodMoment_eq_prod_of_le (μ l) hn] at hpm
      simp [w, hα, hprod0]
    · rw [(hπ_pos l hα).2.2.2.1 n hn, mul_inv_cancel_left₀ hα]
  · intro q hq
    have hae : algebraicSubcube g =ᵐ[ν] (Set.univ : Set (Fin D → ℝ)) := ae_eq_univ.2 hν_compl
    rw [setIntegral_congr_set hae, setIntegral_univ, ← reformulationObj_apply,
      reformulationObj_eq_sum_compMass_mul hD q hμ]
    simp only [ν]
    rw [integral_finset_sum_measure Finset.univ _ fun l _ ↦
      hpi_cont_int l (MvPolynomial.continuous_eval q)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw_nonneg l), smul_eq_mul]
    split_ifs with hα
    · have hael : (Set.univ : Set (Fin D → ℝ)) =ᵐ[Measure.pi (π l)] algebraicSubcube g :=
        (ae_eq_univ.2 (hπ_pos l hα).2.1).symm
      rw [← setIntegral_univ, setIntegral_congr_set hael, (hπ_pos l hα).2.2.2.2 q hq]
    · push Not at hα
      simp [w, hα]

/-- When `μ ∈ ReformulationFeasible D d 2 J g` satisfies the two-component local-minimality
condition, there exist regular Borel 1D probability measures `π : Fin 2 → Fin D → Measure ℝ` on
`[-1, 1]` whose convex combination `ν = ∑ l, ENNReal.ofReal (compMass (μ l)) • Measure.pi (π l)`
is a regular Borel probability measure concentrated on `algebraicSubcube g` that matches all
moments of `μ` up to degree `2 * d`, integrates `p` to the global minimum on
`algebraicSubcube g`, and has nonempty topological support consisting solely of global
minimizers on `algebraicSubcube g`. -/
theorem exists_convex_comb_measure_globalMin_of_forall_isLocalMinOn {D d J : ℕ} (hD : 0 < D)
    {p : MvPolynomial (Fin D) ℝ} (hp : p.totalDegree ≤ 2 * d)
    {g : Fin J → MvPolynomial (Fin D) ℝ} (hg : ∀ j, (g j).totalDegree ≤ d)
    {μ : Fin 2 → Fin D → Fin (2 * d + 1) → ℝ}
    (hμ : μ ∈ ReformulationFeasible D d 2 J g)
    (hloc : ∀ l : Fin 2, compMass (μ l) ≠ 0 →
      IsLocalMinOn (reformulationObj p) (ReformulationFeasible D d 2 J g)
        (normalizedComponent μ l)) :
    ∃ π : Fin 2 → Fin D → Measure ℝ,
      (∀ l i, IsProbabilityMeasure (π l i) ∧ (π l i).Regular ∧ π l i (Set.Icc (-1 : ℝ) 1)ᶜ = 0) ∧
        (∀ l : Fin 2, compMass (μ l) ≠ 0 →
          Measure.pi (π l) (algebraicSubcube g) = 1 ∧
            (Measure.pi (π l)).support ⊆ algebraicSubcube g) ∧
        let ν : Measure (Fin D → ℝ) :=
          ∑ l : Fin 2, ENNReal.ofReal (compMass (μ l)) • Measure.pi (π l)
        IsProbabilityMeasure ν ∧ ν.Regular ∧
          ν (algebraicSubcube g) = 1 ∧
          ν (algebraicSubcube g)ᶜ = 0 ∧
          ν.support ⊆ algebraicSubcube g ∧
          ν.support.Nonempty ∧
          (∀ n : Fin D → ℕ, (hn : ∀ i, n i ≤ 2 * d) →
            ∫ x : Fin D → ℝ, (∏ i, x i ^ n i) ∂ν =
              ∑ l : Fin 2, ∏ i, μ l i ⟨n i, Nat.lt_succ_of_le (hn i)⟩) ∧
          (∀ q : MvPolynomial (Fin D) ℝ, q.totalDegree ≤ 2 * d →
            ∫ x in algebraicSubcube g, MvPolynomial.eval x q ∂ν = momentEval μ q) ∧
          ∫ x in algebraicSubcube g, MvPolynomial.eval x p ∂ν =
            sInf ((fun x : Fin D → ℝ ↦ MvPolynomial.eval x p) '' algebraicSubcube g) ∧
          ∀ x ∈ ν.support,
            IsMinOn (fun y : Fin D → ℝ ↦ MvPolynomial.eval y p) (algebraicSubcube g) x := by
  have hobj_eq_sInf :
      reformulationObj p μ =
        sInf ((fun x : Fin D → ℝ ↦ MvPolynomial.eval x p) '' algebraicSubcube g) :=
    (reformulationObj_eq_sInf_algebraicSubcube_iff_forall_isLocalMinOn hD hp hg hμ).mpr hloc
  obtain ⟨π, hπ_i, hπ_supp, hν_prob, hν_reg, hν_one, hν_compl, hν_supp, hν_supp_ne,
    hν_mom, hν_poly⟩ := exists_sum_product_measure_of_mem_reformulationFeasible hD hg hμ
  let ν : Measure (Fin D → ℝ) :=
    ∑ l : Fin 2, ENNReal.ofReal (compMass (μ l)) • Measure.pi (π l)
  have hν_int_p :
      ∫ x in algebraicSubcube g, MvPolynomial.eval x p ∂ν =
        sInf ((fun x : Fin D → ℝ ↦ MvPolynomial.eval x p) '' algebraicSubcube g) := by
    rw [hν_poly p hp, ← reformulationObj_apply, hobj_eq_sInf]
  refine ⟨π, hπ_i, hπ_supp, hν_prob, hν_reg, hν_one, hν_compl, hν_supp, hν_supp_ne,
    hν_mom, hν_poly, hν_int_p, fun x hx_supp y hy ↦ ?_⟩
  change MvPolynomial.eval x p ≤ MvPolynomial.eval y p
  set pStar := sInf ((fun z : Fin D → ℝ ↦ MvPolynomial.eval z p) '' algebraicSubcube g)
  have hdiff_nonneg : ∀ᵐ z ∂ν, 0 ≤ MvPolynomial.eval z p - pStar := by
    filter_upwards [ae_iff.mpr hν_compl] with z hz
    have hle : pStar ≤ MvPolynomial.eval z p :=
      csInf_le (bddBelow_eval_algebraicSubcube p g) ⟨z, hz, rfl⟩
    linarith
  have hν_int_univ : ∫ z : Fin D → ℝ, MvPolynomial.eval z p ∂ν = pStar := by
    have hae : (Set.univ : Set (Fin D → ℝ)) =ᵐ[ν] algebraicSubcube g := (ae_eq_univ.2 hν_compl).symm
    rw [← setIntegral_univ, setIntegral_congr_set hae, hν_int_p]
  have hp_int : Integrable (fun z : Fin D → ℝ ↦ MvPolynomial.eval z p) ν :=
    integrable_of_continuous_of_unitHypercube
      (measure_mono_null
        (compl_subset_compl.mpr fun _ hz ↦ ((mem_algebraicSubcube_iff_unitHypercube g _).mp hz).1)
        hν_compl)
      (MvPolynomial.continuous_eval p)
  have hdiff_int : Integrable (fun z : Fin D → ℝ ↦ MvPolynomial.eval z p - pStar) ν :=
    hp_int.sub (integrable_const pStar)
  have hdiff_int_zero : ∫ z : Fin D → ℝ, (MvPolynomial.eval z p - pStar) ∂ν = 0 := by
    rw [integral_sub hp_int (integrable_const pStar),
      hν_int_univ, integral_const, probReal_univ, one_smul, sub_self]
  have hae_zero : ∀ᵐ z ∂ν, MvPolynomial.eval z p - pStar = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg hdiff_int).mp hdiff_int_zero
  have hclosed : IsClosed {z : Fin D → ℝ | MvPolynomial.eval z p - pStar = 0} :=
    isClosed_eq ((MvPolynomial.continuous_eval p).sub continuous_const) continuous_const
  have hx_eq : MvPolynomial.eval x p - pStar = 0 :=
    Measure.support_subset_of_isClosed hclosed hae_zero hx_supp
  have hy_ge : pStar ≤ MvPolynomial.eval y p :=
    csInf_le (bddBelow_eval_algebraicSubcube p g) ⟨y, hy, rfl⟩
  linarith

end Theorem2GlobalMinimality

end Papers.arxiv_2311_02037
