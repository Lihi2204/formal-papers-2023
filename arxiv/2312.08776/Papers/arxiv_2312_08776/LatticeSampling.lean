module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cunjing Ge, "Approximate Integer Solution
   Counts over Linear Arithmetic Constraints", arXiv:2312.08776,
   https://arxiv.org/abs/2312.08776. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08776.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Lattice Sampling via Facet Shifting and Rejection Sampling

This module formalizes Section 3.1 (Lattice Sampling, `main.tex:323-458`) of Cunjing Ge,
*"Approximate Integer Solution Counts over Linear Arithmetic Constraints"* (`arXiv:2312.08776`).

## Main definitions

* `Papers.arxiv_2312_08776.facetShift`: the optimal facet shift
  `vᵢ = max_{x ∈ C(0)} Aᵢ · x = (1/2) ∑ⱼ |Aᵢⱼ|` (Equation (1), `main.tex:374`, and Algorithm 1
  line 2, `main.tex:386`).
* `Papers.arxiv_2312_08776.LinearSystem.shiftFacets`: the enlarged polytope
  `P' = {x ∈ ℝⁿ : A x ≤ b + v}` (Algorithm 1 line 4, `main.tex:388`).
* `Papers.arxiv_2312_08776.uniformMeasure`, `acceptanceEvent`, `pickEvent`: uniform real
  sampling in `T(P')`, acceptance event `[T⁻¹(x)] ∈ P ∩ ℤⁿ`, and single-point pick event
  `[T⁻¹(x)] = p` (Algorithm 1, `main.tex:378-403`).

## Main results

* `Papers.arxiv_2312_08776.facetShift_eq_sSup`,
  `Papers.arxiv_2312_08776.unitCube_subset_shiftFacets_polytope`,
  `Papers.arxiv_2312_08776.facetShift_minimal_of_facet_lattice_point`: exact solution and
  optimality of the hyperplane-shifting problem (Equation (1), `main.tex:361-376`).
* `Papers.arxiv_2312_08776.isBounded_shiftFacets_polytope`: enlarging a nonempty bounded
  polytope preserves boundedness and finite positive Lebesgue volume.
* `Papers.arxiv_2312_08776.acceptance_prob_eq` and `acceptance_prob_real_eq`:
  **Lemma 1** (`lem:accept`, `main.tex:431-442`) — the probability of acceptance is
  `|P ∩ ℤⁿ| / Vol(P')` under uniform Hit-and-run sampling in `T(P')`.
* `Papers.arxiv_2312_08776.pick_prob_cond_accepted_eq`, `pick_prob_cond_accepted_real_eq`,
  and `pick_prob_cond_accepted_uniform`: **Theorem 1** (`lem:uniform`, `main.tex:444-456`) —
  conditioned on acceptance, every `p ∈ P ∩ ℤⁿ` is picked with the same probability
  `1 / |P ∩ ℤⁿ|`.
* `Papers.arxiv_2312_08776.direct_sampling_nonuniform_example` and
  `Papers.arxiv_2312_08776.triangle_sampling_witness`: concrete 2D geometric witnesses
  illustrating Example 1 (`main.tex:334-340`) and joint non-vacuity of Lemma 1 and Theorem 1.
-/

public section

namespace Papers.arxiv_2312_08776

open MeasureTheory ProbabilityTheory Set Finset
open scoped Matrix ENNReal

/-! ### Facet shifting optimization (Equation (1), `main.tex:361-376`) -/

/-- The optimal facet shift `vᵢ = (1 / 2) ∑ⱼ |Aᵢⱼ| = max_{x ∈ C(0)} Aᵢ · x`
(Equation (1), `main.tex:374`, Algorithm 1 line 2, `main.tex:386`). -/
noncomputable def facetShift {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin n, |A i j|

theorem facetShift_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    0 ≤ facetShift A i := by
  unfold facetShift
  positivity

/-- For any vector `u ∈ C(0)`, `Aᵢ · u ≤ vᵢ`. -/
theorem dotProduct_le_facetShift {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    {u : Fin n → ℝ} (hu : u ∈ unitCube (0 : Fin n → ℝ)) :
    dotProduct (A i) u ≤ facetShift A i := by
  rw [facetShift, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hj := (mem_unitCube.mp hu) j
  simp only [Pi.zero_apply, zero_sub, zero_add] at hj
  have habs : |u j| ≤ 1 / 2 := abs_le.mpr hj
  calc
    A i j * u j ≤ |A i j * u j| := le_abs_self _
    _ = |A i j| * |u j| := abs_mul _ _
    _ ≤ |A i j| * (1 / 2) := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
    _ = 1 / 2 * |A i j| := mul_comm _ _

/-- The maximum `vᵢ = (1 / 2) ∑ⱼ |Aᵢⱼ|` is attained on `C(0)` at the corner
`uⱼ = ±1/2` matching the sign of `Aᵢⱼ`. -/
theorem exists_mem_unitCube_zero_dotProduct_eq_facetShift {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    ∃ u ∈ unitCube (0 : Fin n → ℝ), dotProduct (A i) u = facetShift A i := by
  classical
  refine ⟨fun j ↦ if 0 ≤ A i j then (1 / 2 : ℝ) else -(1 / 2 : ℝ), ?_, ?_⟩
  · rw [mem_unitCube]
    intro j
    simp only [Pi.zero_apply, zero_sub, zero_add]
    split_ifs <;> constructor <;> norm_num
  · rw [facetShift, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · rw [abs_of_nonneg h, mul_comm]
    · rw [abs_of_neg (not_le.mp h)]
      ring

/-- Equation (1) (`eqn:shiftopt`, `main.tex:374`):
`vᵢ = sup { Aᵢ · x : x ∈ C(0) }`. -/
theorem facetShift_eq_sSup {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    facetShift A i = sSup ((fun u ↦ dotProduct (A i) u) '' unitCube (0 : Fin n → ℝ)) := by
  obtain ⟨u₀, hu₀, hEq⟩ := exists_mem_unitCube_zero_dotProduct_eq_facetShift A i
  have hne : ((fun u ↦ dotProduct (A i) u) '' unitCube (0 : Fin n → ℝ)).Nonempty :=
    ⟨dotProduct (A i) u₀, u₀, hu₀, rfl⟩
  have hbdd : BddAbove ((fun u ↦ dotProduct (A i) u) '' unitCube (0 : Fin n → ℝ)) := by
    refine ⟨facetShift A i, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact dotProduct_le_facetShift A i hu
  exact le_antisymm
    (hEq ▸ le_csSup hbdd ⟨u₀, hu₀, rfl⟩)
    (csSup_le hne fun _ ⟨u, hu, hru⟩ ↦ hru ▸ dotProduct_le_facetShift A i hu)

/-- The facet-shifted linear system `A x ≤ b + v` defining the enlarged polytope `P'`
(Algorithm 1 line 4, `main.tex:388`). -/
noncomputable def LinearSystem.shiftFacets {m n : ℕ} (S : LinearSystem m n) : LinearSystem m n where
  A := S.A
  b := fun i ↦ S.b i + facetShift S.A i

theorem LinearSystem.polytope_subset_shiftFacets_polytope {m n : ℕ} (S : LinearSystem m n) :
    S.polytope ⊆ S.shiftFacets.polytope := by
  intro x hx
  rw [LinearSystem.mem_polytope] at hx ⊢
  intro i
  change dotProduct (S.A i) x ≤ S.b i + facetShift S.A i
  linarith [hx i, facetShift_nonneg S.A i]

/-- Key containment (`main.tex:362`): for every lattice point `p ∈ P ∩ ℤⁿ`, the unit cube `C(p)`
centered at `p` is contained in the enlarged polytope `P'`. -/
theorem LinearSystem.unitCube_subset_shiftFacets_polytope {m n : ℕ} (S : LinearSystem m n)
    {p : Fin n → ℤ} (hp : p ∈ latticePoints S.polytope) :
    unitCube (intCastVec p) ⊆ S.shiftFacets.polytope := by
  intro y hy
  rw [LinearSystem.mem_polytope]
  intro i
  have hp_i : dotProduct (S.A i) (intCastVec p) ≤ S.b i :=
    (LinearSystem.mem_polytope.mp (mem_latticePoints.mp hp)) i
  have hu : y - intCastVec p ∈ unitCube (0 : Fin n → ℝ) := by
    rw [mem_unitCube]
    intro j
    have hj := (mem_unitCube.mp hy) j
    simp only [Pi.zero_apply, Pi.sub_apply, zero_sub, zero_add]
    exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
  have hshift : dotProduct (S.A i) (y - intCastVec p) ≤ facetShift S.A i :=
    dotProduct_le_facetShift S.A i hu
  have hdecomp : dotProduct (S.A i) y =
      dotProduct (S.A i) (intCastVec p) + dotProduct (S.A i) (y - intCastVec p) := by
    rw [← dotProduct_add, add_sub_cancel]
  change dotProduct (S.A i) y ≤ S.b i + facetShift S.A i
  linarith

theorem LinearSystem.roundingCell_subset_shiftFacets_polytope {m n : ℕ} (S : LinearSystem m n)
    {p : Fin n → ℤ} (hp : p ∈ latticePoints S.polytope) :
    roundingCell p ⊆ S.shiftFacets.polytope :=
  (roundingCell_subset_unitCube p).trans (S.unitCube_subset_shiftFacets_polytope hp)

/-- Optimality of Equation (1) (`main.tex:365-375`): if a lattice point `q ∈ P ∩ ℤⁿ` lies on the
`i`-th facet `Aᵢ · q = bᵢ`, then `bᵢ + vᵢ` is the smallest threshold `bᵢ'` such that
`C(p) ⊆ {x : Aᵢ · x ≤ bᵢ'}` for all `p ∈ P ∩ ℤⁿ`. -/
theorem LinearSystem.facetShift_minimal_of_facet_lattice_point {m n : ℕ} (S : LinearSystem m n)
    (i : Fin m) {q : Fin n → ℤ} (hq : q ∈ latticePoints S.polytope)
    (hfacet : dotProduct (S.A i) (intCastVec q) = S.b i) {b' : ℝ}
    (hb' : ∀ p ∈ latticePoints S.polytope, unitCube (intCastVec p) ⊆ halfSpace (S.A i) b') :
    S.b i + facetShift S.A i ≤ b' := by
  obtain ⟨u, hu, huEq⟩ := exists_mem_unitCube_zero_dotProduct_eq_facetShift S.A i
  have hmem : intCastVec q + u ∈ unitCube (intCastVec q) := by
    rw [mem_unitCube]
    intro j
    have hj := (mem_unitCube.mp hu) j
    simp only [Pi.zero_apply, zero_sub, zero_add] at hj
    simp only [Pi.add_apply]
    exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
  have hle : dotProduct (S.A i) (intCastVec q + u) ≤ b' :=
    mem_halfSpace.mp (hb' q hq hmem)
  rw [dotProduct_add, hfacet, huEq] at hle
  exact hle

/-- If `P = {x : A x ≤ b}` is nonempty and bounded, then its recession cone `{d : A d ≤ 0}` is
trivial, and hence the shifted polytope `P' = {x : A x ≤ b + v}` is also bounded. -/
theorem LinearSystem.isBounded_shiftFacets_polytope {m n : ℕ} (S : LinearSystem m n)
    (hB : Bornology.IsBounded S.polytope) (hne : S.polytope.Nonempty) :
    Bornology.IsBounded S.shiftFacets.polytope := by
  by_cases hn : n = 0
  · subst hn
    refine (Metric.isBounded_closedBall (x := (0 : Fin 0 → ℝ)) (r := 0)).subset fun x _ ↦ ?_
    simp [Subsingleton.elim x 0]
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨R, hR⟩ := hB.subset_closedBall 0
  -- Step 1: Trivial recession cone.
  have hrec : ∀ d : Fin n → ℝ, (∀ i : Fin m, dotProduct (S.A i) d ≤ 0) → d = 0 := by
    intro d hd
    by_contra hd0
    have hnorm_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
    let t : ℝ := (max R 0 + ‖x₀‖ + 1) / ‖d‖
    have ht_pos : 0 < t := by positivity
    have hmem : x₀ + t • d ∈ S.polytope := by
      rw [LinearSystem.mem_polytope]
      intro i
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      have h1 := (LinearSystem.mem_polytope.mp hx₀) i
      have h2 : t * dotProduct (S.A i) d ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ht_pos.le (hd i)
      linarith
    have hbound : ‖x₀ + t • d‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
    have hrev : t * ‖d‖ - ‖x₀‖ ≤ ‖x₀ + t • d‖ := by
      have htri : ‖t • d‖ ≤ ‖x₀ + t • d‖ + ‖x₀‖ := by
        calc
          ‖t • d‖ = ‖(x₀ + t • d) - x₀‖ := by abel_nf
          _ ≤ ‖x₀ + t • d‖ + ‖x₀‖ := norm_sub_le _ _
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le] at htri
      linarith
    have htd : t * ‖d‖ = max R 0 + ‖x₀‖ + 1 := div_mul_cancel₀ _ hnorm_pos.ne'
    linarith [le_max_left R 0]
  -- Step 2: `m` must be positive since `n > 0` and `P` is bounded.
  by_cases hm : m = 0
  · subst hm
    have h1 : (fun _ : Fin n ↦ (1 : ℝ)) = 0 := hrec _ fun i ↦ Fin.elim0 i
    have := congrFun h1 ⟨0, Nat.pos_of_ne_zero hn⟩
    norm_num at this
  have hm_univ : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩
  -- Step 3: Continuous max-row functional has strictly positive minimum on the unit sphere.
  let f : (Fin n → ℝ) → ℝ := fun d ↦ Finset.univ.sup' hm_univ fun i ↦ dotProduct (S.A i) d
  have hf_cont : Continuous f := by
    refine Continuous.finset_sup'_apply hm_univ fun i _ ↦ ?_
    unfold dotProduct
    fun_prop
  have hsphere_ne : (Metric.sphere (0 : Fin n → ℝ) 1).Nonempty := by
    refine ⟨fun _ ↦ (1 : ℝ), ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, Pi.norm_def]
    simp [Finset.sup_const (Finset.univ_nonempty (α := Fin n))]
  obtain ⟨d₀, hd₀_mem, hd₀_min⟩ :=
    (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn hsphere_ne hf_cont.continuousOn
  have hδ_pos : 0 < f d₀ := by
    by_contra hle
    push Not at hle
    have hall : ∀ i : Fin m, dotProduct (S.A i) d₀ ≤ 0 := fun i ↦
      (Finset.le_sup' (fun i ↦ dotProduct (S.A i) d₀) (Finset.mem_univ i)).trans hle
    have hd₀_zero : d₀ = 0 := hrec d₀ hall
    rw [Metric.mem_sphere, dist_zero_right, hd₀_zero, norm_zero] at hd₀_mem
    norm_num at hd₀_mem
  -- Step 4: Bound all points in `S.shiftFacets.polytope`.
  let M : ℝ := Finset.univ.sup' hm_univ fun i ↦ S.b i + facetShift S.A i
  refine (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := max 0 (M / f d₀))).subset ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases hx0 : x = 0
  · simp [hx0]
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let u : Fin n → ℝ := (‖x‖⁻¹) • x
  have hu_mem : u ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le),
      inv_mul_cancel₀ hxn.ne']
  have hfu_ge : f d₀ ≤ f u := hd₀_min hu_mem
  have hfu_le : f u ≤ ‖x‖⁻¹ * M := by
    refine Finset.sup'_le hm_univ _ fun i _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul]
    have hxi : dotProduct (S.A i) x ≤ S.b i + facetShift S.A i :=
      (LinearSystem.mem_polytope.mp hx) i
    have hiM : S.b i + facetShift S.A i ≤ M :=
      Finset.le_sup' (fun i ↦ S.b i + facetShift S.A i) (Finset.mem_univ i)
    exact mul_le_mul_of_nonneg_left (hxi.trans hiM) (inv_nonneg.mpr hxn.le)
  have hbound : ‖x‖ ≤ M / f d₀ := by
    rw [le_div_iff₀ hδ_pos]
    have h1 : f d₀ ≤ ‖x‖⁻¹ * M := hfu_ge.trans hfu_le
    have h2 := mul_le_mul_of_nonneg_left h1 hxn.le
    rw [← mul_assoc, mul_inv_cancel₀ hxn.ne', one_mul] at h2
    exact h2
  exact hbound.trans (le_max_right _ _)

theorem LinearSystem.volume_shiftFacets_polytope_pos {m n : ℕ} (S : LinearSystem m n)
    (hne : (latticePoints S.polytope).Nonempty) : 0 < volume S.shiftFacets.polytope := by
  obtain ⟨p, hp⟩ := hne
  calc
    (0 : ℝ≥0∞) < 1 := zero_lt_one
    _ = volume (unitCube (intCastVec p)) := (volume_unitCube _).symm
    _ ≤ volume S.shiftFacets.polytope :=
      measure_mono (S.unitCube_subset_shiftFacets_polytope hp)

theorem LinearSystem.volume_shiftFacets_polytope_lt_top {m n : ℕ} (S : LinearSystem m n)
    (hB : Bornology.IsBounded S.polytope) (hne : S.polytope.Nonempty) :
    volume S.shiftFacets.polytope < ⊤ :=
  S.shiftFacets.volume_lt_top_of_isBounded (S.isBounded_shiftFacets_polytope hB hne)

/-! ### Uniform sampling, Lemma 1 (`lem:accept`), and Theorem 1 (`lem:uniform`) -/

/-- The uniform probability measure on a measurable set `K ⊆ ℝⁿ` (with `0 < Vol(K) < ∞`),
modeled as Lebesgue measure conditioned on `K`. -/
noncomputable def uniformMeasure {n : ℕ} (K : Set (Fin n → ℝ)) : Measure (Fin n → ℝ) :=
  ProbabilityTheory.cond volume K

theorem isProbabilityMeasure_uniformMeasure {n : ℕ} {K : Set (Fin n → ℝ)}
    (hpos : volume K ≠ 0) (hfin : volume K ≠ ⊤) :
    IsProbabilityMeasure (uniformMeasure K) :=
  cond_isProbabilityMeasure_of_finite hpos hfin

/-- The acceptance event in Algorithm 1 (`alg:sample`, `main.tex:396-399`): a real sample
`x ∈ T(P')` is accepted iff `[T⁻¹(x)] ∈ P ∩ ℤⁿ`. -/
noncomputable def acceptanceEvent {n : ℕ} (P : Set (Fin n → ℝ))
    (T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x | roundVec (T.symm x) ∈ latticePoints P}

/-- The single-point pick event in Theorem 1 (`lem:uniform`, `main.tex:449-455`): a real sample
`x ∈ T(P')` rounds under `T⁻¹` to a specific lattice point `p ∈ ℤⁿ`. -/
noncomputable def pickEvent {n : ℕ} (T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (p : Fin n → ℤ) :
    Set (Fin n → ℝ) :=
  {x | roundVec (T.symm x) = p}

private theorem continuous_affineEquiv {n : ℕ} (T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) :
    Continuous T := by
  have hlin : Continuous (T.linear : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :=
    LinearMap.continuous_of_finiteDimensional _
  have heq : (T : (Fin n → ℝ) → (Fin n → ℝ)) = fun x ↦ T.linear x + T 0 := by
    funext x
    have h := T.toAffineMap.map_vadd 0 x
    simpa [vadd_eq_add] using h
  rw [heq]
  exact hlin.add continuous_const

private theorem measurableSet_image_affineEquiv {n : ℕ} (T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ))
    {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) : MeasurableSet (T '' s) := by
  rw [Set.image_eq_preimage_of_inverse T.symm_apply_apply T.apply_symm_apply]
  exact (continuous_affineEquiv T.symm).measurable hs

theorem pickEvent_eq_image_roundingCell {n : ℕ} (T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ))
    (p : Fin n → ℤ) : pickEvent T p = T '' roundingCell p := by
  ext x
  rw [Set.image_eq_preimage_of_inverse T.symm_apply_apply T.apply_symm_apply]
  exact roundVec_eq_iff

theorem acceptanceEvent_eq_biUnion_pickEvent {n : ℕ} (P : Set (Fin n → ℝ))
    (T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) :
    acceptanceEvent P T = ⋃ p ∈ latticePoints P, pickEvent T p := by
  ext x
  simp [acceptanceEvent, pickEvent]

@[measurability]
theorem measurableSet_pickEvent {n : ℕ} (T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (p : Fin n → ℤ) :
    MeasurableSet (pickEvent T p) := by
  rw [pickEvent_eq_image_roundingCell]
  exact measurableSet_image_affineEquiv T (measurableSet_roundingCell p)

theorem measurableSet_acceptanceEvent_of_finite {n : ℕ} {P : Set (Fin n → ℝ)}
    (hfin : (latticePoints P).Finite) (T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) :
    MeasurableSet (acceptanceEvent P T) := by
  rw [acceptanceEvent_eq_biUnion_pickEvent]
  exact MeasurableSet.biUnion hfin.countable fun p _ ↦ measurableSet_pickEvent T p

theorem pairwise_disjoint_pickEvent {n : ℕ} (T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) :
    Pairwise (Function.onFun Disjoint (pickEvent T)) := by
  intro p q hpq
  rw [Function.onFun, Set.disjoint_left]
  intro x hxp hxq
  exact hpq (hxp.symm.trans hxq)

private theorem det_affineEquiv_ne_zero {n : ℕ} (T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) :
    LinearMap.det (T.linear : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) ≠ 0 :=
  (LinearEquiv.isUnit_det' T.linear).ne_zero

/-- Volume scaling under an invertible affine transformation:
`Vol(T(K)) = |det(T)| · Vol(K)` (using `Measure.addHaar_image_affineEquiv`). -/
private theorem volume_image_affineEquiv {n : ℕ} (T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ))
    (K : Set (Fin n → ℝ)) :
    volume (T '' K) =
      ENNReal.ofReal |LinearMap.det (T.linear : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| * volume K :=
  Measure.addHaar_image_affineEquiv volume T K

theorem volume_pickEvent {n : ℕ} (T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (p : Fin n → ℤ) :
    volume (pickEvent T p) =
      ENNReal.ofReal |LinearMap.det (T.linear : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| := by
  rw [pickEvent_eq_image_roundingCell, volume_image_affineEquiv, volume_roundingCell, mul_one]

/-- Under uniform sampling in `T(P')`, every lattice point `p ∈ P ∩ ℤⁿ` has unconditioned hit
probability `1 / Vol(P')` (the key determinant-cancellation step in `main.tex:440, 454`). -/
theorem uniformMeasure_pickEvent {m n : ℕ} (S : LinearSystem m n)
    (T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) {p : Fin n → ℤ} (hp : p ∈ latticePoints S.polytope) :
    uniformMeasure (T '' S.shiftFacets.polytope) (pickEvent T p) =
      (volume S.shiftFacets.polytope)⁻¹ := by
  have hmeas : MeasurableSet (T '' S.shiftFacets.polytope) :=
    measurableSet_image_affineEquiv T S.shiftFacets.measurableSet_polytope
  have hsub : pickEvent T p ⊆ T '' S.shiftFacets.polytope := by
    rw [pickEvent_eq_image_roundingCell]
    exact Set.image_mono (S.roundingCell_subset_shiftFacets_polytope hp)
  have hdet_pos : (0 : ℝ) < |LinearMap.det (T.linear : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| :=
    abs_pos.mpr (det_affineEquiv_ne_zero T)
  have hc_ne0 :
      ENNReal.ofReal |LinearMap.det (T.linear : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hdet_pos).ne'
  have hc_top :
      ENNReal.ofReal |LinearMap.det (T.linear : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| ≠ ⊤ :=
    ENNReal.ofReal_ne_top
  rw [uniformMeasure, cond_apply hmeas, Set.inter_eq_right.mpr hsub, volume_image_affineEquiv,
    volume_pickEvent, ENNReal.mul_inv (Or.inl hc_ne0) (Or.inl hc_top), mul_comm _ (volume _ )⁻¹,
    mul_assoc, ENNReal.inv_mul_cancel hc_ne0 hc_top, mul_one]

/-- **Lemma 1** (`lem:accept`, `main.tex:431-442`): if Hit-and-run samples uniformly from `T(P')`,
then the acceptance probability of Algorithm 1 is `|P ∩ ℤⁿ| / Vol(P')` (in `ℝ≥0∞`). -/
theorem acceptance_prob_eq {m n : ℕ} (S : LinearSystem m n) (hB : Bornology.IsBounded S.polytope)
    (T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) :
    uniformMeasure (T '' S.shiftFacets.polytope) (acceptanceEvent S.polytope T) =
      (latticeCount S.polytope : ℝ≥0∞) / volume S.shiftFacets.polytope := by
  have hfin : (latticePoints S.polytope).Finite := latticePoints_finite_of_isBounded hB
  rw [acceptanceEvent_eq_biUnion_pickEvent]
  have hbi : (⋃ p ∈ latticePoints S.polytope, pickEvent T p) =
      ⋃ p ∈ hfin.toFinset, pickEvent T p := by
    ext x
    simp
  rw [hbi, measure_biUnion_finset
    (fun p _ q _ hpq ↦ pairwise_disjoint_pickEvent T hpq)
    (fun p _ ↦ measurableSet_pickEvent T p)]
  have hsum :
      ∑ p ∈ hfin.toFinset, uniformMeasure (T '' S.shiftFacets.polytope) (pickEvent T p) =
        ∑ _p ∈ hfin.toFinset, (volume S.shiftFacets.polytope)⁻¹ := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    exact uniformMeasure_pickEvent S T (hfin.mem_toFinset.mp hp)
  rw [hsum, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv,
    latticeCount_eq_toFinset_card hfin]

/-- **Lemma 1** (`lem:accept`, `main.tex:431-442`, real-valued form): when `P` is bounded, the
real-valued acceptance probability is `|P ∩ ℤⁿ| / Vol(P')`. -/
theorem acceptance_prob_real_eq {m n : ℕ} (S : LinearSystem m n)
    (hB : Bornology.IsBounded S.polytope)
    (T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) :
    (uniformMeasure (T '' S.shiftFacets.polytope)).real (acceptanceEvent S.polytope T) =
      (latticeCount S.polytope : ℝ) / volume.real S.shiftFacets.polytope := by
  rw [Measure.real_def, Measure.real_def, acceptance_prob_eq S hB T, ENNReal.toReal_div,
    ENNReal.toReal_natCast]

/-- Corollary of Lemma 1: for any bounded polytope `P` with at least one lattice point,
`|P ∩ ℤⁿ| ≤ Vol(P')`. -/
theorem latticeCount_le_volume_real_shiftFacets {m n : ℕ} (S : LinearSystem m n)
    (hB : Bornology.IsBounded S.polytope) (hne : (latticePoints S.polytope).Nonempty) :
    (latticeCount S.polytope : ℝ) ≤ volume.real S.shiftFacets.polytope := by
  have hPne : S.polytope.Nonempty := by
    obtain ⟨p, hp⟩ := hne
    exact ⟨intCastVec p, mem_latticePoints.mp hp⟩
  have hpos : volume S.shiftFacets.polytope ≠ 0 :=
    (S.volume_shiftFacets_polytope_pos hne).ne'
  have hfin : volume S.shiftFacets.polytope ≠ ⊤ :=
    (S.volume_shiftFacets_polytope_lt_top hB hPne).ne
  have hvol_pos : 0 < volume.real S.shiftFacets.polytope :=
    ENNReal.toReal_pos hpos hfin
  have : IsProbabilityMeasure (uniformMeasure S.shiftFacets.polytope) :=
    isProbabilityMeasure_uniformMeasure hpos hfin
  have hle1 : (uniformMeasure (AffineEquiv.refl ℝ (Fin n → ℝ) '' S.shiftFacets.polytope)).real
      (acceptanceEvent S.polytope (AffineEquiv.refl ℝ (Fin n → ℝ))) ≤ 1 := by
    rw [Measure.real_def, AffineEquiv.coe_refl, Set.image_id]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  rw [acceptance_prob_real_eq S hB] at hle1
  exact (div_le_one hvol_pos).mp hle1

/-- **Theorem 1** (`lem:uniform`, `main.tex:444-456`, `ℝ≥0∞`-valued form): conditioned on
acceptance, each lattice point `p ∈ P ∩ ℤⁿ` is picked with probability `1 / |P ∩ ℤⁿ|`. -/
theorem pick_prob_cond_accepted_eq {m n : ℕ} (S : LinearSystem m n)
    (hB : Bornology.IsBounded S.polytope) (hne : (latticePoints S.polytope).Nonempty)
    (T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) {p : Fin n → ℤ} (hp : p ∈ latticePoints S.polytope) :
    ProbabilityTheory.cond (uniformMeasure (T '' S.shiftFacets.polytope))
      (acceptanceEvent S.polytope T) (pickEvent T p) =
      (latticeCount S.polytope : ℝ≥0∞)⁻¹ := by
  have hfin : (latticePoints S.polytope).Finite := latticePoints_finite_of_isBounded hB
  have hPne : S.polytope.Nonempty := ⟨intCastVec p, mem_latticePoints.mp hp⟩
  have hvol_pos : volume S.shiftFacets.polytope ≠ 0 :=
    (S.volume_shiftFacets_polytope_pos hne).ne'
  have hvol_top : volume S.shiftFacets.polytope ≠ ⊤ :=
    (S.volume_shiftFacets_polytope_lt_top hB hPne).ne
  have hacc_meas : MeasurableSet (acceptanceEvent S.polytope T) :=
    measurableSet_acceptanceEvent_of_finite hfin T
  have hsub : pickEvent T p ⊆ acceptanceEvent S.polytope T := by
    intro x hx
    change roundVec (T.symm x) ∈ latticePoints S.polytope
    rw [show roundVec (T.symm x) = p from hx]
    exact hp
  have hcnt_pos : (latticeCount S.polytope : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (latticeCount_pos_of_nonempty hfin hne).ne'
  have hcnt_top : (latticeCount S.polytope : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [cond_apply hacc_meas, Set.inter_eq_right.mpr hsub, acceptance_prob_eq S hB T,
    uniformMeasure_pickEvent S T hp, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl hcnt_pos) (Or.inl hcnt_top), inv_inv,
    mul_assoc, ENNReal.mul_inv_cancel hvol_pos hvol_top, mul_one]

/-- **Theorem 1** (`lem:uniform`, `main.tex:444-456`, real-valued form): conditioned on acceptance,
every `p ∈ P ∩ ℤⁿ` is picked with probability `1 / |P ∩ ℤⁿ|`. -/
theorem pick_prob_cond_accepted_real_eq {m n : ℕ} (S : LinearSystem m n)
    (hB : Bornology.IsBounded S.polytope) (hne : (latticePoints S.polytope).Nonempty)
    (T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) {p : Fin n → ℤ} (hp : p ∈ latticePoints S.polytope) :
    (ProbabilityTheory.cond (uniformMeasure (T '' S.shiftFacets.polytope))
      (acceptanceEvent S.polytope T)).real (pickEvent T p) =
      1 / (latticeCount S.polytope : ℝ) := by
  rw [Measure.real_def, pick_prob_cond_accepted_eq S hB hne T hp, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, one_div]

/-- **Theorem 1** (`lem:uniform`, `main.tex:444-456`, exact uniformity): every two lattice points
`p, q ∈ P ∩ ℤⁿ` are picked with identical probability under Algorithm 1 with uniform Hit-and-run. -/
theorem pick_prob_cond_accepted_uniform {m n : ℕ} (S : LinearSystem m n)
    (hB : Bornology.IsBounded S.polytope) (T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ))
    {p q : Fin n → ℤ} (hp : p ∈ latticePoints S.polytope) (hq : q ∈ latticePoints S.polytope) :
    ProbabilityTheory.cond (uniformMeasure (T '' S.shiftFacets.polytope))
      (acceptanceEvent S.polytope T) (pickEvent T p) =
    ProbabilityTheory.cond (uniformMeasure (T '' S.shiftFacets.polytope))
      (acceptanceEvent S.polytope T) (pickEvent T q) := by
  rw [pick_prob_cond_accepted_eq S hB ⟨p, hp⟩ T hp,
    pick_prob_cond_accepted_eq S hB ⟨p, hp⟩ T hq]

/-! ### Concrete 2D witnesses (Example 1, non-vacuity, and volume-scaling note) -/

/-- Formalization-note witness for `main.tex:268, 429`: for an invertible affine transformation
`T : ℝ¹ ≃ᵃ ℝ¹` given by `T(x) = 2x` on `K = [0, 1]`, `Vol(T(K)) = |det T| · Vol(K) = 2`,
so `Vol(K) = Vol(T(K)) / |det T|` rather than `Vol(T(K)) · det T`. -/
theorem affine_volume_scaling_note_example :
    ∃ (T : (Fin 1 → ℝ) ≃ᵃ[ℝ] (Fin 1 → ℝ)) (K : Set (Fin 1 → ℝ)),
      volume.real (T '' K) =
        |LinearMap.det (T.linear : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ))| * volume.real K ∧
      volume.real K ≠
        volume.real (T '' K) * LinearMap.det (T.linear : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) := by
  let L : (Fin 1 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℝ) :=
    LinearEquiv.smulOfNeZero ℝ (Fin 1 → ℝ) (2 : ℝ) (by norm_num)
  let T : (Fin 1 → ℝ) ≃ᵃ[ℝ] (Fin 1 → ℝ) := L.toAffineEquiv
  let K : Set (Fin 1 → ℝ) := unitCube (0 : Fin 1 → ℝ)
  have hdet : LinearMap.det (T.linear : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) = 2 := by
    have hcoe : (T.linear : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) = (2 : ℝ) • LinearMap.id := by
      refine LinearMap.ext fun x ↦ ?_
      have h : T (x + 0) = T.linear x + T 0 := T.toAffineMap.map_vadd 0 x
      have hT : ∀ y, T y = (2 : ℝ) • y := fun y ↦ rfl
      rw [add_zero, hT, hT, smul_zero, add_zero] at h
      exact h.symm
    rw [hcoe, LinearMap.det_smul, LinearMap.det_id, Module.finrank_fin_fun]
    norm_num
  have hvolK : volume.real K = 1 := by
    simp [Measure.real_def, K, volume_unitCube]
  have hvolTK : volume.real (T '' K) = 2 := by
    rw [Measure.real_def, volume_image_affineEquiv, hdet, volume_unitCube, mul_one]
    norm_num
  refine ⟨T, K, ?_, ?_⟩
  · rw [hvolTK, hdet, hvolK]
    norm_num
  · rw [hvolK, hvolTK, hdet]
    norm_num

/-- Concrete 2D right triangle `P = {(x, y) ∈ ℝ² : x ≥ 0, y ≥ 0, x + y ≤ 3}` with 10 integer
lattice points, interior point `(1, 1)` (`C(1,1) ⊆ P`), and boundary corner `(0, 0)`
(`C(0,0) ⊄ P`), matching the geometry of Figure 1 / Example 1 (`main.tex:334-351`). -/
def exampleTriangle : LinearSystem 3 2 where
  A := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => -1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => -1
    | _, _ => 1
  b := fun i ↦
    match i.1 with
    | 0 => 0
    | 1 => 0
    | _ => 3

private theorem mem_exampleTriangle_polytope {x : Fin 2 → ℝ} :
    x ∈ exampleTriangle.polytope ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 3 := by
  rw [LinearSystem.mem_polytope]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp [exampleTriangle, dotProduct, Fin.sum_univ_two] at h0 h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hx0, hx1, hsum⟩ i
    fin_cases i <;> simp [exampleTriangle, dotProduct, Fin.sum_univ_two] <;> linarith

private theorem exampleTriangle_bounded : Bornology.IsBounded exampleTriangle.polytope := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 3)).subset fun x hx ↦ ?_
  obtain ⟨hx0, hx1, hsum⟩ := mem_exampleTriangle_polytope.mp hx
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  intro j
  fin_cases j
  · change |x 0| ≤ 3
    rw [abs_of_nonneg hx0]
    linarith
  · change |x 1| ≤ 3
    rw [abs_of_nonneg hx1]
    linarith

private theorem exampleTriangle_latticePoints :
    latticePoints exampleTriangle.polytope =
      {p : Fin 2 → ℤ | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 3} := by
  ext p
  rw [mem_latticePoints, mem_exampleTriangle_polytope]
  simp only [intCastVec_apply, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h2⟩,
    fun ⟨h0, h1, h2⟩ ↦ ⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h2⟩⟩

private theorem exampleTriangle_latticeCount : latticeCount exampleTriangle.polytope = 10 := by
  let S : Finset (Fin 2 → ℤ) :=
    (Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (0 : ℤ) 3).filter fun p ↦ p 0 + p 1 ≤ 3
  have hEq : latticePoints exampleTriangle.polytope = (S : Set (Fin 2 → ℤ)) := by
    ext p
    rw [exampleTriangle_latticePoints, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
      Fintype.mem_piFinset]
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨fun j ↦ ?_, h2⟩
      fin_cases j
      · change p 0 ∈ Finset.Icc 0 3
        rw [Finset.mem_Icc]
        omega
      · change p 1 ∈ Finset.Icc 0 3
        rw [Finset.mem_Icc]
        omega
    · rintro ⟨h, h2⟩
      have h0 := Finset.mem_Icc.mp (h 0)
      have h1 := Finset.mem_Icc.mp (h 1)
      exact ⟨h0.1, h1.1, h2⟩
  rw [latticeCount_eq_card_finset hEq]
  decide

/-- Example 1 witness (`main.tex:334-340`): in `exampleTriangle`, the interior lattice point
`v = (1, 1)` satisfies `C(v) ⊆ P`, whereas the boundary lattice point `u = (0, 0)` satisfies
`C(u) ⊄ P` and has strictly smaller direct-sampling weight `Vol(P ∩ roundingCell u) < Vol(P ∩
roundingCell v)`. -/
theorem direct_sampling_nonuniform_example :
    let v : Fin 2 → ℤ := ![1, 1]
    let u : Fin 2 → ℤ := ![0, 0]
    v ∈ latticePoints exampleTriangle.polytope ∧
    u ∈ latticePoints exampleTriangle.polytope ∧
    unitCube (intCastVec v) ⊆ exampleTriangle.polytope ∧
    ¬(unitCube (intCastVec u) ⊆ exampleTriangle.polytope) ∧
    volume (exampleTriangle.polytope ∩ roundingCell u) <
      volume (exampleTriangle.polytope ∩ roundingCell v) := by
  intro v u
  have hv_mem : v ∈ latticePoints exampleTriangle.polytope := by
    rw [exampleTriangle_latticePoints]
    simp [v]
  have hu_mem : u ∈ latticePoints exampleTriangle.polytope := by
    rw [exampleTriangle_latticePoints]
    simp [u]
  have hv_sub : unitCube (intCastVec v) ⊆ exampleTriangle.polytope := by
    intro y hy
    rw [mem_exampleTriangle_polytope]
    have h0 := (mem_unitCube.mp hy) 0
    have h1 := (mem_unitCube.mp hy) 1
    simp only [intCastVec_apply, v, Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_one] at h0 h1
    exact ⟨by linarith, by linarith, by linarith⟩
  have hu_nsub : ¬(unitCube (intCastVec u) ⊆ exampleTriangle.polytope) := by
    intro hsub
    have hpt : (fun _ : Fin 2 ↦ -(1 / 4 : ℝ)) ∈ unitCube (intCastVec u) := by
      rw [mem_unitCube]
      intro j
      fin_cases j <;> simp [intCastVec_apply, u] <;> norm_num
    have hmem := mem_exampleTriangle_polytope.mp (hsub hpt)
    linarith [hmem.1]
  have hvol_v : volume (exampleTriangle.polytope ∩ roundingCell v) = 1 := by
    rw [Set.inter_eq_right.mpr ((roundingCell_subset_unitCube v).trans hv_sub), volume_roundingCell]
  have hvol_u_le :
      volume (exampleTriangle.polytope ∩ roundingCell u) ≤
        volume (Set.univ.pi fun _ : Fin 2 ↦ Set.Ico (0 : ℝ) (1 / 2)) := by
    refine measure_mono fun y hy ↦ ?_
    rw [Set.mem_univ_pi]
    intro j
    have hyP := mem_exampleTriangle_polytope.mp hy.1
    have hyC := (mem_roundingCell.mp hy.2)
    fin_cases j
    · have hyC0 := hyC 0
      simp only [u, Matrix.cons_val_zero, Int.cast_zero, zero_sub, zero_add] at hyC0
      exact ⟨hyP.1, hyC0.2⟩
    · have hyC1 := hyC 1
      simp only [u, Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_zero, zero_sub,
        zero_add] at hyC1
      exact ⟨hyP.2.1, hyC1.2⟩
  have hvol_box : volume (Set.univ.pi fun _ : Fin 2 ↦ Set.Ico (0 : ℝ) (1 / 2)) < 1 := by
    rw [volume_pi_pi]
    simp only [Real.volume_Ico, sub_zero, Fin.prod_univ_two]
    rw [← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  exact ⟨hv_mem, hu_mem, hv_sub, hu_nsub, (hvol_u_le.trans_lt hvol_box).trans_eq hvol_v.symm⟩

/-- Joint non-vacuity witness for Lemma 1 (`lem:accept`) and Theorem 1 (`lem:uniform`) on a
non-degenerate 2D triangle (`|P ∩ ℤ²| = 10`) under a nontrivial affine transformation `T` with
shear and translation (`det T = 6`). -/
theorem triangle_sampling_witness :
    ∃ (S : LinearSystem 3 2) (T : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)),
      Bornology.IsBounded S.polytope ∧
      latticeCount S.polytope = 10 ∧
      LinearMap.det (T.linear : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = 6 ∧
      (uniformMeasure (T '' S.shiftFacets.polytope)).real (acceptanceEvent S.polytope T) =
        (10 : ℝ) / volume.real S.shiftFacets.polytope ∧
      ∀ p ∈ latticePoints S.polytope,
        (ProbabilityTheory.cond (uniformMeasure (T '' S.shiftFacets.polytope))
          (acceptanceEvent S.polytope T)).real (pickEvent T p) = 1 / 10 := by
  let L : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x ↦ ![2 * x 0 + x 1, 3 * x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp <;> ring
      invFun := fun y ↦ ![(y 0 - y 1 / 3) / 2, y 1 / 3]
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun y ↦ by ext i; fin_cases i <;> simp <;> ring }
  let T : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ) :=
    L.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ ![1, -2])
  have hdet : LinearMap.det (T.linear : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = 6 := by
    have hL : (T.linear : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = (L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) := by
      refine LinearMap.ext fun x ↦ ?_
      have h : T (x + 0) = T.linear x + T 0 := T.toAffineMap.map_vadd 0 x
      have hT : ∀ y, T y = L y + ![1, -2] := fun y ↦ by
        simp [T, vadd_eq_add]
      rw [add_zero, hT, hT, map_zero, zero_add] at h
      exact add_right_cancel h.symm
    rw [hL, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)), Matrix.det_fin_two]
    simp [L]
    norm_num
  have hne : (latticePoints exampleTriangle.polytope).Nonempty := by
    refine ⟨![0, 0], ?_⟩
    rw [exampleTriangle_latticePoints]
    simp
  refine ⟨exampleTriangle, T, exampleTriangle_bounded, exampleTriangle_latticeCount, hdet, ?_, ?_⟩
  · rw [acceptance_prob_real_eq exampleTriangle exampleTriangle_bounded T,
      exampleTriangle_latticeCount]
    norm_num
  · intro p hp
    rw [pick_prob_cond_accepted_real_eq exampleTriangle exampleTriangle_bounded hne T hp,
      exampleTriangle_latticeCount]
    norm_num

end Papers.arxiv_2312_08776

end
