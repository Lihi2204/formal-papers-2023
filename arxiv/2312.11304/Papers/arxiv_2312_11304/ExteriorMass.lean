module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryohei Chihara, "Proximal algorithm and
   calibrated cycles", arXiv:2312.11304, https://arxiv.org/abs/2312.11304v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.MassNorm
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Exterior Algebra Norms, Convex Hull of the Oriented Grassmannian, and Decomposable Sums

This module formalizes Section 2.1 of Ryohei Chihara, *Proximal algorithm and calibrated cycles*
(`arXiv:2312.11304v1`) under standard Lean axioms on canonical exterior-power and alternating-form
carriers `⋀[ℝ]^k V` and `V [⋀^Fin k]→L[ℝ] ℝ` over a finite-dimensional real inner product space `V`,
establishing decomposability and oriented Grassmannian characterizations, convex-hull and infimum
representations of the mass norm, optimal decomposable sums, dual inner-product attainment of the
comass norm, Cauchy–Schwarz sum expansions, sharp norm comparisons with simplicity equivalences,
and four-dimensional decomposable and non-decomposable witnesses.

## Main declarations
All declarations reside in `namespace Papers.arxiv_2312_11304`:
* `isSimple_iff_exists_ιMulti_of_pos`, `mem_orientedGrassmannian_iff_exists_ιMulti_and_norm_eq_one`,
  `alternatingFormEquiv_norms`, `unitMassBall_eq_convexHull_orientedGrassmannian`,
  `massNorm_eq_sInf_pos_inv_smul_mem_convexHull`, `sum_norm_mem_convexHull_scalings_of_isSimple`.
* `exists_isSimple_sum_and_massNorm_eq`, `massNorm_le_sum_norm_of_eq_sum_isSimple`, `lemma_mass`,
  `comassNorm_eq_sSup_inner_unitMassBall`, `exists_mem_orientedGrassmannian_inner_eq_comassNorm`,
  `norm_sum_sq_eq_sum_norm_sq_add_offDiag_inner`, `norm_sq_le_sum_norm_sq_of_eq_sum`.
* `comassNorm_le_norm_and_norm_le_massNorm`, `isSimple_iff_norm_eq_massNorm_and_comassNorm_eq_norm`,
  `proposition_exterior_norms`, `proposition_alternatingForm_norms`,
  `decomposable_twoVector_four_norms_and_attainment`,
  `nonDecomposable_twoVector_four_optimal_sum_and_strict_norms`,
  `nonDecomposable_twoForm_four_strict_norms`.

## Source correspondence
Corresponds to `main.tex` (`arXiv:2312.11304v1`, Section 2.1,
`main.tex:58–89`):
* `main.tex:59–64`: `isSimple_iff_exists_ιMulti_of_pos`,
  `mem_orientedGrassmannian_iff_exists_ιMulti_and_norm_eq_one`, `alternatingFormEquiv_norms`,
  `unitMassBall_eq_convexHull_orientedGrassmannian`.
* `main.tex:66–72`: `massNorm_eq_sInf_pos_inv_smul_mem_convexHull`,
  `sum_norm_mem_convexHull_scalings_of_isSimple`, `exists_isSimple_sum_and_massNorm_eq`,
  `massNorm_le_sum_norm_of_eq_sum_isSimple`, `lemma_mass`.
* `main.tex:74, 77–89` (and `main.tex:60, 149–157`): `comassNorm_eq_sSup_inner_unitMassBall`,
  `exists_mem_orientedGrassmannian_inner_eq_comassNorm`,
  `norm_sum_sq_eq_sum_norm_sq_add_offDiag_inner`, `norm_sq_le_sum_norm_sq_of_eq_sum`,
  `comassNorm_le_norm_and_norm_le_massNorm`, `isSimple_iff_norm_eq_massNorm_and_comassNorm_eq_norm`,
  `proposition_exterior_norms`, `proposition_alternatingForm_norms`.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2312_11304

open Module
open scoped InnerProductSpace Pointwise Topology

section DecomposableLinear
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}

/-- In positive degree `0 < k`, `v : ⋀[ℝ]^k V` is decomposable (`exteriorPower.IsSimple`) if and
only if `v = exteriorPower.ιMulti ℝ k x` for some `x : Fin k → V`. -/
theorem isSimple_iff_exists_ιMulti_of_pos (hk : 0 < k) (v : ⋀[ℝ]^k V) :
    exteriorPower.IsSimple v ↔ ∃ x : Fin k → V, v = exteriorPower.ιMulti ℝ k x := by
  rw [exteriorPower.isSimple_iff_mem_range_ιMulti hk, Set.mem_range]
  exact exists_congr fun _ ↦ eq_comm

end DecomposableLinear

section ExteriorAlgebraNorms
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ}

/-- In positive degree `0 < k`, `v ∈ exteriorPower.orientedGrassmannian V k` if and only if `v` is
a pure wedge product `exteriorPower.ιMulti ℝ k x` of unit Euclidean norm. -/
theorem mem_orientedGrassmannian_iff_exists_ιMulti_and_norm_eq_one (hk : 0 < k) (v : ⋀[ℝ]^k V) :
    v ∈ exteriorPower.orientedGrassmannian V k ↔
      (∃ x : Fin k → V, v = exteriorPower.ιMulti ℝ k x) ∧ ‖v‖ = 1 := by
  rw [exteriorPower.mem_orientedGrassmannian_iff, isSimple_iff_exists_ιMulti_of_pos hk]

/-- Under `TauCeti.alternatingFormEquiv V k`, the operator, Euclidean, and mass norms of the
associated alternating $k$-form coincide with the comass, Euclidean, and mass norms of `v`. -/
theorem alternatingFormEquiv_norms (v : ⋀[ℝ]^k V) :
    ‖TauCeti.alternatingFormEquiv V k v‖ = exteriorPower.comassNorm v ∧
      (TauCeti.alternatingFormEquiv V k v).euclidNorm = ‖v‖ ∧
      (TauCeti.alternatingFormEquiv V k v).massNorm = exteriorPower.massNorm v :=
  ⟨(exteriorPower.comassNorm_def v).symm,
    ContinuousAlternatingMap.euclidNorm_alternatingFormEquiv v,
    ContinuousAlternatingMap.massNorm_alternatingFormEquiv v⟩

/-- For `k ≤ Module.finrank ℝ V`, the closed unit mass ball in `⋀[ℝ]^k V` coincides with the convex
hull of the oriented Grassmannian `exteriorPower.orientedGrassmannian V k`. -/
theorem unitMassBall_eq_convexHull_orientedGrassmannian (hk : k ≤ Module.finrank ℝ V) :
    {v : ⋀[ℝ]^k V | exteriorPower.massNorm v ≤ 1} =
      convexHull ℝ (exteriorPower.orientedGrassmannian V k) :=
  (exteriorPower.convexHull_orientedGrassmannian_eq_massBall hk).symm

/-- For `k ≤ Module.finrank ℝ V` and `v ≠ 0`, `exteriorPower.massNorm v` equals the infimum of all
positive scalars `c > 0` with `c⁻¹ • v ∈ convexHull ℝ (exteriorPower.orientedGrassmannian V k)`. -/
theorem massNorm_eq_sInf_pos_inv_smul_mem_convexHull (hk : k ≤ Module.finrank ℝ V)
    {v : ⋀[ℝ]^k V} (hv : v ≠ 0) :
    exteriorPower.massNorm v =
      sInf {c : ℝ | 0 < c ∧ c⁻¹ • v ∈ convexHull ℝ (exteriorPower.orientedGrassmannian V k)} :=
  exteriorPower.massNorm_eq_sInf_inv_smul_convexHull hk hv

/-- If a nonzero $k$-vector `v` is written as a sum `v = ∑ i, c i` of decomposable $k$-vectors,
then `0 < ∑ i, ‖c i‖` and `(∑ i, ‖c i‖)⁻¹ • v` belongs to
`convexHull ℝ (exteriorPower.orientedGrassmannian V k)`. -/
theorem sum_norm_mem_convexHull_scalings_of_isSimple {m : ℕ} {c : Fin m → ⋀[ℝ]^k V}
    (hc : ∀ i, exteriorPower.IsSimple (c i)) {v : ⋀[ℝ]^k V} (hv : v ≠ 0) (hsum : v = ∑ i, c i) :
    0 < ∑ i, ‖c i‖ ∧
      (∑ i, ‖c i‖)⁻¹ • v ∈ convexHull ℝ (exteriorPower.orientedGrassmannian V k) := by
  classical
  let S : ℝ := ∑ i, ‖c i‖
  have hS_pos : 0 < S := (norm_pos_iff.mpr hv).trans_le (hsum ▸ norm_sum_le Finset.univ c)
  refine ⟨hS_pos, ?_⟩
  let t : Finset (Fin m) := Finset.univ.filter fun i ↦ c i ≠ 0
  let w : Fin m → ℝ := fun i ↦ S⁻¹ * ‖c i‖
  let z : Fin m → ⋀[ℝ]^k V := fun i ↦ ‖c i‖⁻¹ • c i
  have hw_nonneg : ∀ i ∈ t, 0 ≤ w i := fun i _ ↦
    mul_nonneg (inv_nonneg.mpr hS_pos.le) (norm_nonneg (c i))
  have hw_sum : ∑ i ∈ t, w i = 1 := by
    have hsub : ∑ i ∈ t, w i = ∑ i : Fin m, w i :=
      Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by
        simp [w, show c i = 0 by simpa [t] using hi]
    rw [hsub, ← Finset.mul_sum, inv_mul_cancel₀ hS_pos.ne']
  have hz_mem : ∀ i ∈ t, z i ∈ convexHull ℝ (exteriorPower.orientedGrassmannian V k) := by
    intro i hi
    have hnorm_ne : ‖c i‖ ≠ 0 := norm_ne_zero_iff.mpr (Finset.mem_filter.mp hi).2
    refine subset_convexHull ℝ _ ((exteriorPower.mem_orientedGrassmannian_iff (z i)).mpr
      ⟨(hc i).smul _, ?_⟩)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg (c i))),
      inv_mul_cancel₀ hnorm_ne]
  have hcomb : ∑ i ∈ t, w i • z i = S⁻¹ • v := by
    have hterm : ∑ i ∈ t, w i • z i = ∑ i ∈ t, S⁻¹ • c i := Finset.sum_congr rfl fun i hi ↦ by
      have hnorm_ne : ‖c i‖ ≠ 0 := norm_ne_zero_iff.mpr (Finset.mem_filter.mp hi).2
      dsimp only [w, z]; rw [smul_smul, mul_assoc, mul_inv_cancel₀ hnorm_ne, mul_one]
    have hall : ∑ i ∈ t, S⁻¹ • c i = ∑ i : Fin m, S⁻¹ • c i :=
      Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by
        simp [show c i = 0 by simpa [t] using hi]
    rw [hterm, hall, ← Finset.smul_sum, ← hsum]
  exact hcomb ▸ (convex_convexHull ℝ _).sum_mem hw_nonneg hw_sum hz_mem

private lemma inv_massNorm_smul_mem_convexHull_via_decreasing_seq {v : ⋀[ℝ]^k V} (hv : v ≠ 0) :
    ∃ c : ℕ → ℝ, StrictAnti c ∧
      (∀ n, 0 < c n ∧ (c n)⁻¹ • v ∈ convexHull ℝ (exteriorPower.orientedGrassmannian V k)) ∧
      Filter.Tendsto c Filter.atTop (𝓝 (exteriorPower.massNorm v)) ∧
      (exteriorPower.massNorm v)⁻¹ • v ∈ convexHull ℝ (exteriorPower.orientedGrassmannian V k) := by
  have hk : k ≤ Module.finrank ℝ V :=
    le_of_not_gt fun hlt ↦ hv (exteriorPower.eq_zero_of_finrank_lt k hlt v)
  have hm_pos : 0 < exteriorPower.massNorm v := lt_of_le_of_ne (exteriorPower.massNorm_nonneg v)
    fun h ↦ hv (exteriorPower.massNorm_eq_zero_iff.mp h.symm)
  let c : ℕ → ℝ := fun n ↦ exteriorPower.massNorm v + ((n : ℝ) + 1)⁻¹
  have hanti : StrictAnti c := fun m n hmn ↦ by
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hlt : (m : ℝ) + 1 < (n : ℝ) + 1 := by exact_mod_cast Nat.add_lt_add_right hmn 1
    exact add_lt_add_right (inv_strictAnti₀ hm1 hlt) _
  have hmem : ∀ n,
      0 < c n ∧ (c n)⁻¹ • v ∈ convexHull ℝ (exteriorPower.orientedGrassmannian V k) := fun n ↦ by
    have hcn_pos : 0 < c n := add_pos hm_pos (by positivity)
    refine ⟨hcn_pos, ?_⟩
    rw [← unitMassBall_eq_convexHull_orientedGrassmannian hk, Set.mem_ofPred_eq,
      exteriorPower.massNorm_smul, abs_of_pos (inv_pos.mpr hcn_pos), inv_mul_le_one₀ hcn_pos]
    exact le_add_of_nonneg_right (by positivity)
  have htend0 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  have htend : Filter.Tendsto c Filter.atTop (𝓝 (exteriorPower.massNorm v)) := by
    simpa [c] using (tendsto_const_nhds (x := exteriorPower.massNorm v)).add htend0
  have htend_smul : Filter.Tendsto (fun n ↦ (c n)⁻¹ • v) Filter.atTop
      (𝓝 ((exteriorPower.massNorm v)⁻¹ • v)) := (htend.inv₀ hm_pos.ne').smul tendsto_const_nhds
  exact ⟨c, hanti, hmem, htend,
    exteriorPower.isCompact_orientedGrassmannian.convexHull.isClosed.mem_of_tendsto htend_smul
      (Filter.Eventually.of_forall fun n ↦ (hmem n).2)⟩

/-- Every $k$-vector `v : ⋀[ℝ]^k V` decomposes as a finite sum `v = ∑ i, b i` of decomposable
$k$-vectors whose Euclidean norms sum to `exteriorPower.massNorm v`. -/
theorem exists_isSimple_sum_and_massNorm_eq (v : ⋀[ℝ]^k V) :
    ∃ (l : ℕ) (b : Fin l → ⋀[ℝ]^k V),
      (∀ i, exteriorPower.IsSimple (b i)) ∧ v = ∑ i, b i ∧
        exteriorPower.massNorm v = ∑ i, ‖b i‖ := by
  by_cases hv : v = 0
  · subst hv; exact ⟨0, Fin.elim0, fun i ↦ i.elim0, by simp, by simp⟩
  · have hm_pos : 0 < exteriorPower.massNorm v := lt_of_le_of_ne (exteriorPower.massNorm_nonneg v)
      fun h ↦ hv (exteriorPower.massNorm_eq_zero_iff.mp h.symm)
    obtain ⟨_, _, _, _, hlim_mem⟩ := inv_massNorm_smul_mem_convexHull_via_decreasing_seq hv
    obtain ⟨ι, _, u, a, hu, -, ha_pos, ha_sum, hcomb⟩ :=
      eq_pos_convex_span_of_mem_convexHull hlim_mem
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    let b : Fin (Fintype.card ι) → ⋀[ℝ]^k V :=
      fun i ↦ (exteriorPower.massNorm v * a (e i)) • u (e i)
    refine ⟨Fintype.card ι, b, fun i ↦ ((exteriorPower.mem_orientedGrassmannian_iff _).mp
      (hu (Set.mem_range_self (e i)))).1.smul _, ?_, ?_⟩
    · have hsum_u : ∑ i, a (e i) • u (e i) = (exteriorPower.massNorm v)⁻¹ • v :=
        (Fintype.sum_equiv e _ (fun j ↦ a j • u j) fun _ ↦ rfl).trans hcomb
      rw [← smul_inv_smul₀ hm_pos.ne' v, ← hsum_u, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ smul_smul _ _ _
    · have hsum_a : ∑ i, a (e i) = 1 := (Fintype.sum_equiv e _ a fun _ ↦ rfl).trans ha_sum
      calc exteriorPower.massNorm v
          = ∑ i, exteriorPower.massNorm v * a (e i) := by rw [← Finset.mul_sum, hsum_a, mul_one]
        _ = ∑ i, ‖b i‖ := Finset.sum_congr rfl fun i _ ↦ by
              have hue := (exteriorPower.mem_orientedGrassmannian_iff _).mp
                (hu (Set.mem_range_self (e i)))
              rw [norm_smul, Real.norm_of_nonneg (mul_pos hm_pos (ha_pos (e i))).le, hue.2, mul_one]

/-- For any finite family `c : Fin m → ⋀[ℝ]^k V` of decomposable $k$-vectors summing to `v`,
`exteriorPower.massNorm v` is bounded above by `∑ i, ‖c i‖`. -/
theorem massNorm_le_sum_norm_of_eq_sum_isSimple {m : ℕ} {c : Fin m → ⋀[ℝ]^k V}
    (hc : ∀ i, exteriorPower.IsSimple (c i)) {v : ⋀[ℝ]^k V} (hv : v = ∑ i, c i) :
    exteriorPower.massNorm v ≤ ∑ i, ‖c i‖ := by
  by_cases hv0 : v = 0
  · subst hv0; rw [exteriorPower.massNorm_zero]; exact Finset.sum_nonneg fun i _ ↦ norm_nonneg (c i)
  · have hk : k ≤ Module.finrank ℝ V :=
      le_of_not_gt fun hlt ↦ hv0 (exteriorPower.eq_zero_of_finrank_lt k hlt v)
    rw [massNorm_eq_sInf_pos_inv_smul_mem_convexHull hk hv0]
    exact csInf_le ⟨0, fun _ hr ↦ hr.1.le⟩
      (sum_norm_mem_convexHull_scalings_of_isSimple hc hv0 hv)

/-- Combined optimal-decomposition characterization of the mass norm on `⋀[ℝ]^k V`: every
$k$-vector admits a decomposable sum attaining `exteriorPower.massNorm v`, and every decomposable
sum upper-bounds `exteriorPower.massNorm v`. -/
theorem lemma_mass (v : ⋀[ℝ]^k V) :
    (∃ (l : ℕ) (b : Fin l → ⋀[ℝ]^k V),
      (∀ i, exteriorPower.IsSimple (b i)) ∧ v = ∑ i, b i ∧ exteriorPower.massNorm v = ∑ i, ‖b i‖) ∧
      ∀ (m : ℕ) (c : Fin m → ⋀[ℝ]^k V),
        (∀ i, exteriorPower.IsSimple (c i)) → v = ∑ i, c i →
          exteriorPower.massNorm v ≤ ∑ i, ‖c i‖ :=
  ⟨exists_isSimple_sum_and_massNorm_eq v,
    fun _ _ hc hv ↦ massNorm_le_sum_norm_of_eq_sum_isSimple hc hv⟩

/-- The comass norm of `v : ⋀[ℝ]^k V` equals the supremum of `⟪v, w⟫_ℝ` as `w` ranges over the
closed unit mass ball `{w : ⋀[ℝ]^k V | exteriorPower.massNorm w ≤ 1}`. -/
theorem comassNorm_eq_sSup_inner_unitMassBall (v : ⋀[ℝ]^k V) :
    exteriorPower.comassNorm v =
      sSup ((fun w : ⋀[ℝ]^k V ↦ ⟪v, w⟫_ℝ) '' {w : ⋀[ℝ]^k V | exteriorPower.massNorm w ≤ 1}) :=
  exteriorPower.comassNorm_eq_sSup_inner_massBall v

/-- For `k ≤ Module.finrank ℝ V` and any `v : ⋀[ℝ]^k V`, compactness of the oriented Grassmannian
yields `w ∈ exteriorPower.orientedGrassmannian V k` with `exteriorPower.comassNorm v = ⟪v, w⟫_ℝ`. -/
theorem exists_mem_orientedGrassmannian_inner_eq_comassNorm (hk : k ≤ Module.finrank ℝ V)
    (v : ⋀[ℝ]^k V) :
    ∃ w ∈ exteriorPower.orientedGrassmannian V k, exteriorPower.comassNorm v = ⟪v, w⟫_ℝ := by
  have hne : (exteriorPower.orientedGrassmannian V k).Nonempty :=
    exteriorPower.nonempty_orientedGrassmannian_iff.mpr hk
  have hcont : ContinuousOn (fun u : ⋀[ℝ]^k V ↦ ⟪v, u⟫_ℝ)
      (exteriorPower.orientedGrassmannian V k) := (innerSL ℝ v).continuous.continuousOn
  obtain ⟨w, hw, hw_max⟩ := exteriorPower.isCompact_orientedGrassmannian.exists_isMaxOn hne hcont
  refine ⟨w, hw, ?_⟩
  have hconv_le : ∀ u ∈ convexHull ℝ (exteriorPower.orientedGrassmannian V k),
      ⟪v, u⟫_ℝ ≤ ⟪v, w⟫_ℝ := by
    refine convexHull_min (fun u hu ↦ hw_max hu) fun x hx y hy a b ha hb hab ↦ ?_
    rw [Set.mem_ofPred_eq] at hx hy ⊢; dsimp only at hx hy ⊢
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc a * ⟪v, x⟫_ℝ + b * ⟪v, y⟫_ℝ ≤ a * ⟪v, w⟫_ℝ + b * ⟪v, w⟫_ℝ := by gcongr
      _ = ⟪v, w⟫_ℝ := by rw [← add_mul, hab, one_mul]
  have hw_ball : w ∈ {u : ⋀[ℝ]^k V | exteriorPower.massNorm u ≤ 1} := by
    rw [unitMassBall_eq_convexHull_orientedGrassmannian hk]; exact subset_convexHull ℝ _ hw
  have hub : ∀ r ∈ (fun u : ⋀[ℝ]^k V ↦ ⟪v, u⟫_ℝ) ''
      {u : ⋀[ℝ]^k V | exteriorPower.massNorm u ≤ 1}, r ≤ ⟪v, w⟫_ℝ := by
    rintro _ ⟨u, hu, rfl⟩
    rw [unitMassBall_eq_convexHull_orientedGrassmannian hk] at hu; exact hconv_le u hu
  rw [comassNorm_eq_sSup_inner_unitMassBall v]
  exact le_antisymm (csSup_le ⟨⟪v, w⟫_ℝ, w, hw_ball, rfl⟩ hub)
    (le_csSup ⟨⟪v, w⟫_ℝ, hub⟩ ⟨w, hw_ball, rfl⟩)

/-- Expanding `‖∑ i, b i‖ ^ 2` via the inner product on `⋀[ℝ]^k V` separates the diagonal squared
norms `∑ i, ‖b i‖ ^ 2` from the off-diagonal inner products `∑ i, ∑ j with j ≠ i, ⟪b i, b j⟫_ℝ`. -/
theorem norm_sum_sq_eq_sum_norm_sq_add_offDiag_inner {l : ℕ} (b : Fin l → ⋀[ℝ]^k V) :
    ‖∑ i, b i‖ ^ 2 = (∑ i, ‖b i‖ ^ 2) + ∑ i, ∑ j with j ≠ i, ⟪b i, b j⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  have hrow (i : Fin l) : ⟪b i, ∑ j, b j⟫_ℝ = ‖b i‖ ^ 2 + ∑ j with j ≠ i, ⟪b i, b j⟫_ℝ := by
    rw [inner_sum, ← Finset.add_sum_erase Finset.univ (fun j ↦ ⟪b i, b j⟫_ℝ) (Finset.mem_univ i),
      real_inner_self_eq_norm_sq]
    congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext j; simp
  simp_rw [hrow, Finset.sum_add_distrib]

/-- If `v = ∑ i, b i` in `⋀[ℝ]^k V`, expanding `‖v‖ ^ 2` and applying Cauchy–Schwarz to every
off-diagonal inner product `⟪b i, b j⟫_ℝ` yields `‖v‖ ^ 2 ≤ (∑ i, ‖b i‖) ^ 2`. -/
theorem norm_sq_le_sum_norm_sq_of_eq_sum {l : ℕ} {b : Fin l → ⋀[ℝ]^k V} {v : ⋀[ℝ]^k V}
    (hv : v = ∑ i, b i) : ‖v‖ ^ 2 ≤ (∑ i, ‖b i‖) ^ 2 := by
  have hrecomb :
      (∑ i, ‖b i‖ ^ 2) + (∑ i, ∑ j with j ≠ i, ‖b i‖ * ‖b j‖) = (∑ i, ‖b i‖) ^ 2 := by
    rw [← Finset.sum_add_distrib, sq, Fintype.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ ‖b i‖ * ‖b j‖) (Finset.mem_univ i), sq]
    congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext j; simp
  calc ‖v‖ ^ 2 = ‖∑ i, b i‖ ^ 2 := by rw [hv]
    _ = (∑ i, ‖b i‖ ^ 2) + ∑ i, ∑ j with j ≠ i, ⟪b i, b j⟫_ℝ :=
        norm_sum_sq_eq_sum_norm_sq_add_offDiag_inner b
    _ ≤ (∑ i, ‖b i‖ ^ 2) + ∑ i, ∑ j with j ≠ i, ‖b i‖ * ‖b j‖ := by
        gcongr with i _ j _; exact real_inner_le_norm (b i) (b j)
    _ = (∑ i, ‖b i‖) ^ 2 := hrecomb

/-- Every $k$-vector `v : ⋀[ℝ]^k V` satisfies `comassNorm v ≤ ‖v‖ ≤ massNorm v`. -/
theorem comassNorm_le_norm_and_norm_le_massNorm (v : ⋀[ℝ]^k V) :
    exteriorPower.comassNorm v ≤ ‖v‖ ∧ ‖v‖ ≤ exteriorPower.massNorm v := by
  refine ⟨?_, ?_⟩
  · by_cases hk : k ≤ Module.finrank ℝ V
    · obtain ⟨w, hw, hw_eq⟩ := exists_mem_orientedGrassmannian_inner_eq_comassNorm hk v
      have hw_norm : ‖w‖ = 1 := ((exteriorPower.mem_orientedGrassmannian_iff w).mp hw).2
      calc exteriorPower.comassNorm v = ⟪v, w⟫_ℝ := hw_eq
        _ ≤ ‖v‖ * ‖w‖ := real_inner_le_norm v w
        _ = ‖v‖ := by rw [hw_norm, mul_one]
    · rw [exteriorPower.eq_zero_of_finrank_lt k (not_le.mp hk) v, exteriorPower.comassNorm_zero,
        norm_zero]
  · obtain ⟨l, b, -, hv_sum, hmass_sum⟩ := exists_isSimple_sum_and_massNorm_eq v
    exact (sq_le_sq₀ (norm_nonneg v) (exteriorPower.massNorm_nonneg v)).mp
      (hmass_sum ▸ norm_sq_le_sum_norm_sq_of_eq_sum hv_sum)

/-- For any `v : ⋀[ℝ]^k V`, the following are equivalent: (1) `v` is decomposable,
(2) `‖v‖ = exteriorPower.massNorm v`, and (3) `exteriorPower.comassNorm v = ‖v‖`. -/
theorem isSimple_iff_norm_eq_massNorm_and_comassNorm_eq_norm (v : ⋀[ℝ]^k V) :
    List.TFAE [exteriorPower.IsSimple v, ‖v‖ = exteriorPower.massNorm v,
      exteriorPower.comassNorm v = ‖v‖] := by
  tfae_have 1 → 2 := fun h ↦ (exteriorPower.massNorm_of_isSimple h).symm
  tfae_have 2 → 1 := fun hnorm ↦ by
    by_cases hv : v = 0
    · subst hv; exact exteriorPower.isSimple_zero
    · obtain ⟨l, b, hb_simp, hv_sum, hmass_sum⟩ := exists_isSimple_sum_and_massNorm_eq v
      obtain ⟨j, hj⟩ : ∃ j : Fin l, b j ≠ 0 := by
        by_contra! hall; exact hv (hv_sum.trans (Finset.sum_eq_zero fun i _ ↦ hall i))
      have hdiff_sum : ∑ i : Fin l, (‖v‖ * ‖b i‖ - ⟪v, b i⟫_ℝ) = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← inner_sum, ← hv_sum, ← hmass_sum,
          ← hnorm, real_inner_self_eq_norm_sq, sq, sub_self]
      have hj_eq : ⟪v, b j⟫_ℝ = ‖v‖ * ‖b j‖ := by
        linarith [(Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
          sub_nonneg.mpr (real_inner_le_norm v (b i))).mp hdiff_sum j (Finset.mem_univ j)]
      have hbj_pos : 0 < ‖b j‖ := norm_pos_iff.mpr hj
      have hsq0 : ‖v - (‖v‖ / ‖b j‖) • b j‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
          Real.norm_of_nonneg (by positivity), hj_eq]
        field_simp [hbj_pos.ne']; ring
      rw [sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))]; exact (hb_simp j).smul _
  tfae_have 1 → 3 := fun h ↦ by
    by_cases hv : v = 0
    · subst hv; simp
    · have hk : k ≤ Module.finrank ℝ V :=
        le_of_not_gt fun hlt ↦ hv (exteriorPower.eq_zero_of_finrank_lt k hlt v)
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let w : ⋀[ℝ]^k V := ‖v‖⁻¹ • v
      have hw_mem : w ∈ exteriorPower.orientedGrassmannian V k :=
        (exteriorPower.mem_orientedGrassmannian_iff w).mpr ⟨h.smul _, by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
            inv_mul_cancel₀ hv_pos.ne']⟩
      have hw_ball : w ∈ {u : ⋀[ℝ]^k V | exteriorPower.massNorm u ≤ 1} := by
        rw [unitMassBall_eq_convexHull_orientedGrassmannian hk]; exact subset_convexHull ℝ _ hw_mem
      have hub : BddAbove ((fun u : ⋀[ℝ]^k V ↦ ⟪v, u⟫_ℝ) ''
          {u : ⋀[ℝ]^k V | exteriorPower.massNorm u ≤ 1}) := ⟨‖v‖, by
        rintro _ ⟨u, hu, rfl⟩; rw [Set.mem_ofPred_eq] at hu
        exact (real_inner_le_norm v u).trans
          ((mul_le_mul_of_nonneg_left (comassNorm_le_norm_and_norm_le_massNorm u).2
            (norm_nonneg v)).trans (mul_le_of_le_one_right (norm_nonneg v) hu))⟩
      refine le_antisymm (comassNorm_le_norm_and_norm_le_massNorm v).1 ?_
      rw [comassNorm_eq_sSup_inner_unitMassBall v]
      have hvw : ⟪v, w⟫_ℝ = ‖v‖ := by
        dsimp only [w]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hv_pos.ne', one_mul]
      exact hvw ▸ le_csSup hub ⟨w, hw_ball, rfl⟩
  tfae_have 3 → 1 := fun hcomass ↦ by
    by_cases hv : v = 0
    · subst hv; exact exteriorPower.isSimple_zero
    · have hk : k ≤ Module.finrank ℝ V :=
        le_of_not_gt fun hlt ↦ hv (exteriorPower.eq_zero_of_finrank_lt k hlt v)
      obtain ⟨w, hw, hw_eq⟩ := exists_mem_orientedGrassmannian_inner_eq_comassNorm hk v
      have hw_mem := (exteriorPower.mem_orientedGrassmannian_iff w).mp hw
      have hsq0 : ‖v - ‖v‖ • w‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
          Real.norm_of_nonneg (norm_nonneg v), hw_mem.2, mul_one, hw_eq.symm.trans hcomass]; ring
      rw [sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))]; exact hw_mem.1.smul _
  tfae_finish

/-- Combined comparison and simplicity characterization for the comass, Euclidean, and mass norms
on `⋀[ℝ]^k V`. -/
theorem proposition_exterior_norms (v : ⋀[ℝ]^k V) :
    (exteriorPower.comassNorm v ≤ ‖v‖ ∧ ‖v‖ ≤ exteriorPower.massNorm v) ∧
      List.TFAE [exteriorPower.IsSimple v, ‖v‖ = exteriorPower.massNorm v,
        exteriorPower.comassNorm v = ‖v‖] :=
  ⟨comassNorm_le_norm_and_norm_le_massNorm v,
    isSimple_iff_norm_eq_massNorm_and_comassNorm_eq_norm v⟩

/-- Alternating-form companion on `V [⋀^Fin k]→L[ℝ] ℝ`: `‖α‖ ≤ α.euclidNorm ≤ α.massNorm`, and
decomposability of `(TauCeti.alternatingFormEquiv V k).symm α` is equivalent to
`α.euclidNorm = α.massNorm` and to `‖α‖ = α.euclidNorm`. -/
theorem proposition_alternatingForm_norms (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    (‖α‖ ≤ α.euclidNorm ∧ α.euclidNorm ≤ α.massNorm) ∧
      List.TFAE [exteriorPower.IsSimple ((TauCeti.alternatingFormEquiv V k).symm α),
        α.euclidNorm = α.massNorm, ‖α‖ = α.euclidNorm] := by
  let v : ⋀[ℝ]^k V := (TauCeti.alternatingFormEquiv V k).symm α
  have hcomass : exteriorPower.comassNorm v = ‖α‖ := by
    rw [exteriorPower.comassNorm_def, (TauCeti.alternatingFormEquiv V k).apply_symm_apply]
  have heuclid : α.euclidNorm = ‖v‖ := ContinuousAlternatingMap.euclidNorm_def α
  have hmass : α.massNorm = exteriorPower.massNorm v := ContinuousAlternatingMap.massNorm_def α
  obtain ⟨⟨hle1, hle2⟩, htfae⟩ := proposition_exterior_norms v
  rw [hcomass, ← heuclid] at hle1; rw [← heuclid, ← hmass] at hle2
  rw [← heuclid, ← hmass, hcomass] at htfae; exact ⟨⟨hle1, hle2⟩, htfae⟩

end ExteriorAlgebraNorms

section FourDimensionalWitnesses

/-- On `v = e₀ ∧ e₁` in `⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))`, `v` belongs to `G(2, 4)`, achieves
`comassNorm v = ⟪v, v⟫_ℝ`, and satisfies `comassNorm v = ‖v‖ = massNorm v = 1`. -/
theorem decomposable_twoVector_four_norms_and_attainment :
    let e : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
    let v : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)) := exteriorPower.ιMulti ℝ 2 ![e 0, e 1]
    exteriorPower.IsSimple v ∧
      v ∈ exteriorPower.orientedGrassmannian (EuclideanSpace ℝ (Fin 4)) 2 ∧
      v ∈ convexHull ℝ (exteriorPower.orientedGrassmannian (EuclideanSpace ℝ (Fin 4)) 2) ∧
      exteriorPower.comassNorm v = ⟪v, v⟫_ℝ ∧
      exteriorPower.comassNorm v = 1 ∧ ‖v‖ = 1 ∧ exteriorPower.massNorm v = 1 := by
  have hmem := exteriorPower.euclideanSingle_mem_orientedGrassmannian_four
  have hsimp_norm := (exteriorPower.mem_orientedGrassmannian_iff _).mp hmem
  have hnorms := exteriorPower.norms_euclideanSingle_four
  exact ⟨hsimp_norm.1, hmem, subset_convexHull ℝ _ hmem,
    by rw [real_inner_self_eq_norm_sq, hsimp_norm.2, one_pow]; exact hnorms.1,
    hnorms.1, hnorms.2.1, hnorms.2.2⟩

/-- On `v = e₀ ∧ e₁ + e₂ ∧ e₃` in `⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))`, `b = ![e₀ ∧ e₁, e₂ ∧ e₃]`
achieves `massNorm v = ‖b 0‖ + ‖b 1‖ = 2`, `(2 : ℝ)⁻¹ • v` lies in the convex hull of `G(2, 4)`,
`b 0 ∈ G(2, 4)` attains `comassNorm v = ⟪v, b 0⟫_ℝ = 1`, and
`comassNorm v = 1 < ‖v‖ = √2 < massNorm v = 2` with `¬ IsSimple v`. -/
theorem nonDecomposable_twoVector_four_optimal_sum_and_strict_norms :
    let e : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
    let b : Fin 2 → ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)) :=
      ![exteriorPower.ιMulti ℝ 2 ![e 0, e 1], exteriorPower.ιMulti ℝ 2 ![e 2, e 3]]
    let v : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)) := b 0 + b 1
    (∀ i : Fin 2, exteriorPower.IsSimple (b i)) ∧ v = ∑ i : Fin 2, b i ∧
      ‖b 0‖ = 1 ∧ ‖b 1‖ = 1 ∧ exteriorPower.massNorm v = ∑ i : Fin 2, ‖b i‖ ∧
      (2 : ℝ)⁻¹ • v ∈
        convexHull ℝ (exteriorPower.orientedGrassmannian (EuclideanSpace ℝ (Fin 4)) 2) ∧
      b 0 ∈ exteriorPower.orientedGrassmannian (EuclideanSpace ℝ (Fin 4)) 2 ∧
      exteriorPower.comassNorm v = ⟪v, b 0⟫_ℝ ∧ exteriorPower.comassNorm v = 1 ∧
      ‖v‖ = √2 ∧ exteriorPower.massNorm v = 2 ∧ exteriorPower.comassNorm v < ‖v‖ ∧
      ‖v‖ < exteriorPower.massNorm v ∧ ¬ exteriorPower.IsSimple v := by
  let e : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let b : Fin 2 → ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)) :=
    ![exteriorPower.ιMulti ℝ 2 ![e 0, e 1], exteriorPower.ιMulti ℝ 2 ![e 2, e 3]]
  let v : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)) := b 0 + b 1
  have hb0_eq : b 0 = exteriorPower.ιMulti ℝ 2 ![e 0, e 1] := rfl
  have hb1_eq : b 1 = exteriorPower.ιMulti ℝ 2 ![e 2, e 3] := rfl
  have hb_simp : ∀ i : Fin 2, exteriorPower.IsSimple (b i) := fun i ↦ by
    fin_cases i <;> exact exteriorPower.isSimple_ιMulti _
  have hv_sum : v = ∑ i : Fin 2, b i := (Fin.sum_univ_two b).symm
  have hb0_mem := exteriorPower.euclideanSingle_mem_orientedGrassmannian_four
  have hb0_norm : ‖b 0‖ = 1 := ((exteriorPower.mem_orientedGrassmannian_iff _).mp hb0_mem).2
  have hb1_norm : ‖b 1‖ = 1 := by
    have hortho : Orthonormal ℝ ![e 2, e 3] := ⟨fun i ↦ by fin_cases i <;> simp [e],
      fun {i j} hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [e, EuclideanSpace.inner_single_left]⟩
    have hb1_sq : ‖b 1‖ ^ 2 = 1 := by
      rw [hb1_eq, exteriorPower.norm_ιMulti_sq, Matrix.gram_eq_one_iff_orthonormal.mpr hortho,
        Matrix.det_one]
    nlinarith [norm_nonneg (b 1), hb1_sq]
  have hstrict := exteriorPower.strict_norms_sum_euclideanSingle_four
  have hcomass : exteriorPower.comassNorm v = 1 := hstrict.1
  have hnorm : ‖v‖ = √2 := hstrict.2.1
  have hmass : exteriorPower.massNorm v = 2 := hstrict.2.2.1
  have hsum_norm : ∑ i : Fin 2, ‖b i‖ = 2 := by rw [Fin.sum_univ_two, hb0_norm, hb1_norm]; norm_num
  have hv_ne : v ≠ 0 := fun hv0 ↦ by linarith [exteriorPower.massNorm_eq_zero_iff.mpr hv0, hmass]
  have hconv : (2 : ℝ)⁻¹ • v ∈
      convexHull ℝ (exteriorPower.orientedGrassmannian (EuclideanSpace ℝ (Fin 4)) 2) :=
    hsum_norm ▸ (sum_norm_mem_convexHull_scalings_of_isSimple hb_simp hv_ne hv_sum).2
  have hinner_b0 : exteriorPower.comassNorm v = ⟪v, b 0⟫_ℝ := by
    have horth : ⟪b 1, b 0⟫_ℝ = 0 := by
      rw [hb1_eq, hb0_eq, exteriorPower.inner_ιMulti_two]
      simp [e, EuclideanSpace.inner_single_left]
    rw [hcomass]; dsimp only [v]
    rw [inner_add_left, real_inner_self_eq_norm_sq, hb0_norm, one_pow, horth, add_zero]
  exact ⟨hb_simp, hv_sum, hb0_norm, hb1_norm, hmass.trans hsum_norm.symm, hconv, hb0_mem,
    hinner_b0, hcomass, hnorm, hmass, hstrict.2.2.2.1, hstrict.2.2.2.2.1, hstrict.2.2.2.2.2⟩

/-- Alternating-form witness on `ℝ⁴`: the standard symplectic $2$-form
`α = TauCeti.alternatingFormEquiv (EuclideanSpace ℝ (Fin 4)) 2 (e₀ ∧ e₁ + e₂ ∧ e₃)` has unit
comass `‖α‖ = 1` while satisfying `‖α‖ = 1 < α.euclidNorm = √2 < α.massNorm = 2`. -/
theorem nonDecomposable_twoForm_four_strict_norms :
    let e : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
    let v : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)) :=
      exteriorPower.ιMulti ℝ 2 ![e 0, e 1] + exteriorPower.ιMulti ℝ 2 ![e 2, e 3]
    let α : (EuclideanSpace ℝ (Fin 4)) [⋀^Fin 2]→L[ℝ] ℝ :=
      TauCeti.alternatingFormEquiv (EuclideanSpace ℝ (Fin 4)) 2 v
    ‖α‖ = 1 ∧ α.euclidNorm = √2 ∧ α.massNorm = 2 ∧
      ‖α‖ < α.euclidNorm ∧ α.euclidNorm < α.massNorm := by
  let e : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let v : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)) :=
    exteriorPower.ιMulti ℝ 2 ![e 0, e 1] + exteriorPower.ιMulti ℝ 2 ![e 2, e 3]
  have hnorms := alternatingFormEquiv_norms v
  have hstrict := exteriorPower.strict_norms_sum_euclideanSingle_four
  exact ⟨hnorms.1.trans hstrict.1, hnorms.2.1.trans hstrict.2.1, hnorms.2.2.trans hstrict.2.2.1,
    by linarith [hstrict.2.2.2.1], by linarith [hstrict.2.2.2.2.1]⟩

end FourDimensionalWitnesses

end Papers.arxiv_2312_11304
