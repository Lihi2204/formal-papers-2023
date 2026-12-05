module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald M. Davis, "Geodesic complexity of a
   tetrahedron", arXiv:2306.11059, https://arxiv.org/abs/2306.11059. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11059.UpperBoundDefs

import Mathlib.Analysis.InnerProductSpace.Convex
import all Papers.arxiv_2306_11059.ExpandedCutLocus

/-!
# Section 3 Source Discrepancies and $E'_5$ Motion-Planning Rule for `arXiv:2306.11059`

Formalizes the first half of Section 3 (`\label{upsec}`, Theorem `\label{upthm}`) of
`arXiv:2306.11059v1`:
1. Shared gluing and $A_4$-equivariance lemmas for geodesic motion-planning rules,
2. Disproofs of the Section 3 source discrepancies (`naiveE1_not_locallyCompactSpace`,
   `naiveE1_second_char_misses_a_d`, `naiveE3_type2_overlaps_E4`),
3. Continuous geodesic motion-planning rule on `E5'` (`exists_geodesicRule_E5'`).

## Formalization Notes

See `README.md#formalization-notes` for the three Section 3 errata proved in Part 1.
-/

public section

open Filter Function Metric MulAction PaperLib Set Topology
open scoped unitInterval

namespace Papers.arxiv_2306_11059

/-! ### Shared Helpers -/

private theorem vec2_ext {z w : EuclideanSpace ℝ (Fin 2)} (h0 : z 0 = w 0) (h1 : z 1 = w 1) :
    z = w := by ext i; fin_cases i <;> assumption
private theorem sqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
private theorem sqrt3_ne_zero : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'
private theorem sq_sqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private theorem dist_sq_eucl (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

private theorem continuous_lineMapPath :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      lineMapPath p.1 p.2) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  change Continuous (fun p : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) × I ↦
    (⟦AffineMap.lineMap p.1.1 p.1.2 (p.2 : ℝ)⟧ : TetraOrbifold))
  refine continuous_quotient_mk'.comp ?_
  simp only [AffineMap.lineMap_apply_module']
  fun_prop

private theorem exists_geodesicRule_of_finite_closed_cover {ι : Type*} [Finite ι]
    {E : Set (TetraOrbifold × TetraOrbifold)} (C : ι → Set (TetraOrbifold × TetraOrbifold))
    (hC_cov : ⋃ i, C i = E) (hC_disj : Pairwise (Disjoint on C))
    (hC_closed : ∀ i, IsClosed ((Subtype.val : E → TetraOrbifold × TetraOrbifold) ⁻¹' C i))
    (hC_rule : ∀ i, Topology.HasGeodesicMotionPlanningRule (C i)) :
    Topology.HasGeodesicMotionPlanningRule E := by
  classical
  have hmem : ∀ q : E, ∃ i : ι, q.1 ∈ C i := fun q ↦ mem_iUnion.mp (hC_cov.symm ▸ q.2)
  choose idx hidx using hmem
  choose φ_raw hφ_raw using hC_rule
  let φ : E → C(I, TetraOrbifold) := fun q ↦ φ_raw (idx q) ⟨q.1, hidx q⟩
  have hφ_cont : Continuous φ := by
    rw [continuous_iff_continuousAt]; intro q₀
    let i₀ := idx q₀
    let K : ι → Set E := fun i ↦ (Subtype.val : E → TetraOrbifold × TetraOrbifold) ⁻¹' C i
    let U : Set E := (⋃ (j : ι) (_ : j ≠ i₀), K j)ᶜ
    have hU_open : IsOpen U :=
      (isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun _ ↦ hC_closed j).isOpen_compl
    have hq₀U : q₀ ∈ U := by
      simp only [U, mem_compl_iff, mem_iUnion, not_exists]
      intro j hj hqj; exact Set.disjoint_left.mp (hC_disj hj.symm) (hidx q₀) hqj
    have hU_sub : U ⊆ K i₀ := fun q hq ↦ by
      by_cases hji : idx q = i₀
      · rw [← hji]; exact hidx q
      · exfalso; simp only [U, mem_compl_iff, mem_iUnion, not_exists] at hq
        exact hq (idx q) hji (hidx q)
    let inc : C(U, C i₀) := ⟨fun q ↦ ⟨q.1.1, hU_sub q.2⟩, by fun_prop⟩
    have hcontOn : ContinuousOn φ U := continuousOn_iff_continuous_domRestrict.mpr
      (((φ_raw i₀).continuous.comp inc.continuous).congr fun q ↦ by
        have hqi : idx q.1 = i₀ := by
          by_contra hne; exact Set.disjoint_left.mp (hC_disj hne) (hidx q.1) (hU_sub q.2)
        have h_eq : ∀ {j : ι} (hj : q.1.1 ∈ C j), j = i₀ →
            (φ_raw j) ⟨q.1.1, hj⟩ = (φ_raw i₀) (inc q) := by rintro _ hj rfl; rfl
        exact (h_eq (hidx q.1) hqi).symm)
    exact hcontOn.continuousAt (hU_open.mem_nhds hq₀U)
  exact ⟨⟨φ, hφ_cont⟩, fun q ↦ (hφ_raw (idx q)).1 ⟨q.1, hidx q⟩,
    fun q ↦ (hφ_raw (idx q)).2 ⟨q.1, hidx q⟩⟩

/-! ### Part 1: Section 3 Source Discrepancy Disproofs -/

/-- Davis's naive first piece $E_1$: all pairs joined by a unique minimal geodesic. -/
def naiveE1 : Set (TetraOrbifold × TetraOrbifold) :=
  {q | ∃! γ ∈ TauCeti.geodesicPaths TetraOrbifold, γ 0 = q.1 ∧ γ 1 = q.2}

theorem ptA_ptD_mem_naiveE1 : ((⟦ptA⟧, ⟦ptD⟧) : TetraOrbifold × TetraOrbifold) ∈ naiveE1 :=
  ptA_ptD_unique_geodesic

theorem dense_naiveE1 : Dense naiveE1 := by
  rw [Metric.dense_iff]
  rintro ⟨P₀, Q₀⟩ r hr
  obtain ⟨p₀, hp₀⟩ := Quotient.exists_rep P₀
  let δ : ℝ := min (r / 4) (1 / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le : δ ≤ 1 / 4 := min_le_right _ _
  have hδ_r : δ < r / 2 := (min_le_left _ _).trans_lt (by linarith)
  have hp_ex : ∃ p : EuclideanSpace ℝ (Fin 2), dist p p₀ ≤ δ ∧ p ∉ vertexLattice := by
    let p₁ := p₀ + vec2 δ 0; let p₂ := p₀ + vec2 (δ / 2) 0
    by_cases h1 : p₁ ∈ vertexLattice
    · refine ⟨p₂, ?_, fun h2 ↦ ?_⟩
      · have hsq : dist p₂ p₀ ^ 2 = (δ / 2) ^ 2 := by rw [dist_sq_eucl]; simp [p₂]
        have hdist : dist p₂ p₀ = δ / 2 := by nlinarith [dist_nonneg (x := p₂) (y := p₀)]
        linarith
      · rcases (mem_vertexLattice_iff _).mp h1 with ⟨m₁, n₁, hm₁⟩
        rcases (mem_vertexLattice_iff _).mp h2 with ⟨m₂, n₂, hm₂⟩
        have h0a := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hm₁
        have h0b := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hm₂
        simp only [p₁, p₂, PiLp.add_apply, vec2_zero] at h0a h0b
        have hdiff : δ / 2 = ((2 * m₁ + n₁ - (2 * m₂ + n₂) : ℤ) : ℝ) := by push_cast; linarith
        have hgt : (0 : ℤ) < 2 * m₁ + n₁ - (2 * m₂ + n₂) := by exact_mod_cast (by linarith :
          (0 : ℝ) < ((2 * m₁ + n₁ - (2 * m₂ + n₂) : ℤ) : ℝ))
        have hlt : 2 * m₁ + n₁ - (2 * m₂ + n₂) < 1 := by exact_mod_cast (by linarith :
          ((2 * m₁ + n₁ - (2 * m₂ + n₂) : ℤ) : ℝ) < 1)
        omega
    · refine ⟨p₁, le_of_eq ?_, h1⟩
      have hsq : dist p₁ p₀ ^ 2 = δ ^ 2 := by rw [dist_sq_eucl]; simp [p₁]
      nlinarith [dist_nonneg (x := p₁) (y := p₀), hδ]
  obtain ⟨p, hp_dist, hp_notV⟩ := hp_ex
  obtain ⟨q₀, hq₀⟩ := Quotient.exists_rep Q₀
  obtain ⟨g₀, hg₀⟩ := exists_smul_dist_eq_orbitDist q₀ p
  let z₀ := g₀ • q₀
  have hz₀_mk : (⟦z₀⟧ : TetraOrbifold) = Q₀ :=
    MulAction.orbitRel.Quotient.quotient_smul_eq.trans hq₀
  have hz₀_dist : dist p z₀ = dist (⟦p⟧ : TetraOrbifold) Q₀ := by
    rw [dist_comm p z₀, hg₀, ← tetraOrbifold_dist_eq_orbitDist, hq₀, dist_comm]
  let s : ℝ := 1 - min (1 / 2) (r / (2 * (dist p z₀ + 1)))
  have hs_lt : s < 1 :=
    sub_lt_self 1 (lt_min (by norm_num) (div_pos hr (by positivity)))
  have hs_pos : 0 < s := by
    dsimp [s]; linarith [min_le_left (1 / 2 : ℝ) (r / (2 * (dist p z₀ + 1)))]
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_lt
  let z : EuclideanSpace ℝ (Fin 2) := AffineMap.lineMap p z₀ s
  have hpz : dist p z = s * dist p z₀ := by
    rw [show z = AffineMap.lineMap p z₀ s from rfl, AffineMap.lineMap_apply_module, dist_eq_norm,
      show p - ((1 - s) • p + s • z₀) = s • (p - z₀) by apply vec2_ext <;> simp <;> ring,
      norm_smul, Real.norm_of_nonneg hs_pos.le, ← dist_eq_norm]
  have hzz₀ : dist z z₀ = (1 - s) * dist p z₀ := by
    rw [show z = AffineMap.lineMap p z₀ s from rfl, AffineMap.lineMap_apply_module, dist_eq_norm,
      show (1 - s) • p + s • z₀ - z₀ = (1 - s) • (p - z₀) by apply vec2_ext <;> simp <;> ring,
      norm_smul, Real.norm_of_nonneg h1s_pos.le, ← dist_eq_norm]
  have hpz_orb : dist (⟦p⟧ : TetraOrbifold) ⟦z⟧ = dist p z := by
    rw [tetraOrbifold_dist_eq_orbitDist]
    refine le_antisymm (MulAction.orbitDist_mk_le_dist p z) ?_
    obtain ⟨g, hg⟩ := exists_smul_dist_eq_orbitDist p z
    rw [← hg, dist_comm (g • p) z]
    have htri : dist p z₀ ≤ dist z (g • p) + dist z z₀ := by
      have h1 : dist (⟦p⟧ : TetraOrbifold) ⟦z₀⟧ ≤ dist (g • p) z₀ := by
        have hsm : (⟦g • p⟧ : TetraOrbifold) = ⟦p⟧ := MulAction.orbitRel.Quotient.quotient_smul_eq
        rw [← hsm, tetraOrbifold_dist_eq_orbitDist]
        exact MulAction.orbitDist_mk_le_dist _ _
      rw [hz₀_mk, ← hz₀_dist] at h1
      exact h1.trans ((dist_triangle (g • p) z z₀).trans_eq (by rw [dist_comm (g • p) z]))
    linarith [show dist p z + dist z z₀ = dist p z₀ by rw [hpz, hzz₀]; ring]
  have huniq : (⟦p⟧, ⟦z⟧) ∈ naiveE1 := by
    refine ⟨lineMapPath p z, ⟨lineMap_mem_geodesicPaths_of_dist_eq hpz_orb.symm,
      lineMapPath_zero _ _, lineMapPath_one _ _⟩, fun γ ⟨hγ, hγ0, hγ1⟩ ↦ ?_⟩
    obtain ⟨g, hgd, hgp⟩ := classify_geodesicPaths_from_nonVertex hγ hγ0 hγ1
    have hd_eq : dist (g⁻¹ • p) z = dist p z := by
      rw [show dist (g⁻¹ • p) z = dist p (g • z) by
        rw [← dist_smul g (g⁻¹ • p) z, smul_inv_smul], hgd, hpz_orb]
    have hgz₀ : dist (g⁻¹ • p) z₀ = dist p z₀ := by
      refine le_antisymm ((dist_triangle (g⁻¹ • p) z z₀).trans_eq (by
        rw [hd_eq, hpz, hzz₀]; ring)) ?_
      have h1 : dist (⟦p⟧ : TetraOrbifold) ⟦z₀⟧ ≤ dist (g⁻¹ • p) z₀ := by
        have hsm : (⟦g⁻¹ • p⟧ : TetraOrbifold) = ⟦p⟧ :=
          MulAction.orbitRel.Quotient.quotient_smul_eq
        rw [← hsm, tetraOrbifold_dist_eq_orbitDist]
        exact MulAction.orbitDist_mk_le_dist _ _
      rwa [hz₀_mk, ← hz₀_dist] at h1
    have hzm : z = AffineMap.lineMap (g⁻¹ • p) z₀ s :=
      eq_lineMap_of_dist_eq_mul_of_dist_eq_mul (by rw [hd_eq, hpz, hgz₀]) (by rw [hzz₀, hgz₀])
    have hsm : (1 - s) • (g⁻¹ • p) = (1 - s) • p := by
      have h1 := congrArg (· - s • z₀) hzm
      simpa [z, AffineMap.lineMap_apply_module] using h1.symm
    have hg1 : g = 1 := inv_eq_one.mp
      (smul_eq_self_of_notMem_vertexLattice hp_notV (smul_right_injective _ h1s_pos.ne' hsm))
    simpa [hg1] using hgp
  refine ⟨(⟦p⟧, ⟦z⟧), Metric.mem_ball.mpr ?_, huniq⟩
  rw [Prod.dist_eq, max_lt_iff]
  refine ⟨?_, ?_⟩
  · calc dist (⟦p⟧ : TetraOrbifold) P₀
        = MulAction.orbitDist TetraGroup (⟦p⟧ : TetraOrbifold) ⟦p₀⟧ := by
          rw [hp₀, tetraOrbifold_dist_eq_orbitDist]
      _ ≤ dist p p₀ := MulAction.orbitDist_mk_le_dist _ _
      _ ≤ δ := hp_dist
      _ < r := by linarith
  · have hle : dist p z₀ / (dist p z₀ + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have h1s_le : 1 - s ≤ r / (2 * (dist p z₀ + 1)) := by
      dsimp [s]; rw [sub_sub_cancel]; exact min_le_right _ _
    calc dist (⟦z⟧ : TetraOrbifold) Q₀
        = MulAction.orbitDist TetraGroup (⟦z⟧ : TetraOrbifold) ⟦z₀⟧ := by
          rw [hz₀_mk, tetraOrbifold_dist_eq_orbitDist]
      _ ≤ dist z z₀ := MulAction.orbitDist_mk_le_dist _ _
      _ = (1 - s) * dist p z₀ := hzz₀
      _ ≤ (r / (2 * (dist p z₀ + 1))) * dist p z₀ :=
          mul_le_mul_of_nonneg_right h1s_le dist_nonneg
      _ = (r / 2) * (dist p z₀ / (dist p z₀ + 1)) := by field_simp
      _ ≤ (r / 2) * 1 := mul_le_mul_of_nonneg_left hle.le (by positivity)
      _ < r := by linarith

theorem naiveE1_not_locallyCompactSpace : ¬ LocallyCompactSpace naiveE1 := by
  intro hlc
  have hopen : IsOpen naiveE1 := Topology.isOpen_of_dense_of_locallyCompactSpace dense_naiveE1 hlc
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (⟦ptA⟧, ⟦ptD⟧) ptA_ptD_mem_naiveE1
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.sqrt 3 / ε)
  let α : ℝ := 1 - 1 / (n + 2 : ℝ); let P := pointP 0 α
  have hden : (0 : ℝ) < n + 2 := by positivity
  have hε_bound : Real.sqrt 3 / (n + 2 : ℝ) < ε := by
    rw [div_lt_iff₀ hden]; rw [div_lt_iff₀ hε] at hn; nlinarith [sqrt3_pos]
  have hα_lo : (1 + (0 : ℝ)) / 3 ≤ α := by
    dsimp [α]; have : (1 : ℝ) / (n + 2 : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hden (by norm_num)]; linarith
    linarith
  have hα_hi : α ≤ 1 - (0 : ℝ) := by dsimp [α]; linarith [div_pos one_pos hden]
  have hα_lt : α < 1 := by dsimp [α]; linarith [div_pos one_pos hden]
  have hball_mem : ((⟦P⟧, ⟦ptD⟧) : TetraOrbifold × TetraOrbifold) ∈
      Metric.ball ((⟦ptA⟧, ⟦ptD⟧) : TetraOrbifold × TetraOrbifold) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, show dist (⟦ptD⟧ : TetraOrbifold) ⟦ptD⟧ = 0 from dist_self _,
      max_eq_left dist_nonneg]
    calc dist (⟦P⟧ : TetraOrbifold) ⟦ptA⟧
        = MulAction.orbitDist TetraGroup (⟦P⟧ : TetraOrbifold) ⟦ptA⟧ :=
          tetraOrbifold_dist_eq_orbitDist _ _
      _ ≤ dist P ptA := MulAction.orbitDist_mk_le_dist _ _
      _ = Real.sqrt 3 / (n + 2 : ℝ) := by
          have hsq : dist P ptA ^ 2 = (Real.sqrt 3 / (n + 2 : ℝ)) ^ 2 := by
            rw [dist_sq_eucl]
            simp only [P, pointP_zero, pointP_one, ptA_def, vec2_zero, vec2_one, α]
            ring
          nlinarith [dist_nonneg (x := P) (y := ptA), div_nonneg sqrt3_pos.le hden.le]
      _ < ε := hε_bound
  have he1 : (⟦P⟧, ⟦ptD⟧) ∈ naiveE1 := hball hball_mem
  have hcl_pm : ∀ s : ℝ, s = 2 ∨ s = -2 → inClosedHexagon 0 α (vec2 s (Real.sqrt 3)) := by
    rintro s (rfl | rfl) <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [vec2_zero, vec2_one, ← sq, sq_sqrt3] <;> linarith
  have hD_plus : (⟦ptDPlus⟧ : TetraOrbifold) = ⟦ptD⟧ := by
    rw [show ptDPlus = trans 0 1 • ptD from by
      apply vec2_ext <;> simp [ptDPlus_def, ptD_def, trans_smul]; ring]
    exact MulAction.orbitRel.Quotient.quotient_smul_eq
  have hD_minus : (⟦ptDMinus⟧ : TetraOrbifold) = ⟦ptD⟧ := by
    rw [show ptDMinus = trans (-1) 1 • ptD from by
      apply vec2_ext <;> simp [ptDMinus_def, ptD_def, trans_smul] <;> ring]
    exact MulAction.orbitRel.Quotient.quotient_smul_eq
  have hgeo_plus : lineMapPath P ptDPlus ∈ TauCeti.geodesicPaths TetraOrbifold :=
    lineMap_mem_geodesicPaths_of_dist_eq
      (dist_pointP_eq_of_inClosedHexagon_acm le_rfl (by norm_num) hα_lo hα_hi hα_lt
        (hcl_pm 2 (Or.inl rfl))).symm
  have hgeo_minus : lineMapPath P ptDMinus ∈ TauCeti.geodesicPaths TetraOrbifold :=
    lineMap_mem_geodesicPaths_of_dist_eq
      (dist_pointP_eq_of_inClosedHexagon_acm le_rfl (by norm_num) hα_lo hα_hi hα_lt
        (hcl_pm (-2) (Or.inr rfl))).symm
  obtain ⟨γ₀, -, hγ₀_uniq⟩ := he1
  have heq_path := (hγ₀_uniq (lineMapPath P ptDPlus)
    ⟨hgeo_plus, lineMapPath_zero _ _, by simpa using hD_plus⟩).trans
    (hγ₀_uniq (lineMapPath P ptDMinus)
      ⟨hgeo_minus, lineMapPath_zero _ _, by simpa using hD_minus⟩).symm
  have hP_notV : P ∉ vertexLattice := fun hm ↦ by
    rcases (mem_vertexLattice_iff _).mp hm with ⟨m, k, hmk⟩
    have hmk1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hmk
    have hk : α = (k : ℝ) := mul_right_cancel₀ sqrt3_ne_zero
      (by simpa [P, pointP_one, vec2_one] using hmk1)
    have hk0 : (0 : ℤ) < k := by exact_mod_cast (by linarith : (0 : ℝ) < k)
    have hk1 : k < (1 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 1)
    omega
  have hne_dist : 0 < dist (⟦P⟧ : TetraOrbifold) ⟦ptDPlus⟧ := dist_pos.mpr fun heq ↦
    hP_notV (by
      have hV : (⟦P⟧ : TetraOrbifold) ∈ Vset := by
        rw [heq, mem_Vset_iff, mk_mem_tetraOrbifoldVertices_iff]; exact ptDPlus_mem_vertexLattice
      simpa using hV)
  have hpt_eq := eq_of_geodesicPath_eq_of_notMem_vertexLattice hP_notV hne_dist
    (fun t ↦ by simpa only [lineMapPath_apply] using DFunLike.congr_fun heq_path t)
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hpt_eq
  simp only [ptDPlus_def, ptDMinus_def, vec2_zero] at h0; linarith

/-- Open interior of Figure `\ref{fig0}` at $P = a$ ($\alpha = 1$). -/
def inOpenFig0A (z : EuclideanSpace ℝ (Fin 2)) : Prop :=
  -2 < z 0 ∧ z 0 < 2 ∧ z 1 < Real.sqrt 3 ∧
    -1 - z 0 < z 1 * Real.sqrt 3 ∧ z 0 - 1 < z 1 * Real.sqrt 3

theorem naiveE1_second_char_misses_a_d :
    ((⟦ptA⟧, ⟦ptD⟧) : TetraOrbifold × TetraOrbifold) ∈ naiveE1 ∧
      ∀ g : TetraGroup, ¬ inOpenFig0A (g • ptD) := by
  refine ⟨ptA_ptD_mem_naiveE1, fun g ⟨hz0_lo, hz0_hi, hz1_lt, hl, hr⟩ ↦ ?_⟩
  have hn : ∃ k : ℤ, (g • ptD) 1 = (2 * k + 1 : ℝ) * Real.sqrt 3 := by
    cases hrot : g.rot
    · refine ⟨g.q - 1, ?_⟩
      simp only [smul_def, hrot, Bool.false_eq_true, ↓reduceIte, PiLp.add_apply, ptD_def, vec2_one,
        tetraLatticeVec_apply_one]; push_cast; ring
    · refine ⟨g.q, ?_⟩
      simp only [smul_def, hrot, ↓reduceIte, PiLp.sub_apply, PiLp.add_apply, ptD_def, vec2_one,
        tetraLatticeVec_apply_one]; ring
  obtain ⟨k, hk⟩ := hn
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := by rw [← sq]; exact sq_sqrt3
  rcases le_or_gt 0 k with hk0 | hk0
  · have hk_real : (1 : ℝ) ≤ (2 * k + 1 : ℤ) := by
      exact_mod_cast (show (1 : ℤ) ≤ 2 * k + 1 by omega)
    have hge : Real.sqrt 3 ≤ (g • ptD) 1 := by
      rw [hk]; push_cast at hk_real ⊢; nlinarith [sqrt3_pos]
    linarith
  · have hk_real : ((2 * k + 1 : ℤ) : ℝ) ≤ -1 := by
      exact_mod_cast (show 2 * k + 1 ≤ (-1 : ℤ) by omega)
    have hmul : (g • ptD) 1 * Real.sqrt 3 = 3 * ((2 * k + 1 : ℤ) : ℝ) := by
      rw [hk]; push_cast
      calc ((2 * (k : ℝ) + 1) * Real.sqrt 3) * Real.sqrt 3
          = (Real.sqrt 3 * Real.sqrt 3) * (2 * k + 1) := by ring
        _ = 3 * (2 * k + 1) := by rw [hsq]
    have hle : (g • ptD) 1 * Real.sqrt 3 ≤ -3 := by rw [hmul]; linarith
    linarith

/-- Davis's Section 3 Type (2) piece of $E_3$ in the fundamental orientation $aCM$. -/
def naiveE3Type2 : Set (TetraOrbifold × TetraOrbifold) :=
  {q | ∃ a : TetraA4, ∃ α y : ℝ, (1 / 3 : ℝ) < α ∧ α ≤ 1 ∧ 0 ≤ y ∧
    3 * α * y ≥ 1 ∧ 3 * (1 - α) * (1 - y) ≥ 0 ∧ y ≤ 1 ∧
    q = applyA4_prod a (⟦pointP 0 α⟧, ⟦vec2 2 (y * Real.sqrt 3)⟧)}

theorem naiveE3_type2_overlaps_E4 :
    ((⟦ptA⟧, ⟦ptCentroidBCD⟧) : TetraOrbifold × TetraOrbifold) ∈ naiveE3Type2 ∩ E4' := by
  refine ⟨⟨⟨0, 0⟩, 1, 1 / 3, by norm_num, le_rfl, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_⟩, ?_⟩
  · have hQ : (⟦vec2 2 ((1 / 3 : ℝ) * Real.sqrt 3)⟧ : TetraOrbifold) = ⟦ptCentroidBCD⟧ := by
      rw [show vec2 2 ((1 / 3 : ℝ) * Real.sqrt 3) = halfTurn 0 0 • ptCentroidBCD from by
        apply vec2_ext <;> simp [ptCentroidBCD_def, halfTurn_smul]; ring]
      exact MulAction.orbitRel.Quotient.quotient_smul_eq
    have hP : pointP 0 1 = ptA := by apply vec2_ext <;> simp [pointP_zero, pointP_one, ptA_def]
    simp only [applyA4_prod_apply, applyA4_zero, hP, hQ]
  · rw [E4'_def]; exact Or.inl ⟨0, Set.mem_univ _, by simp only [applyV4_zero]⟩

/-! ### Part 2: Geodesic Motion-Planning Rule on $E'_5$ -/

private theorem e5P0_inClosedACM {b₂ : Bool} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ (1 - t) / 2 ∧ (1 - t) / 2 ≤ 1 / 2 ∧
      (1 + (1 - t) / 2) / 3 ≤ (if b₂ then (3 - t) / 6 else (1 + t) / 2) ∧
      (if b₂ then (3 - t) / 6 else (1 + t) / 2) ≤ 1 - (1 - t) / 2 := by
  cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem e5Q0_inClosedHexagon {b₂ : Bool} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    inClosedHexagon ((1 - t) / 2) (if b₂ then (3 - t) / 6 else (1 + t) / 2) (e5Q0 b₂ t) := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := by rw [← sq]; exact sq_sqrt3
  let x := (1 - t) / 2
  let α := if b₂ then (3 - t) / 6 else (1 + t) / 2
  let z := e5Q0 b₂ t
  change x - 2 ≤ z 0 ∧ z 0 ≤ x + 2 ∧
    0 ≤ z 0 * x + (3 - z 1 * Real.sqrt 3) * (1 - α) ∧
    0 ≤ (2 - z 0) * (2 - x) + (3 - z 1 * Real.sqrt 3) * (1 - α) ∧
    0 ≤ (z 0 + 1) * (1 + x) + z 1 * Real.sqrt 3 * α ∧
    0 ≤ (1 - z 0) * (1 - x) + z 1 * Real.sqrt 3 * α
  cases b₂
  · simp only [x, α, z, e5Q0_def, Bool.false_eq_true, ↓reduceIte, vec2_zero, vec2_one]
    rw [show Real.sqrt 3 * ((t - 3) / 6) * Real.sqrt 3 =
      (Real.sqrt 3 * Real.sqrt 3) * ((t - 3) / 6) by ring, hsq]
    refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_⟩ <;> nlinarith
  · simp only [x, α, z, e5Q0_def, ↓reduceIte, vec2_zero, vec2_one]
    rw [show Real.sqrt 3 * (-(t + 1) / 2) * Real.sqrt 3 =
      (Real.sqrt 3 * Real.sqrt 3) * (-(t + 1) / 2) by ring, hsq]
    refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_⟩ <;> nlinarith

private theorem e5Path_dist_sq (b₁ b₂ : Bool) (t : ℝ) :
    dist (e5P b₁ b₂ t) (e5Q b₁ b₂ t) ^ 2 = 4 + 4 * t ^ 2 / 3 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := sq_sqrt3
  cases b₁ <;> cases b₂ <;>
    simp only [e5P_def, e5Q_def, e5P0_def, e5Q0_def, symRot180M_apply, trans_smul, PiLp.add_apply,
      tetraLatticeVec_apply_zero, tetraLatticeVec_apply_one, vec2_zero, vec2_one,
      dist_sq_eucl, Bool.false_eq_true, ↓reduceIte] <;>
    (ring_nf; rw [hsq]; ring)

private theorem e5Path_mem_geodesicPaths (p : I × Bool × Bool) :
    e5Path p ∈ TauCeti.geodesicPaths TetraOrbifold := by
  obtain ⟨⟨t, ht0, ht1⟩, b₁, b₂⟩ := p
  have hvorC : |-Real.sqrt 3 / 3 * Real.sqrt 3 - 3| ≤ 4 := by
    rw [show -Real.sqrt 3 / 3 * Real.sqrt 3 = -(Real.sqrt 3 ^ 2) / 3 by ring, sq_sqrt3]; norm_num
  have hdist0 : dist (e5P0 b₂ t) (e5Q0 b₂ t) =
      dist (⟦e5P0 b₂ t⟧ : TetraOrbifold) ⟦e5Q0 b₂ t⟧ := by
    by_cases ht_eq : t = 1
    · subst ht_eq; cases b₂ <;> simp only [e5P0_def, e5Q0_def, Bool.false_eq_true, ↓reduceIte]
      · have hP : vec2 ((1 - 1) / 2) ((1 + 1) / 2 * Real.sqrt 3) = ptA := by
          apply vec2_ext <;> simp [ptA_def]
        have hQ : vec2 (-(1 - 1) / 2) (Real.sqrt 3 * ((1 - 3) / 6)) = ptCentroidBCD := by
          apply vec2_ext <;> simp [ptCentroidBCD_def]; ring
        rw [hP, hQ, dist_comm, dist_ptA_eq_of_voronoiA (by simp [ptCentroidBCD_def])
          (by simpa [ptCentroidBCD_def] using hvorC), dist_comm]
      · have hP : vec2 ((1 - 1) / 2) ((3 - 1) / 6 * Real.sqrt 3) = symRot180BC ptCentroidBCD := by
          apply vec2_ext <;> simp [symRot180BC_apply, ptCentroidBCD_def]; ring
        have hQ : vec2 (-(1 - 1) / 2) (Real.sqrt 3 * (-(1 + 1) / 2)) = symRot180BC ptA := by
          apply vec2_ext <;> simp [symRot180BC_apply, ptA_def]
        rw [hP, hQ, symRot180BC.dist_eq, ← orbRot180BC_apply, ← orbRot180BC_apply,
          orbRot180BC.dist_eq, dist_ptA_eq_of_voronoiA (by simp [ptCentroidBCD_def])
            (by simpa [ptCentroidBCD_def] using hvorC)]
    · have ht_lt : t < 1 := lt_of_le_of_ne ht1 ht_eq
      have hα_lt : (if b₂ then (3 - t) / 6 else (1 + t) / 2) < 1 := by
        cases b₂ <;> simp <;> linarith
      have hP_eq : e5P0 b₂ t = pointP ((1 - t) / 2) (if b₂ then (3 - t) / 6 else (1 + t) / 2) := by
        cases b₂ <;> apply vec2_ext <;> simp [e5P0_def, pointP_zero, pointP_one]
      have hacm := e5P0_inClosedACM (b₂ := b₂) ht0 ht1
      rw [hP_eq]
      exact (dist_pointP_eq_of_inClosedHexagon_acm hacm.1 hacm.2.1 hacm.2.2.1 hacm.2.2.2 hα_lt
        (e5Q0_inClosedHexagon ht0 ht1)).symm
  have hdist : dist (e5P b₁ b₂ t) (e5Q b₁ b₂ t) =
      dist (⟦e5P b₁ b₂ t⟧ : TetraOrbifold) ⟦e5Q b₁ b₂ t⟧ := by
    have hnorm : dist (e5P b₁ b₂ t) (e5Q b₁ b₂ t) = dist (e5P0 b₂ t) (e5Q0 b₂ t) := by
      have hsq : dist (e5P b₁ b₂ t) (e5Q b₁ b₂ t) ^ 2 = dist (e5P0 b₂ t) (e5Q0 b₂ t) ^ 2 := by
        rw [e5Path_dist_sq b₁ b₂ t]
        have hf := e5Path_dist_sq false b₂ t
        simp only [e5P_def, e5Q_def, Bool.false_eq_true, ↓reduceIte] at hf; exact hf.symm
      nlinarith [dist_nonneg (x := e5P b₁ b₂ t) (y := e5Q b₁ b₂ t),
        dist_nonneg (x := e5P0 b₂ t) (y := e5Q0 b₂ t)]
    rw [hnorm, hdist0]
    cases b₁
    · simp only [e5P_def, e5Q_def, Bool.false_eq_true, ↓reduceIte]
    · simp only [e5P_def, e5Q_def, ↓reduceIte]
      rw [MulAction.orbitRel.Quotient.quotient_smul_eq, ← orbRot180M_apply, ← orbRot180M_apply,
        orbRot180M.dist_eq]
  rw [e5Path_def]; exact lineMap_mem_geodesicPaths_of_dist_eq hdist

private theorem e5P0_vertex_dists (b₂ : Bool) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (dist (⟦e5P0 b₂ t⟧ : TetraOrbifold) (applyV4 0 ⟦ptA⟧) ^ 2 =
      if b₂ then 1 + t ^ 2 / 3 else (1 - t) ^ 2) ∧
    (dist (⟦e5P0 b₂ t⟧ : TetraOrbifold) (applyV4 2 ⟦ptA⟧) ^ 2 =
      if b₂ then 1 + t ^ 2 / 3 else (1 + t) ^ 2) ∧
    (dist (⟦e5P0 b₂ t⟧ : TetraOrbifold) (applyV4 1 ⟦ptA⟧) ^ 2 =
      if b₂ then 3 + 2 * t + t ^ 2 / 3 else 3 + t ^ 2) ∧
    (dist (⟦e5P0 b₂ t⟧ : TetraOrbifold) (applyV4 3 ⟦ptA⟧) ^ 2 =
      if b₂ then 3 - 2 * t + t ^ 2 / 3 else 3 + t ^ 2) := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := sq_sqrt3
  have hsq' : Real.sqrt 3 * Real.sqrt 3 = 3 := by rw [← sq]; exact hsq
  have hmul3 : ∀ a : ℝ, a * Real.sqrt 3 * Real.sqrt 3 = 3 * a := fun a ↦ by
    calc a * Real.sqrt 3 * Real.sqrt 3 = a * (Real.sqrt 3 * Real.sqrt 3) := by ring
      _ = 3 * a := by rw [hsq']; ring
  have h_abs : ∀ a b : ℝ, a + b ≤ 4 → -a + b ≤ 4 → a - b ≤ 4 → -a - b ≤ 4 → |a| + |b| ≤ 4 :=
    fun a b h1 h2 h3 h4 ↦ by
      rcases abs_cases a with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases abs_cases b with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  have eval_v : ∀ (v : Fin 4) (g : TetraGroup) (x₀ y₀ : ℝ),
      g • applyV4Planar v (e5P0 b₂ t) = vec2 x₀ (y₀ * Real.sqrt 3) →
      |x₀| ≤ 2 → |x₀| + |3 * y₀ - 3| ≤ 4 →
      dist (⟦e5P0 b₂ t⟧ : TetraOrbifold) (applyV4 v ⟦ptA⟧) ^ 2 = x₀ ^ 2 + 3 * (y₀ - 1) ^ 2 := by
    intro v g x₀ y₀ hvec hx hy
    rw [dist_sq_applyV4_ptA_eq hvec (by simpa using hx)
      (by simpa [vec2_zero, vec2_one, hmul3] using hy)]
    simp only [vec2_zero, vec2_one]; ring_nf; rw [hsq]; ring
  cases b₂ <;> refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eval_v 0 1 ((1 - t) / 2) ((1 + t) / 2)
      (by rw [one_smul, applyV4Planar_zero]; change e5P0 false t = _; simp [e5P0_def])
      (abs_le.mpr ⟨by linarith, by linarith⟩)
      (h_abs _ _ (by linarith) (by linarith) (by linarith) (by linarith))]; simp; ring
  · rw [eval_v 2 1 ((1 + t) / 2) ((1 - t) / 2)
      (by rw [one_smul, applyV4Planar_two, e5P0_def]; apply vec2_ext <;>
        simp [symRot180M_apply] <;> ring) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (h_abs _ _ (by linarith) (by linarith) (by linarith) (by linarith))]; simp; ring
  · rw [eval_v 1 (trans 0 1) (2 - (1 - t) / 2) (2 - (1 + t) / 2)
      (by rw [applyV4Planar_one, e5P0_def]; apply vec2_ext <;>
        simp [trans_smul, symRot180BC_apply] <;> ring) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (h_abs _ _ (by linarith) (by linarith) (by linarith) (by linarith))]; simp; ring
  · rw [eval_v 3 1 (-(3 - t) / 2) ((1 - t) / 2)
      (by rw [one_smul, applyV4Planar_three, e5P0_def]; apply vec2_ext <;>
        simp [symRot180AB_apply] <;> ring) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (h_abs _ _ (by linarith) (by linarith) (by linarith) (by linarith))]; simp; ring
  · rw [eval_v 0 1 ((1 - t) / 2) ((3 - t) / 6)
      (by rw [one_smul, applyV4Planar_zero]; change e5P0 true t = _; simp [e5P0_def])
      (abs_le.mpr ⟨by linarith, by linarith⟩)
      (h_abs _ _ (by linarith) (by linarith) (by linarith) (by linarith))]; simp; ring
  · rw [eval_v 2 1 ((1 + t) / 2) ((3 + t) / 6)
      (by rw [one_smul, applyV4Planar_two, e5P0_def]; apply vec2_ext <;>
        simp [symRot180M_apply] <;> ring) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (h_abs _ _ (by linarith) (by linarith) (by linarith) (by linarith))]; simp; ring
  · rw [eval_v 1 (trans 0 1) (2 - (1 - t) / 2) (2 - (3 - t) / 6)
      (by rw [applyV4Planar_one, e5P0_def]; apply vec2_ext <;>
        simp [trans_smul, symRot180BC_apply] <;> ring) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (h_abs _ _ (by linarith) (by linarith) (by linarith) (by linarith))]; simp; ring
  · rw [eval_v 3 1 (-(3 - t) / 2) ((3 + t) / 6)
      (by rw [one_smul, applyV4Planar_three, e5P0_def]; apply vec2_ext <;>
        simp [symRot180AB_apply] <;> ring) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (h_abs _ _ (by linarith) (by linarith) (by linarith) (by linarith))]; simp; ring

private theorem e5Eval_mk_P_eq (b₁ b₂ : Bool) (t : ℝ) :
    (⟦e5P b₁ b₂ t⟧ : TetraOrbifold) = applyV4 (if b₁ then 2 else 0) ⟦e5P0 b₂ t⟧ := by
  cases b₁
  · simp only [e5P_def, Bool.false_eq_true, ↓reduceIte, applyV4_zero]
  · simp [e5P_def, applyV4_apply, applyV4Planar_two]

private theorem e5Eval_mk_Q_eq (b₁ b₂ : Bool) (t : ℝ) :
    (⟦e5Q b₁ b₂ t⟧ : TetraOrbifold) = applyV4 (if b₁ then 3 else 1) ⟦e5P0 (!b₂) t⟧ := by
  have hQ0 : e5Q0 b₂ t = symRot180BC (e5P0 (!b₂) t) := by
    cases b₂ <;> apply vec2_ext <;> simp [e5Q0_def, e5P0_def, symRot180BC_apply] <;> ring
  have h2_eq : ∀ q : TetraOrbifold, orbRot180M q = applyV4 2 q := fun q ↦ by
    induction q using Quotient.inductionOn with
    | h z => rw [orbRot180M_apply, applyV4_apply, applyV4Planar_two]
  cases b₁
  · simp only [e5Q_def, Bool.false_eq_true, ↓reduceIte, hQ0, applyV4_apply, applyV4Planar_one]
  · simp only [e5Q_def, ↓reduceIte, MulAction.orbitRel.Quotient.quotient_smul_eq,
      ← orbRot180M_apply, hQ0]
    rw [h2_eq, ← applyV4Planar_one, ← applyV4_apply 1, applyV4_applyV4]; rfl

private theorem dist_applyV4_e5P_sq (b₁ b₂ : Bool) (t : ℝ) (v : Fin 4) :
    dist (⟦e5P b₁ b₂ t⟧ : TetraOrbifold) (applyV4 v ⟦ptA⟧) ^ 2 =
      dist (⟦e5P0 b₂ t⟧ : TetraOrbifold)
        (applyV4 (v4Mul (if b₁ then 2 else 0) v) ⟦ptA⟧) ^ 2 := by
  rw [e5Eval_mk_P_eq]
  have heq : applyV4 v ⟦ptA⟧ = applyV4 (if b₁ then 2 else 0)
      (applyV4 (v4Mul (if b₁ then 2 else 0) v) ⟦ptA⟧) := by
    rw [applyV4_applyV4]; cases b₁ <;>
      simp [show ∀ x : Fin 4, v4Mul 2 (v4Mul 2 x) = x by decide,
        show ∀ x : Fin 4, v4Mul 0 (v4Mul 0 x) = x by decide]
  nth_rw 1 [heq]; rw [(applyV4 _).dist_eq]

private theorem dist_applyV4_e5Q_sq (b₁ b₂ : Bool) (t : ℝ) (v : Fin 4) :
    dist (⟦e5Q b₁ b₂ t⟧ : TetraOrbifold) (applyV4 v ⟦ptA⟧) ^ 2 =
      dist (⟦e5P0 (!b₂) t⟧ : TetraOrbifold)
        (applyV4 (v4Mul (if b₁ then 3 else 1) v) ⟦ptA⟧) ^ 2 := by
  rw [e5Eval_mk_Q_eq]
  have heq : applyV4 v ⟦ptA⟧ = applyV4 (if b₁ then 3 else 1)
      (applyV4 (v4Mul (if b₁ then 3 else 1) v) ⟦ptA⟧) := by
    rw [applyV4_applyV4]; cases b₁ <;>
      simp [show ∀ x : Fin 4, v4Mul 3 (v4Mul 3 x) = x by decide,
        show ∀ x : Fin 4, v4Mul 1 (v4Mul 1 x) = x by decide]
  nth_rw 1 [heq]; rw [(applyV4 _).dist_eq]

private theorem e5Path_zero_eq (b₁ b₂ : Bool) :
    e5Path (0, b₁, b₂) = lineMapPath ptMidAC ptBDown := by
  have hp : e5P b₁ b₂ 0 = ptMidAC := by
    cases b₁ <;> cases b₂ <;> apply vec2_ext <;>
      simp [e5P_def, e5P0_def, symRot180M_apply, ptMidAC_def] <;> ring
  have hq : e5Q b₁ b₂ 0 = ptBDown := by
    cases b₁ <;> cases b₂ <;> apply vec2_ext <;>
      simp [e5Q_def, e5Q0_def, symRot180M_apply, trans_smul, ptBDown_def, ptMidBD_def] <;> ring
  rw [e5Path_def]; simp only [show ((0 : I) : ℝ) = 0 from rfl]; rw [hp, hq]

private theorem v4Mul_zero (v : Fin 4) : v4Mul 0 v = v := by fin_cases v <;> rfl
private theorem v4Mul_self (v : Fin 4) : v4Mul v v = 0 := by fin_cases v <;> rfl
private theorem v4Mul_one_three : v4Mul 1 3 = 2 := rfl
private theorem v4Mul_three_one : v4Mul 3 1 = 2 := rfl
private theorem v4Mul_two_zero : v4Mul 2 0 = 2 := rfl

private theorem e5P_sum02 (b₁ b₂ : Bool) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    dist (⟦e5P b₁ b₂ t⟧ : TetraOrbifold) (applyV4 0 ⟦ptA⟧) ^ 2 +
      dist (⟦e5P b₁ b₂ t⟧ : TetraOrbifold) (applyV4 2 ⟦ptA⟧) ^ 2 =
      if b₂ then 2 + 2 * t ^ 2 / 3 else 2 + 2 * t ^ 2 := by
  have vp := e5P0_vertex_dists b₂ ht0 ht1
  rw [dist_applyV4_e5P_sq, dist_applyV4_e5P_sq]
  cases b₁
  · cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true, v4Mul_zero] <;>
      rw [vp.1, vp.2.1] <;> simp <;> ring
  · cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true, v4Mul_two_zero, v4Mul_self] <;>
      rw [vp.1, vp.2.1] <;> simp <;> ring

private theorem e5Q_sum13 (b₁ b₂ : Bool) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    dist (⟦e5Q b₁ b₂ t⟧ : TetraOrbifold) (applyV4 1 ⟦ptA⟧) ^ 2 +
      dist (⟦e5Q b₁ b₂ t⟧ : TetraOrbifold) (applyV4 3 ⟦ptA⟧) ^ 2 =
      if b₂ then 2 + 2 * t ^ 2 else 2 + 2 * t ^ 2 / 3 := by
  have vq := e5P0_vertex_dists (!b₂) ht0 ht1
  rw [dist_applyV4_e5Q_sq, dist_applyV4_e5Q_sq]
  cases b₁
  · cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true, v4Mul_self, v4Mul_one_three] <;>
      rw [vq.1, vq.2.1] <;> simp <;> ring
  · cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true, v4Mul_three_one, v4Mul_self] <;>
      rw [vq.1, vq.2.1] <;> simp <;> ring

private theorem e5Path_eq_of_e5Eval_eq {p₁ p₂ : I × Bool × Bool}
    (hp₁ : (p₁.1 : ℝ) < 1) (hp₂ : (p₂.1 : ℝ) < 1) (heq : e5Eval p₁ = e5Eval p₂) :
    e5Path p₁ = e5Path p₂ := by
  rcases p₁ with ⟨⟨t₁, ht₁0, ht₁1⟩, b₁, b₂⟩; rcases p₂ with ⟨⟨t₂, ht₂0, ht₂1⟩, c₁, c₂⟩
  change (t₁ : ℝ) < 1 at hp₁; change (t₂ : ℝ) < 1 at hp₂
  have hP := congrArg Prod.fst heq; have hQ := congrArg Prod.snd heq
  simp only [e5Eval_def] at hP hQ
  have hdP : ∀ v : Fin 4, dist (⟦e5P b₁ b₂ t₁⟧ : TetraOrbifold) (applyV4 v ⟦ptA⟧) ^ 2 =
      dist (⟦e5P c₁ c₂ t₂⟧ : TetraOrbifold) (applyV4 v ⟦ptA⟧) ^ 2 := fun v ↦ by rw [hP]
  have hdQ : ∀ v : Fin 4, dist (⟦e5Q b₁ b₂ t₁⟧ : TetraOrbifold) (applyV4 v ⟦ptA⟧) ^ 2 =
      dist (⟦e5Q c₁ c₂ t₂⟧ : TetraOrbifold) (applyV4 v ⟦ptA⟧) ^ 2 := fun v ↦ by rw [hQ]
  have hsumP := congrArg₂ HAdd.hAdd (hdP 0) (hdP 2)
  have hsumQ := congrArg₂ HAdd.hAdd (hdQ 1) (hdQ 3)
  rw [e5P_sum02 b₁ b₂ ht₁0 ht₁1, e5P_sum02 c₁ c₂ ht₂0 ht₂1] at hsumP
  rw [e5Q_sum13 b₁ b₂ ht₁0 ht₁1, e5Q_sum13 c₁ c₂ ht₂0 ht₂1] at hsumQ
  by_cases ht10 : t₁ = 0
  · subst ht10
    have ht20 : t₂ = 0 := sq_eq_zero_iff.mp (by
      cases c₂ <;> cases b₂ <;> simp at hsumP <;> nlinarith)
    rw [show (⟨0, ht₁0, ht₁1⟩ : I) = 0 from Subtype.ext rfl,
      show (⟨t₂, ht₂0, ht₂1⟩ : I) = 0 from Subtype.ext ht20, e5Path_zero_eq, e5Path_zero_eq]
  · have hbc : b₂ = c₂ := by
      by_contra hne; have ht1sq : 0 < t₁ ^ 2 := sq_pos_iff.mpr ht10
      cases b₂ <;> cases c₂ <;>
        first | exact False.elim (hne rfl) | (simp at hsumP hsumQ; linarith)
    subst hbc
    have ht_eq : t₁ = t₂ := by
      have hsq_eq : t₁ ^ 2 = t₂ ^ 2 := by cases b₂ <;> simp at hsumP <;> linarith
      nlinarith [ht₁0, ht₂0]
    subst ht_eq
    have hb1 : b₁ = c₁ := by
      by_contra hne
      have vp := e5P0_vertex_dists b₂ ht₁0 ht₁1; have vq := e5P0_vertex_dists (!b₂) ht₁0 ht₁1
      cases b₂
      · have h0 := hdP 0; rw [dist_applyV4_e5P_sq, dist_applyV4_e5P_sq] at h0
        cases b₁ <;> cases c₁ <;> first | exact False.elim (hne rfl) |
          (simp only [↓reduceIte, Bool.false_eq_true, v4Mul_zero, v4Mul_two_zero] at h0
           rw [vp.1, vp.2.1] at h0; simp at h0; exact ht10 (by nlinarith))
      · have h1 := hdQ 1; rw [dist_applyV4_e5Q_sq, dist_applyV4_e5Q_sq] at h1
        cases b₁ <;> cases c₁ <;> first | exact False.elim (hne rfl) |
          (simp only [↓reduceIte, Bool.false_eq_true, v4Mul_self, v4Mul_three_one] at h1
           rw [vq.1, vq.2.1] at h1; simp at h1; exact ht10 (by nlinarith))
    subst hb1; rfl

private theorem continuous_e5Path : Continuous e5Path := by
  let f : I × Bool × Bool → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ (e5P p.2.1 p.2.2 p.1, e5Q p.2.1 p.2.2 p.1)
  have hc : ∀ b₁ b₂ : Bool, Continuous fun t : I ↦ f (t, b₁, b₂) := fun b₁ b₂ ↦ by
    have hP : Continuous fun t : ℝ ↦ e5P b₁ b₂ t := by
      cases b₁ <;> cases b₂ <;>
        simp only [e5P_def, e5P0_def, symRot180M_apply, vec2_def, Bool.false_eq_true,
          ↓reduceIte] <;> fun_prop
    have hQ : Continuous fun t : ℝ ↦ e5Q b₁ b₂ t := by
      cases b₁ <;> cases b₂ <;>
        simp only [e5Q_def, e5Q0_def, trans_smul, symRot180M_apply, vec2_def, Bool.false_eq_true,
          ↓reduceIte] <;> fun_prop
    exact (hP.comp continuous_subtype_val).prodMk (hQ.comp continuous_subtype_val)
  have hf : Continuous f := by
    rw [continuous_iff_continuousAt]; rintro ⟨t₀, b₁, b₂⟩
    have hm : (Set.univ : Set I) ×ˢ ({(b₁, b₂)} : Set (Bool × Bool)) ∈ 𝓝 (t₀, (b₁, b₂)) :=
      (isOpen_univ.prod (isOpen_discrete _)).mem_nhds ⟨trivial, rfl⟩
    exact ((hc b₁ b₂).comp continuous_fst).continuousAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem hm fun ⟨t, c₁, c₂⟩ ⟨_, hc'⟩ ↦ by
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hc'; rfl)
  rw [show e5Path = fun p ↦ lineMapPath (f p).1 (f p).2 from funext fun p ↦ e5Path_def p]
  exact continuous_lineMapPath.comp hf

private theorem exists_geodesicRule_E5Star0 :
    Topology.HasGeodesicMotionPlanningRule (ClosedE5Star0 \ E4') := by
  let S₀ := ClosedE5Star0 \ E4'
  have hex : ∀ q : S₀, ∃ p : I × Bool × Bool, (p.1 : ℝ) < 1 ∧ e5Eval p = q.1 := by
    rintro ⟨q, hqS, hq4⟩; rw [ClosedE5Star0_def, Set.mem_range] at hqS; obtain ⟨p, rfl⟩ := hqS
    exact ⟨p, lt_of_le_of_ne p.1.2.2 (fun h ↦ hq4 ((e5Eval_mem_E4'_iff p).mpr h)), rfl⟩
  choose lift hl_lt hl_eq using hex
  let φ : S₀ → C(I, TetraOrbifold) := fun q ↦ e5Path (lift q)
  have hφ_cont : Continuous φ := by
    rw [continuous_iff_seqContinuous]; intro u q₀ hu
    by_contra hnot; rw [Filter.not_tendsto_iff_exists_frequently_notMem] at hnot
    obtain ⟨V, hV_nhds, hV_freq⟩ := hnot
    obtain ⟨ψ, hψ_mono, hψ_not⟩ := extraction_of_frequently_atTop hV_freq
    obtain ⟨p, -, θ, hθ_mono, hθ_lim⟩ :=
      (isCompact_univ : IsCompact (Set.univ : Set (I × Bool × Bool))).isSeqCompact
        (fun k ↦ Set.mem_univ (lift (u (ψ k))))
    have hp_eval : e5Eval p = q₀.1 := tendsto_nhds_unique
      (continuous_e5Eval.continuousAt.tendsto.comp hθ_lim)
      (((continuous_subtype_val.continuousAt.tendsto.comp hu).comp
        (hψ_mono.tendsto_atTop.comp hθ_mono.tendsto_atTop)).congr
        (fun k ↦ (hl_eq (u (ψ (θ k)))).symm))
    have hp_lt : (p.1 : ℝ) < 1 := lt_of_le_of_ne p.1.2.2 fun h ↦
      q₀.2.2 (hp_eval ▸ (e5Eval_mem_E4'_iff p).mpr h)
    have hp_path : e5Path p = e5Path (lift q₀) :=
      e5Path_eq_of_e5Eval_eq hp_lt (hl_lt q₀) (hp_eval.trans (hl_eq q₀).symm)
    have hlim : Tendsto (fun k ↦ φ (u (ψ (θ k)))) atTop (𝓝 (φ q₀)) := by
      dsimp only [φ]; rw [← hp_path]
      exact continuous_e5Path.continuousAt.tendsto.comp hθ_lim
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually hV_nhds)
    exact hψ_not (θ N) (hN N le_rfl)
  refine ⟨⟨φ, hφ_cont⟩, fun q ↦ ?_, fun q ↦ e5Path_mem_geodesicPaths _⟩
  change (e5Path (lift q) 0, e5Path (lift q) 1).1 = q.1.1 ∧
    (e5Path (lift q) 0, e5Path (lift q) 1).2 = q.1.2
  rw [← hl_eq q, e5Path_def, e5Eval_def, lineMapPath_zero, lineMapPath_one]; exact ⟨rfl, rfl⟩

private theorem hasGeodesicRule_mapA4 (a : TetraA4) {S : Set (TetraOrbifold × TetraOrbifold)}
    (h : Topology.HasGeodesicMotionPlanningRule S) :
    Topology.HasGeodesicMotionPlanningRule (applyA4_prod a '' S) := by
  obtain ⟨φ, hφ_end, hφ_geo⟩ := h
  let back : C(↥(applyA4_prod a '' S), S) :=
    ⟨fun q ↦ ⟨(applyA4_prod a).symm q.1, by
      obtain ⟨x, hx, hxq⟩ := q.2; rw [← hxq, Homeomorph.symm_apply_apply]; exact hx⟩,
      ((applyA4_prod a).symm.continuous.comp continuous_subtype_val).subtype_mk fun q ↦ by
        obtain ⟨x, hx, hxq⟩ := q.2; dsimp; rw [← hxq, Homeomorph.symm_apply_apply]; exact hx⟩
  let post : C(C(I, TetraOrbifold), C(I, TetraOrbifold)) :=
    ⟨fun γ ↦ (⟨applyA4 a, (applyA4 a).continuous⟩ : C(TetraOrbifold, TetraOrbifold)).comp γ,
      ContinuousMap.continuous_postcomp _⟩
  refine ⟨post.comp (φ.comp back), fun q ↦ ?_, fun q ↦ ?_⟩
  · have hq := hφ_end (back q)
    change applyA4 a (φ (back q) 0) = q.1.1 ∧ applyA4 a (φ (back q) 1) = q.1.2
    rw [hq.1, hq.2]; dsimp [back]
    have hfst := congrArg Prod.fst ((applyA4_prod a).apply_symm_apply q.1)
    have hsnd := congrArg Prod.snd ((applyA4_prod a).apply_symm_apply q.1)
    rw [applyA4_prod_apply] at hfst hsnd
    exact ⟨hfst, hsnd⟩
  · exact (liftTetraIso_preserves_geodesicPaths (applyA4 a) _).mpr (hφ_geo (back q))

private def starVertSet (i : Fin 6) (v : Fin 4) : Prop :=
  v = v4Mul (edgeCoset i).v4 (c3V4Vert (edgeCoset i).c3 0) ∨
    v = v4Mul (edgeCoset i).v4 (c3V4Vert (edgeCoset i).c3 2)

private theorem starVertSet_injective : Function.Injective starVertSet := by
  intro i j hij
  have hdec : ∀ (u w : Fin 6),
      (∀ v : Fin 4, (v = v4Mul (edgeCoset u).v4 (c3V4Vert (edgeCoset u).c3 0) ∨
        v = v4Mul (edgeCoset u).v4 (c3V4Vert (edgeCoset u).c3 2)) ↔
        (v = v4Mul (edgeCoset w).v4 (c3V4Vert (edgeCoset w).c3 0) ∨
        v = v4Mul (edgeCoset w).v4 (c3V4Vert (edgeCoset w).c3 2))) → u = w := by decide
  exact hdec i j (fun v ↦ iff_of_eq (congrFun hij v))

private theorem e5P0_four_thirds (b₂ : Bool) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (ht_if : b₂ = false → t = 0) (u : Fin 4) :
    (1 ≤ dist (⟦e5P0 b₂ t⟧ : TetraOrbifold) (applyV4 u ⟦ptA⟧) ^ 2) ∧
    ((u = 0 ∨ u = 2) ↔ dist (⟦e5P0 b₂ t⟧ : TetraOrbifold) (applyV4 u ⟦ptA⟧) ^ 2 < 4 / 3) ∧
    ((u = 1 ∨ u = 3) ↔ 4 / 3 < dist (⟦e5P0 b₂ t⟧ : TetraOrbifold) (applyV4 u ⟦ptA⟧) ^ 2) := by
  have vp := e5P0_vertex_dists b₂ ht0 ht1.le
  have forall4 : ∀ {P : Fin 4 → Prop}, P 0 → P 1 → P 2 → P 3 → ∀ v, P v := by
    rintro P h0 h1 h2 h3 ⟨k, hk⟩
    rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  cases b₂
  · obtain rfl := ht_if rfl; revert u; refine forall4 ?_ ?_ ?_ ?_
    · rw [vp.1]; simp only [Bool.false_eq_true, ↓reduceIte]; norm_num
    · rw [vp.2.2.1]; simp only [Bool.false_eq_true, ↓reduceIte]; norm_num
    · rw [vp.2.1]; simp only [Bool.false_eq_true, ↓reduceIte]; norm_num
    · rw [vp.2.2.2]; simp only [Bool.false_eq_true, ↓reduceIte]; norm_num
  · revert u; refine forall4 ?_ ?_ ?_ ?_
    · rw [vp.1]; simp only [↓reduceIte]
      refine ⟨by nlinarith, ⟨fun _ ↦ by nlinarith, fun _ ↦ by decide⟩,
        ⟨fun h ↦ by cases h <;> contradiction, fun h ↦ by nlinarith⟩⟩
    · rw [vp.2.2.1]; simp only [↓reduceIte]
      refine ⟨by nlinarith, ⟨fun h ↦ by cases h <;> contradiction,
        fun h ↦ by nlinarith⟩, ⟨fun _ ↦ by nlinarith, fun _ ↦ by decide⟩⟩
    · rw [vp.2.1]; simp only [↓reduceIte]
      refine ⟨by nlinarith, ⟨fun _ ↦ by nlinarith, fun _ ↦ by decide⟩,
        ⟨fun h ↦ by cases h <;> contradiction, fun h ↦ by nlinarith⟩⟩
    · rw [vp.2.2.2]; simp only [↓reduceIte]
      refine ⟨by nlinarith, ⟨fun h ↦ by cases h <;> contradiction,
        fun h ↦ by nlinarith⟩, ⟨fun _ ↦ by nlinarith, fun _ ↦ by decide⟩⟩

private theorem sStar_pairwise_disjoint :
    Pairwise (Disjoint on fun i : Fin 6 ↦ (applyA4_prod (edgeCoset i) '' ClosedE5Star0) \ E4') := by
  intro i j hij
  refine Set.disjoint_left.mpr fun q hqi hqj ↦ hij ?_
  have extract : ∀ k : Fin 6, q ∈ (applyA4_prod (edgeCoset k) '' ClosedE5Star0) \ E4' →
      ((∀ v, 1 ≤ dist q.1 (applyV4 v ⟦ptA⟧) ^ 2) ∨
        (∀ v, 1 ≤ dist q.2 (applyV4 v ⟦ptA⟧) ^ 2)) ∧
      ((∀ v, 1 ≤ dist q.1 (applyV4 v ⟦ptA⟧) ^ 2) →
        ∀ v, starVertSet k v ↔ dist q.1 (applyV4 v ⟦ptA⟧) ^ 2 < 4 / 3) ∧
      ((∀ v, 1 ≤ dist q.2 (applyV4 v ⟦ptA⟧) ^ 2) →
        ∀ v, starVertSet k v ↔ 4 / 3 < dist q.2 (applyV4 v ⟦ptA⟧) ^ 2) := by
    rintro k ⟨⟨x, hx0, hxk⟩, hqn4⟩
    rw [ClosedE5Star0_def, Set.mem_range] at hx0; obtain ⟨⟨⟨t, ht0, ht1⟩, b₁, b₂⟩, rfl⟩ := hx0
    have ht_lt : t < 1 := lt_of_le_of_ne ht1 fun h1 ↦ hqn4 (by
      rw [← hxk, applyA4_prod_mem_E4'_iff]; exact (e5Eval_mem_E4'_iff _).mpr h1)
    let a := edgeCoset k; let perm : Fin 4 → Fin 4 := fun u ↦ v4Mul a.v4 (c3V4Vert a.c3 u)
    have hperm_bij : Function.Bijective perm := (Finite.injective_iff_bijective).mp (by
      have h : ∀ c : Fin 3, ∀ w : Fin 4,
          Function.Injective (fun u : Fin 4 ↦ v4Mul w (c3V4Vert c u)) := by decide
      exact h a.c3 a.v4)
    have hdistP : ∀ u : Fin 4, dist q.1 (applyV4 (perm u) ⟦ptA⟧) ^ 2 =
        dist (⟦e5P0 b₂ t⟧ : TetraOrbifold) (applyV4 (v4Mul (if b₁ then 2 else 0) u) ⟦ptA⟧) ^ 2 :=
      fun u ↦ by
        rw [← hxk, applyA4_prod_apply, e5Eval_def, ← applyA4_applyV4_ptA a u, (applyA4 a).dist_eq,
          dist_applyV4_e5P_sq]
    have hdistQ : ∀ u : Fin 4, dist q.2 (applyV4 (perm u) ⟦ptA⟧) ^ 2 =
        dist (⟦e5P0 (!b₂) t⟧ : TetraOrbifold)
          (applyV4 (v4Mul (if b₁ then 3 else 1) u) ⟦ptA⟧) ^ 2 :=
      fun u ↦ by
        rw [← hxk, applyA4_prod_apply, e5Eval_def, ← applyA4_applyV4_ptA a u, (applyA4 a).dist_eq,
          dist_applyV4_e5Q_sq]
    have hstar : ∀ u : Fin 4, starVertSet k (perm u) ↔ u = 0 ∨ u = 2 := fun u ↦ by
      change perm u = perm 0 ∨ perm u = perm 2 ↔ u = 0 ∨ u = 2
      simp only [hperm_bij.1.eq_iff]
    have hswP : ∀ (b : Bool) (u : Fin 4),
        (u = 0 ∨ u = 2) ↔ (v4Mul (if b then 2 else 0) u = 0 ∨
          v4Mul (if b then 2 else 0) u = 2) := by decide
    have hswQ : ∀ (b : Bool) (u : Fin 4),
        (u = 0 ∨ u = 2) ↔ (v4Mul (if b then 3 else 1) u = 1 ∨
          v4Mul (if b then 3 else 1) u = 3) := by decide
    have vp := e5P0_vertex_dists b₂ ht0 ht1; have vq := e5P0_vertex_dists (!b₂) ht0 ht1
    refine ⟨?_, fun hA v ↦ ?_, fun hB v ↦ ?_⟩
    · cases b₂
      · right; intro v; obtain ⟨u, rfl⟩ := hperm_bij.2 v; rw [hdistQ u]
        exact (e5P0_four_thirds true ht0 ht_lt (fun h ↦ Bool.noConfusion h) _).1
      · left; intro v; obtain ⟨u, rfl⟩ := hperm_bij.2 v; rw [hdistP u]
        exact (e5P0_four_thirds true ht0 ht_lt (fun h ↦ Bool.noConfusion h) _).1
    · have ht_if : b₂ = false → t = 0 := fun hb ↦ by
        have hv := hA (perm (if b₁ then 2 else 0))
        rw [hdistP, show v4Mul (if b₁ then 2 else 0) (if b₁ then 2 else 0) = 0 by
          cases b₁ <;> rfl] at hv
        rw [hb] at vp hv; rw [vp.1] at hv; simp only [Bool.false_eq_true, ↓reduceIte] at hv
        nlinarith
      obtain ⟨u, rfl⟩ := hperm_bij.2 v; rw [hstar u, hdistP u, hswP b₁ u]
      exact (e5P0_four_thirds b₂ ht0 ht_lt ht_if _).2.1
    · have ht_if : b₂ = true → t = 0 := fun hb ↦ by
        have hv := hB (perm (if b₁ then 3 else 1))
        rw [hdistQ, show v4Mul (if b₁ then 3 else 1) (if b₁ then 3 else 1) = 0 by
          cases b₁ <;> rfl] at hv
        rw [hb] at vq hv; simp only [Bool.not_true, Bool.false_eq_true] at vq hv
        rw [vq.1] at hv; simp only [↓reduceIte] at hv; nlinarith
      obtain ⟨u, rfl⟩ := hperm_bij.2 v; rw [hstar u, hdistQ u, hswQ b₁ u]
      exact (e5P0_four_thirds (!b₂) ht0 ht_lt
        (fun h ↦ ht_if (by cases b₂ <;> first | rfl | exact absurd h (by decide))) _).2.2
  obtain ⟨hi_or, hiA, hiB⟩ := extract i hqi; obtain ⟨_, hjA, hjB⟩ := extract j hqj
  rcases hi_or with hA | hB
  · exact starVertSet_injective (funext fun v ↦ propext ((hiA hA v).trans (hjA hA v).symm))
  · exact starVertSet_injective (funext fun v ↦ propext ((hiB hB v).trans (hjB hB v).symm))

private theorem exists_voronoiA_min_lift (Q : TetraOrbifold) :
    ∃ z : EuclideanSpace ℝ (Fin 2),
      |z 0| ≤ 2 ∧ |z 0| + |z 1 * Real.sqrt 3 - 3| ≤ 4 ∧ (⟦z⟧ : TetraOrbifold) = Q := by
  obtain ⟨q₀, hq₀⟩ := Quotient.exists_rep Q
  obtain ⟨g₀, hg₀⟩ := exists_smul_dist_eq_orbitDist q₀ ptA
  let z := g₀ • q₀
  have hmin : ∀ g : TetraGroup, dist z ptA ^ 2 ≤ dist (g • z) ptA ^ 2 := fun g ↦ by
    have h1 : dist z ptA ≤ dist (g • z) ptA := by
      rw [hg₀, ← tetraOrbifold_dist_eq_orbitDist, hq₀]
      calc dist Q ⟦ptA⟧ = MulAction.orbitDist TetraGroup (⟦g • z⟧ : TetraOrbifold) ⟦ptA⟧ := by
            rw [MulAction.orbitRel.Quotient.quotient_smul_eq,
              MulAction.orbitRel.Quotient.quotient_smul_eq, hq₀, tetraOrbifold_dist_eq_orbitDist]
        _ ≤ dist (g • z) ptA := MulAction.orbitDist_mk_le_dist _ _
    nlinarith [dist_nonneg (x := z) (y := ptA), dist_nonneg (x := g • z) (y := ptA)]
  have hsq : Real.sqrt 3 ^ 2 = 3 := sq_sqrt3
  have chk : ∀ p q : ℤ, dist (trans p q • z) ptA ^ 2 - dist z ptA ^ 2 =
      4 * ((2 * (p : ℝ) + q) * (2 * p + q + z 0) + q * (3 * q + (z 1 * Real.sqrt 3 - 3))) := by
    intro p q; rw [dist_sq_eucl, dist_sq_eucl]
    simp only [trans_smul, PiLp.add_apply, tetraLatticeVec_apply_zero, tetraLatticeVec_apply_one,
      ptA_def, vec2_zero, vec2_one]; ring_nf; rw [hsq]; ring
  have bad : ∀ p q : ℤ, dist (trans p q • z) ptA ^ 2 < dist z ptA ^ 2 → False :=
    fun p q h ↦ absurd h (not_lt.mpr (hmin _))
  have hz0_hi : z 0 ≤ 2 :=
    by_contra fun h ↦ bad (-1) 0 (by have := chk (-1) 0; norm_num at *; linarith)
  have hz0_lo : -2 ≤ z 0 :=
    by_contra fun h ↦ bad 1 0 (by have := chk 1 0; norm_num at *; linarith)
  have h1 : z 0 + (z 1 * Real.sqrt 3 - 3) ≤ 4 :=
    by_contra fun h ↦ bad 0 (-1) (by have := chk 0 (-1); norm_num at *; linarith)
  have h2 : -z 0 + (z 1 * Real.sqrt 3 - 3) ≤ 4 :=
    by_contra fun h ↦ bad 1 (-1) (by have := chk 1 (-1); norm_num at *; linarith)
  have h3 : z 0 + (3 - z 1 * Real.sqrt 3) ≤ 4 :=
    by_contra fun h ↦ bad (-1) 1 (by have := chk (-1) 1; norm_num at *; linarith)
  have h4 : -z 0 + (3 - z 1 * Real.sqrt 3) ≤ 4 :=
    by_contra fun h ↦ bad 0 1 (by have := chk 0 1; norm_num at *; linarith)
  refine ⟨z, abs_le.mpr ⟨hz0_lo, hz0_hi⟩, ?_,
    MulAction.orbitRel.Quotient.quotient_smul_eq.trans hq₀⟩
  rcases abs_cases (z 0) with ⟨hx, _⟩ | ⟨hx, _⟩ <;>
    rcases abs_cases (z 1 * Real.sqrt 3 - 3) with ⟨hy, _⟩ | ⟨hy, _⟩ <;> linarith

private theorem voronoiA_boundary_mem_oppYTreeA {z : EuclideanSpace ℝ (Fin 2)}
    (hz0 : |z 0| ≤ 2) (hz1 : |z 0| + |z 1 * Real.sqrt 3 - 3| ≤ 4)
    (hb : |z 0| = 2 ∨ |z 0| + |z 1 * Real.sqrt 3 - 3| = 4) :
    (⟦z⟧ : TetraOrbifold) ∈ oppYTreeA := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := sq_sqrt3; have hs : Real.sqrt 3 ≠ 0 := sqrt3_ne_zero
  let y := z 1 / Real.sqrt 3
  have hz1_y : z 1 = y * Real.sqrt 3 := (div_mul_cancel₀ _ hs).symm
  have hz1_mul : z 1 * Real.sqrt 3 = 3 * y := by
    rw [hz1_y]; calc (y * Real.sqrt 3) * Real.sqrt 3 = y * Real.sqrt 3 ^ 2 := by ring
      _ = 3 * y := by rw [hsq]; ring
  have mkLine : ∀ (g : TetraGroup) (w : EuclideanSpace ℝ (Fin 2)) (t : ℝ), 0 ≤ t → t ≤ 1 →
      (w = ptB ∨ w = ptC ∨ w = ptD) → g • z = AffineMap.lineMap ptCentroidBCD w t →
      (⟦z⟧ : TetraOrbifold) ∈ oppYTreeA := by
    intro g w t ht0 ht1 hw hgz
    rw [show (⟦z⟧ : TetraOrbifold) = ⟦g • z⟧ from MulAction.orbitRel.Quotient.quotient_smul_eq.symm,
      hgz, oppYTreeA_def]
    rcases hw with rfl | rfl | rfl
    · exact Or.inl (Or.inl ⟨⟨t, ht0, ht1⟩, Set.mem_univ _, rfl⟩)
    · exact Or.inl (Or.inr ⟨⟨t, ht0, ht1⟩, Set.mem_univ _, rfl⟩)
    · exact Or.inr ⟨⟨t, ht0, ht1⟩, Set.mem_univ _, rfl⟩
  rcases abs_le.mp hz0 with ⟨hz0_lo, hz0_hi⟩
  rcases hb with hb0 | hb1
  · have h3y : |3 * y - 3| ≤ 2 := by rw [← hz1_mul]; linarith
    rcases abs_le.mp h3y with ⟨hy_lo, hy_hi⟩
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).mp hb0 with hx2 | hxm2
    · rcases le_or_gt y 1 with hy1 | hy1
      · exact mkLine (halfTurn 0 0) ptD ((3 * y - 1) / 2) (by linarith) (by linarith)
          (Or.inr (Or.inr rfl)) (by (apply vec2_ext <;>
            simp [AffineMap.lineMap_apply_module', ptCentroidBCD_def, ptD_def,
              halfTurn_smul, hx2, hz1_y]); ring)
      · exact mkLine (trans 0 (-1)) ptD ((5 - 3 * y) / 2) (by linarith) (by linarith)
          (Or.inr (Or.inr rfl)) (by (apply vec2_ext <;>
            simp [AffineMap.lineMap_apply_module', ptCentroidBCD_def, ptD_def,
              trans_smul, hx2, hz1_y]); ring)
    · rcases le_or_gt y 1 with hy1 | hy1
      · exact mkLine (halfTurn (-1) 0) ptD ((3 * y - 1) / 2) (by linarith) (by linarith)
          (Or.inr (Or.inr rfl)) (by (apply vec2_ext <;>
            simp [AffineMap.lineMap_apply_module', ptCentroidBCD_def, ptD_def,
              halfTurn_smul, hxm2, hz1_y]) <;> ring)
      · exact mkLine (trans 1 (-1)) ptD ((5 - 3 * y) / 2) (by linarith) (by linarith)
          (Or.inr (Or.inr rfl)) (by (apply vec2_ext <;>
            simp [AffineMap.lineMap_apply_module', ptCentroidBCD_def, ptD_def,
              trans_smul, hxm2, hz1_y]) <;> ring)
  · rw [hz1_mul] at hb1
    rcases le_or_gt 0 (z 0) with hx0 | hx0 <;> rcases le_or_gt 1 y with hy1 | hy1
    · rw [abs_of_nonneg hx0, abs_of_nonneg (by linarith)] at hb1
      have hy : y = (7 - z 0) / 3 := by linarith
      rcases le_or_gt (z 0) 1 with hx1 | hx1
      · exact mkLine (halfTurn (-1) 0 * trans 0 (-1)) ptB (z 0) hx0 hx1 (Or.inl rfl) (by
          rw [mul_smul]; (apply vec2_ext <;>
            simp [AffineMap.lineMap_apply_module', ptCentroidBCD_def, ptB_def,
              halfTurn_smul, trans_smul, hz1_y, hy]) <;> ring)
      · exact mkLine (trans 0 (-1)) ptB (2 - z 0) (by linarith) (by linarith) (Or.inl rfl) (by
          (apply vec2_ext <;>
            simp [AffineMap.lineMap_apply_module', ptCentroidBCD_def, ptB_def,
              trans_smul, hz1_y, hy]) <;> ring)
    · rw [abs_of_nonneg hx0, abs_of_neg (by linarith)] at hb1
      have hy : y = (-1 + z 0) / 3 := by linarith
      rcases le_or_gt (z 0) 1 with hx1 | hx1
      · exact mkLine 1 ptC (z 0) hx0 hx1 (Or.inr (Or.inl rfl)) (by (apply vec2_ext <;>
          simp [AffineMap.lineMap_apply_module', ptCentroidBCD_def, ptC_def, hz1_y, hy]); ring)
      · exact mkLine (halfTurn 0 0) ptC (2 - z 0) (by linarith) (by linarith) (Or.inr (Or.inl rfl))
          (by (apply vec2_ext <;>
            simp [AffineMap.lineMap_apply_module', ptCentroidBCD_def, ptC_def,
              halfTurn_smul, hz1_y, hy]); ring)
    · rw [abs_of_neg hx0, abs_of_nonneg (by linarith)] at hb1
      have hy : y = (7 + z 0) / 3 := by linarith
      rcases le_or_gt (-1) (z 0) with hx1 | hx1
      · exact mkLine (halfTurn 0 0 * trans 1 (-1)) ptC (-z 0) (by linarith) (by linarith)
          (Or.inr (Or.inl rfl)) (by rw [mul_smul]; (apply vec2_ext <;>
            simp [AffineMap.lineMap_apply_module', ptCentroidBCD_def, ptC_def, halfTurn_smul,
              trans_smul, hz1_y, hy]) <;> ring)
      · exact mkLine (trans 1 (-1)) ptC (z 0 + 2) (by linarith) (by linarith)
          (Or.inr (Or.inl rfl)) (by (apply vec2_ext <;>
            simp [AffineMap.lineMap_apply_module', ptCentroidBCD_def, ptC_def,
              trans_smul, hz1_y, hy]) <;> ring)
    · rw [abs_of_neg hx0, abs_of_neg (by linarith)] at hb1
      have hy : y = (-1 - z 0) / 3 := by linarith
      rcases le_or_gt (-1) (z 0) with hx1 | hx1
      · exact mkLine 1 ptB (-z 0) (by linarith) (by linarith) (Or.inl rfl) (by
          (apply vec2_ext <;>
            simp [AffineMap.lineMap_apply_module', ptCentroidBCD_def, ptB_def, hz1_y, hy]); ring)
      · exact mkLine (halfTurn (-1) 0) ptB (z 0 + 2) (by linarith) (by linarith) (Or.inl rfl) (by
          (apply vec2_ext <;>
            simp [AffineMap.lineMap_apply_module', ptCentroidBCD_def, ptB_def,
              halfTurn_smul, hz1_y, hy]) <;> ring)

private theorem unique_geodesic_of_notMem_oppYTree (v : Fin 4) {Q : TetraOrbifold}
    (hQ : Q ∉ oppYTree v) :
    ∃! γ ∈ TauCeti.geodesicPaths TetraOrbifold, γ 0 = applyV4 v ⟦ptA⟧ ∧ γ 1 = Q := by
  have hQ0 : (applyV4 v).symm Q ∉ oppYTreeA := fun h ↦ by
    apply hQ; rw [oppYTree_def]; exact ⟨(applyV4 v).symm Q, h, (applyV4 v).apply_symm_apply Q⟩
  obtain ⟨z, hz0, hz1, hz_mk⟩ := exists_voronoiA_min_lift ((applyV4 v).symm Q)
  have hz0_lt : |z 0| < 2 := lt_of_le_of_ne hz0 fun h ↦
    hQ0 (hz_mk ▸ voronoiA_boundary_mem_oppYTreeA hz0 hz1 (Or.inl h))
  have hz1_lt : |z 0| + |z 1 * Real.sqrt 3 - 3| < 4 := lt_of_le_of_ne hz1 fun h ↦
    hQ0 (hz_mk ▸ voronoiA_boundary_mem_oppYTreeA hz0 hz1 (Or.inr h))
  obtain ⟨γ₀, ⟨hγ₀_geo, hγ₀_0, hγ₀_1⟩, hγ₀_uniq⟩ :=
    unique_geodesic_ptA_of_voronoiA_strict hz0_lt hz1_lt
  let post : C(I, TetraOrbifold) → C(I, TetraOrbifold) := fun η ↦
    (⟨applyV4 v, (applyV4 v).continuous⟩ : C(TetraOrbifold, TetraOrbifold)).comp η
  refine ⟨post γ₀, ⟨(liftTetraIso_preserves_geodesicPaths (applyV4 v) γ₀).mpr hγ₀_geo,
    by simp [post, hγ₀_0], ?_⟩, fun γ ⟨hγ, hγ0, hγ1⟩ ↦ ?_⟩
  · change applyV4 v (γ₀ 1) = Q
    rw [hγ₀_1, hz_mk, (applyV4 v).apply_symm_apply]
  · let η : C(I, TetraOrbifold) :=
      (⟨(applyV4 v).symm, (applyV4 v).symm.continuous⟩ : C(TetraOrbifold, TetraOrbifold)).comp γ
    have hη0 : η 0 = ⟦ptA⟧ := by
      simp only [η, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hγ0,
        IsometryEquiv.symm_apply_apply]
    have hη1 : η 1 = ⟦z⟧ := by
      simp only [η, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hγ1, hz_mk]
    have hη_eq : η = γ₀ :=
      hγ₀_uniq η ⟨(liftTetraIso_preserves_geodesicPaths (applyV4 v).symm γ).mpr hγ, hη0, hη1⟩
    ext t
    calc γ t = applyV4 v ((applyV4 v).symm (γ t)) := ((applyV4 v).apply_symm_apply (γ t)).symm
      _ = applyV4 v (η t) := rfl
      _ = applyV4 v (γ₀ t) := by rw [hη_eq]

private theorem exists_geodesicRule_vertexFiber (v : Fin 4) :
    Topology.HasGeodesicMotionPlanningRule ({applyV4 v ⟦ptA⟧} ×ˢ (Set.univ \ oppYTree v)) := by
  let F := ({applyV4 v ⟦ptA⟧} ×ˢ (Set.univ \ oppYTree v))
  have hex : ∀ q : F, ∃ γ ∈ TauCeti.geodesicPaths TetraOrbifold,
      γ 0 = q.1.1 ∧ γ 1 = q.1.2 := fun q ↦ TauCeti.IsGeodesicSpace.exists_mem_geodesicPaths _ _
  let φ : F → C(I, TetraOrbifold) := fun q ↦ Classical.choose (hex q)
  have hφ_mem : ∀ q : F, φ q ∈ TauCeti.geodesicPaths TetraOrbifold :=
    fun q ↦ (Classical.choose_spec (hex q)).1
  have hφ_end : ∀ q : F, φ q 0 = q.1.1 ∧ φ q 1 = q.1.2 :=
    fun q ↦ (Classical.choose_spec (hex q)).2
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun q₀ ↦
    Topology.continuousAt_of_unique_geodesic hφ_end hφ_mem
      ((Set.mem_singleton_iff.mp q₀.2.1) ▸ unique_geodesic_of_notMem_oppYTree v q₀.2.2.2)
  exact ⟨⟨φ, hφ_cont⟩, hφ_end, hφ_mem⟩

theorem exists_geodesicRule_E5' : Topology.HasGeodesicMotionPlanningRule E5' := by
  let C : Fin 6 ⊕ Fin 4 → Set (TetraOrbifold × TetraOrbifold) := Sum.elim
    (fun i ↦ (applyA4_prod (edgeCoset i) '' ClosedE5Star0) \ E4')
    (fun v ↦ {applyV4 v ⟦ptA⟧} ×ˢ (Set.univ \ oppYTree v))
  have hC_sub : ∀ x, C x ⊆ E5' := by
    rw [E5'_def, E5Star_def, ClosedE5Star_def]
    rintro (i | v) q hq
    · exact Or.inl ⟨mem_iUnion.mpr ⟨i, hq.1⟩, hq.2⟩
    · exact Or.inr (mem_iUnion.mpr ⟨v, hq⟩)
  have hC_cov : ⋃ x, C x = E5' := by
    refine Subset.antisymm (iUnion_subset hC_sub) ?_
    rw [E5'_def, E5Star_def]
    rintro q (⟨hqS, hq4⟩ | hqF)
    · rw [ClosedE5Star_def, mem_iUnion] at hqS; obtain ⟨i, hi⟩ := hqS
      exact mem_iUnion.mpr ⟨Sum.inl i, hi, hq4⟩
    · rw [mem_iUnion] at hqF; obtain ⟨v, hv⟩ := hqF
      exact mem_iUnion.mpr ⟨Sum.inr v, hv⟩
  have hdisj_SF : ∀ (i : Fin 6) (v : Fin 4), Disjoint (C (Sum.inl i)) (C (Sum.inr v)) := by
    intro i v; refine Set.disjoint_left.mpr fun q ⟨hqS, hq4⟩ ⟨hqv, _⟩ ↦ hq4 ?_
    have hV : q.1 ∈ Vset := by
      rw [Set.mem_singleton_iff.mp hqv, applyV4_mem_Vset_iff, mem_Vset_iff,
        mk_mem_tetraOrbifoldVertices_iff]
      exact ptA_mem_vertexLattice
    exact ClosedE5Star_inter_Vset_subset_E4'
      ⟨(by rw [ClosedE5Star_def]; exact mem_iUnion.mpr ⟨i, hqS⟩), hV, trivial⟩
  have hC_disj : Pairwise (Disjoint on C) := by
    rintro (i₁ | v₁) (i₂ | v₂) hne
    · exact sStar_pairwise_disjoint (fun h ↦ hne (congrArg Sum.inl h))
    · exact hdisj_SF i₁ v₂
    · exact (hdisj_SF i₂ v₁).symm
    · refine Set.disjoint_left.mpr fun q ⟨h1, _⟩ ⟨h2, _⟩ ↦ hne (congrArg Sum.inr ?_)
      exact applyV4_ptA_injective ((Set.mem_singleton_iff.mp h1).symm.trans
        (Set.mem_singleton_iff.mp h2))
  have hC_closed : ∀ x, IsClosed ((Subtype.val : E5' → TetraOrbifold × TetraOrbifold) ⁻¹' C x) := by
    rintro (i | v)
    · have hcl : IsClosed (applyA4_prod (edgeCoset i) '' ClosedE5Star0) :=
        (applyA4_prod (edgeCoset i)).isClosed_image.mpr isClosed_ClosedE5Star0
      have heq : (Subtype.val : E5' → TetraOrbifold × TetraOrbifold) ⁻¹' C (Sum.inl i) =
          (Subtype.val : E5' → TetraOrbifold × TetraOrbifold) ⁻¹'
            (applyA4_prod (edgeCoset i) '' ClosedE5Star0) := by
        ext ⟨q, hq⟩; simp only [mem_preimage, C, Sum.elim_inl]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by
          rw [E5'_def, E5Star_def] at hq
          rcases hq with ⟨_, hq4⟩ | hqF
          · exact hq4
          · exfalso; rw [mem_iUnion] at hqF; obtain ⟨w, hw1, _, hw2⟩ := hqF
            have hV : q.1 ∈ Vset := by
              rw [Set.mem_singleton_iff.mp hw1, applyV4_mem_Vset_iff, mem_Vset_iff,
                mk_mem_tetraOrbifoldVertices_iff]
              exact ptA_mem_vertexLattice
            exact Set.disjoint_left.mp (vertex_fiber_disjoint_E4' w) ⟨hw1, trivial, hw2⟩
              (ClosedE5Star_inter_Vset_subset_E4'
                ⟨(by rw [ClosedE5Star_def]; exact mem_iUnion.mpr ⟨i, h⟩), hV, trivial⟩)⟩⟩
      rw [heq]; exact hcl.preimage continuous_subtype_val
    · have hcl : IsClosed ({applyV4 v ⟦ptA⟧} ×ˢ (Set.univ : Set TetraOrbifold)) :=
        isClosed_singleton.prod isClosed_univ
      have heq : (Subtype.val : E5' → TetraOrbifold × TetraOrbifold) ⁻¹' C (Sum.inr v) =
          (Subtype.val : E5' → TetraOrbifold × TetraOrbifold) ⁻¹'
            ({applyV4 v ⟦ptA⟧} ×ˢ (Set.univ : Set TetraOrbifold)) := by
        ext ⟨q, hq⟩; simp only [mem_preimage, C, Sum.elim_inr]
        refine ⟨fun h ↦ ⟨h.1, trivial⟩, fun ⟨hv, _⟩ ↦ ⟨hv, trivial, fun hT ↦ ?_⟩⟩
        rw [E5'_def, E5Star_def] at hq
        rcases hq with ⟨hqS, hq4⟩ | hqF
        · have hV : q.1 ∈ Vset := by
            rw [Set.mem_singleton_iff.mp hv, applyV4_mem_Vset_iff, mem_Vset_iff,
              mk_mem_tetraOrbifoldVertices_iff]
            exact ptA_mem_vertexLattice
          exact hq4 (ClosedE5Star_inter_Vset_subset_E4' ⟨hqS, hV, trivial⟩)
        · rw [mem_iUnion] at hqF; obtain ⟨w, hw1, _, hw2⟩ := hqF
          have hvw : w = v := applyV4_ptA_injective
            ((Set.mem_singleton_iff.mp hw1).symm.trans (Set.mem_singleton_iff.mp hv))
          exact hw2 (hvw ▸ hT)
      rw [heq]; exact hcl.preimage continuous_subtype_val
  have hC_rule : ∀ x, Topology.HasGeodesicMotionPlanningRule (C x) := by
    rintro (i | v)
    · have himg : C (Sum.inl i) = applyA4_prod (edgeCoset i) '' (ClosedE5Star0 \ E4') := by
        ext q; simp only [C, Sum.elim_inl, Set.mem_sdiff, mem_image]
        exact ⟨fun ⟨⟨x, hx, hxq⟩, hq4⟩ ↦ ⟨x, ⟨hx, fun h4 ↦ hq4 (by
          rw [← hxq, applyA4_prod_mem_E4'_iff]; exact h4)⟩, hxq⟩,
          fun ⟨x, ⟨hx, hx4⟩, hxq⟩ ↦ ⟨⟨x, hx, hxq⟩, fun h4 ↦ hx4 (by
            rw [← hxq, applyA4_prod_mem_E4'_iff] at h4; exact h4)⟩⟩
      rw [himg]; exact hasGeodesicRule_mapA4 (edgeCoset i) exists_geodesicRule_E5Star0
    · exact exists_geodesicRule_vertexFiber v
  exact exists_geodesicRule_of_finite_closed_cover C hC_cov hC_disj hC_closed hC_rule


end Papers.arxiv_2306_11059
