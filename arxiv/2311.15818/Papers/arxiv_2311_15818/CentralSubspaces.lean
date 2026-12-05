module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Syamantak Das, Tanmoy Paul, "A study on various generalizations of Generalized centers $(GC)$ in
   Banach spaces", arXiv:2311.15818 (v2), https://arxiv.org/abs/2311.15818, DOI:
   https://doi.org/10.1080/02331934.2024.2410253#d1e328. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Normed.MStructure
public import Papers.arxiv_2311_15818.ACSubspaces

import Mathlib.Analysis.Normed.Module.WeakDual
import TauCeti.Analysis.Normed.Module.Dual.Submodule

/-!
# Central Subspaces, Projections, $M$-Ideals, and `wrcp` Observations

This module formalizes the second half of Section 2 (`main.tex` lines 354–396) together with
the finite-tuple `wrcp` observations of Subsection 1.3 (`main.tex` line 229) of Das and Paul
(`arXiv:2311.15818v2`).

## Main declarations

* `exists_bidual_ball_of_hasNXIP`, `isCentralSubspace_of_hasClassGC_of_forall_hasNXIP`
* `theorem_2_7`, `theorem_2_8`
* `theorem_2_9`, `theorem_2_9_almost`, `theorem_2_9_standard_families`,
  `theorem_2_9_almost_standard_families`
* `proposition_2_10`, `proposition_2_10_almost`, `proposition_2_10_standard_families`,
  `proposition_2_10_almost_standard_families`
* `rangeTupleWeight`, `rangeTupleWeight_apply`, `le_rangeTupleWeight`,
  `tupleWeightedSup_eq_weightedRadius_range`
* `HasClassGC.of_hasRestrictedWeightedChebyshevProp_finite`,
  `isCentralSubspace_of_wrcp_finite`,
  `isCentralSubspace_of_hasRestrictedWeightedChebyshevProp_finite`,
  `line_229_counterexample_without_equal_radius`

## Source correspondence

* `main.tex` (`arXiv:2311.15818v2`):
  - Subsection 1.3 (line 229): `HasClassGC.of_hasRestrictedWeightedChebyshevProp_finite`,
    `isCentralSubspace_of_wrcp_finite`,
    `isCentralSubspace_of_hasRestrictedWeightedChebyshevProp_finite`,
    `line_229_counterexample_without_equal_radius` (see `README.md` for the omitted equal-radius
    hypothesis note).
  - Theorem 2.7 (`\label{T3}`, lines 356–365): `theorem_2_7`.
  - Theorem 2.8 (`\label{T9}`, lines 367–374): `theorem_2_8`.
  - Theorem 2.9 (lines 376–388): `theorem_2_9`, `theorem_2_9_almost`,
    `theorem_2_9_standard_families`, `theorem_2_9_almost_standard_families`.
  - Proposition 2.10 (lines 390–395): `proposition_2_10`, `proposition_2_10_almost`,
    `proposition_2_10_standard_families`, `proposition_2_10_almost_standard_families`.
-/

public section

open Filter Function Metric Set Topology WeakDual
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2311_15818

section CentralSubspaces

/-! ### Bidual Ball Intersection via $n.X.I.P.$ and Theorems 2.7–2.8 -/

/-- If `Y` has `n.X.I.P.` in `X` and `n` closed balls with centers in `Y` intersect in `X`,
then their canonical images in `Y**` intersect in `Y**`. -/
theorem exists_bidual_ball_of_hasNXIP {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Submodule ℝ X} {n : ℕ} [NeZero n] (hNXIP : HasNXIP X Y n)
    (a : Fin n → Y) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (hx : (⋂ i, Metric.closedBall (a i : X) (r i)).Nonempty) :
    (⋂ i, Metric.closedBall (NormedSpace.inclusionInDoubleDual ℝ Y (a i)) (r i)).Nonempty := by
  choose yseq hyseq using fun m : ℕ ↦ hNXIP a r hr hx (1 / (m + 1 : ℝ)) (by positivity)
  let jY := NormedSpace.inclusionInDoubleDual ℝ Y
  let w : ℕ → WeakDual ℝ (StrongDual ℝ Y) := fun m ↦ WeakDual.toStrongDual.symm (jY (yseq m))
  let M : ℝ := r 0 + 1 + ‖a 0‖
  let K_dual : Set (WeakDual ℝ (StrongDual ℝ Y)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 M
  have hw_mem (m : ℕ) : w m ∈ K_dual := by
    simp only [K_dual, w, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    have h0 : ‖yseq m - a 0‖ ≤ r 0 + 1 := by
      have hm := Set.mem_iInter.mp (hyseq m) 0
      rw [Metric.mem_closedBall, dist_eq_norm] at hm
      have hdiv : (1 : ℝ) / (m + 1 : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    calc ‖jY (yseq m)‖ = ‖yseq m‖ := (NormedSpace.inclusionInDoubleDualLi ℝ (E := Y)).norm_map _
      _ ≤ ‖yseq m - a 0‖ + ‖a 0‖ := by simpa [sub_add_cancel] using norm_add_le (yseq m - a 0) (a 0)
      _ ≤ M := by dsimp only [M]; linarith
  obtain ⟨z_w, _, hz_cluster⟩ := (WeakDual.isCompact_closedBall (0 : StrongDual ℝ (StrongDual ℝ Y))
    M).exists_clusterPt (f := Filter.map w atTop)
    (Filter.le_principal_iff.mpr (Eventually.of_forall (p := fun m ↦ w m ∈ K_dual) hw_mem))
  refine ⟨WeakDual.toStrongDual z_w, Set.mem_iInter.mpr fun i ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let C_ball : Set (WeakDual ℝ (StrongDual ℝ Y)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (jY (a i)) (r i + ε)
  have hC_closed : IsClosed C_ball := by
    have hC_eq : C_ball = ⋂ f' : StrongDual ℝ Y,
        {ψ : WeakDual ℝ (StrongDual ℝ Y) | |ψ f' - jY (a i) f'| ≤ (r i + ε) * ‖f'‖} := by
      ext ψ; simp only [C_ball, Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm,
        Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun h f' ↦ ((WeakDual.toStrongDual ψ - jY (a i)).le_opNorm f').trans
        (mul_le_mul_of_nonneg_right h (norm_nonneg _)),
        fun h ↦ ContinuousLinearMap.opNorm_le_bound _ (by linarith [hr i]) h⟩
    rw [hC_eq]
    exact isClosed_iInter fun f' ↦ isClosed_le
      (continuous_abs.comp ((WeakDual.eval_continuous f').sub continuous_const)) continuous_const
  have hev_C : ∀ᶠ m in atTop, w m ∈ C_ball := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine (eventually_ge_atTop N).mono fun m hm ↦ ?_
    simp only [C_ball, w, Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm]
    have hi := Set.mem_iInter.mp (hyseq m) i; rw [Metric.mem_closedBall, dist_eq_norm] at hi
    have hdiv : (1 : ℝ) / (m + 1 : ℝ) ≤ ε := by
      have hm1 : (1 / ε : ℝ) < (m + 1 : ℝ) := hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hm)
      rw [div_le_iff₀ (by positivity)]; have h1 := (div_lt_iff₀ hε).mp hm1; linarith
    calc ‖jY (yseq m) - jY (a i)‖
        = ‖NormedSpace.inclusionInDoubleDualLi ℝ (E := Y) (yseq m - a i)‖ := by rw [map_sub]; rfl
      _ = ‖yseq m - a i‖ := (NormedSpace.inclusionInDoubleDualLi ℝ (E := Y)).norm_map _
      _ ≤ r i + ε := by linarith
  have hz_in : z_w ∈ C_ball := by
    rw [← hC_closed.closure_eq, mem_closure_iff_clusterPt]
    exact hz_cluster.mono (Filter.le_principal_iff.mpr hev_C)
  simpa [C_ball, Metric.mem_closedBall, dist_eq_norm] using hz_in

/-- Any subspace `Y ≤ X` with `Y ∈ (GC)` that has `n.X.I.P.` in `X` for all `n : ℕ` is a
central subspace of `X`. -/
theorem isCentralSubspace_of_hasClassGC_of_forall_hasNXIP {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {Y : Submodule ℝ X} (hGC : HasClassGC Y)
    (hNXIP : ∀ n : ℕ, HasNXIP X Y n) :
    IsCentralSubspace X Y := by
  intro n a r hr hx
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact ⟨0, Set.mem_iInter.mpr fun i ↦ Fin.elim0 i⟩
  · have : NeZero n := ⟨hn_pos.ne'⟩
    exact hGC n a r hr (exists_bidual_ball_of_hasNXIP (hNXIP n) a r hr hx)

/-- **Theorem 2.7** (`\label{T3}`, `main.tex` lines 356–365): If `Y ∈ (GC)`, then `Y` is a
restricted central subspace of `X` if and only if `Y` is a central subspace of `X`. -/
theorem theorem_2_7 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Submodule ℝ X} (hGC : HasClassGC Y) :
    IsRestrictedCentralSubspace X Y ↔ IsCentralSubspace X Y := by
  refine ⟨fun hRC n a r hr hx ↦ ?_, fun hC n a r hr hx ↦ hC n a (fun _ ↦ r) (fun _ ↦ hr) hx⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact ⟨0, Set.mem_iInter.mpr fun i ↦ Fin.elim0 i⟩
  · have : NeZero n := ⟨hn_pos.ne'⟩
    have hNXIP : HasNXIP X Y n := lemma_2_4 fun b s hs hb ε hε ↦ by
      obtain ⟨y, hy⟩ := hRC n b s hs hb; rw [Set.mem_iInter] at hy
      exact ⟨y, Set.mem_iInter.mpr fun i ↦ by
        simp only [Metric.mem_closedBall] at hy ⊢; linarith [hy i]⟩
    exact hGC n a r hr (exists_bidual_ball_of_hasNXIP hNXIP a r hr hx)

/-- **Theorem 2.8** (`\label{T9}`, `main.tex` lines 367–374): If `X` admits weighted Chebyshev
centers for all finite tuples in `Y` and `Y` has `n.X.I.P.` in `X` for all `n`, then `Y` is a
central subspace of `X` if and only if `Y ∈ (GC)`. -/
theorem theorem_2_8 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Submodule ℝ X}
    (hW : ∀ (n : ℕ) [NeZero n] (a : Fin n → Y),
      HasTupleWeightedChebyshevCenter X (fun i ↦ (a i : X)))
    (hNXIP : ∀ n : ℕ, HasNXIP X Y n) :
    IsCentralSubspace X Y ↔ HasClassGC Y := by
  refine ⟨fun hC ↦ ?_, fun hGC ↦ ?_⟩
  · rw [hasClassGC_iff_weightedChebyshev]
    intro n _ a ρ hρ
    obtain ⟨x₀, hx₀⟩ := hW n a ρ hρ
    let R₀ := tupleWeightedSup ρ (fun i ↦ ‖x₀ - (a i : X)‖)
    have hR₀_nonneg : 0 ≤ R₀ :=
      (mul_nonneg (hρ 0).le (norm_nonneg _)).trans
        (mul_le_tupleWeightedSup ρ (fun i ↦ ‖x₀ - (a i : X)‖) 0)
    rcases hR₀_nonneg.eq_or_lt with hR₀_zero | hR₀_pos
    · refine ⟨a 0, fun y ↦ ?_⟩
      have h0 : tupleWeightedSup ρ (fun i ↦ ‖a 0 - a i‖) ≤ 0 := by
        rw [tupleWeightedSup_le_iff]; intro i
        have hnorm_eq (k : Fin n) : x₀ = (a k : X) := by
          have hle := (mul_le_tupleWeightedSup ρ (fun j ↦ ‖x₀ - (a j : X)‖) k).trans
            (le_of_eq hR₀_zero.symm)
          exact sub_eq_zero.mp (norm_eq_zero.mp
            (le_antisymm (nonpos_of_mul_nonpos_right hle (hρ k)) (norm_nonneg _)))
        have hdiff : a 0 - a i = 0 :=
          Subtype.ext (sub_eq_zero.mpr ((hnorm_eq 0).symm.trans (hnorm_eq i)))
        simp [hdiff]
      exact h0.trans ((mul_nonneg (hρ 0).le (norm_nonneg _)).trans
        (mul_le_tupleWeightedSup ρ (fun i ↦ ‖y - a i‖) 0))
    · obtain ⟨y₀, hy₀⟩ := hC n a (fun i ↦ R₀ / ρ i) (fun i ↦ div_pos hR₀_pos (hρ i))
        ⟨x₀, Set.mem_iInter.mpr fun i ↦ by
          rw [Metric.mem_closedBall, dist_eq_norm, le_div_iff₀' (hρ i)]
          exact mul_le_tupleWeightedSup ρ (fun j ↦ ‖x₀ - (a j : X)‖) i⟩
      rw [Set.mem_iInter] at hy₀
      refine ⟨y₀, fun y ↦ ((tupleWeightedSup_le_iff _ _).mpr fun i ↦ ?_).trans (hx₀ (y : X))⟩
      have hi := hy₀ i
      rwa [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm, le_div_iff₀' (hρ i)] at hi
  · rw [← theorem_2_7 hGC]
    intro n a r hr ⟨x, hx⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exact ⟨0, Set.mem_iInter.mpr fun i ↦ Fin.elim0 i⟩
    · have : NeZero n := ⟨hn_pos.ne'⟩
      rw [Set.mem_iInter] at hx
      obtain ⟨y₀, hy₀⟩ := ((hasClassGC_iff_weightedChebyshev.mp hGC) n a)
        (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
      let F : Set Y := Set.range a
      have h14 := (theorem_2_6 Y).out 1 4
      have hrad_eq := h14.mp hNXIP F
        (mem_nonemptyFiniteSubsets_iff.mpr ⟨Set.range_nonempty a, Set.finite_range a⟩)
        (weightedSupFun (Subtype.val '' F) (unitWeight (Subtype.val '' F)))
        (continuous_weightedSupFun _) (isMonotoneRadiusFun_weightedSupFun fun _ ↦ by simp)
      have hF'_ne : (Subtype.val '' F : Set X).Nonempty := (Set.range_nonempty a).image _
      have hF'_bdd : Bornology.IsBounded (Subtype.val '' F : Set X) :=
        ((Set.finite_range a).image _).isBounded
      have hrx : chebyshevRadius x (Subtype.val '' F) ≤ r := by
        rw [chebyshevRadius_le_iff hF'_ne hF'_bdd]
        rintro ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩⟩; simpa [Metric.mem_closedBall, dist_eq_norm] using hx i
      have hbdd_univ := bddBelow_radiusFun_image_of_isMonotoneRadiusFun (Set.univ : Set X)
        (isMonotoneRadiusFun_weightedSupFun (ρ := unitWeight (Subtype.val '' F)) fun _ ↦ by simp)
      have hrad_Y_le : restrictedChebyshevRadius (Y : Set X) (Subtype.val '' F) ≤ r := by
        rw [restrictedChebyshevRadius_def, hrad_eq]
        exact (restrictedRadius_le_radiusFun hbdd_univ (Set.mem_univ x)).trans hrx
      refine ⟨y₀, Set.mem_iInter.mpr fun i ↦ ?_⟩
      rw [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm]
      have hy₀_i : ‖(y₀ : X) - (a i : X)‖ ≤
          tupleWeightedSup (fun _ : Fin n ↦ (1 : ℝ)) (fun k ↦ ‖y₀ - a k‖) := by
        simpa using mul_le_tupleWeightedSup (fun _ : Fin n ↦ (1 : ℝ)) (fun k ↦ ‖y₀ - a k‖) i
      refine hy₀_i.trans (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      have hlt : restrictedRadius (Y : Set X) (Subtype.val '' F)
          (weightedSupFun (Subtype.val '' F) (unitWeight (Subtype.val '' F))) < r + ε := by
        rw [← restrictedChebyshevRadius_def]; linarith
      rw [restrictedRadius_def] at hlt
      obtain ⟨_, ⟨y, hyY, rfl⟩, hy_lt⟩ := exists_lt_of_csInf_lt
        (Set.Nonempty.image _ ⟨0, Y.zero_mem⟩) hlt
      have hcy : chebyshevRadius y (Subtype.val '' F) ≤ r + ε := hy_lt.le
      rw [chebyshevRadius_le_iff hF'_ne hF'_bdd] at hcy
      exact (hy₀ ⟨y, hyY⟩).trans ((tupleWeightedSup_le_iff _ _).mpr fun k ↦ by
        simpa using hcy ⟨(a k : X), ⟨a k, ⟨k, rfl⟩, rfl⟩⟩)

/-! ### Theorem 2.9 and Proposition 2.10 (`main.tex` lines 376–395) -/

private lemma norm_one_proj_ac_step {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : X →L[ℝ] X} (hP_idem : P.comp P = P) (hP_norm : ‖P‖ ≤ 1)
    {Z : Submodule ℝ X} (hZ : Z ≤ LinearMap.range P.toLinearMap)
    (p : LinearMap.range P.toLinearMap) (A : Set (Z.comap (LinearMap.range P.toLinearMap).subtype))
    {δ : ℝ} (w : (LinearMap.ker P.toLinearMap ⊔ Z : Submodule ℝ X))
    (hw : ∀ b : Set.image (fun z : Z.comap (LinearMap.range P.toLinearMap).subtype ↦
      (⟨(z.1 : X), Submodule.mem_sup_right z.2⟩ :
        (LinearMap.ker P.toLinearMap ⊔ Z : Submodule ℝ X))) A,
      ‖(w : X) - (b.1 : X)‖ ≤ ‖(p : X) - (b.1 : X)‖ + δ) :
    ∃ z : Z.comap (LinearMap.range P.toLinearMap).subtype,
      ∀ a : A, ‖(z : LinearMap.range P.toLinearMap) - (a.1 : LinearMap.range P.toLinearMap)‖ ≤
        ‖p - (a.1 : LinearMap.range P.toLinearMap)‖ + δ := by
  obtain ⟨y₀, hy₀, z₀, hz₀, hyz⟩ := Submodule.mem_sup.mp w.2
  have hPz₀ : P z₀ = z₀ := by rcases hZ hz₀ with ⟨u, rfl⟩; exact DFunLike.congr_fun hP_idem u
  have hPw : P (w : X) = z₀ := by
    rw [← hyz, map_add, (show P y₀ = 0 from hy₀), hPz₀, zero_add]
  refine ⟨⟨⟨z₀, hZ hz₀⟩, hz₀⟩, fun a ↦ ?_⟩
  have hPa : P (a.1.1 : X) = (a.1.1 : X) := by
    rcases a.1.1.2 with ⟨u, hu⟩; exact hu ▸ DFunLike.congr_fun hP_idem u
  have ha_le := hw ⟨⟨(a.1.1 : X), Submodule.mem_sup_right a.1.2⟩, ⟨a.1, a.2, rfl⟩⟩
  change ‖z₀ - (a.1.1 : X)‖ ≤ ‖(p : X) - (a.1.1 : X)‖ + δ
  calc ‖z₀ - (a.1.1 : X)‖ = ‖P ((w : X) - (a.1.1 : X))‖ := by rw [map_sub, hPw, hPa]
    _ ≤ ‖P‖ * ‖(w : X) - (a.1.1 : X)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖(w : X) - (a.1.1 : X)‖ := mul_le_mul_of_nonneg_right hP_norm (norm_nonneg _)
    _ ≤ ‖(p : X) - (a.1.1 : X)‖ + δ := by rw [one_mul]; exact ha_le

/-- **Theorem 2.9** (exact version, `main.tex` lines 376–388): If `P : X →L[ℝ] X` is a norm-`1`
projection, `Y = ker P`, `Z ≤ range P`, and `Y ⊔ Z` is an `𝒜`-`C`-subspace of `X`, then `Z` is an
`𝒜`-`C`-subspace of `range P`. -/
theorem theorem_2_9 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : X →L[ℝ] X} (hP_idem : P.comp P = P) (hP_norm : ‖P‖ ≤ 1)
    {Z : Submodule ℝ X} (hZ : Z ≤ LinearMap.range P.toLinearMap)
    {𝒜 : Set (Set (LinearMap.ker P.toLinearMap ⊔ Z : Submodule ℝ X))}
    (hYZ : IsACSubspace X (LinearMap.ker P.toLinearMap ⊔ Z : Submodule ℝ X) 𝒜) :
    IsACSubspace (LinearMap.range P.toLinearMap)
      (Z.comap (LinearMap.range P.toLinearMap).subtype)
      {A | Set.image (fun z : Z.comap (LinearMap.range P.toLinearMap).subtype ↦
        (⟨(z.1 : X), Submodule.mem_sup_right z.2⟩ :
          (LinearMap.ker P.toLinearMap ⊔ Z : Submodule ℝ X))) A ∈ 𝒜} := by
  intro p A hA
  obtain ⟨w, hw⟩ := hYZ (p : X) _ hA
  simpa using norm_one_proj_ac_step hP_idem hP_norm hZ p A w (δ := 0) (fun b ↦ by simpa using hw b)

/-- **Theorem 2.9** (almost version, `main.tex` lines 376–388): If `P : X →L[ℝ] X` is a norm-`1`
projection, `Y = ker P`, `Z ≤ range P`, and `Y ⊔ Z` is an almost `𝒜`-`C`-subspace of `X`, then
`Z` is an almost `𝒜`-`C`-subspace of `range P`. -/
theorem theorem_2_9_almost {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : X →L[ℝ] X} (hP_idem : P.comp P = P) (hP_norm : ‖P‖ ≤ 1)
    {Z : Submodule ℝ X} (hZ : Z ≤ LinearMap.range P.toLinearMap)
    {𝒜 : Set (Set (LinearMap.ker P.toLinearMap ⊔ Z : Submodule ℝ X))}
    (hYZ : IsAlmostACSubspace X (LinearMap.ker P.toLinearMap ⊔ Z : Submodule ℝ X) 𝒜) :
    IsAlmostACSubspace (LinearMap.range P.toLinearMap)
      (Z.comap (LinearMap.range P.toLinearMap).subtype)
      {A | Set.image (fun z : Z.comap (LinearMap.range P.toLinearMap).subtype ↦
        (⟨(z.1 : X), Submodule.mem_sup_right z.2⟩ :
          (LinearMap.ker P.toLinearMap ⊔ Z : Submodule ℝ X))) A ∈ 𝒜} := by
  intro p A hA ε hε
  obtain ⟨w, hw⟩ := hYZ (p : X) _ hA ε hε
  exact norm_one_proj_ac_step hP_idem hP_norm hZ p A w hw

private lemma norm_one_proj_image_mem_standard_family {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {P : X →L[ℝ] X} (hP_idem : P.comp P = P)
    {Z : Submodule ℝ X} (hZ : Z ≤ LinearMap.range P.toLinearMap)
    {𝒜_YZ : Set (Set (LinearMap.ker P.toLinearMap ⊔ Z : Submodule ℝ X))}
    {𝒜_Z : Set (Set (Z.comap (LinearMap.range P.toLinearMap).subtype))}
    (h𝒜 : (𝒜_YZ = nonemptyFiniteSubsets _ ∧ 𝒜_Z = nonemptyFiniteSubsets _) ∨
          (𝒜_YZ = nonemptyCompactSubsets _ ∧ 𝒜_Z = nonemptyCompactSubsets _) ∨
          (𝒜_YZ = nonemptyClosedBoundedSubsets _ ∧ 𝒜_Z = nonemptyClosedBoundedSubsets _) ∨
          (𝒜_YZ = Set.univ ∧ 𝒜_Z = Set.univ))
    {A : Set (Z.comap (LinearMap.range P.toLinearMap).subtype)} (hA : A ∈ 𝒜_Z) :
    Set.image (fun z : Z.comap (LinearMap.range P.toLinearMap).subtype ↦
      (⟨(z.1 : X), Submodule.mem_sup_right z.2⟩ :
        (LinearMap.ker P.toLinearMap ⊔ Z : Submodule ℝ X))) A ∈ 𝒜_YZ := by
  let ι : Z.comap (LinearMap.range P.toLinearMap).subtype →
      (LinearMap.ker P.toLinearMap ⊔ Z : Submodule ℝ X) :=
    fun z ↦ ⟨(z.1 : X), Submodule.mem_sup_right z.2⟩
  have hι_isom : Isometry ι := fun _ _ ↦ rfl
  rcases h𝒜 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [mem_nonemptyFiniteSubsets_iff] at hA ⊢
    exact ⟨hA.1.image ι, hA.2.image ι⟩
  · rw [mem_nonemptyCompactSubsets_iff] at hA ⊢
    exact ⟨hA.1.image ι, hA.2.image hι_isom.continuous⟩
  · rw [mem_nonemptyClosedBoundedSubsets_iff] at hA ⊢
    have hrange_eq : Set.range ι =
        {w : (LinearMap.ker P.toLinearMap ⊔ Z : Submodule ℝ X) | P (w : X) = (w : X)} := by
      ext w
      constructor
      · rintro ⟨z, rfl⟩
        change P (z.1 : X) = (z.1 : X)
        rcases z.1.2 with ⟨u, hu⟩
        rw [← hu]
        exact DFunLike.congr_fun hP_idem u
      · intro hPw
        obtain ⟨y₀, hy₀, z₀, hz₀, hyz⟩ := Submodule.mem_sup.mp w.2
        have hPz₀ : P z₀ = z₀ := by
          rcases hZ hz₀ with ⟨u, rfl⟩
          exact DFunLike.congr_fun hP_idem u
        have hw_eq : (w : X) = z₀ := by
          rw [← hPw, ← hyz, map_add, (show P y₀ = 0 from hy₀), hPz₀, zero_add]
        exact ⟨⟨⟨z₀, hZ hz₀⟩, hz₀⟩, Subtype.ext hw_eq.symm⟩
    have hrange_closed : IsClosed (Set.range ι) := by
      rw [hrange_eq]
      exact isClosed_eq (P.continuous.comp continuous_subtype_val) continuous_subtype_val
    have hι_closed : Topology.IsClosedEmbedding ι := ⟨hι_isom.isEmbedding, hrange_closed⟩
    exact ⟨hA.1.image ι, hι_closed.isClosed_iff_image_isClosed.mp hA.2.1,
      hι_isom.lipschitzWith.isBounded_image hA.2.2⟩
  · exact Set.mem_univ _

/-- **Theorem 2.9** (exact version for the four standard families `ℱ, 𝒦, ℬ, 𝒫`,
`main.tex` lines 376–388): If `P : X →L[ℝ] X` is a norm-`1` projection, `Y = ker P`,
`Z ≤ range P`, and `Y ⊔ Z` is an `𝒜(Y ⊔ Z)`-`C`-subspace of `X` for `𝒜` among `ℱ`, `𝒦`, `ℬ`,
or `𝒫`, then `Z` is an `𝒜(Z)`-`C`-subspace of `range P`. -/
theorem theorem_2_9_standard_families {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : X →L[ℝ] X} (hP_idem : P.comp P = P) (hP_norm : ‖P‖ ≤ 1)
    {Z : Submodule ℝ X} (hZ : Z ≤ LinearMap.range P.toLinearMap)
    {𝒜_YZ : Set (Set (LinearMap.ker P.toLinearMap ⊔ Z : Submodule ℝ X))}
    {𝒜_Z : Set (Set (Z.comap (LinearMap.range P.toLinearMap).subtype))}
    (h𝒜 : (𝒜_YZ = nonemptyFiniteSubsets _ ∧ 𝒜_Z = nonemptyFiniteSubsets _) ∨
          (𝒜_YZ = nonemptyCompactSubsets _ ∧ 𝒜_Z = nonemptyCompactSubsets _) ∨
          (𝒜_YZ = nonemptyClosedBoundedSubsets _ ∧ 𝒜_Z = nonemptyClosedBoundedSubsets _) ∨
          (𝒜_YZ = Set.univ ∧ 𝒜_Z = Set.univ))
    (hYZ : IsACSubspace X (LinearMap.ker P.toLinearMap ⊔ Z : Submodule ℝ X) 𝒜_YZ) :
    IsACSubspace (LinearMap.range P.toLinearMap)
      (Z.comap (LinearMap.range P.toLinearMap).subtype) 𝒜_Z := fun p A hA ↦
  theorem_2_9 hP_idem hP_norm hZ hYZ p A
    (norm_one_proj_image_mem_standard_family hP_idem hZ h𝒜 hA)

/-- **Theorem 2.9** (almost version for the four standard families `ℱ, 𝒦, ℬ, 𝒫`,
`main.tex` lines 376–388): If `P : X →L[ℝ] X` is a norm-`1` projection, `Y = ker P`,
`Z ≤ range P`, and `Y ⊔ Z` is an almost `𝒜(Y ⊔ Z)`-`C`-subspace of `X` for `𝒜` among `ℱ`, `𝒦`,
`ℬ`, or `𝒫`, then `Z` is an almost `𝒜(Z)`-`C`-subspace of `range P`. -/
theorem theorem_2_9_almost_standard_families {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : X →L[ℝ] X} (hP_idem : P.comp P = P) (hP_norm : ‖P‖ ≤ 1)
    {Z : Submodule ℝ X} (hZ : Z ≤ LinearMap.range P.toLinearMap)
    {𝒜_YZ : Set (Set (LinearMap.ker P.toLinearMap ⊔ Z : Submodule ℝ X))}
    {𝒜_Z : Set (Set (Z.comap (LinearMap.range P.toLinearMap).subtype))}
    (h𝒜 : (𝒜_YZ = nonemptyFiniteSubsets _ ∧ 𝒜_Z = nonemptyFiniteSubsets _) ∨
          (𝒜_YZ = nonemptyCompactSubsets _ ∧ 𝒜_Z = nonemptyCompactSubsets _) ∨
          (𝒜_YZ = nonemptyClosedBoundedSubsets _ ∧ 𝒜_Z = nonemptyClosedBoundedSubsets _) ∨
          (𝒜_YZ = Set.univ ∧ 𝒜_Z = Set.univ))
    (hYZ : IsAlmostACSubspace X (LinearMap.ker P.toLinearMap ⊔ Z : Submodule ℝ X) 𝒜_YZ) :
    IsAlmostACSubspace (LinearMap.range P.toLinearMap)
      (Z.comap (LinearMap.range P.toLinearMap).subtype) 𝒜_Z := fun p A hA ε hε ↦
  theorem_2_9_almost hP_idem hP_norm hZ hYZ p A
    (norm_one_proj_image_mem_standard_family hP_idem hZ h𝒜 hA) ε hε

private lemma exists_dual_rep_norm_lt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) (f : StrongDual ℝ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : StrongDual ℝ X,
      g - f ∈ Y.orthogonalBilin (topDualPairing ℝ X).flip ∧ ‖g‖ < ‖f.comp Y.subtypeL‖ + ε := by
  let Y_perp := Y.orthogonalBilin (topDualPairing ℝ X).flip
  have hq_norm : ‖(Submodule.Quotient.mk f : StrongDual ℝ X ⧸ Y_perp)‖ = ‖f.comp Y.subtypeL‖ := by
    rw [← Y.quotientAnnihilatorEquivDual_symm_comp_subtypeL f]
    exact Y.quotientAnnihilatorEquivDual.symm.norm_map _
  obtain ⟨g, hgf, hg_lt⟩ :=
    Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk f : StrongDual ℝ X ⧸ Y_perp) hε
  exact ⟨g, (Submodule.Quotient.eq _).mp hgf, hq_norm ▸ hg_lt⟩

private lemma exists_bidual_domination_of_isMIdeal {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {Y : Submodule ℝ X} (hY : Y.IsMIdeal) (x : X) :
    ∃ ψ : StrongDual ℝ (StrongDual ℝ Y),
      ∀ a : Y, ‖ψ - NormedSpace.inclusionInDoubleDual ℝ Y a‖ ≤ ‖x - (a : X)‖ := by
  let Y_perp := Y.orthogonalBilin (topDualPairing ℝ X).flip
  rw [Submodule.isMIdeal_iff] at hY
  obtain ⟨_, hLs⟩ := hY
  rw [Submodule.isLSummand_iff] at hLs
  obtain ⟨Q, hQL, hQr⟩ := hLs
  let Q' : StrongDual ℝ (StrongDual ℝ X) →L[ℝ] StrongDual ℝ (StrongDual ℝ X) :=
    ContinuousLinearMap.precomp ℝ Q
  let jX := NormedSpace.inclusionInDoubleDual ℝ X
  let jY := NormedSpace.inclusionInDoubleDual ℝ Y
  let Φ : StrongDual ℝ (StrongDual ℝ X) := (1 - Q') (jX x)
  have hQ_ann (f : StrongDual ℝ X) (hf : f ∈ Y_perp) : Q f = f := by
    have hmem : f ∈ LinearMap.range Q.toLinearMap := hQr.symm ▸ hf
    rcases hmem with ⟨g, rfl⟩; exact DFunLike.congr_fun hQL.mul_self g
  have hΦ_ker : Y_perp ≤ LinearMap.ker Φ.toLinearMap := by
    intro f hf; change f x - (Q f) x = 0; rw [hQ_ann f hf, sub_self]
  let L_lin : StrongDual ℝ Y →ₗ[ℝ] ℝ :=
    (Y_perp.liftQ Φ.toLinearMap hΦ_ker).comp
      Y.quotientAnnihilatorEquivDual.symm.toLinearEquiv.toLinearMap
  have hL_comp (f : StrongDual ℝ X) : L_lin (f.comp Y.subtypeL) = Φ f := by simp [L_lin]
  let ψ : StrongDual ℝ (StrongDual ℝ Y) :=
    L_lin.mkContinuous ‖Φ‖ fun y' ↦ by
      obtain ⟨f, rfl⟩ := Y.surjective_precomp_subtypeL y'
      change |L_lin (f.comp Y.subtypeL)| ≤ ‖Φ‖ * ‖f.comp Y.subtypeL‖
      rw [hL_comp f]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hε' : 0 < ε / (‖Φ‖ + 1) := div_pos hε (by positivity)
      obtain ⟨g, hdiff, hg_lt⟩ := exists_dual_rep_norm_lt Y f hε'
      have hΦg : Φ g = Φ f := sub_eq_zero.mp (map_sub Φ g f ▸ hΦ_ker hdiff)
      rw [← hΦg]
      calc |Φ g| ≤ ‖Φ‖ * ‖g‖ := Φ.le_opNorm g
        _ ≤ ‖Φ‖ * (‖f.comp Y.subtypeL‖ + ε / (‖Φ‖ + 1)) :=
            mul_le_mul_of_nonneg_left hg_lt.le (norm_nonneg _)
        _ ≤ ‖Φ‖ * ‖f.comp Y.subtypeL‖ + ε := by
            rw [mul_add, add_le_add_iff_left, mul_div_assoc']
            exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [norm_nonneg Φ])
  refine ⟨ψ, fun a ↦ ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y' ↦ ?_⟩
  obtain ⟨f, rfl⟩ := Y.surjective_precomp_subtypeL y'
  have hQa (h : StrongDual ℝ X) : (Q h) (a : X) = 0 := by
    have hmem : Q h ∈ LinearMap.range Q.toLinearMap := ⟨h, rfl⟩
    rw [hQr] at hmem
    exact Submodule.mem_orthogonalBilin.mp hmem (a : X) a.2
  have heval (h : StrongDual ℝ X) :
      (ψ - jY a) (h.comp Y.subtypeL) = ((1 - Q') (jX (x - (a : X)))) h := by
    rw [sub_apply]
    change L_lin (h.comp Y.subtypeL) - jY a (h.comp Y.subtypeL) = _
    rw [hL_comp h]
    dsimp only [Φ, Q', jX, jY]
    rw [map_sub, map_sub, sub_apply, sub_apply, ContinuousLinearMap.precomp_apply]
    change ((1 - ContinuousLinearMap.precomp ℝ Q) (NormedSpace.inclusionInDoubleDual ℝ X x)) h -
      h (a : X) =
      ((1 - ContinuousLinearMap.precomp ℝ Q) (NormedSpace.inclusionInDoubleDual ℝ X x)) h -
      (h (a : X) - (Q h) (a : X))
    rw [hQa h, sub_zero]
  change |(ψ - jY a) (f.comp Y.subtypeL)| ≤ ‖x - (a : X)‖ * ‖f.comp Y.subtypeL‖
  rw [heval f]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε' : 0 < ε / (‖x - (a : X)‖ + 1) := div_pos hε (by positivity)
  obtain ⟨g, hdiff, hg_lt⟩ := exists_dual_rep_norm_lt Y f hε'
  have hres : g.comp Y.subtypeL = f.comp Y.subtypeL := by
    ext y; simpa [sub_eq_zero] using Submodule.mem_orthogonalBilin.mp hdiff (y : X) y.2
  have heval_g : ((1 - Q') (jX (x - (a : X)))) f = ((1 - Q') (jX (x - (a : X)))) g := by
    rw [← heval f, ← hres, heval g]
  rw [heval_g, ← Real.norm_eq_abs]
  have h1Q_le : ‖(1 - Q') (jX (x - (a : X)))‖ ≤ ‖x - (a : X)‖ :=
    (hQL.precomp.one_sub.norm_smul_le _).trans_eq
      ((NormedSpace.inclusionInDoubleDualLi ℝ (E := X)).norm_map _)
  calc ‖((1 - Q') (jX (x - (a : X)))) g‖
      ≤ ‖(1 - Q') (jX (x - (a : X)))‖ * ‖g‖ := ContinuousLinearMap.le_opNorm _ g
    _ ≤ ‖x - (a : X)‖ * (‖f.comp Y.subtypeL‖ + ε / (‖x - (a : X)‖ + 1)) :=
        mul_le_mul h1Q_le hg_lt.le (norm_nonneg _) (norm_nonneg _)
    _ ≤ ‖x - (a : X)‖ * ‖f.comp Y.subtypeL‖ + ε := by
        rw [mul_add, add_le_add_iff_left, mul_div_assoc']
        exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [norm_nonneg (x - (a : X))])

private lemma mIdeal_ac_step {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Z Y : Submodule ℝ X} (hZY : Z ≤ Y) (hY : Y.IsMIdeal)
    (x : X) (A : Set Z) {δ₁ δ₂ : ℝ}
    (hY_step : ∀ ψ : StrongDual ℝ (StrongDual ℝ Y),
      ∃ y₀ : Y, ∀ a : A,
        ‖NormedSpace.inclusionInDoubleDual ℝ Y y₀ -
          NormedSpace.inclusionInDoubleDual ℝ Y ⟨(a.1 : X), hZY a.1.2⟩‖ ≤
          ‖ψ - NormedSpace.inclusionInDoubleDual ℝ Y ⟨(a.1 : X), hZY a.1.2⟩‖ + δ₁)
    (hZ_step : ∀ y₀ : Y,
      ∃ z₀ : Z.comap Y.subtype, ∀ a : A,
        ‖(z₀ : Y) - ⟨(a.1 : X), hZY a.1.2⟩‖ ≤ ‖y₀ - ⟨(a.1 : X), hZY a.1.2⟩‖ + δ₂) :
    ∃ z : Z, ∀ a : A, ‖(z : X) - (a.1 : X)‖ ≤ ‖x - (a.1 : X)‖ + (δ₁ + δ₂) := by
  obtain ⟨ψ, hψ⟩ := exists_bidual_domination_of_isMIdeal hY x
  obtain ⟨y₀, hy₀⟩ := hY_step ψ
  obtain ⟨z₀, hz₀⟩ := hZ_step y₀
  refine ⟨⟨(z₀.1 : X), z₀.2⟩, fun a ↦ ?_⟩
  let jY := NormedSpace.inclusionInDoubleDual ℝ Y
  have hnorm_Y : ‖y₀ - ⟨(a.1 : X), hZY a.1.2⟩‖ =
      ‖jY y₀ - jY ⟨(a.1 : X), hZY a.1.2⟩‖ := by
    calc ‖y₀ - ⟨(a.1 : X), hZY a.1.2⟩‖
        = ‖NormedSpace.inclusionInDoubleDualLi ℝ (E := Y) (y₀ - ⟨(a.1 : X), hZY a.1.2⟩)‖ :=
            ((NormedSpace.inclusionInDoubleDualLi ℝ (E := Y)).norm_map _).symm
      _ = ‖jY y₀ - jY ⟨(a.1 : X), hZY a.1.2⟩‖ := by rw [map_sub]; rfl
  have hzy : ‖(z₀.1 : X) - (a.1 : X)‖ = ‖(z₀ : Y) - ⟨(a.1 : X), hZY a.1.2⟩‖ := rfl
  have h1 := hz₀ a
  have h2 := hnorm_Y ▸ hy₀ a
  have h3 := hψ ⟨(a.1 : X), hZY a.1.2⟩
  change ‖(z₀.1 : X) - (a.1 : X)‖ ≤ ‖x - (a.1 : X)‖ + (δ₁ + δ₂)
  linarith

/-- **Proposition 2.10** (exact version, `main.tex` lines 390–395): Let `Z ≤ Y` be subspaces of
`X` such that `Y` is an $M$-ideal in `X`. If `Z` is an `𝒜`-`C`-subspace of `Y` and `Y` has
`𝒜`-IP, then `Z` is an `𝒜`-`C`-subspace of `X`. -/
theorem proposition_2_10 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Z Y : Submodule ℝ X} (hZY : Z ≤ Y) (hY : Y.IsMIdeal)
    {𝒜_Z : Set (Set (Z.comap Y.subtype))} {𝒜_Y : Set (Set Y)}
    (hZ_AC : IsACSubspace Y (Z.comap Y.subtype) 𝒜_Z) (hY_IP : HasAIP Y 𝒜_Y) :
    IsACSubspace X Z {A : Set Z |
      Set.image (fun z : Z ↦ (⟨⟨(z : X), hZY z.2⟩, z.2⟩ : Z.comap Y.subtype)) A ∈ 𝒜_Z ∧
      Set.image (fun z : Z ↦ (⟨(z : X), hZY z.2⟩ : Y)) A ∈ 𝒜_Y} := by
  intro x A ⟨hAZ, hAY⟩
  simpa using mIdeal_ac_step hZY hY x A (δ₁ := 0) (δ₂ := 0)
    (fun ψ ↦ by
      obtain ⟨⟨_, ⟨y₀, rfl⟩⟩, hy₀⟩ := hY_IP ψ _ ⟨_, hAY, rfl⟩
      exact ⟨y₀, fun a ↦ by simpa using hy₀ ⟨⟨_, ⟨_, rfl⟩⟩, ⟨_, ⟨a.1, a.2, rfl⟩, rfl⟩⟩⟩)
    (fun y₀ ↦ by
      obtain ⟨z₀, hz₀⟩ := hZ_AC y₀ _ hAZ
      exact ⟨z₀, fun a ↦ by simpa using hz₀ ⟨⟨⟨(a.1 : X), hZY a.1.2⟩, a.1.2⟩, ⟨a.1, a.2, rfl⟩⟩⟩)

/-- **Proposition 2.10** (almost version, `main.tex` lines 390–395): Let `Z ≤ Y` be subspaces of
`X` such that `Y` is an $M$-ideal in `X`. If `Z` is an almost `𝒜`-`C`-subspace of `Y` and `Y` has
almost `𝒜`-IP, then `Z` is an almost `𝒜`-`C`-subspace of `X`. -/
theorem proposition_2_10_almost {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Z Y : Submodule ℝ X} (hZY : Z ≤ Y) (hY : Y.IsMIdeal)
    {𝒜_Z : Set (Set (Z.comap Y.subtype))} {𝒜_Y : Set (Set Y)}
    (hZ_AC : IsAlmostACSubspace Y (Z.comap Y.subtype) 𝒜_Z) (hY_IP : HasAlmostAIP Y 𝒜_Y) :
    IsAlmostACSubspace X Z {A : Set Z |
      Set.image (fun z : Z ↦ (⟨⟨(z : X), hZY z.2⟩, z.2⟩ : Z.comap Y.subtype)) A ∈ 𝒜_Z ∧
      Set.image (fun z : Z ↦ (⟨(z : X), hZY z.2⟩ : Y)) A ∈ 𝒜_Y} := by
  intro x A ⟨hAZ, hAY⟩ ε hε
  simpa [add_halves] using mIdeal_ac_step hZY hY x A (δ₁ := ε / 2) (δ₂ := ε / 2)
    (fun ψ ↦ by
      obtain ⟨⟨_, ⟨y₀, rfl⟩⟩, hy₀⟩ := hY_IP ψ _ ⟨_, hAY, rfl⟩ (ε / 2) (half_pos hε)
      exact ⟨y₀, fun a ↦ hy₀ ⟨⟨_, ⟨_, rfl⟩⟩, ⟨_, ⟨a.1, a.2, rfl⟩, rfl⟩⟩⟩)
    (fun y₀ ↦ by
      obtain ⟨z₀, hz₀⟩ := hZ_AC y₀ _ hAZ (ε / 2) (half_pos hε)
      exact ⟨z₀, fun a ↦ hz₀ ⟨⟨⟨(a.1 : X), hZY a.1.2⟩, a.1.2⟩, ⟨a.1, a.2, rfl⟩⟩⟩)

private lemma mIdeal_image_mem_standard_family {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Z Y : Submodule ℝ X} (hZY : Z ≤ Y) (hZ_closed : IsClosed (Z : Set X))
    {𝒜_Z : Set (Set (Z.comap Y.subtype))} {𝒜_Y : Set (Set Y)} {𝒜_Z' : Set (Set Z)}
    (h𝒜 : (𝒜_Z = nonemptyFiniteSubsets _ ∧ 𝒜_Y = nonemptyFiniteSubsets _ ∧
            𝒜_Z' = nonemptyFiniteSubsets _) ∨
          (𝒜_Z = nonemptyCompactSubsets _ ∧ 𝒜_Y = nonemptyCompactSubsets _ ∧
            𝒜_Z' = nonemptyCompactSubsets _) ∨
          (𝒜_Z = nonemptyClosedBoundedSubsets _ ∧ 𝒜_Y = nonemptyClosedBoundedSubsets _ ∧
            𝒜_Z' = nonemptyClosedBoundedSubsets _) ∨
          (𝒜_Z = Set.univ ∧ 𝒜_Y = Set.univ ∧ 𝒜_Z' = Set.univ))
    {A : Set Z} (hA : A ∈ 𝒜_Z') :
    Set.image (fun z : Z ↦ (⟨⟨(z : X), hZY z.2⟩, z.2⟩ : Z.comap Y.subtype)) A ∈ 𝒜_Z ∧
    Set.image (fun z : Z ↦ (⟨(z : X), hZY z.2⟩ : Y)) A ∈ 𝒜_Y := by
  let ι₁ : Z → Z.comap Y.subtype := fun z ↦ ⟨⟨(z : X), hZY z.2⟩, z.2⟩
  let ι₂ : Z → Y := fun z ↦ ⟨(z : X), hZY z.2⟩
  have hι₁_isom : Isometry ι₁ := fun _ _ ↦ rfl
  have hι₂_isom : Isometry ι₂ := fun _ _ ↦ rfl
  rcases h𝒜 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rw [mem_nonemptyFiniteSubsets_iff] at hA
    rw [mem_nonemptyFiniteSubsets_iff, mem_nonemptyFiniteSubsets_iff]
    exact ⟨⟨hA.1.image ι₁, hA.2.image ι₁⟩, ⟨hA.1.image ι₂, hA.2.image ι₂⟩⟩
  · rw [mem_nonemptyCompactSubsets_iff] at hA
    rw [mem_nonemptyCompactSubsets_iff, mem_nonemptyCompactSubsets_iff]
    exact ⟨⟨hA.1.image ι₁, hA.2.image hι₁_isom.continuous⟩,
      ⟨hA.1.image ι₂, hA.2.image hι₂_isom.continuous⟩⟩
  · rw [mem_nonemptyClosedBoundedSubsets_iff] at hA
    rw [mem_nonemptyClosedBoundedSubsets_iff, mem_nonemptyClosedBoundedSubsets_iff]
    have hι₁_range : Set.range ι₁ = Set.univ := by
      ext w
      exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ⟨⟨(w.1 : X), w.2⟩, rfl⟩⟩
    have hι₁_closed : Topology.IsClosedEmbedding ι₁ :=
      ⟨hι₁_isom.isEmbedding, hι₁_range ▸ isClosed_univ⟩
    have hι₂_range : Set.range ι₂ = (Z.comap Y.subtype : Set Y) := by
      ext y
      exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ z.2, fun hy ↦ ⟨⟨(y : X), hy⟩, rfl⟩⟩
    have hι₂_closed : Topology.IsClosedEmbedding ι₂ :=
      ⟨hι₂_isom.isEmbedding, hι₂_range ▸ hZ_closed.preimage continuous_subtype_val⟩
    exact ⟨⟨hA.1.image ι₁, hι₁_closed.isClosed_iff_image_isClosed.mp hA.2.1,
        hι₁_isom.lipschitzWith.isBounded_image hA.2.2⟩,
      ⟨hA.1.image ι₂, hι₂_closed.isClosed_iff_image_isClosed.mp hA.2.1,
        hι₂_isom.lipschitzWith.isBounded_image hA.2.2⟩⟩
  · exact ⟨Set.mem_univ _, Set.mem_univ _⟩

/-- **Proposition 2.10** (exact version for the four standard families `ℱ, 𝒦, ℬ, 𝒫`,
`main.tex` lines 390–395): Let `Z ≤ Y` be subspaces of `X` with `Z` closed and `Y` an $M$-ideal
in `X`. If `Z` is an `𝒜(Z)`-`C`-subspace of `Y` and `Y` has `𝒜(Y)`-IP for `𝒜` among `ℱ`, `𝒦`,
`ℬ`, or `𝒫`, then `Z` is an `𝒜(Z)`-`C`-subspace of `X`. -/
theorem proposition_2_10_standard_families {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Z Y : Submodule ℝ X} (hZY : Z ≤ Y) (hZ_closed : IsClosed (Z : Set X)) (hY : Y.IsMIdeal)
    {𝒜_Z : Set (Set (Z.comap Y.subtype))} {𝒜_Y : Set (Set Y)} {𝒜_Z' : Set (Set Z)}
    (h𝒜 : (𝒜_Z = nonemptyFiniteSubsets _ ∧ 𝒜_Y = nonemptyFiniteSubsets _ ∧
            𝒜_Z' = nonemptyFiniteSubsets _) ∨
          (𝒜_Z = nonemptyCompactSubsets _ ∧ 𝒜_Y = nonemptyCompactSubsets _ ∧
            𝒜_Z' = nonemptyCompactSubsets _) ∨
          (𝒜_Z = nonemptyClosedBoundedSubsets _ ∧ 𝒜_Y = nonemptyClosedBoundedSubsets _ ∧
            𝒜_Z' = nonemptyClosedBoundedSubsets _) ∨
          (𝒜_Z = Set.univ ∧ 𝒜_Y = Set.univ ∧ 𝒜_Z' = Set.univ))
    (hZ_AC : IsACSubspace Y (Z.comap Y.subtype) 𝒜_Z) (hY_IP : HasAIP Y 𝒜_Y) :
    IsACSubspace X Z 𝒜_Z' := fun x A hA ↦
  proposition_2_10 hZY hY hZ_AC hY_IP x A
    (mIdeal_image_mem_standard_family hZY hZ_closed h𝒜 hA)

/-- **Proposition 2.10** (almost version for the four standard families `ℱ, 𝒦, ℬ, 𝒫`,
`main.tex` lines 390–395): Let `Z ≤ Y` be subspaces of `X` with `Z` closed and `Y` an $M$-ideal
in `X`. If `Z` is an almost `𝒜(Z)`-`C`-subspace of `Y` and `Y` has almost `𝒜(Y)`-IP for `𝒜` among
`ℱ`, `𝒦`, `ℬ`, or `𝒫`, then `Z` is an almost `𝒜(Z)`-`C`-subspace of `X`. -/
theorem proposition_2_10_almost_standard_families {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {Z Y : Submodule ℝ X} (hZY : Z ≤ Y) (hZ_closed : IsClosed (Z : Set X))
    (hY : Y.IsMIdeal)
    {𝒜_Z : Set (Set (Z.comap Y.subtype))} {𝒜_Y : Set (Set Y)} {𝒜_Z' : Set (Set Z)}
    (h𝒜 : (𝒜_Z = nonemptyFiniteSubsets _ ∧ 𝒜_Y = nonemptyFiniteSubsets _ ∧
            𝒜_Z' = nonemptyFiniteSubsets _) ∨
          (𝒜_Z = nonemptyCompactSubsets _ ∧ 𝒜_Y = nonemptyCompactSubsets _ ∧
            𝒜_Z' = nonemptyCompactSubsets _) ∨
          (𝒜_Z = nonemptyClosedBoundedSubsets _ ∧ 𝒜_Y = nonemptyClosedBoundedSubsets _ ∧
            𝒜_Z' = nonemptyClosedBoundedSubsets _) ∨
          (𝒜_Z = Set.univ ∧ 𝒜_Y = Set.univ ∧ 𝒜_Z' = Set.univ))
    (hZ_AC : IsAlmostACSubspace Y (Z.comap Y.subtype) 𝒜_Z) (hY_IP : HasAlmostAIP Y 𝒜_Y) :
    IsAlmostACSubspace X Z 𝒜_Z' := fun x A hA ε hε ↦
  proposition_2_10_almost hZY hY hZ_AC hY_IP x A
    (mIdeal_image_mem_standard_family hZY hZ_closed h𝒜 hA) ε hε

/-! ### Tuple-Weight Reduction and Subsection 1.3 `wrcp` Observations (`main.tex` line 229) -/

/-- Weight on `Set.range b` obtained by taking the supremum over repeated indices of
`b : Fin n → α`. -/
@[expose] noncomputable def rangeTupleWeight {α : Type*} {n : ℕ} [NeZero n] (b : Fin n → α)
    (ρ : Fin n → ℝ) : lp (fun _ : Set.range b ↦ ℝ) ⊤ :=
  ⟨fun t ↦ sSup (Set.range fun j : {i : Fin n // b i = t.1} ↦ ρ j.1),
    memℓp_infty ⟨Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |ρ j|), by
      rintro _ ⟨t, rfl⟩
      dsimp only
      rcases t.2 with ⟨i, hi⟩
      have : Nonempty {j : Fin n // b j = t.1} := ⟨⟨i, hi⟩⟩
      have hfin : (Set.range fun j : {j : Fin n // b j = t.1} ↦ ρ j.1).Finite :=
        Set.finite_range _
      have hbd_up : sSup (Set.range fun j : {j : Fin n // b j = t.1} ↦ ρ j.1) ≤
          Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |ρ k|) :=
        csSup_le (Set.range_nonempty _) fun _ ⟨j, hj⟩ ↦
          hj ▸ (le_abs_self _).trans (Finset.le_sup' (fun k ↦ |ρ k|) (Finset.mem_univ j.1))
      have hbd_lo : -(Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |ρ k|)) ≤
          sSup (Set.range fun j : {j : Fin n // b j = t.1} ↦ ρ j.1) :=
        le_csSup_of_le hfin.bddAbove ⟨⟨i, hi⟩, rfl⟩
          (neg_le.mp ((neg_le_abs _).trans
            (Finset.le_sup' (fun k ↦ |ρ k|) (Finset.mem_univ i))))
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨hbd_lo, hbd_up⟩⟩⟩

@[simp]
theorem rangeTupleWeight_apply {α : Type*} {n : ℕ} [NeZero n] (b : Fin n → α) (ρ : Fin n → ℝ)
    (t : Set.range b) :
    rangeTupleWeight b ρ t = sSup (Set.range fun j : {i : Fin n // b i = t.1} ↦ ρ j.1) := rfl

/-- If `c ≤ ρ i` for all `i`, then `c ≤ rangeTupleWeight b ρ t` for all `t`. -/
theorem le_rangeTupleWeight {α : Type*} {n : ℕ} [NeZero n] (b : Fin n → α) (ρ : Fin n → ℝ)
    {c : ℝ} (hc : ∀ i, c ≤ ρ i) (t : Set.range b) :
    c ≤ rangeTupleWeight b ρ t := by
  rcases t.2 with ⟨i, hi⟩
  exact (hc i).trans (le_csSup (Set.finite_range _).bddAbove ⟨⟨i, hi⟩, rfl⟩)

/-- For nonnegative weights `ρ : Fin n → ℝ`, the tuple weighted radius equals the weighted
radius on `Set.range b` with weight `rangeTupleWeight b ρ`. -/
theorem tupleWeightedSup_eq_weightedRadius_range {α : Type*} [NormedAddCommGroup α] {n : ℕ}
    [NeZero n] (b : Fin n → α) {ρ : Fin n → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (z : α) :
    tupleWeightedSup ρ (fun i ↦ ‖z - b i‖) = weightedRadius (rangeTupleWeight b ρ) z := by
  have hF_bdd : Bornology.IsBounded (Set.range b) := (Set.finite_range b).isBounded
  rw [weightedRadius_def, radiusFun_def, weightedSupFun_apply]
  refine le_antisymm ?_ ?_
  · rw [tupleWeightedSup_le_iff]
    intro i
    have hdist_i : distProfile z (Set.range b) ⟨b i, ⟨i, rfl⟩⟩ = ‖z - b i‖ :=
      distProfile_apply hF_bdd ⟨b i, ⟨i, rfl⟩⟩
    rw [← hdist_i]
    have hub : BddAbove (Set.range fun t : Set.range b ↦
        rangeTupleWeight b ρ t * distProfile z (Set.range b) t) :=
      ⟨‖rangeTupleWeight b ρ‖ *
          (‖z‖ + Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖b j‖), by
        rintro _ ⟨t, rfl⟩
        dsimp only
        rcases t.2 with ⟨j, hj⟩
        have h1 : rangeTupleWeight b ρ t ≤ ‖rangeTupleWeight b ρ‖ :=
          (le_abs_self _).trans
            (lp.norm_apply_le_norm (p := ⊤) ENNReal.top_ne_zero (rangeTupleWeight b ρ) t)
        have h2 : distProfile z (Set.range b) t ≤
            ‖z‖ + Finset.univ.sup' Finset.univ_nonempty fun k ↦ ‖b k‖ := by
          rw [distProfile_apply hF_bdd t, ← hj]
          exact (norm_sub_le _ _).trans
            (add_le_add le_rfl (Finset.le_sup' (fun k ↦ ‖b k‖) (Finset.mem_univ j)))
        exact mul_le_mul h1 h2 (distProfile_nonneg z (Set.range b) t) (norm_nonneg _)⟩
    have h_term_i : rangeTupleWeight b ρ ⟨b i, ⟨i, rfl⟩⟩ *
        distProfile z (Set.range b) ⟨b i, ⟨i, rfl⟩⟩ ≤
        sSup (Set.range fun t : Set.range b ↦
          rangeTupleWeight b ρ t * distProfile z (Set.range b) t) :=
      le_csSup hub (Set.mem_range_self (⟨b i, ⟨i, rfl⟩⟩ : Set.range b))
    exact (mul_le_mul_of_nonneg_right
      (le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self (⟨i, rfl⟩ : {j // b j = b i})))
      (distProfile_nonneg z (Set.range b) ⟨b i, ⟨i, rfl⟩⟩)).trans h_term_i
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    dsimp only
    rw [distProfile_apply hF_bdd t]
    rcases t.2 with ⟨i₁, hi₁⟩
    have : Nonempty {j : Fin n // b j = t.1} := ⟨⟨i₁, hi₁⟩⟩
    have hmul_eq : rangeTupleWeight b ρ t * ‖z - t.1‖ =
        sSup (Set.range fun j : {j : Fin n // b j = t.1} ↦ ρ j.1 * ‖z - b j.1‖) := by
      refine le_antisymm ?_ (csSup_le (Set.range_nonempty _) ?_)
      · by_cases h0 : ‖z - t.1‖ = 0
        · rw [h0, mul_zero]
          exact Real.sSup_nonneg
            (by rintro _ ⟨⟨j, _⟩, rfl⟩; exact mul_nonneg (hρ j) (norm_nonneg _))
        · have hpos : 0 < ‖z - t.1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
          rw [← le_div_iff₀ hpos]
          refine csSup_le (Set.range_nonempty _) ?_
          rintro _ ⟨⟨j, hj⟩, rfl⟩
          dsimp only
          have hterm : ρ j * ‖z - b j‖ = ρ j * ‖z - t.1‖ := by rw [hj]
          rw [le_div_iff₀ hpos, ← hterm]
          exact le_csSup (Set.finite_range _).bddAbove ⟨⟨j, hj⟩, rfl⟩
      · rintro _ ⟨⟨j, hj⟩, rfl⟩
        dsimp only
        have hterm : ρ j * ‖z - b j‖ = ρ j * ‖z - t.1‖ := by rw [hj]
        rw [hterm]
        exact mul_le_mul_of_nonneg_right
          (le_csSup (Set.finite_range _).bddAbove ⟨⟨j, hj⟩, rfl⟩) (norm_nonneg _)
    rw [hmul_eq]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨⟨j, _⟩, rfl⟩
    exact mul_le_tupleWeightedSup ρ (fun k ↦ ‖z - b k‖) j

/-- **Subsection 1.3 observation** (`main.tex` line 229, first assertion): If `(X, Y, ℱ(X))` has
`wrcp`, then `Y ∈ (GC)`. -/
theorem HasClassGC.of_hasRestrictedWeightedChebyshevProp_finite {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {Y : Submodule ℝ X}
    (hwrcp : HasRestrictedWeightedChebyshevProp (Y : Set X) (nonemptyFiniteSubsets X)) :
    HasClassGC Y := by
  rw [hasClassGC_iff_weightedChebyshev]
  intro n _ a ρ hρ
  let b : Fin n → X := fun i ↦ (a i : X)
  let F : Set X := Set.range b
  have hF_mem : F ∈ nonemptyFiniteSubsets X :=
    mem_nonemptyFiniteSubsets_iff.mpr ⟨Set.range_nonempty b, Set.finite_range b⟩
  let ρ_F := rangeTupleWeight b ρ
  have hρ_F_nonneg : ∀ t : F, 0 ≤ ρ_F t := le_rangeTupleWeight b ρ fun i ↦ (hρ i).le
  obtain ⟨y₀, hy₀_Y, hy₀_min⟩ := hwrcp F hF_mem ρ_F hρ_F_nonneg
  have hbdd := bddBelow_radiusFun_image_of_isMonotoneRadiusFun (Y : Set X)
    (isMonotoneRadiusFun_weightedSupFun hρ_F_nonneg)
  refine ⟨⟨y₀, hy₀_Y⟩, fun y ↦ ?_⟩
  have h_eq (z : Y) : tupleWeightedSup ρ (fun i ↦ ‖z - a i‖) = weightedRadius ρ_F (z : X) := by
    have hnorm : (fun i ↦ ‖z - a i‖) = (fun i ↦ ‖(z : X) - b i‖) := funext fun _ ↦ rfl
    rw [hnorm]
    exact tupleWeightedSup_eq_weightedRadius_range b (fun i ↦ (hρ i).le) (z : X)
  rw [h_eq ⟨y₀, hy₀_Y⟩, h_eq y, weightedRadius_def, weightedRadius_def, hy₀_min]
  exact restrictedRadius_le_radiusFun hbdd y.2

/-- **Subsection 1.3 observation** (`main.tex` line 229, second assertion, via Theorem 2.3): If
`Y ≤ X` is closed, `rad_Y^f(F) = rad_X^f(F)` and `X` admits `f`-centers for all `F ∈ ℱ(Y)` and
continuous monotone `f`, and `(X, Y, ℱ(Y))` has `wrcp`, then `Y` is a central subspace of `X`. -/
theorem isCentralSubspace_of_wrcp_finite {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Submodule ℝ X} (hY : IsClosed (Y : Set X))
    (hwrcp : HasRestrictedWeightedChebyshevProp (Y : Set X)
      (Set.image Subtype.val '' nonemptyFiniteSubsets Y))
    (hradius : ∀ F ∈ nonemptyFiniteSubsets Y, ∀ f : lp (fun _ : (Subtype.val '' F) ↦ ℝ) ⊤ → ℝ,
      Continuous f → IsMonotoneRadiusFun f →
      restrictedRadius (Y : Set X) (Subtype.val '' F) f =
        restrictedRadius (Set.univ : Set X) (Subtype.val '' F) f)
    (hcentX : ∀ F ∈ nonemptyFiniteSubsets Y, ∀ f : lp (fun _ : (Subtype.val '' F) ↦ ℝ) ⊤ → ℝ,
      Continuous f → IsMonotoneRadiusFun f →
      (restrictedCenters (Set.univ : Set X) (Subtype.val '' F) f).Nonempty) :
    IsCentralSubspace X Y :=
  (isCentralSubspace_iff_isACSubspace_finite Y).mpr
    (((theorem_2_3 hY (Set.mem_insert _ _) hradius hcentX).out 2 1).mp hwrcp)

/-- Specialization of `isCentralSubspace_of_wrcp_finite` to `(X, Y, ℱ(X))` having `wrcp`,
matching the phrasing at `main.tex` line 229. -/
theorem isCentralSubspace_of_hasRestrictedWeightedChebyshevProp_finite {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {Y : Submodule ℝ X} (hY : IsClosed (Y : Set X))
    (hwrcp : HasRestrictedWeightedChebyshevProp (Y : Set X) (nonemptyFiniteSubsets X))
    (hradius : ∀ F ∈ nonemptyFiniteSubsets Y, ∀ f : lp (fun _ : (Subtype.val '' F) ↦ ℝ) ⊤ → ℝ,
      Continuous f → IsMonotoneRadiusFun f →
      restrictedRadius (Y : Set X) (Subtype.val '' F) f =
        restrictedRadius (Set.univ : Set X) (Subtype.val '' F) f)
    (hcentX : ∀ F ∈ nonemptyFiniteSubsets Y, ∀ f : lp (fun _ : (Subtype.val '' F) ↦ ℝ) ⊤ → ℝ,
      Continuous f → IsMonotoneRadiusFun f →
      (restrictedCenters (Set.univ : Set X) (Subtype.val '' F) f).Nonempty) :
    IsCentralSubspace X Y := by
  refine isCentralSubspace_of_wrcp_finite hY ?_ hradius hcentX
  rintro _ ⟨F, hF, rfl⟩ ρ hρ
  exact hwrcp (Subtype.val '' F)
    (mem_nonemptyFiniteSubsets_iff.mpr
      ⟨(mem_nonemptyFiniteSubsets_iff.mp hF).1.image _,
        (mem_nonemptyFiniteSubsets_iff.mp hF).2.image _⟩)
    ρ hρ

private lemma restrictedCenters_nonempty_of_properSpace {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {C F : Set E} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hF_bdd : Bornology.IsBounded F) {f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ}
    (hf_cont : Continuous f) (hf_mono : IsMonotoneRadiusFun f) :
    (restrictedCenters C F f).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hC_ne
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hF_bdd
  let B' : ℝ := max B 0
  let M : ℝ := ‖x₀‖ + 2 * B'
  let K : Set E := C ∩ Metric.closedBall 0 M
  have hK_comp : IsCompact K := (isCompact_closedBall (0 : E) M).inter_left hC_closed
  have hx₀_K : x₀ ∈ K := ⟨hx₀, by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hB'_nonneg : 0 ≤ B' := le_max_right B 0
    linarith⟩
  obtain ⟨z₀, hz₀_K, hz₀_min⟩ :=
    hK_comp.exists_isMinOn ⟨x₀, hx₀_K⟩ (continuous_radiusFun hf_cont hF_bdd).continuousOn
  refine ⟨z₀, (mem_restrictedCenters_iff_of_monotone hf_mono).mpr ⟨hz₀_K.1, fun z hzC ↦ ?_⟩⟩
  by_cases hzM : ‖z‖ ≤ M
  · exact hz₀_min ⟨hzC, by simpa [Metric.mem_closedBall, dist_zero_right] using hzM⟩
  · push Not at hzM
    have hle : radiusFun F f x₀ ≤ radiusFun F f z := by
      rw [radiusFun_def, radiusFun_def]
      refine hf_mono (distProfile_nonneg x₀ F) fun a ↦ ?_
      rw [distProfile_apply hF_bdd, distProfile_apply hF_bdd]
      have ha_le : ‖(a : E)‖ ≤ B' := by
        have haB := hB a.2
        rw [Metric.mem_closedBall, dist_zero_right] at haB
        exact haB.trans (le_max_left B 0)
      have h1 : ‖x₀ - (a : E)‖ ≤ ‖x₀‖ + ‖(a : E)‖ := norm_sub_le x₀ a.1
      have h2 : ‖z‖ ≤ ‖z - (a : E)‖ + ‖(a : E)‖ := by
        simpa [sub_add_cancel] using norm_add_le (z - (a : E)) (a : E)
      linarith
    exact (hz₀_min hx₀_K).trans hle

/-- **Erratum counterexample for Subsection 1.3 (`main.tex` line 229) without equal radii**:
In `X = ℓ_∞^3` (`Fin 3 → ℝ`) with the closed hyperplane `Y = {y | y 0 + y 1 + y 2 = 0}`,
`(X, Y, ℱ(X))` has `wrcp` and `X` admits `f`-centers for every `F ∈ ℱ(X)` and every continuous
monotone `f : ℓ_∞(F) → ℝ` (hence in particular for all `F ∈ ℱ(Y)` and all continuous monotone
coercive `f`), yet `Y` is not a central subspace of `X` because the three radius-`3/2` closed
balls centered at `(-2, 1, 1), (1, -2, 1), (1, 1, -2) ∈ Y` meet at `(-1/2, -1/2, -1/2) ∈ X`
but have empty intersection in `Y`. -/
theorem line_229_counterexample_without_equal_radius :
    ∃ (Y : Submodule ℝ (Fin 3 → ℝ)),
      IsClosed (Y : Set (Fin 3 → ℝ)) ∧
      HasRestrictedWeightedChebyshevProp (Y : Set (Fin 3 → ℝ))
        (nonemptyFiniteSubsets (Fin 3 → ℝ)) ∧
      (∀ F ∈ nonemptyFiniteSubsets (Fin 3 → ℝ), ∀ f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ,
        Continuous f → IsMonotoneRadiusFun f →
        (restrictedCenters (Set.univ : Set (Fin 3 → ℝ)) F f).Nonempty) ∧
      ¬ IsCentralSubspace (Fin 3 → ℝ) Y := by
  let Y : Submodule ℝ (Fin 3 → ℝ) :=
    { carrier := {y | y 0 + y 1 + y 2 = 0}
      zero_mem' := by simp
      add_mem' := fun {u v} hu hv ↦ by
        simp only [Set.mem_ofPred_eq, Pi.add_apply] at hu hv ⊢; linarith
      smul_mem' := fun c {u} hu ↦ by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hu ⊢
        calc c * u 0 + c * u 1 + c * u 2 = c * (u 0 + u 1 + u 2) := by ring
          _ = 0 := by rw [hu, mul_zero] }
  have hY_closed : IsClosed (Y : Set (Fin 3 → ℝ)) :=
    isClosed_eq (((continuous_apply (0 : Fin 3)).add (continuous_apply (1 : Fin 3))).add
      (continuous_apply (2 : Fin 3))) continuous_const
  refine ⟨Y, hY_closed, ?_, ?_, ?_⟩
  · intro F hF ρ hρ
    rw [restrictedWeightedCenters_def]
    exact restrictedCenters_nonempty_of_properSpace ⟨0, Y.zero_mem⟩ hY_closed
      (mem_nonemptyFiniteSubsets_iff.mp hF).2.isBounded
      (continuous_weightedSupFun ρ) (isMonotoneRadiusFun_weightedSupFun hρ)
  · intro F hF f hf_cont hf_mono
    exact restrictedCenters_nonempty_of_properSpace ⟨0, Set.mem_univ 0⟩ isClosed_univ
      (mem_nonemptyFiniteSubsets_iff.mp hF).2.isBounded hf_cont hf_mono
  · intro hC
    let a : Fin 3 → Y :=
      ![⟨![-2, 1, 1], by simp [Y]; norm_num⟩,
        ⟨![1, -2, 1], by simp [Y]; norm_num⟩,
        ⟨![1, 1, -2], by simp [Y]; norm_num⟩]
    let r : Fin 3 → ℝ := fun _ ↦ (3 / 2 : ℝ)
    have hr : ∀ i : Fin 3, 0 < r i := fun _ ↦ by dsimp [r]; norm_num
    have hx : (⋂ i : Fin 3, Metric.closedBall (a i : Fin 3 → ℝ) (r i)).Nonempty := by
      refine ⟨fun _ ↦ (-1 / 2 : ℝ), Set.mem_iInter.mpr fun i ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by dsimp [r]; norm_num)]
      intro j
      fin_cases i <;> fin_cases j <;> simp [a, r] <;> norm_num
    obtain ⟨y, hy⟩ := hC 3 a r hr hx
    rw [Set.mem_iInter] at hy
    have hcoord (i : Fin 3) : y.1 i ≤ -1 / 2 := by
      have hi := hy i
      rw [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm] at hi
      have hle : ‖(y.1 - (a i).1) i‖ ≤ 3 / 2 :=
        (norm_le_pi_norm (y.1 - (a i).1) i).trans hi
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_le] at hle
      have hai : (a i).1 i = -2 := by fin_cases i <;> simp [a]
      linarith
    have hsum : y.1 0 + y.1 1 + y.1 2 = 0 := y.2
    linarith [hcoord 0, hcoord 1, hcoord 2]

end CentralSubspaces

end Papers.arxiv_2311_15818
