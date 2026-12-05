module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thiago Cavalheiro, Alexandre Santana, João
   Cossich, Victor Ayala, "Controllability of discrete-time linear systems on solvable Lie
   groups", arXiv:2302.00145, https://arxiv.org/abs/2302.00145. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00145.AffineCriteria

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Sharpness Counterexamples for Openness on `Aff2`

This module formalizes explicit counterexamples verifying the sharpness of
`Proposition opennessofR` (`main.tex:956-957`) in Section 3.2 of Cavalheiro, Santana, Cossich,
and Ayala, *Controllability of discrete-time linear systems on solvable Lie groups*
(`arXiv:2302.00145v6`), which requires the derivative hypotheses `h'(0) ≠ 0` and
`-a h'(0) ≠ g'(0)(d - 1)` rather than accessibility alone (correcting the earlier `v1`
formulation):

* General reverse-reachability duality `aff2_controllable_eq_reverse_reachable`;
* Explicit smooth linear control system `(a, d, U, h, g) = (0, 1, [-1, 1], 1 + u^2, u)` on
  `Aff2` satisfying all standing hypotheses (`aff2_openness_counterexample_valid`) and
  accessibility (`IsAccessible`), yet whose reachable set `ℛ(1)` fails to be open;
* Sharpness theorems `aff2_proposition_openness_false` and `aff2_theorem_opennessOfR_false`
  showing that `IsAccessible → IsOpen ℛ(1) ∧ IsOpen 𝒞(1)` and
  `(IsOpen ℛ(1) ∧ IsOpen 𝒞(1)) ↔ IsAccessible` fail without the derivative conditions of
  `Proposition opennessofR`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2302_00145

open Filter
open scoped ContDiff Manifold Pointwise Topology

/-! ### Sharpness Counterexamples for `Proposition opennessofR` (`main.tex:956-957`) -/

section OpennessCounterexample

private theorem traj_eq_of_eq_lt_local
    {M : Type*} [TopologicalSpace M] {V' : Type*} {U' : Set V'}
    (sys : DiscreteControlSystem M U') (k : ℕ) (x : M) {u v : ControlSeq U'}
    (h : ∀ j < k, u j = v j) : sys.traj k x u = sys.traj k x v := by
  induction k with
  | zero => simp only [DiscreteControlSystem.traj_zero]
  | succ m ihm =>
    rw [DiscreteControlSystem.traj_succ, DiscreteControlSystem.traj_succ,
      ihm (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)), h m (Nat.lt_succ_self m)]

/-- General duality between controllable sets of `sys` and reachable sets of `sys.reverse`:
`p ∈ sys.controllable q ↔ p ∈ sys.reverse.reachable q`. -/
theorem aff2_controllable_eq_reverse_reachable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G]
    {V : Type*} [TopologicalSpace V] [Zero V] {U : Set V}
    (sys : LinearControlSystem I G U) (p q : G) :
    p ∈ sys.controllable q ↔ p ∈ sys.reverse.reachable q := by
  have htraj_iff : ∀ (k : ℕ) (p q : G) (u : ControlSeq U),
      sys.traj k p u = q ↔ sys.reverse.traj k q (fun j ↦ u (k - 1 - j)) = p := by
    intro k; induction k with
    | zero => intro p q u; simp [eq_comm]
    | succ k ih =>
      intro p q u
      have hstep : sys.f (sys.traj k p u) (u k).1 = q ↔
          sys.traj k p u = sys.reverse.f q (u k).1 :=
        ⟨fun h ↦ by rw [← h, sys.reverse_f_f (u k).2],
         fun h ↦ by rw [h, sys.f_reverse_f (u k).2]⟩
      rw [sys.traj_succ, hstep, ih p (sys.reverse.f q (u k).1) u]
      have hrev : sys.reverse.traj (k + 1) q (fun j ↦ u (k + 1 - 1 - j)) =
          sys.reverse.traj k (sys.reverse.f q (u k).1) (fun j ↦ u (k - 1 - j)) := by
        rw [sys.reverse.traj_def, sys.reverse.traj_def, DiscreteControlSystem.traj_add]
        simp only [DiscreteControlSystem.traj_succ, DiscreteControlSystem.traj_zero,
          Nat.add_sub_cancel, Nat.sub_zero, sys.reverse.toDiscreteControlSystem_f]
        refine traj_eq_of_eq_lt_local sys.reverse.toDiscreteControlSystem k _ fun j hj ↦ ?_
        simp only [shift_apply]; congr 1; omega
      rw [hrev]
  rw [sys.controllable_def, sys.reverse.reachable_def,
    DiscreteControlSystem.mem_controllable_iff, DiscreteControlSystem.mem_reachable_iff]
  refine ⟨fun ⟨k, hk, hmem⟩ ↦ ⟨k, hk, ?_⟩, fun ⟨k, hk, hmem⟩ ↦ ⟨k, hk, ?_⟩⟩
  · simp only [DiscreteControlSystem.mem_controllableAt_iff, ← sys.traj_def] at hmem
    obtain ⟨u, hu⟩ := hmem
    simp only [DiscreteControlSystem.mem_reachableAt_iff, ← sys.reverse.traj_def]
    exact ⟨fun j ↦ u (k - 1 - j), (htraj_iff k p q u).mp hu⟩
  · simp only [DiscreteControlSystem.mem_reachableAt_iff, ← sys.reverse.traj_def] at hmem
    obtain ⟨v, hv⟩ := hmem
    simp only [DiscreteControlSystem.mem_controllableAt_iff, ← sys.traj_def]
    refine ⟨fun j ↦ v (k - 1 - j), (htraj_iff k p q (fun j ↦ v (k - 1 - j))).mpr ?_⟩
    rw [sys.reverse.traj_def] at hv ⊢
    exact (traj_eq_of_eq_lt_local sys.reverse.toDiscreteControlSystem k q fun j hj ↦ by
      congr 1; omega).trans hv

private theorem hasStrictFDerivAt_of_eq {f : ℝ × ℝ → ℝ} {L₁ L₂ : (ℝ × ℝ) →L[ℝ] ℝ} {x : ℝ × ℝ}
    (hf : HasStrictFDerivAt f L₁ x) (h : L₁ = L₂) : HasStrictFDerivAt f L₂ x := h ▸ hf

/-- Verification of all standing system assumptions for the counterexample
`a = 0`, `d = 1`, `U = [-1, 1]`, `h(u) = 1 + u²`, `g(u) = u`. -/
theorem aff2_openness_counterexample_valid :
    let U : Set ℝ := Set.Icc (-1 : ℝ) 1
    let h : ℝ → ℝ := fun u ↦ 1 + u ^ 2
    let g : ℝ → ℝ := fun u ↦ u
    IsCompact U ∧ Convex ℝ U ∧ U ∈ 𝓝 (0 : ℝ) ∧
      ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ g ∧
      (∀ u : ℝ, 0 < h u) ∧ h 0 = 1 ∧ g 0 = 0 :=
  ⟨isCompact_Icc, convex_Icc (-1 : ℝ) 1, Icc_mem_nhds (by norm_num) (by norm_num),
    contDiff_const.add (contDiff_id.pow 2), contDiff_id,
    fun u ↦ by positivity, by norm_num, rfl⟩

private noncomputable abbrev counterexampleSys :
    LinearControlSystem 𝓘(ℝ, ℝ × ℝ) Aff2 (Set.Icc (-1 : ℝ) 1) :=
  let hV := aff2_openness_counterexample_valid
  aff2LinearSystem 0 1 one_ne_zero hV.1 hV.2.2.1 (fun u ↦ 1 + u ^ 2) (fun u ↦ u)
    hV.2.2.2.1.continuous.continuousOn hV.2.2.2.2.1.continuous.continuousOn
    (fun u _ ↦ hV.2.2.2.2.2.1 u) hV.2.2.2.2.2.2.1 hV.2.2.2.2.2.2.2

private theorem counterexample_reverse_f (p : Aff2) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    (counterexampleSys.reverse.f p u).x = p.x / (1 + u ^ 2) ∧
      (counterexampleSys.reverse.f p u).y = p.y - u * (p.x / (1 + u ^ 2)) := by
  have hV := aff2_openness_counterexample_valid
  have hc := aff2LinearSystem_reverse_f_coords (a := 0) (d := 1) (hd := one_ne_zero)
    (hU_comp := hV.1) (hU_nhds := hV.2.2.1)
    (hh_cont := hV.2.2.2.1.continuous.continuousOn)
    (hg_cont := hV.2.2.2.2.1.continuous.continuousOn)
    (hh_pos := fun u _ ↦ hV.2.2.2.2.2.1 u) (hh0 := hV.2.2.2.2.2.2.1)
    (hg0 := hV.2.2.2.2.2.2.2) p hu
  exact ⟨hc.1, by rw [hc.2]; ring⟩

private theorem counterexample_isAccessible : counterexampleSys.IsAccessible := by
  let U : Set ℝ := Set.Icc (-1 : ℝ) 1
  have hUU : U ×ˢ U ∈ 𝓝 ((0 : ℝ), (1 / 2 : ℝ)) := by
    rw [nhds_prod_eq]; exact Filter.prod_mem_prod (Icc_mem_nhds (by norm_num) (by norm_num))
      (Icc_mem_nhds (by norm_num) (by norm_num))
  have hh0 : HasStrictDerivAt (fun u : ℝ ↦ 1 + u ^ 2) 0 0 := by
    convert (hasStrictDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasStrictDerivAt_id 0).pow 2) using 1
      <;> first | rfl | norm_num
  have hh_half : HasStrictDerivAt (fun v : ℝ ↦ 1 + v ^ 2) 1 (1 / 2) := by
    convert (hasStrictDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).add
      ((hasStrictDerivAt_id (1 / 2 : ℝ)).pow 2) using 1 <;> first | rfl | norm_num
  have hhu := hh0.comp_hasStrictFDerivAt ((0 : ℝ), (1 / 2 : ℝ))
    (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hhv := hh_half.comp_hasStrictFDerivAt ((0 : ℝ), (1 / 2 : ℝ))
    (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  rw [counterexampleSys.isAccessible_def, DiscreteControlSystem.isAccessible_def,
    ← counterexampleSys.isForwardAccessible_def, ← counterexampleSys.isBackwardAccessible_def]
  refine ⟨?_, ?_⟩
  · rw [counterexampleSys.isForwardAccessible_def, DiscreteControlSystem.isForwardAccessible_def]
    simp only [← counterexampleSys.reachable_def]; intro p
    have hfx : HasStrictFDerivAt (fun uv : ℝ × ℝ ↦ (1 + uv.1 ^ 2) * ((1 + uv.2 ^ 2) * p.x))
        ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + p.x • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (0, 1 / 2) :=
      hasStrictFDerivAt_of_eq (hhu.mul (hhv.mul_const p.x)) (by ext <;> simp)
    have hfy : HasStrictFDerivAt
        (fun uv : ℝ × ℝ ↦ p.y + uv.2 * p.x + uv.1 * ((1 + uv.2 ^ 2) * p.x))
        (((5 / 4 : ℝ) * p.x) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          p.x • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1 / 2) :=
      hasStrictFDerivAt_of_eq (((hasStrictFDerivAt_const p.y ((0 : ℝ), (1 / 2 : ℝ))).add
        ((hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)
          (p := ((0 : ℝ), (1 / 2 : ℝ)))).mul_const p.x)).add
        ((hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)
          (p := ((0 : ℝ), (1 / 2 : ℝ)))).mul (hhv.mul_const p.x))) (by ext <;> simp; norm_num)
    have hev : (fun uv : ℝ × ℝ ↦ (counterexampleSys.f (counterexampleSys.f p uv.2) uv.1).toProd)
        =ᶠ[𝓝 (0, 1 / 2)] fun uv ↦ ((1 + uv.1 ^ 2) * ((1 + uv.2 ^ 2) * p.x),
          p.y + uv.2 * p.x + uv.1 * ((1 + uv.2 ^ 2) * p.x)) := by
      filter_upwards [hUU] with uv ⟨hu, hv⟩
      rw [Aff2.toProd_apply, aff2LinearSystem_f_x _ hu, aff2LinearSystem_f_x p hv,
        aff2LinearSystem_f_y, aff2LinearSystem_f_y, aff2LinearSystem_f_x p hv]
      exact Prod.ext rfl (by ring)
    have hpre := twoStep_preimage_mem_nhds hUU (show (0 : ℝ) * p.x - p.x * ((5 / 4 : ℝ) * p.x) ≠ 0
        by have := p.hx.ne'; rw [zero_mul, zero_sub]; exact neg_ne_zero.mpr (by positivity))
      ((hfx.prodMk hfy).congr_of_eventuallyEq hev.symm)
    refine ⟨counterexampleSys.f (counterexampleSys.f p (1 / 2)) 0, mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset hpre fun z hz ↦ ?_)⟩
    rw [counterexampleSys.reachable_def, DiscreteControlSystem.mem_reachable_iff]
    exact ⟨2, by omega, by rw [← counterexampleSys.reachableAt_def]; exact
      twoStep_preimage_subset_reachableAt counterexampleSys p hz⟩
  · rw [counterexampleSys.isBackwardAccessible_def, DiscreteControlSystem.isBackwardAccessible_def]
    simp only [← counterexampleSys.controllable_def]; intro p
    have hru := (show HasStrictDerivAt (fun u : ℝ ↦ 1 / (1 + u ^ 2)) 0 0 by
      convert (hasStrictDerivAt_const (0 : ℝ) (1 : ℝ)).div hh0 (by norm_num) using 1
      norm_num).comp_hasStrictFDerivAt ((0 : ℝ), (1 / 2 : ℝ))
      (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have hrv := (show HasStrictDerivAt (fun v : ℝ ↦ 1 / (1 + v ^ 2)) (-16 / 25) (1 / 2) by
      convert (hasStrictDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).div hh_half (by norm_num) using 1
      norm_num).comp_hasStrictFDerivAt ((0 : ℝ), (1 / 2 : ℝ))
      (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have hqv := (show HasStrictDerivAt (fun v : ℝ ↦ v / (1 + v ^ 2)) (12 / 25) (1 / 2) by
      convert (hasStrictDerivAt_id (1 / 2)).div hh_half (by norm_num) using 1
      <;> first | rfl | norm_num).comp_hasStrictFDerivAt ((0 : ℝ), (1 / 2 : ℝ))
      (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have hqu := (show HasStrictDerivAt (fun u : ℝ ↦ u / (1 + u ^ 2)) 1 0 by
      convert (hasStrictDerivAt_id 0).div hh0 (by norm_num) using 1
      <;> first | rfl | norm_num).comp_hasStrictFDerivAt ((0 : ℝ), (1 / 2 : ℝ))
      (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have hrx : HasStrictFDerivAt
        (fun uv : ℝ × ℝ ↦ p.x * (1 / (1 + uv.2 ^ 2)) * (1 / (1 + uv.1 ^ 2)))
        ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ((-16 / 25 : ℝ) * p.x) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1 / 2) :=
      hasStrictFDerivAt_of_eq ((hrv.const_mul p.x).mul hru) (by ext <;> simp; norm_num; ring)
    have hry : HasStrictFDerivAt
        (fun uv : ℝ × ℝ ↦ p.y - p.x * (uv.2 / (1 + uv.2 ^ 2)) -
          p.x * (uv.1 / (1 + uv.1 ^ 2)) * (1 / (1 + uv.2 ^ 2)))
        (((-4 / 5 : ℝ) * p.x) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ((-12 / 25 : ℝ) * p.x) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1 / 2) :=
      hasStrictFDerivAt_of_eq
        (((hasStrictFDerivAt_const p.y ((0 : ℝ), (1 / 2 : ℝ))).sub (hqv.const_mul p.x)).sub
          ((hqu.const_mul p.x).mul hrv)) (by ext <;> simp <;> norm_num; ring)
    have hev : (fun uv : ℝ × ℝ ↦
        (counterexampleSys.reverse.f (counterexampleSys.reverse.f p uv.2) uv.1).toProd) =ᶠ[
        𝓝 (0, 1 / 2)] fun uv ↦ (p.x * (1 / (1 + uv.2 ^ 2)) * (1 / (1 + uv.1 ^ 2)),
          p.y - p.x * (uv.2 / (1 + uv.2 ^ 2)) -
            p.x * (uv.1 / (1 + uv.1 ^ 2)) * (1 / (1 + uv.2 ^ 2))) := by
      filter_upwards [hUU] with uv ⟨hu, hv⟩
      have h1 := counterexample_reverse_f p hv
      have h2 := counterexample_reverse_f (counterexampleSys.reverse.f p uv.2) hu
      rw [Aff2.toProd_apply, h2.1, h2.2, h1.1, h1.2]
      exact Prod.ext (by ring) (by ring)
    have hpre := twoStep_preimage_mem_nhds hUU (show (0 : ℝ) * ((-12 / 25 : ℝ) * p.x) -
          ((-16 / 25 : ℝ) * p.x) * ((-4 / 5 : ℝ) * p.x) ≠ 0 by
        have := p.hx.ne'; rw [zero_mul, zero_sub]; exact neg_ne_zero.mpr (by positivity))
      ((hrx.prodMk hry).congr_of_eventuallyEq hev.symm)
    refine ⟨counterexampleSys.reverse.f (counterexampleSys.reverse.f p (1 / 2)) 0,
      mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hpre fun z hz ↦ ?_)⟩
    rw [aff2_controllable_eq_reverse_reachable, counterexampleSys.reverse.reachable_def,
      DiscreteControlSystem.mem_reachable_iff]
    exact ⟨2, by omega, by rw [← counterexampleSys.reverse.reachableAt_def]; exact
      twoStep_preimage_subset_reachableAt counterexampleSys.reverse p hz⟩

private theorem counterexample_not_isOpen_reachable : ¬ IsOpen (counterexampleSys.reachable 1) := by
  intro hopen
  have hge : ∀ (k : ℕ) (u : ControlSeq (Set.Icc (-1 : ℝ) 1)),
      1 ≤ (counterexampleSys.traj k 1 u).x := by
    intro k u; induction k with
    | zero => simp
    | succ k ih =>
      rw [counterexampleSys.traj_succ, aff2LinearSystem_f_x _ (u k).2]
      exact one_le_mul_of_one_le_of_one_le (by nlinarith [sq_nonneg (u k).1]) ih
  have hsub : Aff2.toProd '' counterexampleSys.reachable 1 ⊆ {w : ℝ × ℝ | 1 ≤ w.1} := by
    rintro _ ⟨q, hq, rfl⟩
    rw [counterexampleSys.reachable_def, DiscreteControlSystem.mem_reachable_iff] at hq
    obtain ⟨k, _, hqk⟩ := hq
    rw [DiscreteControlSystem.mem_reachableAt_iff] at hqk
    obtain ⟨u, rfl⟩ := hqk
    simpa [Aff2.toProd_apply, counterexampleSys.traj_def] using hge k u
  have hnhds : {w : ℝ × ℝ | 1 ≤ w.1} ∈ 𝓝 ((1 : Aff2).toProd) :=
    Filter.mem_of_superset (Aff2.isOpenEmbedding_toProd.isOpenMap _ hopen |>.mem_nhds
      ⟨1, counterexampleSys.one_mem_reachable, rfl⟩) hsub
  have hnonpos : ∀ᶠ t : ℝ in 𝓝 0, t ≤ 0 := by
    filter_upwards [((continuousAt_const.sub continuousAt_id).prodMk
      (continuousAt_const (y := (0 : ℝ)))).preimage_mem_nhds
      (by simpa [Aff2.toProd_apply] using hnhds)] with t ht
    change (1 : ℝ) ≤ 1 - t at ht; linarith
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnonpos
  have hpt : ε / 2 ≤ 0 := hball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (half_pos hε).le]; linarith)
  linarith

/-- Sharpness of `Proposition opennessofR` (`main.tex:956-957`, correcting the earlier `v1`
formulation): accessibility of a smooth linear system on `Aff2` does not imply openness of
`ℛ(1)` and `𝒞(1)` without the derivative conditions `h'(0) ≠ 0` and
`-a h'(0) ≠ g'(0)(d - 1)`. -/
theorem aff2_proposition_openness_false :
    ¬ ∀ (a d : ℝ) (hd : d ≠ 0) (U : Set ℝ)
      (hU_comp : IsCompact U), Convex ℝ U → ∀ (hU_nhds : U ∈ 𝓝 (0 : ℝ))
      (h g : ℝ → ℝ) (hh_cd : ContDiff ℝ ∞ h) (hg_cd : ContDiff ℝ ∞ g)
      (hh_pos : ∀ u : ℝ, 0 < h u) (hh0 : h 0 = 1) (hg0 : g 0 = 0),
      let sys := aff2LinearSystem a d hd hU_comp hU_nhds h g
        hh_cd.continuous.continuousOn hg_cd.continuous.continuousOn
        (fun u _ ↦ hh_pos u) hh0 hg0
      sys.IsAccessible → IsOpen (sys.reachable 1) ∧ IsOpen (sys.controllable 1) := by
  intro hall
  have hV := aff2_openness_counterexample_valid
  exact counterexample_not_isOpen_reachable (hall 0 1 one_ne_zero (Set.Icc (-1 : ℝ) 1) hV.1 hV.2.1
    hV.2.2.1 (fun u ↦ 1 + u ^ 2) (fun u ↦ u) hV.2.2.2.1 hV.2.2.2.2.1
    hV.2.2.2.2.2.1 hV.2.2.2.2.2.2.1 hV.2.2.2.2.2.2.2 counterexample_isAccessible).1

/-- Sharpness of `Proposition opennessofR` (`main.tex:956-957`, correcting the earlier `v1`
formulation): `(IsOpen ℛ(1) ∧ IsOpen 𝒞(1))` is not equivalent to accessibility in general
without the derivative conditions `h'(0) ≠ 0` and `-a h'(0) ≠ g'(0)(d - 1)`. -/
theorem aff2_theorem_opennessOfR_false :
    ¬ ∀ (a d : ℝ) (hd : d ≠ 0) (U : Set ℝ)
      (hU_comp : IsCompact U), Convex ℝ U → ∀ (hU_nhds : U ∈ 𝓝 (0 : ℝ))
      (h g : ℝ → ℝ) (hh_cd : ContDiff ℝ ∞ h) (hg_cd : ContDiff ℝ ∞ g)
      (hh_pos : ∀ u : ℝ, 0 < h u) (hh0 : h 0 = 1) (hg0 : g 0 = 0),
      let sys := aff2LinearSystem a d hd hU_comp hU_nhds h g
        hh_cd.continuous.continuousOn hg_cd.continuous.continuousOn
        (fun u _ ↦ hh_pos u) hh0 hg0
      (IsOpen (sys.reachable 1) ∧ IsOpen (sys.controllable 1)) ↔ sys.IsAccessible :=
  fun hall ↦ aff2_proposition_openness_false fun a d hd U hc hcv hn h g hh hg hp h0 g0 ↦
    (hall a d hd U hc hcv hn h g hh hg hp h0 g0).mpr

end OpennessCounterexample

end Papers.arxiv_2302_00145
