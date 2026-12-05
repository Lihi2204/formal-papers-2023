module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Durea, Elena-Andreea Florea, "Conic
   cancellation laws and some applications", arXiv:2307.07185, https://arxiv.org/abs/2307.07185.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SetOptimization.Excess
public import PaperLib.Optimization.SetOptimization.ConeCompact
public import Papers.arxiv_2307_07185.Cancellation

import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Conic Excess Invariance and Semigroup Cancellation

Consequences of the conic Rådström cancellation laws for one-sided Hausdorff set excess
`Metric.setExcess` and cancellative semigroup structures modulo interior and closed-cone
translations in real normed spaces relative to a proper convex ordering cone `K : ProperCone ℝ E`:

1. **Cone-bounded excess finiteness and closure/cone identities**: finiteness of
   `Metric.setExcess (A + K) (B + K)` for `K`-bounded `A` and nonempty `B`, together with the
   chain of closure and cone-absorption identities relating `e(A, B + K)`, `e(A + K, B + K)`,
   `e(A, closure (B + K))`, `e(A, closure B + K)`, and `e(closure A + K, closure B + K)`.
2. **Excess invariance under weakly `K`-compact translation and solid-cone semigroup laws**:
   invariance `e(A + C, B + K + C) = e(A, B + K)` when `C` is weakly `K`-compact and `closure B`
   is `K`-convex, characterization of convexity of `closure B` via open-ball enlargements
   `B + α • Metric.ball 0 1`, and cancellation, excess invariance, and commutative cancellative
   semigroup structure on `{S | S.Nonempty ∧ K.IsWeaklyKCompact S ∧ K.IsKConvex S}` modulo
   `+ interior K` for solid cones `K`.
3. **Excess invariance under `K`-bounded translation and `K`-sequentially compact semigroup laws**:
   invariance `e(A + C, C + B + K) = e(A, B + K)` for `K`-bounded `C` when `B + α • closedBall 0 1`
   is `K`-convex and `K`-closed for all `α > 0`, preservation of `K`-convexity and `K`-closedness
   under closed-ball enlargements for `K`-sequentially compact `B` when `Metric.closedBall 0 1`
   is `K`-closed, and the resulting equality cancellation and excess invariance modulo `+ K`.

## Main declarations

- `Papers.arxiv_2307_07185.setExcess_add_cone_lt_top_of_isKBounded`
- `Papers.arxiv_2307_07185.setExcess_add_cone_identities`
- `Papers.arxiv_2307_07185.setExcess_add_cone_add_eq_of_isWeaklyKCompact`
- `Papers.arxiv_2307_07185.convex_closure_iff_convex_add_ball`
- `Papers.arxiv_2307_07185.isKConvex_add_ball_of_isKConvex_closure`
- `Papers.arxiv_2307_07185.isKConvex_closure_iff_isKConvex_add_ball`
- `Papers.arxiv_2307_07185.cancel_add_interior_cone_eq`
- `Papers.arxiv_2307_07185.setExcess_add_interior_cone_add_eq`
- `Papers.arxiv_2307_07185.semigroup_embeddability_weaklyKCompact_interior`
- `Papers.arxiv_2307_07185.setExcess_add_cone_add_eq_of_isKBounded`
- `Papers.arxiv_2307_07185.isKConvex_and_isKClosed_add_closedBall`
- `Papers.arxiv_2307_07185.cancel_add_cone_eq_of_isKSeqCompact`
- `Papers.arxiv_2307_07185.setExcess_add_cone_add_eq_of_isKSeqCompact`

## Source correspondence

Formalizes Section 3, Part 1 (`main.tex` lines 741–874) of
`arXiv:2307.07185v1`:
- Remark (`\label{rmk_bounded_K}`, L741–760):
  `Papers.arxiv_2307_07185.setExcess_add_cone_lt_top_of_isKBounded`,
  `Papers.arxiv_2307_07185.setExcess_add_cone_identities`.
- Proposition (`\label{pr_Rlema3_1}`, L764–771):
  `Papers.arxiv_2307_07185.setExcess_add_cone_add_eq_of_isWeaklyKCompact`.
- Open-ball enlargement convexity remark (L793–797):
  `Papers.arxiv_2307_07185.convex_closure_iff_convex_add_ball`,
  `Papers.arxiv_2307_07185.isKConvex_add_ball_of_isKConvex_closure`,
  `Papers.arxiv_2307_07185.isKConvex_closure_iff_isKConvex_add_ball`.
- Solid-cone weakly `K`-compact corollary (L804–813):
  `Papers.arxiv_2307_07185.cancel_add_interior_cone_eq` (part (i)),
  `Papers.arxiv_2307_07185.setExcess_add_interior_cone_add_eq` (part (ii)).
- Semigroup embeddability remark (L825–830):
  `Papers.arxiv_2307_07185.semigroup_embeddability_weaklyKCompact_interior`.
- Bounded-set excess invariance proposition (L837–844):
  `Papers.arxiv_2307_07185.setExcess_add_cone_add_eq_of_isKBounded`.
- Closed-ball enlargement remark (L860–864):
  `Papers.arxiv_2307_07185.isKConvex_and_isKClosed_add_closedBall`.
- `K`-sequentially compact corollary (L866–873):
  `Papers.arxiv_2307_07185.cancel_add_cone_eq_of_isKSeqCompact` (part (i)),
  `Papers.arxiv_2307_07185.setExcess_add_cone_add_eq_of_isKSeqCompact` (part (ii)).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise ENNReal

namespace Papers.arxiv_2307_07185

/-! ### Conic excess finiteness and closure/cone identities -/

section ConeBoundedIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `A` is `K`-bounded and `B` is nonempty, then `Metric.setExcess (A + K) (B + K)` is
finite (`< ⊤`). -/
theorem setExcess_add_cone_lt_top_of_isKBounded {K : ProperCone ℝ E} {A B : Set E}
    (hA : K.IsKBounded A) (hB : B.Nonempty) :
    Metric.setExcess (A + (K : Set E)) (B + (K : Set E)) < ⊤ :=
  Metric.setExcess_add_cone_lt_top_of_bounded hA.2 hB

/-- Chain of conic set-excess invariance identities under cone addition and topological closure:
`e(A, B + K) = e(A + K, B + K) = e(A, closure (B + K)) = e(A, closure B + K) =
e(closure A + K, closure B + K)`. -/
theorem setExcess_add_cone_identities (A B : Set E) (K : ProperCone ℝ E) :
    Metric.setExcess A (B + (K : Set E)) =
      Metric.setExcess (A + (K : Set E)) (B + (K : Set E)) ∧
    Metric.setExcess (A + (K : Set E)) (B + (K : Set E)) =
      Metric.setExcess A (closure (B + (K : Set E))) ∧
    Metric.setExcess A (closure (B + (K : Set E))) =
      Metric.setExcess A (closure B + (K : Set E)) ∧
    Metric.setExcess A (closure B + (K : Set E)) =
      Metric.setExcess (closure A + (K : Set E)) (closure B + (K : Set E)) :=
  ⟨(Metric.setExcess_add_cone_left A B K).symm,
    (Metric.setExcess_add_cone_left A B K).trans
      (Metric.setExcess_closure_right A (B + (K : Set E))).symm,
    Metric.setExcess_closure_add_cone_right A B K,
    (Metric.setExcess_add_cone_closure_right A B K).trans
      (Metric.setExcess_closure_add_cone A B K).symm⟩

end ConeBoundedIdentities

/-! ### Weakly `K`-compact translation invariance and solid-cone semigroup laws -/

section WeaklyKCompactInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma add_smul_ball_eq_closure_add_smul_ball (B : Set E) {α : ℝ} (hα : 0 < α) :
    B + α • Metric.ball (0 : E) 1 = closure B + α • Metric.ball (0 : E) 1 := by
  refine subset_antisymm (Set.add_subset_add_right subset_closure) ?_
  rintro _ ⟨y, hy, u, hu, rfl⟩
  have hu_norm : ‖u‖ < α := by
    rwa [_root_.smul_unitBall_of_pos hα, _root_.mem_ball_zero_iff] at hu
  have hδ : 0 < α - ‖u‖ := sub_pos.mpr hu_norm
  obtain ⟨b, hbB, hyb⟩ := Metric.mem_closure_iff.mp hy (α - ‖u‖) hδ
  rw [dist_eq_norm] at hyb
  refine ⟨b, hbB, (y - b) + u, ?_, by abel_nf⟩
  rw [_root_.smul_unitBall_of_pos hα, _root_.mem_ball_zero_iff]
  have htri : ‖(y - b) + u‖ ≤ ‖y - b‖ + ‖u‖ := norm_add_le (y - b) u
  linarith

omit [NormedSpace ℝ E] in
private lemma closure_add_closure_left_set (S T : Set E) :
    closure (closure S + T) = closure (S + T) := by
  refine subset_antisymm (closure_minimal ?_ isClosed_closure)
    (closure_mono (Set.add_subset_add_right subset_closure))
  rintro _ ⟨x, hx, t, ht, rfl⟩
  have hcont : Continuous fun z : E ↦ z + t := continuous_add_const t
  have himg : (fun z : E ↦ z + t) '' S ⊆ S + T := by
    rintro _ ⟨s, hs, rfl⟩
    exact Set.add_mem_add hs ht
  exact closure_mono himg (image_closure_subset_closure_image hcont ⟨x, hx, rfl⟩)

/-- Convexity of `closure B` is equivalent to convexity of `B + α • Metric.ball 0 1` for every
`α > 0`. -/
theorem convex_closure_iff_convex_add_ball (B : Set E) :
    Convex ℝ (closure B) ↔ ∀ {α : ℝ}, 0 < α → Convex ℝ (B + α • Metric.ball (0 : E) 1) := by
  refine ⟨fun hBcl α hα ↦ ?_, fun hall ↦ ?_⟩
  · rw [add_smul_ball_eq_closure_add_smul_ball B hα]
    exact hBcl.add ((convex_ball (0 : E) 1).smul α)
  · intro x hx y hy a b ha hb hab
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hx' : x ∈ B + ε • Metric.ball (0 : E) 1 := by
      rw [add_smul_ball_eq_closure_add_smul_ball B hε]
      exact ⟨x, hx, 0, ⟨0, Metric.mem_ball_self zero_lt_one, smul_zero ε⟩, add_zero x⟩
    have hy' : y ∈ B + ε • Metric.ball (0 : E) 1 := by
      rw [add_smul_ball_eq_closure_add_smul_ball B hε]
      exact ⟨y, hy, 0, ⟨0, Metric.mem_ball_self zero_lt_one, smul_zero ε⟩, add_zero y⟩
    obtain ⟨z, hzB, u, hu, hcomb⟩ := Set.mem_add.mp (hall hε hx' hy' ha hb hab)
    rw [_root_.smul_unitBall_of_pos hε, _root_.mem_ball_zero_iff] at hu
    refine ⟨z, hzB, ?_⟩
    rw [dist_eq_norm, ← hcomb, add_sub_cancel_left]
    exact hu

/-- If `closure B` is `K`-convex, then `B + α • Metric.ball 0 1` is `K`-convex for every
`α > 0`. -/
theorem isKConvex_add_ball_of_isKConvex_closure {K : ProperCone ℝ E} {B : Set E}
    (hBcl : K.IsKConvex (closure B)) {α : ℝ} (hα : 0 < α) :
    K.IsKConvex (B + α • Metric.ball (0 : E) 1) := by
  rw [ProperCone.isKConvex_iff, add_smul_ball_eq_closure_add_smul_ball B hα, add_right_comm]
  exact hBcl.convex_add.add ((convex_ball (0 : E) 1).smul α)

/-- When `closure B` is `K`-closed, `K`-convexity of `closure B` is equivalent to
`K`-convexity of `B + α • Metric.ball 0 1` for every `α > 0`. -/
theorem isKConvex_closure_iff_isKConvex_add_ball {K : ProperCone ℝ E} {B : Set E}
    (hBclosed : K.IsKClosed (closure B)) :
    K.IsKConvex (closure B) ↔ ∀ {α : ℝ}, 0 < α → K.IsKConvex (B + α • Metric.ball (0 : E) 1) := by
  refine ⟨fun hBcl α hα ↦ isKConvex_add_ball_of_isKConvex_closure hBcl hα, fun hall ↦ ?_⟩
  have hall' : ∀ {α : ℝ}, 0 < α → Convex ℝ ((B + (K : Set E)) + α • Metric.ball (0 : E) 1) := by
    intro α hα
    have heq : (B + (K : Set E)) + α • Metric.ball (0 : E) 1 =
        (B + α • Metric.ball (0 : E) 1) + (K : Set E) := add_right_comm _ _ _
    rw [heq]
    exact hall hα
  have hcl_conv : Convex ℝ (closure (B + (K : Set E))) :=
    (convex_closure_iff_convex_add_ball (B + (K : Set E))).mpr hall'
  rw [ProperCone.isKConvex_iff, ← hBclosed.isClosed_add.closure_eq,
    closure_add_closure_left_set]
  exact hcl_conv

/-- Conic counterpart of Rådström's Lemma 3: if `A, B, C` are nonempty, `C` is weakly
`K`-compact, and `closure B` is `K`-convex, then `e(A + C, B + K + C) = e(A, B + K)`. -/
theorem setExcess_add_cone_add_eq_of_isWeaklyKCompact {K : ProperCone ℝ E} {A B C : Set E}
    (_hA : A.Nonempty) (_hB : B.Nonempty) (hC : K.IsWeaklyKCompact C)
    (hBcl : K.IsKConvex (closure B)) :
    Metric.setExcess (A + C) (B + (K : Set E) + C) = Metric.setExcess A (B + (K : Set E)) := by
  rw [Metric.setExcess_eq_sInf_ball, Metric.setExcess_eq_sInf_ball]
  refine iInf_congr fun α ↦ iInf_congr fun hα ↦ ?_
  let Bα : Set E := B + α • Metric.ball (0 : E) 1
  have hBα_open : IsOpen Bα := (Metric.isOpen_ball.smul₀ hα.ne').add_left
  have hBα_conv : K.IsKConvex Bα := isKConvex_add_ball_of_isKConvex_closure hBcl hα
  have h_iff : A + C ⊆ B + (K : Set E) + C + α • Metric.ball (0 : E) 1 ↔
      A ⊆ B + (K : Set E) + α • Metric.ball (0 : E) 1 := by
    refine ⟨fun hsub ↦ ?_, fun hsub ↦ ?_⟩
    · have hsub' : A + C ⊆ C + Bα + (K : Set E) := by
        have heq : B + (K : Set E) + C + α • Metric.ball (0 : E) 1 = C + Bα + (K : Set E) := by
          dsimp only [Bα]
          calc
            B + (K : Set E) + C + α • Metric.ball (0 : E) 1
              = (B + C) + ((K : Set E) + α • Metric.ball (0 : E) 1) := by ac_rfl
            _ = (C + B) + (α • Metric.ball (0 : E) 1 + (K : Set E)) := by
                rw [add_comm B C, add_comm (K : Set E) _]
            _ = C + (B + α • Metric.ball (0 : E) 1) + (K : Set E) := by ac_rfl
        rwa [heq] at hsub
      have hcancel := radstrom_cancel_open_weaklyKCompact hC hBα_open hsub'
      rw [hBα_conv.convexHull_add_eq] at hcancel
      simpa only [Bα, add_right_comm] using hcancel
    · have hsub' := Set.add_subset_add_right (t := C) hsub
      have heq : B + (K : Set E) + α • Metric.ball (0 : E) 1 + C =
          B + (K : Set E) + C + α • Metric.ball (0 : E) 1 := add_right_comm _ _ _
      rwa [heq] at hsub'
  exact iInf_congr_Prop h_iff fun _ ↦ rfl

private lemma interior_add_interior_eq (K : ProperCone ℝ E) :
    interior (K : Set E) + interior (K : Set E) = interior (K : Set E) := by
  refine le_antisymm ?_ fun u hu ↦ ?_
  · exact (Set.add_subset_add_right interior_subset).trans K.add_interior_eq.le
  · have hhalf : (1 / 2 : ℝ) • u ∈ interior (K : Set E) := by
      have h1 : (1 / 2 : ℝ) • u ∈
          (Homeomorph.smulOfNeZero (1 / 2 : ℝ) (by norm_num)) '' interior (K : Set E) :=
        Set.smul_mem_smul_set hu
      rw [(Homeomorph.smulOfNeZero (1 / 2 : ℝ) (by norm_num)).image_interior] at h1
      have himg : (Homeomorph.smulOfNeZero (1 / 2 : ℝ) (by norm_num)) '' (K : Set E) =
          (K : Set E) := K.smul_cone_eq (by norm_num)
      rwa [himg] at h1
    refine ⟨(1 / 2 : ℝ) • u, hhalf, (1 / 2 : ℝ) • u, hhalf, ?_⟩
    change (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • u = u
    rw [← add_smul]
    norm_num

private lemma isWeaklyKCompact_add {K : ProperCone ℝ E} {A B : Set E}
    (hA : K.IsWeaklyKCompact A) (hB : K.IsWeaklyKCompact B) : K.IsWeaklyKCompact (A + B) := by
  classical
  refine ⟨hA.nonempty.add hB.nonempty, fun 𝒰 hopen hcov ↦ ?_⟩
  let f : E → WeakSpace ℝ E := toWeakSpace ℝ E
  have hpair : ∀ (a : A) (b : B), ∃ U ∈ 𝒰, ∃ V W : Set (WeakSpace ℝ E),
      IsOpen V ∧ IsOpen W ∧ f a.1 ∈ V ∧ f b.1 ∈ W ∧
      ∀ x ∈ f ⁻¹' V, ∀ y ∈ f ⁻¹' W, x + y ∈ f ⁻¹' U + (K : Set E) := by
    intro a b
    obtain ⟨U, hU, u, huU, k, hkK, hauk⟩ := Set.mem_iUnion₂.mp (hcov (Set.add_mem_add a.2 b.2))
    have hcont : Continuous fun p : WeakSpace ℝ E × WeakSpace ℝ E ↦ p.1 + p.2 - f k :=
      (continuous_fst.add continuous_snd).sub continuous_const
    have hmemU : f a.1 + f b.1 - f k ∈ U := by
      have hauk' : u + k = a.1 + b.1 := hauk
      have hfab : f a.1 + f b.1 = f u + f k := by
        dsimp only [f]
        rw [← map_add, ← map_add, hauk']
      rw [hfab, add_sub_cancel_right]
      exact huU
    obtain ⟨V, W, hVopen, hWopen, haV, hbW, hVW⟩ :=
      isOpen_prod_iff.mp ((hopen U hU).preimage hcont) (f a.1) (f b.1) hmemU
    refine ⟨U, hU, V, W, hVopen, hWopen, haV, hbW, fun x hx y hy ↦ ?_⟩
    refine ⟨x + y - k, ?_, k, hkK, sub_add_cancel (x + y) k⟩
    change toWeakSpace ℝ E (x + y - k) ∈ U
    rw [map_sub, map_add]
    exact hVW (Set.mk_mem_prod hx hy)
  choose U_fn hU_mem V_fn W_fn hVopen hWopen haV hbW hVW_mem using hpair
  have hfor_a : ∀ a : A, ∃ t : Finset B, ∃ Va : Set (WeakSpace ℝ E),
      IsOpen Va ∧ f a.1 ∈ Va ∧
      ∀ x ∈ f ⁻¹' Va, ∀ y ∈ B, ∃ b ∈ t, x + y ∈ f ⁻¹' U_fn a b + (K : Set E) := by
    intro a
    have hBcov : B ⊆ ⋃ b : B, (f ⁻¹' W_fn a b + (K : Set E)) := fun y hy ↦
      Set.mem_iUnion.mpr ⟨⟨y, hy⟩, y, hbW a ⟨y, hy⟩, 0, K.zero_mem, add_zero y⟩
    obtain ⟨t, ht⟩ := hB.elim_finite_subcover_indexed (fun b : B ↦ hWopen a b) hBcov
    refine ⟨t, ⋂ b ∈ t, V_fn a b, t.finite_toSet.isOpen_biInter fun b _ ↦ hVopen a b,
      Set.mem_iInter₂.mpr fun b _ ↦ haV a b, fun x hx y hy ↦ ?_⟩
    obtain ⟨b, hbt, y', hy', k, hk, hy'ky⟩ := Set.mem_iUnion₂.mp (ht hy)
    have hxV : x ∈ f ⁻¹' V_fn a b := Set.mem_iInter₂.mp hx b hbt
    have hxy' : x + y' ∈ f ⁻¹' U_fn a b + (K : Set E) := hVW_mem a b x hxV y' hy'
    refine ⟨b, hbt, ?_⟩
    have heq : x + y = (x + y') + k := by
      have hy'ky' : y' + k = y := hy'ky
      rw [← hy'ky', add_assoc]
    rw [heq, ← K.add_cone_idem (f ⁻¹' U_fn a b)]
    exact Set.add_mem_add hxy' hk
  choose t_fn Va_fn hVa_open haVa hVa_prop using hfor_a
  have hAcov : A ⊆ ⋃ a : A, (f ⁻¹' Va_fn a + (K : Set E)) := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, x, haVa ⟨x, hx⟩, 0, K.zero_mem, add_zero x⟩
  obtain ⟨s, hs⟩ := hA.elim_finite_subcover_indexed hVa_open hAcov
  let ℱ : Set (Set (WeakSpace ℝ E)) :=
    ↑(s.biUnion fun a ↦ t_fn a |>.image fun b ↦ U_fn a b)
  refine ⟨ℱ, ?_, Finset.finite_toSet _, fun z hz ↦ ?_⟩
  · rintro _ hU
    rw [Finset.mem_coe, Finset.mem_biUnion] at hU
    obtain ⟨a, _, hU'⟩ := hU
    rw [Finset.mem_image] at hU'
    obtain ⟨b, _, rfl⟩ := hU'
    exact hU_mem a b
  · obtain ⟨x, hxA, y, hyB, rfl⟩ := Set.mem_add.mp hz
    obtain ⟨a, has, x', hx', k, hk, hx'kx⟩ := Set.mem_iUnion₂.mp (hs hxA)
    obtain ⟨b, hbt, hx'y⟩ := hVa_prop a x' hx' y hyB
    have hUℱ : U_fn a b ∈ ℱ := by
      rw [Finset.mem_coe, Finset.mem_biUnion]
      exact ⟨a, has, Finset.mem_image.mpr ⟨b, hbt, rfl⟩⟩
    refine Set.mem_iUnion₂.mpr ⟨U_fn a b, hUℱ, ?_⟩
    have heq : x + y = (x' + y) + k := by
      have hx'kx' : x' + k = x := hx'kx
      rw [← hx'kx', add_right_comm]
    rw [heq, ← K.add_cone_idem (f ⁻¹' U_fn a b)]
    exact Set.add_mem_add hx'y hk

/-- Solid-cone weakly `K`-compact cancellation modulo `+ interior K` (part (i)): if `K` is solid
and `A, B, C` are nonempty, weakly `K`-compact, and `K`-convex, then
`A + C + interior K = C + B + interior K` implies `A + interior K = B + interior K`. -/
theorem cancel_add_interior_cone_eq {K : ProperCone ℝ E} (hK : K.IsSolid) {A B C : Set E}
    (_hA : K.IsWeaklyKCompact A) (hAconv : K.IsKConvex A)
    (_hB : K.IsWeaklyKCompact B) (hBconv : K.IsKConvex B)
    (hC : K.IsWeaklyKCompact C) (_hCconv : K.IsKConvex C)
    (heq : A + C + interior (K : Set E) = C + B + interior (K : Set E)) :
    A + interior (K : Set E) = B + interior (K : Set E) := by
  have hsub1 : (A + interior (K : Set E)) + C ⊆ C + B + interior (K : Set E) := by
    rw [add_right_comm, heq]
  have hcancel1 : A + interior (K : Set E) ⊆ B + interior (K : Set E) := by
    have hc := radstrom_cancel_solid_weaklyKCompact hK hC hsub1
    rwa [hBconv.convexHull_add_interior_eq] at hc
  have hsub2 : (B + interior (K : Set E)) + C ⊆ C + A + interior (K : Set E) := by
    have heq2 : (B + interior (K : Set E)) + C = C + A + interior (K : Set E) := by
      calc
        (B + interior (K : Set E)) + C = C + B + interior (K : Set E) := by ac_rfl
        _ = A + C + interior (K : Set E) := heq.symm
        _ = C + A + interior (K : Set E) := by rw [add_comm A C]
    exact heq2.subset
  have hcancel2 : B + interior (K : Set E) ⊆ A + interior (K : Set E) := by
    have hc := radstrom_cancel_solid_weaklyKCompact hK hC hsub2
    rwa [hAconv.convexHull_add_interior_eq] at hc
  exact le_antisymm hcancel1 hcancel2

/-- Solid-cone weakly `K`-compact excess invariance modulo `+ interior K` (part (ii)): if `K` is
solid and `A, B, C` are nonempty, weakly `K`-compact, and `K`-convex, then
`e(A + C + interior K, B + C + interior K) = e(A + interior K, B + interior K)`. -/
theorem setExcess_add_interior_cone_add_eq {K : ProperCone ℝ E} (hK : K.IsSolid) {A B C : Set E}
    (hA : K.IsWeaklyKCompact A) (_hAconv : K.IsKConvex A)
    (hB : K.IsWeaklyKCompact B) (hBconv : K.IsKConvex B)
    (hC : K.IsWeaklyKCompact C) (_hCconv : K.IsKConvex C) :
    Metric.setExcess (A + C + interior (K : Set E)) (B + C + interior (K : Set E)) =
      Metric.setExcess (A + interior (K : Set E)) (B + interior (K : Set E)) := by
  rw [Metric.setExcess_add_interior_eq hK, Metric.setExcess_add_interior_eq hK, add_right_comm B C]
  exact setExcess_add_cone_add_eq_of_isWeaklyKCompact hA.nonempty hB.nonempty hC
    (hBconv.closure_of_isKClosed hB.isKClosed)

/-- Commutative cancellative semigroup laws for `{A + interior K | A ∈ 𝒮}` where
`𝒮 = {S : Set E | S.Nonempty ∧ K.IsWeaklyKCompact S ∧ K.IsKConvex S}` for a solid proper cone
`K`, providing the algebraic prerequisites for Rådström's vector-space embedding theorem. -/
theorem semigroup_embeddability_weaklyKCompact_interior {K : ProperCone ℝ E} (hK : K.IsSolid) :
    let 𝒮 : Set (Set E) := {S : Set E | S.Nonempty ∧ K.IsWeaklyKCompact S ∧ K.IsKConvex S}
    let 𝒥 : Set (Set E) := {U : Set E | ∃ A ∈ 𝒮, U = A + interior (K : Set E)}
    (∀ A ∈ 𝒮, ∀ B ∈ 𝒮, A + B ∈ 𝒮) ∧
    (∀ U ∈ 𝒥, ∀ V ∈ 𝒥, U + V ∈ 𝒥) ∧
    (∀ U ∈ 𝒥, ∀ V ∈ 𝒥, U + V = V + U) ∧
    (∀ U ∈ 𝒥, ∀ V ∈ 𝒥, ∀ W ∈ 𝒥, (U + V) + W = U + (V + W)) ∧
    (∀ U ∈ 𝒥, ∀ V ∈ 𝒥, ∀ W ∈ 𝒥, U + W = V + W → U = V) ∧
    (∀ U ∈ 𝒥, ∀ V ∈ 𝒥, ∀ W ∈ 𝒥, W + U = W + V → U = V) := by
  intro 𝒮 𝒥
  have h𝒮_add : ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, A + B ∈ 𝒮 := fun A hA B hB ↦
    ⟨hA.1.add hB.1, isWeaklyKCompact_add hA.2.1 hB.2.1, hA.2.2.add hB.2.2⟩
  refine ⟨h𝒮_add, ?_, fun U _ V _ ↦ add_comm U V, fun U _ V _ W _ ↦ add_assoc U V W, ?_, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    refine ⟨A + B, h𝒮_add A hA B hB, ?_⟩
    calc
      (A + interior (K : Set E)) + (B + interior (K : Set E))
        = (A + B) + (interior (K : Set E) + interior (K : Set E)) := by ac_rfl
      _ = (A + B) + interior (K : Set E) := by rw [interior_add_interior_eq K]
  · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ _ ⟨C, hC, rfl⟩ heq
    have heq' : A + C + interior (K : Set E) = C + B + interior (K : Set E) := by
      calc
        A + C + interior (K : Set E)
          = A + C + (interior (K : Set E) + interior (K : Set E)) := by
              nth_rw 1 [← interior_add_interior_eq K]
        _ = (A + interior (K : Set E)) + (C + interior (K : Set E)) := by ac_rfl
        _ = (B + interior (K : Set E)) + (C + interior (K : Set E)) := heq
        _ = C + B + (interior (K : Set E) + interior (K : Set E)) := by ac_rfl
        _ = C + B + interior (K : Set E) := by rw [interior_add_interior_eq K]
    exact cancel_add_interior_cone_eq hK hA.2.1 hA.2.2 hB.2.1 hB.2.2 hC.2.1 hC.2.2 heq'
  · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ _ ⟨C, hC, rfl⟩ heq
    have heq' : A + C + interior (K : Set E) = C + B + interior (K : Set E) := by
      calc
        A + C + interior (K : Set E)
          = A + C + (interior (K : Set E) + interior (K : Set E)) := by
              nth_rw 1 [← interior_add_interior_eq K]
        _ = (C + interior (K : Set E)) + (A + interior (K : Set E)) := by ac_rfl
        _ = (C + interior (K : Set E)) + (B + interior (K : Set E)) := heq
        _ = C + B + (interior (K : Set E) + interior (K : Set E)) := by ac_rfl
        _ = C + B + interior (K : Set E) := by rw [interior_add_interior_eq K]
    exact cancel_add_interior_cone_eq hK hA.2.1 hA.2.2 hB.2.1 hB.2.2 hC.2.1 hC.2.2 heq'

end WeaklyKCompactInvariance

/-! ### `K`-bounded excess invariance and `K`-sequentially compact semigroup laws -/

section KSeqCompactInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `A, B, C` are nonempty, `C` is `K`-bounded, and `B + α • Metric.closedBall 0 1` is both
`K`-convex and `K`-closed for every `α > 0`, then `e(A + C, C + B + K) = e(A, B + K)`. -/
theorem setExcess_add_cone_add_eq_of_isKBounded {K : ProperCone ℝ E} {A B C : Set E}
    (_hA : A.Nonempty) (_hB : B.Nonempty) (hC : K.IsKBounded C)
    (hBα : ∀ α : ℝ, 0 < α →
      K.IsKConvex (B + α • Metric.closedBall (0 : E) 1) ∧
        K.IsKClosed (B + α • Metric.closedBall (0 : E) 1)) :
    Metric.setExcess (A + C) (C + B + (K : Set E)) = Metric.setExcess A (B + (K : Set E)) := by
  rw [Metric.setExcess_eq_sInf_closedBall, Metric.setExcess_eq_sInf_closedBall]
  refine iInf_congr fun α ↦ iInf_congr fun hα ↦ ?_
  let Bα : Set E := B + α • Metric.closedBall (0 : E) 1
  have h_iff : A + C ⊆ C + B + (K : Set E) + α • Metric.closedBall (0 : E) 1 ↔
      A ⊆ B + (K : Set E) + α • Metric.closedBall (0 : E) 1 := by
    refine ⟨fun hsub ↦ ?_, fun hsub ↦ ?_⟩
    · have hsub' : A + C ⊆ C + Bα + (K : Set E) := by
        have heq :
            C + B + (K : Set E) + α • Metric.closedBall (0 : E) 1 = C + Bα + (K : Set E) := by
          dsimp only [Bα]
          ac_rfl
        rwa [heq] at hsub
      have hcancel := radstrom_cancel_closure_convex_cone hC hsub'
      rw [(hBα α hα).1.convex_add.convexHull_eq, (hBα α hα).2.isClosed_add.closure_eq] at hcancel
      simpa only [Bα, add_right_comm] using hcancel
    · have hsub' := Set.add_subset_add_right (t := C) hsub
      have heq : B + (K : Set E) + α • Metric.closedBall (0 : E) 1 + C =
          C + B + (K : Set E) + α • Metric.closedBall (0 : E) 1 := by
        calc
          B + (K : Set E) + α • Metric.closedBall (0 : E) 1 + C
            = C + (B + (K : Set E) + α • Metric.closedBall (0 : E) 1) := add_comm _ C
          _ = C + B + (K : Set E) + α • Metric.closedBall (0 : E) 1 := by ac_rfl
      rwa [heq] at hsub'
  exact iInf_congr_Prop h_iff fun _ ↦ rfl

/-- If `B` is `K`-convex and `K`-sequentially compact and `Metric.closedBall 0 1` is `K`-closed,
then `B + α • Metric.closedBall 0 1` is both `K`-convex and `K`-closed for every `α > 0`. -/
theorem isKConvex_and_isKClosed_add_closedBall {K : ProperCone ℝ E} {B : Set E}
    (hBconv : K.IsKConvex B) (hBseq : K.IsKSeqCompact B)
    (hD : K.IsKClosed (Metric.closedBall (0 : E) 1)) {α : ℝ} (hα : 0 < α) :
    K.IsKConvex (B + α • Metric.closedBall (0 : E) 1) ∧
      K.IsKClosed (B + α • Metric.closedBall (0 : E) 1) :=
  ⟨hBconv.add ((convex_closedBall (0 : E) 1).smul α).isKConvex,
    hBseq.add_smul_closedBall_isKClosed hD hα.le⟩

/-- `K`-sequentially compact cancellation modulo `+ K` (part (i)): if `A, B, C` are nonempty,
`K`-sequentially compact, and `K`-convex, and `Metric.closedBall 0 1` is `K`-closed, then
`A + C + K = C + B + K` implies `A + K = B + K`. -/
theorem cancel_add_cone_eq_of_isKSeqCompact {K : ProperCone ℝ E} {A B C : Set E}
    (hAseq : K.IsKSeqCompact A) (hAconv : K.IsKConvex A)
    (hBseq : K.IsKSeqCompact B) (hBconv : K.IsKConvex B)
    (hCseq : K.IsKSeqCompact C) (_hCconv : K.IsKConvex C)
    (_hD : K.IsKClosed (Metric.closedBall (0 : E) 1))
    (heq : A + C + (K : Set E) = C + B + (K : Set E)) :
    A + (K : Set E) = B + (K : Set E) := by
  have hsub1 : A + C ⊆ C + B + (K : Set E) := by
    rw [← heq]
    exact K.subset_add_cone (A + C)
  have hcancel1 : A ⊆ B + (K : Set E) := by
    have hc := radstrom_cancel_closure_convex_cone hCseq.isKBounded hsub1
    rwa [hBconv.convex_add.convexHull_eq, hBseq.isKClosed.isClosed_add.closure_eq] at hc
  have hsub2 : B + C ⊆ C + A + (K : Set E) := by
    calc
      B + C ⊆ B + C + (K : Set E) := K.subset_add_cone (B + C)
      _ = C + B + (K : Set E) := by rw [add_comm B C]
      _ = A + C + (K : Set E) := heq.symm
      _ = C + A + (K : Set E) := by rw [add_comm A C]
  have hcancel2 : B ⊆ A + (K : Set E) := by
    have hc := radstrom_cancel_closure_convex_cone hCseq.isKBounded hsub2
    rwa [hAconv.convex_add.convexHull_eq, hAseq.isKClosed.isClosed_add.closure_eq] at hc
  refine le_antisymm ?_ ?_
  · calc
      A + (K : Set E) ⊆ (B + (K : Set E)) + (K : Set E) := Set.add_subset_add_right hcancel1
      _ = B + (K : Set E) := K.add_cone_idem B
  · calc
      B + (K : Set E) ⊆ (A + (K : Set E)) + (K : Set E) := Set.add_subset_add_right hcancel2
      _ = A + (K : Set E) := K.add_cone_idem A

/-- `K`-sequentially compact excess invariance modulo `+ K` (part (ii)): if `A, B, C` are nonempty,
`K`-sequentially compact, and `K`-convex, and `Metric.closedBall 0 1` is `K`-closed, then
`e(A + C + K, B + C + K) = e(A + K, B + K)`. -/
theorem setExcess_add_cone_add_eq_of_isKSeqCompact {K : ProperCone ℝ E} {A B C : Set E}
    (hAseq : K.IsKSeqCompact A) (_hAconv : K.IsKConvex A)
    (hBseq : K.IsKSeqCompact B) (hBconv : K.IsKConvex B)
    (hCseq : K.IsKSeqCompact C) (_hCconv : K.IsKConvex C)
    (hD : K.IsKClosed (Metric.closedBall (0 : E) 1)) :
    Metric.setExcess (A + C + (K : Set E)) (B + C + (K : Set E)) =
      Metric.setExcess (A + (K : Set E)) (B + (K : Set E)) := by
  rw [Metric.setExcess_add_cone_left, Metric.setExcess_add_cone_left, add_comm B C]
  exact setExcess_add_cone_add_eq_of_isKBounded hAseq.nonempty hBseq.nonempty hCseq.isKBounded
    fun _ hα ↦ isKConvex_and_isKClosed_add_closedBall hBconv hBseq hD hα

end KSeqCompactInvariance

end Papers.arxiv_2307_07185
