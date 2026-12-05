module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Zhang, "Spatial Process Approximations:
   Assessing Their Necessity", arXiv:2311.03201 (v1), https://arxiv.org/abs/2311.03201. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03201.PredictiveProcess
import PaperLib.Analysis.IntegralEquation.Compact
import PaperLib.Analysis.PositiveDefinite.MercerTrace

/-!
# Optimal Low-Rank Spatial Process Approximations (Optimality A and B)

This module proves the continuous-domain low-rank approximation optimality theorems from Section 4
and the Appendix of `arXiv:2311.03201v1` (`JRSSB.tex`):

1. **Optimality A rank-$k$ factor form (`kl_optimality_A_factor_lower_bound`)**: for every
   $a_0, \dots, a_{k-1} \in L^2(D)$ and $Z_0, \dots, Z_{k-1} \in L^2(\mathbb{P})$,
   $\int_D E(Y(s) - \sum_{r=0}^{k-1} a_r(s) Z_r)^2\,ds \ge \sum_{i=k}^\infty \lambda_i$.
2. **Optimality B (`optimality_B_lower_bound`, `optimality_B_attained`,
   `optimality_B_factor_lower_bound`)**: over $k$-dimensional subspaces $W_k \le H_n$ (or rank-$k$
   approximations with $Z_r \in H_n$),
   $\min_{W_k \le H_n} \int_D E(Y(s) - \Pi[Y(s) \mid W_k])^2\,ds =
   \sum_{i=k}^{n-1} \lambda_{n,i}^* + \int_D E(Y(s) - Y_n^*(s))^2\,ds$
   (Theorem 3 / `\label{Thm-Optm-B}`).

## Main declarations

* `CenteredSpatialProcess.kl_optimality_A_factor_lower_bound`: Optimality A rank-$k$ factor form.
* `CenteredSpatialProcess.optimality_B_lower_bound`, `CenteredSpatialProcess.optimality_B_attained`,
  `CenteredSpatialProcess.optimality_B_factor_lower_bound`: Theorem 3 (Optimality B).

## Source correspondence

* Formalized version: `arXiv:2311.03201v1` (`JRSSB.tex`).
* Section 4, Optimality A (lines 249–259): `kl_optimality_A_factor_lower_bound`.
* Section 4 & Appendix, Optimality B (`\label{Optim-B}`, `\label{Thm-Optm-B}`):
  `optimality_B_lower_bound`, `optimality_B_attained`, `optimality_B_factor_lower_bound`.

-/

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2311_03201

private lemma hilbertBasis_tsum_inner_sq_opt {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : HilbertBasis ι ℝ E) (x : E) :
    Summable (fun i : ι ↦ ⟪b i, x⟫_ℝ ^ 2) ∧ ∑' i : ι, ⟪b i, x⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
  have hsumm := b.summable_inner_mul_inner x x
  have htsum := b.tsum_inner_mul_inner x x
  have heq : (fun i : ι ↦ ⟪x, b i⟫_ℝ * ⟪b i, x⟫_ℝ) = fun i : ι ↦ ⟪b i, x⟫_ℝ ^ 2 := by
    ext i
    rw [real_inner_comm x (b i), sq]
  rw [heq] at hsumm htsum
  rw [real_inner_self_eq_norm_sq] at htsum
  exact ⟨hsumm, htsum⟩

private lemma orthonormalBasis_sum_inner_sq_opt {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (b : OrthonormalBasis ι ℝ E) (x : E) :
    ∑ i : ι, ⟪b i, x⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
  simpa using (hilbertBasis_tsum_inner_sq_opt b.toHilbertBasis x).2

private lemma norm_sub_starProjection_le_of_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : Submodule ℝ E) [U.HasOrthogonalProjection] {x z : E}
    (hz : z ∈ U) :
    ‖x - U.starProjection x‖ ≤ ‖x - z‖ := by
  have hPz : U.starProjection z = z := Submodule.starProjection_eq_self_iff.mpr hz
  have hdiff : x - U.starProjection x = (x - z) - U.starProjection (x - z) := by
    rw [map_sub, hPz]
    abel
  have horth : ⟪(x - z) - U.starProjection (x - z), U.starProjection (x - z)⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.sub_starProjection_mem_orthogonal (K := U) (x - z))
      (Submodule.le_orthogonal_orthogonal (K := U) (U.starProjection_apply_mem (x - z)))
  have hadd := norm_add_sq_real ((x - z) - U.starProjection (x - z)) (U.starProjection (x - z))
  rw [sub_add_cancel, horth] at hadd
  have hsq : ‖x - U.starProjection x‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
    rw [hdiff]
    nlinarith [sq_nonneg ‖U.starProjection (x - z)‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma eq_starProjection_of_mem_of_inner_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : Submodule ℝ E) [U.HasOrthogonalProjection] {x y : E}
    (hy : y ∈ U) (hinner : ∀ w ∈ U, ⟪y, w⟫_ℝ = ⟪x, w⟫_ℝ) :
    y = U.starProjection x := by
  have horth : y - U.starProjection x ∈ Uᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hproj := Submodule.inner_right_of_mem_orthogonal
      (Submodule.sub_starProjection_mem_orthogonal (K := U) x)
      (Submodule.le_orthogonal_orthogonal (K := U) hw)
    rw [inner_sub_left, sub_eq_zero] at hproj
    rw [inner_sub_right, real_inner_comm y w, real_inner_comm (U.starProjection x) w,
      hinner w hw, hproj, sub_self]
  have hself : y - U.starProjection x ∈ U := Submodule.sub_mem U hy (U.starProjection_apply_mem x)
  have hzero : ⟪y - U.starProjection x, y - U.starProjection x⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal horth
      (Submodule.le_orthogonal_orthogonal (K := U) hself)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

private lemma exists_finrank_subspace_sup_opt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} (W₀ : Submodule ℝ E)
    [FiniteDimensional ℝ W₀] (hW₀ : Module.finrank ℝ W₀ ≤ k)
    (hdim : ¬ FiniteDimensional ℝ E ∨ k ≤ Module.finrank ℝ E) :
    ∃ (W : Submodule ℝ E) (_ : FiniteDimensional ℝ W), W₀ ≤ W ∧ Module.finrank ℝ W = k := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hW₀
  induction m generalizing k with
  | zero =>
    exact ⟨W₀, inferInstance, le_rfl, by omega⟩
  | succ m ih =>
    have hdim1 : ¬ FiniteDimensional ℝ E ∨ k - 1 ≤ Module.finrank ℝ E :=
      hdim.imp id (fun h ↦ by omega)
    obtain ⟨W, hfinW, hW₀W, hrankW⟩ := ih (k := k - 1) (by omega) hdim1 (by omega)
    have hW_ne_top : W ≠ ⊤ := by
      intro htop
      rcases hdim with hnotfin | hle
      · apply hnotfin
        have htop_fin : FiniteDimensional ℝ (⊤ : Submodule ℝ E) := htop ▸ hfinW
        exact LinearEquiv.finiteDimensional (Submodule.topEquiv (R := ℝ) (M := E))
      · have hrank_top : Module.finrank ℝ W = Module.finrank ℝ E := by
          rw [htop]
          exact finrank_top ℝ E
        omega
    have hex_v : ∃ v : E, v ∉ W := by
      by_contra hall
      push Not at hall
      apply hW_ne_top
      exact eq_top_iff.mpr fun v _ ↦ hall v
    obtain ⟨v, hv⟩ := hex_v
    let L : Submodule ℝ E := Submodule.span ℝ {v}
    have hdisj : Disjoint W L := by
      rw [Submodule.disjoint_def]
      intro x hxW hxL
      rw [Submodule.mem_span_singleton] at hxL
      obtain ⟨c, rfl⟩ := hxL
      by_cases hc : c = 0
      · simp [hc]
      · exfalso
        apply hv
        simpa [hc] using W.smul_mem c⁻¹ hxW
    have hv_ne : v ≠ 0 := fun h0 ↦ hv (h0 ▸ W.zero_mem)
    have hrankL : Module.finrank ℝ L = 1 := finrank_span_singleton hv_ne
    have hfinL : FiniteDimensional ℝ L :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_singleton v)
    let W' : Submodule ℝ E := W ⊔ L
    have hfinW' : FiniteDimensional ℝ W' := Submodule.finiteDimensional_sup W L
    have hrankW' : Module.finrank ℝ W' = k := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq W L
      rw [hdisj.eq_bot, finrank_bot, add_zero, hrankW, hrankL] at hsup
      have hk1 : k - 1 + 1 = k := by omega
      rw [hk1] at hsup
      exact hsup
    exact ⟨W', hfinW', hW₀W.trans le_sup_left, hrankW'⟩

private lemma exists_finset_sum_ge_decreasingRearrangement_opt {ι : Type*}
    (nu : ι → ℝ) (hnu_nn : ∀ j, 0 ≤ nu j) (hnull : Tendsto nu cofinite (𝓝 0))
    (hbdd : BddAbove (Set.range nu)) (k : ℕ) :
    ∃ S : Finset {j : ι // 0 < nu j}, S.card ≤ k ∧
      ∑ r ∈ Finset.range k, TauCeti.decreasingRearrangement nu r ≤ ∑ j ∈ S, nu j.1 := by
  classical
  let P_pos := {j : ι // 0 < nu j}
  let nu_pos : P_pos → ℝ := fun j ↦ nu j.1
  have hnu_pos_nn : ∀ j : P_pos, 0 ≤ nu_pos j := fun j ↦ hnu_nn j.1
  have hnu_pos_bdd : BddAbove (Set.range nu_pos) :=
    hbdd.mono (Set.range_comp_subset_range Subtype.val nu)
  have hcomp_rearr : ∀ r : ℕ,
      TauCeti.decreasingRearrangement nu r = TauCeti.decreasingRearrangement nu_pos r := fun r ↦ by
    dsimp only [nu_pos, P_pos]
    exact (TauCeti.decreasingRearrangement_comp_subtypeVal
      (S := {j : ι | 0 < nu j}) (fun _ hpos ↦ hpos) r).symm
  simp_rw [hcomp_rearr]
  by_cases hkl0 : TauCeti.decreasingRearrangement nu_pos k = 0
  · have hfin_univ : {j : P_pos | 0 < nu_pos j}.Finite := by
      simpa only [hkl0] using TauCeti.finite_setOf_decreasingRearrangement_lt hnu_pos_bdd k
    set T : Finset P_pos := hfin_univ.toFinset
    have hT_card_le : T.card ≤ k :=
      TauCeti.card_le_of_forall_decreasingRearrangement_lt hnu_pos_bdd (s := T) (n := k)
        fun j hj ↦ by
          rw [hkl0]
          exact j.2
    have hmem_T : ∀ j : P_pos, j ∈ T := fun j ↦ hfin_univ.mem_toFinset.mpr j.2
    refine ⟨T, hT_card_le, ?_⟩
    rw [← Finset.sum_range_add_sum_Ico _ hT_card_le]
    have htail_zero : ∑ r ∈ Finset.Ico T.card k, TauCeti.decreasingRearrangement nu_pos r ≤ 0 := by
      refine Finset.sum_nonpos fun r hr ↦ ?_
      have hr_ge : T.card ≤ r := (Finset.mem_Ico.mp hr).1
      exact TauCeti.decreasingRearrangement_le_of_card_le (n := r) le_rfl hr_ge
        fun j hj ↦ (hj (hmem_T j)).elim
    let eqT : T ≃ Fin T.card := Finset.equivFin T
    let f : Fin T.card → ℝ := fun t ↦ nu_pos (eqT.symm t).1
    let σ := Tuple.sortDesc f
    have hsum_T : ∑ j ∈ T, nu_pos j = ∑ t : Fin T.card, f (σ t) := by
      have h1 : ∑ j ∈ T, nu_pos j = ∑ x : T, nu_pos x.1 :=
        (Finset.sum_coe_sort T fun x ↦ nu_pos x).symm
      rw [h1, ← eqT.symm.sum_comp, ← Equiv.sum_comp σ]
    have hhead_le : ∑ r ∈ Finset.range T.card, TauCeti.decreasingRearrangement nu_pos r ≤
        ∑ j ∈ T, nu_pos j := by
      rw [hsum_T, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      let P_t : Finset P_pos := (Finset.univ.filter fun u : Fin T.card ↦ u < t).image
        (fun u ↦ (eqT.symm (σ u)).1)
      have hcard_Pt : P_t.card ≤ t.1 := by
        calc P_t.card ≤ (Finset.univ.filter fun u : Fin T.card ↦ u < t).card :=
              Finset.card_image_le
          _ = t.1 := by
              rw [← Finset.card_range t.1]
              refine Finset.card_bij (fun (u : Fin T.card) _ ↦ u.1)
                (fun u hu ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
                (fun _ _ _ _ h ↦ Fin.ext h)
                (fun r hr ↦ ⟨⟨r, lt_trans (Finset.mem_range.mp hr) t.isLt⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)
      refine TauCeti.decreasingRearrangement_le_of_card_le (n := t.1)
        (hnu_pos_nn _) hcard_Pt fun j hj ↦ ?_
      let u : Fin T.card := σ.symm (eqT ⟨j, hmem_T j⟩)
      have hu_eq : (eqT.symm (σ u)).1 = j := by simp [u]
      have hnot_lt : ¬ u < t := fun hlt ↦
        hj (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hu_eq⟩)
      have hval : nu_pos j = f (σ u) := by simp [f, hu_eq]
      rw [hval]
      exact Tuple.antitone_sortDesc f (not_lt.mp hnot_lt)
    linarith
  · have ha_pos : 0 < TauCeti.decreasingRearrangement nu_pos k :=
      lt_of_le_of_ne (TauCeti.decreasingRearrangement_nonneg k) (Ne.symm hkl0)
    set a : ℝ := TauCeti.decreasingRearrangement nu_pos k
    have hfin_gt : {j : P_pos | a < nu_pos j}.Finite :=
      TauCeti.finite_setOf_decreasingRearrangement_lt hnu_pos_bdd k
    have hfin_half : {j : P_pos | a / 2 < nu_pos j}.Finite := by
      have hcomp : {j : ι | a / 2 < nu j}ᶜ ∈ cofinite := by
        have hev := (tendsto_order.mp hnull).2 (a / 2) (half_pos ha_pos)
        refine hev.mono fun j hj hmem ↦ ?_
        rw [Set.mem_ofPred_eq] at hmem
        linarith
      have hfin_half_s : {j : ι | a / 2 < nu j}.Finite := by
        simpa using Filter.mem_cofinite.mp hcomp
      exact hfin_half_s.preimage Subtype.val_injective.injOn
    have hfin_ge : {j : P_pos | a ≤ nu_pos j}.Finite :=
      hfin_half.subset fun j hj ↦ by
        rw [Set.mem_ofPred_eq] at hj ⊢
        linarith
    set S_gt : Finset P_pos := hfin_gt.toFinset
    set S_ge : Finset P_pos := hfin_ge.toFinset
    have hgt_sub_ge : S_gt ⊆ S_ge := fun j hj ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hj ⊢
      exact hj.le
    have hgt_card_le : S_gt.card ≤ k :=
      TauCeti.card_le_of_forall_decreasingRearrangement_lt hnu_pos_bdd (s := S_gt) (n := k)
        fun j hj ↦ by
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hj
          exact hj
    have hk_le_ge_card : k ≤ S_ge.card := by
      by_contra hlt
      push Not at hlt
      have hSge_le : S_ge.card ≤ k := Nat.le_of_lt hlt
      set S_diff : Finset P_pos := hfin_half.toFinset \ S_ge
      let b : ℝ := if hne : S_diff.Nonempty then
        max (a / 2) (S_diff.sup' hne fun j ↦ nu_pos j) else a / 2
      have hb_nn : 0 ≤ b := by
        dsimp only [b]
        split_ifs
        · exact le_max_of_le_left (half_pos ha_pos).le
        · exact (half_pos ha_pos).le
      have hb_lt_a : b < a := by
        dsimp only [b]
        split_ifs with hne
        · rw [max_lt_iff]
          refine ⟨by linarith, ?_⟩
          rw [Finset.sup'_lt_iff]
          intro j hj
          have hnot_ge : j ∉ S_ge := (Finset.mem_sdiff.mp hj).2
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hnot_ge
          exact hnot_ge
        · linarith
      have hle_b : ∀ j ∉ S_ge, nu_pos j ≤ b := by
        intro j hj
        by_cases hhalf : a / 2 < nu_pos j
        · have hmem_diff : j ∈ S_diff :=
            Finset.mem_sdiff.mpr ⟨hfin_half.mem_toFinset.mpr hhalf, hj⟩
          have hne : S_diff.Nonempty := ⟨j, hmem_diff⟩
          simp only [b, hne, ↓reduceDIte]
          exact le_max_of_le_right (Finset.le_sup' (fun x : P_pos ↦ nu_pos x) hmem_diff)
        · push Not at hhalf
          dsimp only [b]
          split_ifs
          · exact le_max_of_le_left hhalf
          · exact hhalf
      have hrearr_le :=
        TauCeti.decreasingRearrangement_le_of_card_le (n := k) hb_nn hSge_le hle_b
      linarith
    have hsdiff_card : (S_ge \ S_gt).card = S_ge.card - S_gt.card :=
      Finset.card_sdiff_of_subset hgt_sub_ge
    obtain ⟨R, hR_sub, hR_card⟩ :=
      Finset.exists_subset_card_eq (by omega : k - S_gt.card ≤ (S_ge \ S_gt).card)
    set T : Finset P_pos := S_gt ∪ R
    have hdisj_gt_R : Disjoint S_gt R :=
      Finset.disjoint_left.mpr fun j hjS hiR ↦ (Finset.mem_sdiff.mp (hR_sub hiR)).2 hjS
    have hT_card : T.card = k := by
      rw [Finset.card_union_of_disjoint hdisj_gt_R, hR_card]
      omega
    have hSgt_sub_T : S_gt ⊆ T := Finset.subset_union_left
    have hT_sub_Sge : T ⊆ S_ge := Finset.union_subset hgt_sub_ge (hR_sub.trans Finset.sdiff_subset)
    refine ⟨T, hT_card.le, ?_⟩
    let eqT : T ≃ Fin T.card := Finset.equivFin T
    let f : Fin T.card → ℝ := fun t ↦ nu_pos (eqT.symm t).1
    let σ := Tuple.sortDesc f
    have hsum_T : ∑ j ∈ T, nu_pos j = ∑ t : Fin T.card, f (σ t) := by
      have h1 : ∑ j ∈ T, nu_pos j = ∑ x : T, nu_pos x.1 :=
        (Finset.sum_coe_sort T fun x ↦ nu_pos x).symm
      rw [h1, ← eqT.symm.sum_comp, ← Equiv.sum_comp σ]
    rw [hsum_T, ← hT_card, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    let P_t : Finset P_pos := (Finset.univ.filter fun u : Fin T.card ↦ u < t).image
      (fun u ↦ (eqT.symm (σ u)).1)
    have hcard_Pt : P_t.card ≤ t.1 := by
      calc P_t.card ≤ (Finset.univ.filter fun u : Fin T.card ↦ u < t).card :=
            Finset.card_image_le
        _ = t.1 := by
            rw [← Finset.card_range t.1]
            refine Finset.card_bij (fun (u : Fin T.card) _ ↦ u.1)
              (fun u hu ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
              (fun _ _ _ _ h ↦ Fin.ext h)
              (fun r hr ↦ ⟨⟨r, lt_trans (Finset.mem_range.mp hr) t.isLt⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)
    refine TauCeti.decreasingRearrangement_le_of_card_le (n := t.1)
      (hnu_pos_nn _) hcard_Pt fun j hj ↦ ?_
    by_cases hjT : j ∈ T
    · let u : Fin T.card := σ.symm (eqT ⟨j, hjT⟩)
      have hu_eq : (eqT.symm (σ u)).1 = j := by simp [u]
      have hnot_lt : ¬ u < t := fun hlt ↦
        hj (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hu_eq⟩)
      have hval : nu_pos j = f (σ u) := by simp [f, hu_eq]
      rw [hval]
      exact Tuple.antitone_sortDesc f (not_lt.mp hnot_lt)
    · have hnot_gt : j ∉ S_gt := fun hmem ↦ hjT (hSgt_sub_T hmem)
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt] at hnot_gt
      have ht_ge : a ≤ f (σ t) := by
        have ht_mem : (eqT.symm (σ t)).1 ∈ S_ge := hT_sub_Sge (eqT.symm (σ t)).2
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at ht_mem
        exact ht_mem
      exact hnot_gt.trans ht_ge

namespace CenteredSpatialProcess

variable {d : ℕ} {Ω : Type*} [MeasureSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (proc : CenteredSpatialProcess d Ω P)

private noncomputable def sampleSubspaceHilbert {n : ℕ} (s : Fin n → proc.domain) :
    Submodule ℝ proc.processHilbertSpace :=
  (proc.sampleSubspace s).comap proc.processHilbertSpace.subtype

private lemma map_sampleSubspaceHilbert {n : ℕ} (s : Fin n → proc.domain) :
    (proc.sampleSubspaceHilbert s).map proc.processHilbertSpace.subtype =
      proc.sampleSubspace s := by
  ext v
  simp only [sampleSubspaceHilbert, Submodule.mem_map, Submodule.coe_subtype]
  exact ⟨fun ⟨u, hu, huv⟩ ↦ huv ▸ hu,
    fun hv ↦ ⟨⟨v, proc.sampleSubspace_le_processHilbertSpace s hv⟩, hv, rfl⟩⟩

private lemma finiteDimensional_sampleSubspaceHilbert {n : ℕ} (s : Fin n → proc.domain) :
    FiniteDimensional ℝ (proc.sampleSubspaceHilbert s) := by
  have heq : (proc.sampleSubspaceHilbert s).map proc.processHilbertSpace.subtype =
      proc.sampleSubspace s := proc.map_sampleSubspaceHilbert s
  have hfin_map : FiniteDimensional ℝ
      ((proc.sampleSubspaceHilbert s).map proc.processHilbertSpace.subtype) := by
    rw [heq]
    infer_instance
  exact LinearEquiv.finiteDimensional
    (Submodule.equivMapOfInjective proc.processHilbertSpace.subtype
      (fun _ _ h ↦ Subtype.ext h) (proc.sampleSubspaceHilbert s)).symm

private lemma completeSpace_sampleSubspaceHilbert {n : ℕ} (s : Fin n → proc.domain) :
    CompleteSpace (proc.sampleSubspaceHilbert s) := by
  have := proc.finiteDimensional_sampleSubspaceHilbert s
  exact FiniteDimensional.completeSpace ℝ (proc.sampleSubspaceHilbert s)

private lemma inner_analysisOp_eq_inner_proj {n : ℕ} (s : Fin n → proc.domain)
    (hcomp : CompleteSpace (proc.sampleSubspaceHilbert s))
    (P_Hn : proc.processHilbertSpace →L[ℝ] proc.processHilbertSpace)
    (hPHn_def : P_Hn = (proc.sampleSubspaceHilbert s).subtypeL.comp
      (proc.sampleSubspaceHilbert s).orthogonalProjectionOnto)
    (v : proc.processHilbertSpace) (hv : (v : Lp ℝ 2 P) ∈ proc.sampleSubspace s)
    (g : Lp ℝ 2 proc.domainMeasure) :
    ⟪g, proc.analysisOp v⟫_ℝ = ⟪P_Hn (proc.analysisOp.adjoint g), v⟫_ℝ := by
  let Hn := proc.sampleSubspaceHilbert s
  have : CompleteSpace Hn := hcomp
  have hv_PHn : P_Hn v = v := by
    rw [hPHn_def]
    have h1 : ⟪v, v - Hn.subtypeL (Hn.orthogonalProjectionOnto v)⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (show v ∈ Hn from hv)
        (Submodule.sub_starProjection_mem_orthogonal (K := Hn) v)
    have h2 : ⟪Hn.subtypeL (Hn.orthogonalProjectionOnto v),
        v - Hn.subtypeL (Hn.orthogonalProjectionOnto v)⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Hn.orthogonalProjectionOnto v).2
        (Submodule.sub_starProjection_mem_orthogonal (K := Hn) v)
    have h3 : ⟪v - Hn.subtypeL (Hn.orthogonalProjectionOnto v),
        v - Hn.subtypeL (Hn.orthogonalProjectionOnto v)⟫_ℝ = 0 := by
      rw [inner_sub_left, h1, h2, sub_zero]
    exact (sub_eq_zero.mp (inner_self_eq_zero.mp h3)).symm
  have hadj : ⟪v, proc.analysisOp.adjoint g⟫_ℝ = ⟪proc.analysisOp v, g⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_right proc.analysisOp v g
  have horth : ⟪P_Hn v, proc.analysisOp.adjoint g - P_Hn (proc.analysisOp.adjoint g)⟫_ℝ = 0 := by
    rw [hPHn_def]
    exact Submodule.inner_right_of_mem_orthogonal
      (Hn.orthogonalProjectionOnto v).2
      (Submodule.sub_starProjection_mem_orthogonal (K := Hn) (proc.analysisOp.adjoint g))
  have hsub : ⟪P_Hn v, proc.analysisOp.adjoint g⟫_ℝ -
      ⟪P_Hn v, P_Hn (proc.analysisOp.adjoint g)⟫_ℝ = 0 := by
    rwa [inner_sub_right] at horth
  have hproj : ⟪P_Hn v, proc.analysisOp.adjoint g⟫_ℝ =
      ⟪P_Hn v, P_Hn (proc.analysisOp.adjoint g)⟫_ℝ :=
    sub_eq_zero.mp hsub
  calc ⟪g, proc.analysisOp v⟫_ℝ
      = ⟪proc.analysisOp v, g⟫_ℝ := (real_inner_comm g (proc.analysisOp v)).symm
    _ = ⟪v, proc.analysisOp.adjoint g⟫_ℝ := hadj.symm
    _ = ⟪P_Hn v, proc.analysisOp.adjoint g⟫_ℝ := by rw [hv_PHn]
    _ = ⟪P_Hn v, P_Hn (proc.analysisOp.adjoint g)⟫_ℝ := hproj
    _ = ⟪P_Hn (proc.analysisOp.adjoint g), P_Hn v⟫_ℝ :=
        (real_inner_comm (P_Hn v) (P_Hn (proc.analysisOp.adjoint g))).symm
    _ = ⟪P_Hn (proc.analysisOp.adjoint g), v⟫_ℝ := by rw [hv_PHn]

private lemma predictive_norm_sq_analysisOp {n : ℕ} (s : Fin n → proc.domain)
    (hcomp : CompleteSpace (proc.sampleSubspaceHilbert s))
    (P_Hn : proc.processHilbertSpace →L[ℝ] proc.processHilbertSpace)
    (hPHn_def : P_Hn = (proc.sampleSubspaceHilbert s).subtypeL.comp
      (proc.sampleSubspaceHilbert s).orthogonalProjectionOnto)
    {ι : Type} (e : HilbertBasis ι ℝ (Lp ℝ 2 proc.domainMeasure)) (nu : ι → ℝ)
    (hnu_nn : ∀ j, 0 ≤ nu j)
    (hA_inner : ∀ j, nu j = ‖P_Hn (proc.analysisOp.adjoint (e j))‖ ^ 2)
    (v : proc.processHilbertSpace) (hv : (v : Lp ℝ 2 P) ∈ proc.sampleSubspace s) :
    ‖proc.analysisOp v‖ ^ 2 =
      ∑' j : {j : ι // 0 < nu j},
        nu j.1 * ⟪(Real.sqrt (nu j.1))⁻¹ • P_Hn (proc.analysisOp.adjoint (e j.1)), v⟫_ℝ ^ 2 := by
  classical
  let P_pos := {j : ι // 0 < nu j}
  obtain ⟨hsumm_e, hp_e⟩ := hilbertBasis_tsum_inner_sq_opt e (proc.analysisOp v)
  have heq_e : (fun j : ι ↦ ⟪e j, proc.analysisOp v⟫_ℝ ^ 2) =
      fun j : ι ↦ ⟪P_Hn (proc.analysisOp.adjoint (e j)), v⟫_ℝ ^ 2 := by
    ext j
    exact congrArg (· ^ 2)
      (proc.inner_analysisOp_eq_inner_proj s hcomp P_Hn hPHn_def v hv (e j))
  rw [heq_e] at hp_e
  have hsupp : Function.support (fun j : ι ↦ ⟪P_Hn (proc.analysisOp.adjoint (e j)), v⟫_ℝ ^ 2) ⊆
      {j : ι | 0 < nu j} := by
    intro j hj
    simp only [Function.mem_support, ne_eq] at hj
    change 0 < nu j
    by_contra hle
    push Not at hle
    have hnu0 : nu j = 0 := le_antisymm hle (hnu_nn j)
    have hP0 : P_Hn (proc.analysisOp.adjoint (e j)) = 0 := by
      have hsq := hA_inner j
      rw [hnu0] at hsq
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq.symm)
    exact hj (by simp [hP0])
  have htsum_sub :
      ∑' j : P_pos, ⟪P_Hn (proc.analysisOp.adjoint (e j.1)), v⟫_ℝ ^ 2 =
        ∑' j : ι, ⟪P_Hn (proc.analysisOp.adjoint (e j)), v⟫_ℝ ^ 2 :=
    (tsum_subtype {j : ι | 0 < nu j}
      (fun j ↦ ⟪P_Hn (proc.analysisOp.adjoint (e j)), v⟫_ℝ ^ 2)).trans
      (by rw [Set.indicator_eq_self.mpr hsupp])
  rw [← hp_e, ← htsum_sub]
  refine tsum_congr fun j ↦ ?_
  simp only [inner_smul_left, conj_trivial, mul_pow, inv_pow, Real.sq_sqrt j.2.le]
  have hne : nu j.1 ≠ 0 := ne_of_gt j.2
  field_simp

private lemma exists_predictive_eigensystem {n : ℕ} (s : Fin n → proc.domain) :
    ∃ (ι : Type) (_ : HilbertBasis ι ℝ (Lp ℝ 2 proc.domainMeasure)) (nu : ι → ℝ),
      (∀ j, 0 ≤ nu j) ∧
      Tendsto nu cofinite (𝓝 0) ∧
      BddAbove (Set.range nu) ∧
      (∀ r, proc.predictiveKlEigenvalue s r =
        TauCeti.decreasingRearrangement (fun j : {j : ι // 0 < nu j} ↦ nu j.1) r) ∧
      (∃ (ξ : {j : ι // 0 < nu j} → proc.processHilbertSpace),
        Orthonormal ℝ ξ ∧
        (∀ j, (ξ j : Lp ℝ 2 P) ∈ proc.sampleSubspace s) ∧
        (∀ (v : proc.processHilbertSpace), (v : Lp ℝ 2 P) ∈ proc.sampleSubspace s →
          ‖proc.analysisOp v‖ ^ 2 = ∑' j : {j : ι // 0 < nu j}, nu j.1 * ⟪ξ j, v⟫_ℝ ^ 2)) := by
  classical
  let Hn : Submodule ℝ proc.processHilbertSpace := proc.sampleSubspaceHilbert s
  have hfin_Hn : FiniteDimensional ℝ Hn := proc.finiteDimensional_sampleSubspaceHilbert s
  have hcomp_Hn : CompleteSpace Hn := proc.completeSpace_sampleSubspaceHilbert s
  set P_Hn : proc.processHilbertSpace →L[ℝ] proc.processHilbertSpace :=
    Hn.subtypeL.comp Hn.orthogonalProjectionOnto with hPHn_def
  have hPHn_mem (v : proc.processHilbertSpace) : P_Hn v ∈ Hn := by
    rw [hPHn_def]
    exact (Hn.orthogonalProjectionOnto v).2
  have hPHn_orth (v : proc.processHilbertSpace) : v - P_Hn v ∈ Hnᗮ := by
    rw [hPHn_def]
    exact Submodule.sub_starProjection_mem_orthogonal (K := Hn) v
  have hPHn_inner (v w : proc.processHilbertSpace) : ⟪P_Hn v, w⟫_ℝ = ⟪P_Hn v, P_Hn w⟫_ℝ := by
    have horth : ⟪P_Hn v, w - P_Hn w⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (hPHn_mem v) (hPHn_orth w)
    rw [inner_sub_right, sub_eq_zero] at horth
    exact horth
  have hA_comp : IsCompactOperator (proc.predictiveKernelIntegralOp s) :=
    isCompactOperator_hilbertSchmidtIntegralCLM _
  have hA_pos : (proc.predictiveKernelIntegralOp s).IsPositive :=
    isPositive_hilbertSchmidtIntegralCLM_of_posSemidef fun m x ↦ by
      have hgram : (Matrix.of fun a b ↦ proc.predictiveCovKernel s (x a, x b)) =
          Matrix.gram ℝ (fun a : Fin m ↦ proc.predictiveProcess s (x a)) := by
        ext a b
        simp [Matrix.gram, proc.predictiveCovKernel_def]
      rw [hgram]
      exact Matrix.posSemidef_gram ℝ _
  obtain ⟨ι, e, nu, he_coe, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector hA_comp hA_pos.isSymmetric
  have hAe (j : ι) : proc.predictiveKernelIntegralOp s (e j) = nu j • e j := by
    rw [he_coe]; exact (hev j).apply_eq_smul
  have hnu_nn (j : ι) : 0 ≤ nu j := by
    have hp := hA_pos.inner_nonneg_right (e j)
    rwa [hAe, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 j, one_pow, mul_one]
      at hp
  have horth : Pairwise fun j l ↦
      ⟪proc.predictiveKernelIntegralOp s (e j), proc.predictiveKernelIntegralOp s (e l)⟫_ℝ = 0 :=
    fun j l hjl ↦ by
      dsimp only
      rw [hAe j, hAe l, inner_smul_left, inner_smul_right, e.orthonormal.inner_eq_zero hjl,
        mul_zero, mul_zero]
  have hnorm : ∀ j, ‖proc.predictiveKernelIntegralOp s (e j)‖ = nu j := fun j ↦ by
    rw [hAe j, norm_smul, Real.norm_eq_abs, e.orthonormal.1 j, mul_one, abs_of_nonneg (hnu_nn j)]
  have hnull : Tendsto nu cofinite (𝓝 0) := by
    simpa only [hnorm] using e.orthonormal.tendsto_norm_apply_cofinite hA_comp
  have hbdd : BddAbove (Set.range nu) := ⟨‖proc.predictiveKernelIntegralOp s‖, by
    rintro _ ⟨j, rfl⟩
    simpa [hnorm j, e.orthonormal.1 j] using (proc.predictiveKernelIntegralOp s).le_opNorm (e j)⟩
  have hkl_eq (r : ℕ) : proc.predictiveKlEigenvalue s r = TauCeti.decreasingRearrangement nu r := by
    rw [proc.predictiveKlEigenvalue_def, e.singularValue_eq_decreasingRearrangement horth r]
    simp_rw [hnorm]
  have hA_fac : proc.predictiveKernelIntegralOp s =
      proc.analysisOp.comp (P_Hn.comp proc.analysisOp.adjoint) := by
    rw [hPHn_def]
    exact proc.predictiveKernelIntegralOp_eq_comp s
  have hA_inner (j : ι) : nu j = ‖P_Hn (proc.analysisOp.adjoint (e j))‖ ^ 2 := by
    have h1 : ⟪e j, proc.predictiveKernelIntegralOp s (e j)⟫_ℝ = nu j := by
      rw [hAe j, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 j, one_pow, mul_one]
    rw [← h1, hA_fac, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left proc.analysisOp _ (e j),
      real_inner_comm, hPHn_inner, real_inner_self_eq_norm_sq]
  let P_pos := {j : ι // 0 < nu j}
  let ξ : P_pos → proc.processHilbertSpace := fun j ↦
    (Real.sqrt (nu j.1))⁻¹ • P_Hn (proc.analysisOp.adjoint (e j.1))
  have hξ_mem (j : P_pos) : (ξ j : Lp ℝ 2 P) ∈ proc.sampleSubspace s :=
    Submodule.smul_mem _ _ (hPHn_mem (proc.analysisOp.adjoint (e j.1)))
  have hξ_orth : Orthonormal ℝ ξ := by
    rw [orthonormal_iff_ite]
    intro j l
    have hinner_PHn : ⟪P_Hn (proc.analysisOp.adjoint (e j.1)),
        P_Hn (proc.analysisOp.adjoint (e l.1))⟫_ℝ =
        ⟪e j.1, proc.predictiveKernelIntegralOp s (e l.1)⟫_ℝ := by
      rw [real_inner_comm, ← hPHn_inner, real_inner_comm,
        ContinuousLinearMap.adjoint_inner_left proc.analysisOp _ (e j.1),
        hA_fac, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, hPHn_def, ContinuousLinearMap.comp_apply]
    simp only [ξ, inner_smul_left, inner_smul_right, conj_trivial, hinner_PHn, hAe l.1]
    by_cases hjl : j = l
    · subst hjl
      have he1 : ⟪e j.1, e j.1⟫_ℝ = 1 := by
        have h0 := orthonormal_iff_ite.mp e.orthonormal j.1 j.1
        rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim] at h0
        exact h0
      rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, he1]
      simp only [mul_one, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt j.2.le,
        inv_mul_cancel₀ (ne_of_gt j.2)]
    · have hval : j.1 ≠ l.1 := fun h ↦ hjl (Subtype.ext h)
      simp only [ite_eq_right_iff.mpr fun h ↦ (hjl h).elim, e.orthonormal.inner_eq_zero hval,
        mul_zero]
  refine ⟨ι, e, nu, hnu_nn, hnull, hbdd, ?_, ξ, hξ_orth, hξ_mem,
    fun v hv ↦ proc.predictive_norm_sq_analysisOp s hcomp_Hn P_Hn hPHn_def
      e nu hnu_nn hA_inner v hv⟩
  intro r
  rw [hkl_eq r]
  exact (TauCeti.decreasingRearrangement_comp_subtypeVal
    (S := {j : ι | 0 < nu j}) (fun _ hpos ↦ hpos) r).symm

/-- **Theorem 3 / Optimality B (Lower Bound)** (`arXiv:2311.03201v1`, `\label{Thm-Optm-B}`):
for every $k$-dimensional subspace $W_k \le H_n$,
$\int_D E(Y(s) - \Pi[Y(s) \mid W_k])^2\,ds \ge \sum_{i=k}^{n-1} \lambda_{n,i}^* +
\int_D E(Y(s) - Y_n^*(s))^2\,ds$. -/
theorem optimality_B_lower_bound {n k : ℕ} (hk : k ≤ n) (s : Fin n → proc.domain)
    {W : Submodule ℝ proc.processHilbertSpace} [FiniteDimensional ℝ W]
    (hW : W.map proc.processHilbertSpace.subtype ≤ proc.sampleSubspace s)
    (hdim : Module.finrank ℝ W = k) :
    (∑ i ∈ Finset.Ico k n, proc.predictiveKlEigenvalue s i) +
      (∫ x : proc.domain, ‖proc.field x - proc.predictiveProcess s x‖ ^ 2 ∂proc.domainMeasure) ≤
    ∫ x : proc.domain,
      ‖proc.field x - (W.map proc.processHilbertSpace.subtype).starProjection (proc.field x)‖ ^ 2
        ∂proc.domainMeasure := by
  classical
  rw [proc.optimality_B_projection_split s hW, add_comm]
  refine add_le_add_right ?_ _
  obtain ⟨u⟩ : Nonempty (OrthonormalBasis (Fin k) ℝ W) :=
    ⟨(stdOrthonormalBasis ℝ W).reindex (finCongr hdim)⟩
  set W_Lp : Submodule ℝ (Lp ℝ 2 P) := W.map proc.processHilbertSpace.subtype with hWLp_def
  have hfin_W_Lp : FiniteDimensional ℝ W_Lp := hWLp_def ▸ inferInstance
  have hcomp_W_Lp : CompleteSpace W_Lp := FiniteDimensional.completeSpace ℝ W_Lp
  let b_Lp : OrthonormalBasis (Fin k) ℝ W_Lp :=
    (OrthonormalBasis.mk (v := fun j : Fin k ↦
        (⟨((u j : proc.processHilbertSpace) : Lp ℝ 2 P),
          hWLp_def ▸ Submodule.mem_map_of_mem (u j).2⟩ : W_Lp))
      (by
        rw [orthonormal_iff_ite]
        intro j l
        change ⟪u j, u l⟫_ℝ = _
        rw [orthonormal_iff_ite.mp u.orthonormal j l])
      (by
        have hspan := u.toBasis.span_eq
        rintro x -
        have hx2 : (x : Lp ℝ 2 P) ∈ W.map proc.processHilbertSpace.subtype := hWLp_def ▸ x.2
        obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hx2
        have hx_eq : x = ⟨(y : Lp ℝ 2 P), hWLp_def ▸ Submodule.mem_map_of_mem hy⟩ :=
          Subtype.ext hyx.symm
        rw [hx_eq]
        let yW : W := ⟨y, hy⟩
        have hy_mem : yW ∈ Submodule.span ℝ (Set.range u) := hspan ▸ trivial
        refine Submodule.span_induction
          (p := fun (v : W) _ ↦ (⟨((v : proc.processHilbertSpace) : Lp ℝ 2 P),
            hWLp_def ▸ Submodule.mem_map_of_mem v.2⟩ : W_Lp) ∈
            Submodule.span ℝ (Set.range fun j : Fin k ↦
              (⟨((u j : proc.processHilbertSpace) : Lp ℝ 2 P),
                hWLp_def ▸ Submodule.mem_map_of_mem (u j).2⟩ : W_Lp)))
          (fun v hv ↦ by obtain ⟨j, rfl⟩ := hv; exact Submodule.subset_span ⟨j, rfl⟩)
          (by
            have h0 : (⟨(((0 : W) : proc.processHilbertSpace) : Lp ℝ 2 P),
                hWLp_def ▸ Submodule.mem_map_of_mem (0 : W).2⟩ : W_Lp) = 0 := Subtype.ext rfl
            rw [h0]
            exact zero_mem _)
          (fun v₁ v₂ _ _ ha hb ↦ by
            have hadd : (⟨(((v₁ + v₂ : W) : proc.processHilbertSpace) : Lp ℝ 2 P),
                hWLp_def ▸ Submodule.mem_map_of_mem (v₁ + v₂).2⟩ : W_Lp) =
                ⟨((v₁ : proc.processHilbertSpace) : Lp ℝ 2 P),
                  hWLp_def ▸ Submodule.mem_map_of_mem v₁.2⟩ +
                ⟨((v₂ : proc.processHilbertSpace) : Lp ℝ 2 P),
                  hWLp_def ▸ Submodule.mem_map_of_mem v₂.2⟩ := Subtype.ext rfl
            rw [hadd]
            exact add_mem ha hb)
          (fun c v _ ha ↦ by
            have hsmul : (⟨(((c • v : W) : proc.processHilbertSpace) : Lp ℝ 2 P),
                hWLp_def ▸ Submodule.mem_map_of_mem (c • v).2⟩ : W_Lp) =
                c • ⟨((v : proc.processHilbertSpace) : Lp ℝ 2 P),
                  hWLp_def ▸ Submodule.mem_map_of_mem v.2⟩ := Subtype.ext rfl
            rw [hsmul]
            exact Submodule.smul_mem _ c ha)
          hy_mem))
  have hW_Lp_le : W_Lp ≤ proc.sampleSubspace s := hWLp_def ▸ hW
  have hpt (x : proc.domain) :
      ‖proc.predictiveProcess s x - W_Lp.starProjection (proc.predictiveProcess s x)‖ ^ 2 =
        ‖proc.predictiveProcess s x‖ ^ 2 -
          ∑ j : Fin k, ⟪proc.field x, ((u j : proc.processHilbertSpace) : Lp ℝ 2 P)⟫_ℝ ^ 2 := by
    have horth : ⟪proc.predictiveProcess s x - W_Lp.starProjection (proc.predictiveProcess s x),
        W_Lp.starProjection (proc.predictiveProcess s x)⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal
        (Submodule.sub_starProjection_mem_orthogonal (K := W_Lp) (proc.predictiveProcess s x))
        (Submodule.le_orthogonal_orthogonal (K := W_Lp)
          (Submodule.starProjection_apply_mem W_Lp (proc.predictiveProcess s x)))
    have hpyth :
        ‖proc.predictiveProcess s x - W_Lp.starProjection (proc.predictiveProcess s x)‖ ^ 2 +
        ‖W_Lp.starProjection (proc.predictiveProcess s x)‖ ^ 2 =
        ‖proc.predictiveProcess s x‖ ^ 2 := by
      have hadd := norm_add_sq_real
        (proc.predictiveProcess s x - W_Lp.starProjection (proc.predictiveProcess s x))
        (W_Lp.starProjection (proc.predictiveProcess s x))
      rw [sub_add_cancel, horth] at hadd
      linarith
    have hproj_norm : ‖W_Lp.starProjection (proc.predictiveProcess s x)‖ ^ 2 =
        ∑ j : Fin k, ⟪proc.field x, ((u j : proc.processHilbertSpace) : Lp ℝ 2 P)⟫_ℝ ^ 2 := by
      let ps : W_Lp := ⟨W_Lp.starProjection (proc.predictiveProcess s x),
        Submodule.starProjection_apply_mem W_Lp (proc.predictiveProcess s x)⟩
      have hp : ∑ j : Fin k, ⟪b_Lp j, ps⟫_ℝ ^ 2 =
          ‖W_Lp.starProjection (proc.predictiveProcess s x)‖ ^ 2 :=
        orthonormalBasis_sum_inner_sq_opt b_Lp ps
      rw [← hp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_comm]
      have hmem_j : (b_Lp j : Lp ℝ 2 P) ∈ W_Lp := (b_Lp j).2
      have hproj1 : ⟪W_Lp.starProjection (proc.predictiveProcess s x), (b_Lp j : Lp ℝ 2 P)⟫_ℝ =
          ⟪proc.predictiveProcess s x, (b_Lp j : Lp ℝ 2 P)⟫_ℝ := by
        rw [Submodule.inner_starProjection_left_eq_right,
          Submodule.starProjection_eq_self_iff.mpr hmem_j]
      have hproj2 : ⟪proc.predictiveProcess s x, (b_Lp j : Lp ℝ 2 P)⟫_ℝ =
          ⟪proc.field x, (b_Lp j : Lp ℝ 2 P)⟫_ℝ := by
        rw [proc.predictiveProcess_def, Submodule.inner_starProjection_left_eq_right,
          Submodule.starProjection_eq_self_iff.mpr (hW_Lp_le hmem_j)]
      change ⟪W_Lp.starProjection (proc.predictiveProcess s x), (b_Lp j : Lp ℝ 2 P)⟫_ℝ ^ 2 =
        ⟪proc.field x, ((u j : proc.processHilbertSpace) : Lp ℝ 2 P)⟫_ℝ ^ 2
      rw [hproj1, hproj2]
      simp [b_Lp]
    linarith
  have hint_px : Integrable (fun x : proc.domain ↦ ‖proc.predictiveProcess s x‖ ^ 2)
      proc.domainMeasure :=
    (⟨fun x : proc.domain ↦ ‖proc.predictiveProcess s x‖ ^ 2,
      (((proc.sampleSubspace s).starProjection.continuous.comp
        proc.continuous_field_subtype).norm.pow 2)⟩ :
      C(proc.domain, ℝ)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_term (j : Fin k) :
      Integrable (fun x : proc.domain ↦
        ⟪proc.field x, ((u j : proc.processHilbertSpace) : Lp ℝ 2 P)⟫_ℝ ^ 2) proc.domainMeasure :=
    (⟨fun x : proc.domain ↦ ⟪proc.field x, ((u j : proc.processHilbertSpace) : Lp ℝ 2 P)⟫_ℝ ^ 2,
      (proc.continuous_field_subtype.inner continuous_const).pow 2⟩ :
        C(proc.domain, ℝ)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [← hWLp_def, hpt]
  rw [integral_sub hint_px (integrable_finsetSum Finset.univ fun j _ ↦ hint_term j),
    integral_finsetSum Finset.univ fun j _ ↦ hint_term j,
    ← proc.sum_predictiveKlEigenvalue_eq s, ← Finset.sum_range_add_sum_Ico _ hk]
  obtain ⟨ι, _, nu, hnu_nn, _, hbdd, hkl_rearr, ξ, hξ_orth, _, hS_norm_sq⟩ :=
    proc.exists_predictive_eigensystem s
  let P_pos := {j : ι // 0 < nu j}
  let w : P_pos → ℝ := fun j ↦ ∑ r : Fin k, ⟪ξ j, (u r : proc.processHilbertSpace)⟫_ℝ ^ 2
  have hw_nn (j : P_pos) : 0 ≤ w j := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hu_orth : Orthonormal ℝ (fun r : Fin k ↦ (u r : proc.processHilbertSpace)) := by
    rw [orthonormal_iff_ite]
    intro r₁ r₂
    change ⟪u r₁, u r₂⟫_ℝ = _
    exact orthonormal_iff_ite.mp u.orthonormal r₁ r₂
  have hw_le_one (j : P_pos) : w j ≤ 1 := by
    have hb := hu_orth.sum_inner_products_le (s := Finset.univ) (ξ j)
    have heq : ∑ r : Fin k, ‖⟪(u r : proc.processHilbertSpace), ξ j⟫_ℝ‖ ^ 2 = w j := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
    rw [heq] at hb
    calc w j ≤ ‖ξ j‖ ^ 2 := hb
      _ = 1 := by rw [hξ_orth.1 j, one_pow]
  have hw_r_sum (r : Fin k) :
      Summable (fun j : P_pos ↦ ⟪ξ j, (u r : proc.processHilbertSpace)⟫_ℝ ^ 2) ∧
        ∑' j : P_pos, ⟪ξ j, (u r : proc.processHilbertSpace)⟫_ℝ ^ 2 ≤ 1 := by
    have hsumm0 : Summable fun j : P_pos ↦ ‖⟪ξ j, (u r : proc.processHilbertSpace)⟫_ℝ‖ ^ 2 :=
      hξ_orth.inner_products_summable (u r : proc.processHilbertSpace)
    have hb0 := hξ_orth.tsum_inner_products_le (u r : proc.processHilbertSpace)
    simp only [Real.norm_eq_abs, sq_abs] at hsumm0 hb0
    refine ⟨hsumm0, ?_⟩
    calc ∑' j : P_pos, ⟪ξ j, (u r : proc.processHilbertSpace)⟫_ℝ ^ 2 ≤
          ‖(u r : proc.processHilbertSpace)‖ ^ 2 := hb0
      _ = 1 := by rw [hu_orth.1 r, one_pow]
  have hw_sum : Summable w := summable_sum fun r _ ↦ (hw_r_sum r).1
  have hw_tot : ∑' j : P_pos, w j ≤ (k : ℝ) := by
    rw [Summable.tsum_finsetSum fun r _ ↦ (hw_r_sum r).1]
    calc ∑ r : Fin k, ∑' j : P_pos, ⟪ξ j, (u r : proc.processHilbertSpace)⟫_ℝ ^ 2
        ≤ ∑ _r : Fin k, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦ (hw_r_sum r).2
      _ = (k : ℝ) := by simp
  have hnu_pos_bdd : BddAbove (Set.range fun j : P_pos ↦ nu j.1) :=
    hbdd.mono (Set.range_comp_subset_range Subtype.val nu)
  have hky := kyFan_bessel_sum_le (fun j : P_pos ↦ nu j.1) (fun j ↦ hnu_nn j.1)
    hnu_pos_bdd w hw_nn hw_le_one hw_sum k hw_tot
  dsimp only [P_pos] at hky
  simp_rw [← hkl_rearr] at hky
  have hsum_le : ∑ j : Fin k,
      ∫ x : proc.domain, ⟪proc.field x, ((u j : proc.processHilbertSpace) : Lp ℝ 2 P)⟫_ℝ ^ 2
        ∂proc.domainMeasure ≤
      ∑ i ∈ Finset.range k, proc.predictiveKlEigenvalue s i := by
    simp_rw [← proc.norm_sq_analysisOp,
      fun j : Fin k ↦ hS_norm_sq (u j) (hW ⟨u j, (u j).2, rfl⟩)]
    rw [← Summable.tsum_finsetSum fun r _ ↦ ?_]
    · simp_rw [← Finset.mul_sum]
      exact hky
    · have ⟨M, hM⟩ := hbdd
      refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hnu_nn j.1) (sq_nonneg _))
        (fun j ↦ mul_le_mul_of_nonneg_right (hM ⟨j.1, rfl⟩) (sq_nonneg _))
        ((hw_r_sum r).1.mul_left M)
  linarith

/-- **Theorem 3 / Optimality B (Attainment)** (`arXiv:2311.03201v1`, `\label{Thm-Optm-B}`):
for any $k \le \dim H_n$, there exists a $k$-dimensional subspace $W_k \le H_n$ attaining
$\int_D E(Y(s) - \Pi[Y(s) \mid W_k])^2\,ds = \sum_{i=k}^{n-1} \lambda_{n,i}^* +
\int_D E(Y(s) - Y_n^*(s))^2\,ds$. -/
theorem optimality_B_attained {n k : ℕ}
    (s : Fin n → proc.domain) (hk : k ≤ Module.finrank ℝ (proc.sampleSubspace s)) :
    ∃ (W : Submodule ℝ proc.processHilbertSpace) (_ : FiniteDimensional ℝ W),
      W.map proc.processHilbertSpace.subtype ≤ proc.sampleSubspace s ∧ Module.finrank ℝ W = k ∧
      ∫ x : proc.domain,
        ‖proc.field x - (W.map proc.processHilbertSpace.subtype).starProjection (proc.field x)‖ ^ 2
          ∂proc.domainMeasure =
        (∑ i ∈ Finset.Ico k n, proc.predictiveKlEigenvalue s i) +
          ∫ x : proc.domain,
            ‖proc.field x - proc.predictiveProcess s x‖ ^ 2 ∂proc.domainMeasure := by
  classical
  let Hn : Submodule ℝ proc.processHilbertSpace := proc.sampleSubspaceHilbert s
  have hfin_Hn : FiniteDimensional ℝ Hn := proc.finiteDimensional_sampleSubspaceHilbert s
  have hcomp_Hn : CompleteSpace Hn := proc.completeSpace_sampleSubspaceHilbert s
  have hrank_Hn : Module.finrank ℝ Hn = Module.finrank ℝ (proc.sampleSubspace s) := by
    have hmap_eq : Hn.map proc.processHilbertSpace.subtype = proc.sampleSubspace s :=
      proc.map_sampleSubspaceHilbert s
    rw [← hmap_eq]
    exact LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective proc.processHilbertSpace.subtype
        (fun _ _ h ↦ Subtype.ext h) Hn)
  have hrank_sn_le_n : Module.finrank ℝ (proc.sampleSubspace s) ≤ n := by
    have hle : Module.finrank ℝ (proc.sampleSubspace s) ≤
        (Set.range fun j : Fin n ↦ proc.field (s j)).toFinset.card :=
      finrank_span_le_card (R := ℝ) (Set.range fun j : Fin n ↦ proc.field (s j))
    rw [Set.toFinset_range] at hle
    exact hle.trans (Finset.card_image_le.trans (by simp))
  have hk_n : k ≤ n := hk.trans hrank_sn_le_n
  obtain ⟨ι, _, nu, hnu_nn, hnull, hbdd, hkl_rearr, ξ, hξ_orth, hξ_mem, hS_norm_sq⟩ :=
    proc.exists_predictive_eigensystem s
  let P_pos := {j : ι // 0 < nu j}
  obtain ⟨S, hS_card, hS_sum⟩ :=
    exists_finset_sum_ge_decreasingRearrangement_opt nu hnu_nn hnull hbdd k
  let W₀_Hn : Submodule ℝ Hn :=
    Submodule.span ℝ (Set.range fun j : S ↦ (⟨ξ j.1, hξ_mem j.1⟩ : Hn))
  have hfin_W₀_Hn : FiniteDimensional ℝ W₀_Hn :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hdim_W₀_Hn : Module.finrank ℝ W₀_Hn = S.card := by
    have hli : LinearIndependent ℝ (fun j : S ↦ (⟨ξ j.1, hξ_mem j.1⟩ : Hn)) := by
      have hli0 : LinearIndependent ℝ (fun j : S ↦ ξ j.1) :=
        hξ_orth.linearIndependent.comp _ Subtype.val_injective
      exact hli0.of_comp Hn.subtype
    rw [finrank_span_eq_card hli, Fintype.card_coe]
  obtain ⟨W_Hn, hfin_W_Hn, hW₀_le, hdim_W_Hn⟩ :=
    exists_finrank_subspace_sup_opt W₀_Hn (hdim_W₀_Hn ▸ hS_card) (Or.inr (hrank_Hn ▸ hk))
  let W : Submodule ℝ proc.processHilbertSpace := W_Hn.map Hn.subtype
  have hfin_W : FiniteDimensional ℝ W := inferInstance
  have hW_le_sn : W.map proc.processHilbertSpace.subtype ≤ proc.sampleSubspace s := by
    rintro _ ⟨_, ⟨y, _, rfl⟩, rfl⟩
    exact y.2
  have hdim_W : Module.finrank ℝ W = k := by
    rw [← hdim_W_Hn]
    exact (LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective Hn.subtype (fun _ _ h ↦ Subtype.ext h) W_Hn)).symm
  refine ⟨W, hfin_W, hW_le_sn, hdim_W,
    le_antisymm ?_ (proc.optimality_B_lower_bound hk_n s hW_le_sn hdim_W)⟩
  set W_Lp : Submodule ℝ (Lp ℝ 2 P) := W.map proc.processHilbertSpace.subtype with hWLp_def
  have hfin_W_Lp : FiniteDimensional ℝ W_Lp := hWLp_def ▸ inferInstance
  have hcomp_W_Lp : CompleteSpace W_Lp := FiniteDimensional.completeSpace ℝ W_Lp
  rw [proc.optimality_B_projection_split s hW_le_sn, add_comm]
  simp only [← hWLp_def]
  refine add_le_add_left ?_
    (∫ x : proc.domain, ‖proc.field x - proc.predictiveProcess s x‖ ^ 2 ∂proc.domainMeasure)
  obtain ⟨u⟩ : Nonempty (OrthonormalBasis (Fin k) ℝ W) :=
    ⟨(stdOrthonormalBasis ℝ W).reindex (finCongr hdim_W)⟩
  let b_Lp : OrthonormalBasis (Fin k) ℝ W_Lp :=
    (OrthonormalBasis.mk (v := fun j : Fin k ↦
        (⟨((u j : proc.processHilbertSpace) : Lp ℝ 2 P),
          hWLp_def ▸ Submodule.mem_map_of_mem (u j).2⟩ : W_Lp))
      (by
        rw [orthonormal_iff_ite]
        intro j l
        change ⟪u j, u l⟫_ℝ = _
        rw [orthonormal_iff_ite.mp u.orthonormal j l])
      (by
        have hspan := u.toBasis.span_eq
        rintro x -
        have hx2 : (x : Lp ℝ 2 P) ∈ W.map proc.processHilbertSpace.subtype := hWLp_def ▸ x.2
        obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hx2
        have hx_eq : x = ⟨(y : Lp ℝ 2 P), hWLp_def ▸ Submodule.mem_map_of_mem hy⟩ :=
          Subtype.ext hyx.symm
        rw [hx_eq]
        let yW : W := ⟨y, hy⟩
        have hy_mem : yW ∈ Submodule.span ℝ (Set.range u) := hspan ▸ trivial
        refine Submodule.span_induction
          (p := fun (v : W) _ ↦ (⟨((v : proc.processHilbertSpace) : Lp ℝ 2 P),
            hWLp_def ▸ Submodule.mem_map_of_mem v.2⟩ : W_Lp) ∈
            Submodule.span ℝ (Set.range fun j : Fin k ↦
              (⟨((u j : proc.processHilbertSpace) : Lp ℝ 2 P),
                hWLp_def ▸ Submodule.mem_map_of_mem (u j).2⟩ : W_Lp)))
          (fun v hv ↦ by obtain ⟨j, rfl⟩ := hv; exact Submodule.subset_span ⟨j, rfl⟩)
          (by
            have h0 : (⟨(((0 : W) : proc.processHilbertSpace) : Lp ℝ 2 P),
                hWLp_def ▸ Submodule.mem_map_of_mem (0 : W).2⟩ : W_Lp) = 0 := Subtype.ext rfl
            rw [h0]
            exact zero_mem _)
          (fun v₁ v₂ _ _ ha hb ↦ by
            have hadd : (⟨(((v₁ + v₂ : W) : proc.processHilbertSpace) : Lp ℝ 2 P),
                hWLp_def ▸ Submodule.mem_map_of_mem (v₁ + v₂).2⟩ : W_Lp) =
                ⟨((v₁ : proc.processHilbertSpace) : Lp ℝ 2 P),
                  hWLp_def ▸ Submodule.mem_map_of_mem v₁.2⟩ +
                ⟨((v₂ : proc.processHilbertSpace) : Lp ℝ 2 P),
                  hWLp_def ▸ Submodule.mem_map_of_mem v₂.2⟩ := Subtype.ext rfl
            rw [hadd]
            exact add_mem ha hb)
          (fun c v _ ha ↦ by
            have hsmul : (⟨(((c • v : W) : proc.processHilbertSpace) : Lp ℝ 2 P),
                hWLp_def ▸ Submodule.mem_map_of_mem (c • v).2⟩ : W_Lp) =
                c • ⟨((v : proc.processHilbertSpace) : Lp ℝ 2 P),
                  hWLp_def ▸ Submodule.mem_map_of_mem v.2⟩ := Subtype.ext rfl
            rw [hsmul]
            exact Submodule.smul_mem _ c ha)
          hy_mem))
  have hW_Lp_le : W_Lp ≤ proc.sampleSubspace s := hWLp_def ▸ hW_le_sn
  have hpt (x : proc.domain) :
      ‖proc.predictiveProcess s x - W_Lp.starProjection (proc.predictiveProcess s x)‖ ^ 2 =
        ‖proc.predictiveProcess s x‖ ^ 2 -
          ∑ j : Fin k, ⟪proc.field x, ((u j : proc.processHilbertSpace) : Lp ℝ 2 P)⟫_ℝ ^ 2 := by
    have horth : ⟪proc.predictiveProcess s x - W_Lp.starProjection (proc.predictiveProcess s x),
        W_Lp.starProjection (proc.predictiveProcess s x)⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal
        (Submodule.sub_starProjection_mem_orthogonal (K := W_Lp) (proc.predictiveProcess s x))
        (Submodule.le_orthogonal_orthogonal (K := W_Lp)
          (Submodule.starProjection_apply_mem W_Lp (proc.predictiveProcess s x)))
    have hpyth :
        ‖proc.predictiveProcess s x - W_Lp.starProjection (proc.predictiveProcess s x)‖ ^ 2 +
        ‖W_Lp.starProjection (proc.predictiveProcess s x)‖ ^ 2 =
        ‖proc.predictiveProcess s x‖ ^ 2 := by
      have hadd := norm_add_sq_real
        (proc.predictiveProcess s x - W_Lp.starProjection (proc.predictiveProcess s x))
        (W_Lp.starProjection (proc.predictiveProcess s x))
      rw [sub_add_cancel, horth] at hadd
      linarith
    have hproj_norm : ‖W_Lp.starProjection (proc.predictiveProcess s x)‖ ^ 2 =
        ∑ j : Fin k, ⟪proc.field x, ((u j : proc.processHilbertSpace) : Lp ℝ 2 P)⟫_ℝ ^ 2 := by
      let ps : W_Lp := ⟨W_Lp.starProjection (proc.predictiveProcess s x),
        Submodule.starProjection_apply_mem W_Lp (proc.predictiveProcess s x)⟩
      have hp : ∑ j : Fin k, ⟪b_Lp j, ps⟫_ℝ ^ 2 =
          ‖W_Lp.starProjection (proc.predictiveProcess s x)‖ ^ 2 :=
        orthonormalBasis_sum_inner_sq_opt b_Lp ps
      rw [← hp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_comm]
      have hmem_j : (b_Lp j : Lp ℝ 2 P) ∈ W_Lp := (b_Lp j).2
      have hproj1 : ⟪W_Lp.starProjection (proc.predictiveProcess s x), (b_Lp j : Lp ℝ 2 P)⟫_ℝ =
          ⟪proc.predictiveProcess s x, (b_Lp j : Lp ℝ 2 P)⟫_ℝ := by
        rw [Submodule.inner_starProjection_left_eq_right,
          Submodule.starProjection_eq_self_iff.mpr hmem_j]
      have hproj2 : ⟪proc.predictiveProcess s x, (b_Lp j : Lp ℝ 2 P)⟫_ℝ =
          ⟪proc.field x, (b_Lp j : Lp ℝ 2 P)⟫_ℝ := by
        rw [proc.predictiveProcess_def, Submodule.inner_starProjection_left_eq_right,
          Submodule.starProjection_eq_self_iff.mpr (hW_Lp_le hmem_j)]
      change ⟪W_Lp.starProjection (proc.predictiveProcess s x), (b_Lp j : Lp ℝ 2 P)⟫_ℝ ^ 2 =
        ⟪proc.field x, ((u j : proc.processHilbertSpace) : Lp ℝ 2 P)⟫_ℝ ^ 2
      rw [hproj1, hproj2]
      simp [b_Lp]
    linarith
  have hint_px : Integrable (fun x : proc.domain ↦ ‖proc.predictiveProcess s x‖ ^ 2)
      proc.domainMeasure :=
    (⟨fun x : proc.domain ↦ ‖proc.predictiveProcess s x‖ ^ 2,
      (((proc.sampleSubspace s).starProjection.continuous.comp
        proc.continuous_field_subtype).norm.pow 2)⟩ :
      C(proc.domain, ℝ)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_term (j : Fin k) :
      Integrable (fun x : proc.domain ↦
        ⟪proc.field x, ((u j : proc.processHilbertSpace) : Lp ℝ 2 P)⟫_ℝ ^ 2) proc.domainMeasure :=
    (⟨fun x : proc.domain ↦ ⟪proc.field x, ((u j : proc.processHilbertSpace) : Lp ℝ 2 P)⟫_ℝ ^ 2,
      (proc.continuous_field_subtype.inner continuous_const).pow 2⟩ :
        C(proc.domain, ℝ)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [hpt]
  rw [integral_sub hint_px (integrable_finsetSum Finset.univ fun j _ ↦ hint_term j),
    integral_finsetSum Finset.univ fun j _ ↦ hint_term j,
    ← proc.sum_predictiveKlEigenvalue_eq s, ← Finset.sum_range_add_sum_Ico _ hk_n]
  have hS_le_u : ∑ r ∈ Finset.range k, proc.predictiveKlEigenvalue s r ≤
      ∑ j : Fin k,
        ∫ x : proc.domain, ⟪proc.field x, ((u j : proc.processHilbertSpace) : Lp ℝ 2 P)⟫_ℝ ^ 2
          ∂proc.domainMeasure := by
    simp_rw [← proc.norm_sq_analysisOp,
      fun j : Fin k ↦ hS_norm_sq (u j) (hW_le_sn ⟨u j, (u j).2, rfl⟩)]
    have hsumm_j (j : Fin k) :
        Summable fun p : P_pos ↦ nu p.1 * ⟪ξ p, (u j : proc.processHilbertSpace)⟫_ℝ ^ 2 := by
      have ⟨M, hM⟩ := hbdd
      have hsumm0 : Summable fun p : P_pos ↦ ‖⟪ξ p, (u j : proc.processHilbertSpace)⟫_ℝ‖ ^ 2 :=
        hξ_orth.inner_products_summable (u j : proc.processHilbertSpace)
      simp only [Real.norm_eq_abs, sq_abs] at hsumm0
      refine Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (hnu_nn p.1) (sq_nonneg _))
        (fun p ↦ mul_le_mul_of_nonneg_right (hM ⟨p.1, rfl⟩) (sq_nonneg _))
        (hsumm0.mul_left M)
    have hsumm_tot :
        Summable fun p : P_pos ↦
          nu p.1 * ∑ j : Fin k, ⟪ξ p, (u j : proc.processHilbertSpace)⟫_ℝ ^ 2 := by
      refine (summable_sum (s := Finset.univ) fun j _ ↦ hsumm_j j).congr fun p ↦ ?_
      exact (Finset.mul_sum _ _ _).symm
    rw [← Summable.tsum_finsetSum fun j _ ↦ hsumm_j j]
    simp_rw [← Finset.mul_sum]
    have hcomp_rearr : ∀ r : ℕ,
        TauCeti.decreasingRearrangement (fun j : {j : ι // 0 < nu j} ↦ nu j.1) r =
          TauCeti.decreasingRearrangement nu r :=
      fun r ↦ TauCeti.decreasingRearrangement_comp_subtypeVal
        (S := {j : ι | 0 < nu j}) (fun _ hpos ↦ hpos) r
    have hS_sum' : ∑ r ∈ Finset.range k, proc.predictiveKlEigenvalue s r ≤ ∑ p ∈ S, nu p.1 := by
      simp_rw [hkl_rearr, hcomp_rearr]
      exact hS_sum
    calc ∑ r ∈ Finset.range k, proc.predictiveKlEigenvalue s r
        ≤ ∑ p ∈ S, nu p.1 := hS_sum'
      _ = ∑ p ∈ S, nu p.1 * ∑ j : Fin k, ⟪ξ p, (u j : proc.processHilbertSpace)⟫_ℝ ^ 2 := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hmem_W : ξ p ∈ W :=
            ⟨⟨ξ p, hξ_mem p⟩, hW₀_le (Submodule.subset_span ⟨⟨p, hp⟩, rfl⟩), rfl⟩
          let xp_W : W := ⟨ξ p, hmem_W⟩
          have hp_eq := orthonormalBasis_sum_inner_sq_opt u xp_W
          have heq : ∑ j : Fin k, ⟪ξ p, (u j : proc.processHilbertSpace)⟫_ℝ ^ 2 = ‖xp_W‖ ^ 2 := by
            rw [← hp_eq]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [real_inner_comm]
            rfl
          have hnorm_xp : ‖xp_W‖ ^ 2 = 1 := by
            change ‖ξ p‖ ^ 2 = 1
            rw [hξ_orth.1 p, one_pow]
          rw [heq, hnorm_xp, mul_one]
      _ ≤ ∑' p : P_pos, nu p.1 * ∑ j : Fin k, ⟪ξ p, (u j : proc.processHilbertSpace)⟫_ℝ ^ 2 :=
          hsumm_tot.sum_le_tsum S fun p _ ↦ mul_nonneg (hnu_nn p.1)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- **Optimality A (Rank-$k$ Factor Lower Bound)** (`arXiv:2311.03201v1`, Section 4, lines 249–259):
for any $a_0, \dots, a_{k-1} \in L^2(D)$ and $Z_0, \dots, Z_{k-1} \in L^2(\mathbb{P})$ with
$k \le \dim H$,
$\int_D E(Y(s) - \sum_{r=0}^{k-1} a_r(s) Z_r)^2\,ds \ge \sum_{i=k}^\infty \lambda_i$. -/
theorem kl_optimality_A_factor_lower_bound {k : ℕ}
    (hk : ¬ FiniteDimensional ℝ proc.processHilbertSpace ∨
      k ≤ Module.finrank ℝ proc.processHilbertSpace)
    (a : Fin k → proc.domain → ℝ) (Z : Fin k → Lp ℝ 2 P)
    (hint : Integrable
      (fun x : proc.domain ↦ ‖proc.field x - ∑ r : Fin k, a r x • Z r‖ ^ 2) proc.domainMeasure) :
    ∑' i : ℕ, proc.klEigenvalue (i + k) ≤
      ∫ x : proc.domain, ‖proc.field x - ∑ r : Fin k, a r x • Z r‖ ^ 2 ∂proc.domainMeasure := by
  classical
  let Z_H : Fin k → proc.processHilbertSpace := fun r ↦
    ⟨(proc.processHilbertSpace).starProjection (Z r), Submodule.starProjection_apply_mem _ _⟩
  let W₀ : Submodule ℝ proc.processHilbertSpace := Submodule.span ℝ (Set.range Z_H)
  have hfin_W₀ : FiniteDimensional ℝ W₀ := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hdim_W₀ : Module.finrank ℝ W₀ ≤ k := by
    have hle := finrank_span_le_card (R := ℝ) (Set.range Z_H)
    rw [Set.toFinset_range] at hle
    exact hle.trans (Finset.card_image_le.trans (by simp))
  obtain ⟨W, hfin_W, hW₀_le, hdim_W⟩ := exists_finrank_subspace_sup_opt W₀ hdim_W₀ hk
  set W_Lp : Submodule ℝ (Lp ℝ 2 P) := W.map proc.processHilbertSpace.subtype with hWLp_def
  have hfin_W_Lp : FiniteDimensional ℝ W_Lp := hWLp_def ▸ inferInstance
  have hcomp_W_Lp : CompleteSpace W_Lp := FiniteDimensional.completeSpace ℝ W_Lp
  refine (proc.kl_optimality_A_lower_bound W hdim_W).trans ?_
  have hint_W : Integrable
      (fun x : proc.domain ↦ ‖proc.field x - W_Lp.starProjection (proc.field x)‖ ^ 2)
      proc.domainMeasure :=
    (⟨fun x : proc.domain ↦ ‖proc.field x - W_Lp.starProjection (proc.field x)‖ ^ 2,
      ((proc.continuous_field_subtype.sub
        (W_Lp.starProjection.continuous.comp proc.continuous_field_subtype)).norm.pow 2)⟩ :
      C(proc.domain, ℝ)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine integral_mono hint_W hint fun x ↦ ?_
  have hsum_mem : ∑ r : Fin k, a r x • (Z_H r : Lp ℝ 2 P) ∈ W_Lp := by
    rw [hWLp_def]
    refine Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ (a r x) ?_
    exact ⟨Z_H r, hW₀_le (Submodule.subset_span ⟨r, rfl⟩), rfl⟩
  have hle1 : ‖proc.field x - W_Lp.starProjection (proc.field x)‖ ≤
      ‖proc.field x - ∑ r : Fin k, a r x • (Z_H r : Lp ℝ 2 P)‖ :=
    norm_sub_starProjection_le_of_mem W_Lp hsum_mem
  have hproj_H : (proc.processHilbertSpace).starProjection (proc.field x) = proc.field x :=
    Submodule.starProjection_eq_self_iff.mpr (proc.field_mem_processHilbertSpace x)
  have hproj_sum : (proc.processHilbertSpace).starProjection (∑ r : Fin k, a r x • Z r) =
      ∑ r : Fin k, a r x • (Z_H r : Lp ℝ 2 P) := by
    simp only [map_sum, map_smul, Z_H]
  have hcontr : ‖proc.field x - ∑ r : Fin k, a r x • (Z_H r : Lp ℝ 2 P)‖ ≤
      ‖proc.field x - ∑ r : Fin k, a r x • Z r‖ := by
    calc ‖proc.field x - ∑ r : Fin k, a r x • (Z_H r : Lp ℝ 2 P)‖
        = ‖(proc.processHilbertSpace).starProjection
            (proc.field x - ∑ r : Fin k, a r x • Z r)‖ := by
          rw [map_sub, hproj_H, hproj_sum]
      _ ≤ ‖proc.field x - ∑ r : Fin k, a r x • Z r‖ :=
          Submodule.norm_starProjection_apply_le _ _
  exact sq_le_sq.mpr (by
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
    exact hle1.trans hcontr)

/-- **Optimality B (Rank-$k$ Factor Lower Bound)** (`arXiv:2311.03201v1`, Section 4, lines 261–271):
for any $a_0, \dots, a_{k-1} \in L^2(D)$ and $Z_0, \dots, Z_{k-1} \in H_n$ with
$k \le \dim H_n$,
$\int_D E(Y(s) - \sum_{r=0}^{k-1} a_r(s) Z_r)^2\,ds \ge \sum_{i=k}^{n-1} \lambda_{n,i}^* +
\int_D E(Y(s) - Y_n^*(s))^2\,ds$. -/
theorem optimality_B_factor_lower_bound {n k : ℕ}
    (s : Fin n → proc.domain) (hk : k ≤ Module.finrank ℝ (proc.sampleSubspace s))
    (a : Fin k → proc.domain → ℝ) (Z : Fin k → Lp ℝ 2 P)
    (hZ : ∀ r : Fin k, Z r ∈ proc.sampleSubspace s)
    (hint : Integrable
      (fun x : proc.domain ↦ ‖proc.field x - ∑ r : Fin k, a r x • Z r‖ ^ 2) proc.domainMeasure) :
    (∑ i ∈ Finset.Ico k n, proc.predictiveKlEigenvalue s i) +
      (∫ x : proc.domain, ‖proc.field x - proc.predictiveProcess s x‖ ^ 2 ∂proc.domainMeasure) ≤
    ∫ x : proc.domain, ‖proc.field x - ∑ r : Fin k, a r x • Z r‖ ^ 2 ∂proc.domainMeasure := by
  classical
  let Hn : Submodule ℝ proc.processHilbertSpace := proc.sampleSubspaceHilbert s
  have hfin_Hn : FiniteDimensional ℝ Hn := proc.finiteDimensional_sampleSubspaceHilbert s
  have hcomp_Hn : CompleteSpace Hn := proc.completeSpace_sampleSubspaceHilbert s
  have hrank_Hn : Module.finrank ℝ Hn = Module.finrank ℝ (proc.sampleSubspace s) := by
    have hmap_eq : Hn.map proc.processHilbertSpace.subtype = proc.sampleSubspace s :=
      proc.map_sampleSubspaceHilbert s
    rw [← hmap_eq]
    exact LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective proc.processHilbertSpace.subtype
        (fun _ _ h ↦ Subtype.ext h) Hn)
  have hrank_sn_le_n : Module.finrank ℝ (proc.sampleSubspace s) ≤ n := by
    have hle : Module.finrank ℝ (proc.sampleSubspace s) ≤
        (Set.range fun j : Fin n ↦ proc.field (s j)).toFinset.card :=
      finrank_span_le_card (R := ℝ) (Set.range fun j : Fin n ↦ proc.field (s j))
    rw [Set.toFinset_range] at hle
    exact hle.trans (Finset.card_image_le.trans (by simp))
  have hk_n : k ≤ n := hk.trans hrank_sn_le_n
  let Z_Hn : Fin k → Hn := fun r ↦
    ⟨⟨Z r, proc.sampleSubspace_le_processHilbertSpace s (hZ r)⟩, hZ r⟩
  let W₀_Hn : Submodule ℝ Hn := Submodule.span ℝ (Set.range Z_Hn)
  have hfin_W₀_Hn : FiniteDimensional ℝ W₀_Hn :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hdim_W₀_Hn : Module.finrank ℝ W₀_Hn ≤ k := by
    have hle := finrank_span_le_card (R := ℝ) (Set.range Z_Hn)
    rw [Set.toFinset_range] at hle
    exact hle.trans (Finset.card_image_le.trans (by simp))
  obtain ⟨W_Hn, hfin_W_Hn, hW₀_le, hdim_W_Hn⟩ :=
    exists_finrank_subspace_sup_opt W₀_Hn hdim_W₀_Hn (Or.inr (hrank_Hn ▸ hk))
  let W : Submodule ℝ proc.processHilbertSpace := W_Hn.map Hn.subtype
  have hfin_W : FiniteDimensional ℝ W := inferInstance
  have hW_le_sn : W.map proc.processHilbertSpace.subtype ≤ proc.sampleSubspace s := by
    rintro _ ⟨_, ⟨y, _, rfl⟩, rfl⟩
    exact y.2
  have hdim_W : Module.finrank ℝ W = k := by
    rw [← hdim_W_Hn]
    exact (LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective Hn.subtype (fun _ _ h ↦ Subtype.ext h) W_Hn)).symm
  set W_Lp : Submodule ℝ (Lp ℝ 2 P) := W.map proc.processHilbertSpace.subtype with hWLp_def
  have hfin_W_Lp : FiniteDimensional ℝ W_Lp := hWLp_def ▸ inferInstance
  have hcomp_W_Lp : CompleteSpace W_Lp := FiniteDimensional.completeSpace ℝ W_Lp
  refine (proc.optimality_B_lower_bound hk_n s hW_le_sn hdim_W).trans ?_
  have hint_W : Integrable
      (fun x : proc.domain ↦ ‖proc.field x - W_Lp.starProjection (proc.field x)‖ ^ 2)
      proc.domainMeasure :=
    (⟨fun x : proc.domain ↦ ‖proc.field x - W_Lp.starProjection (proc.field x)‖ ^ 2,
      ((proc.continuous_field_subtype.sub
        (W_Lp.starProjection.continuous.comp proc.continuous_field_subtype)).norm.pow 2)⟩ :
      C(proc.domain, ℝ)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine integral_mono hint_W hint fun x ↦ ?_
  have hsum_mem : ∑ r : Fin k, a r x • Z r ∈ W_Lp := by
    rw [hWLp_def]
    refine Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ (a r x) ?_
    exact ⟨⟨Z r, proc.sampleSubspace_le_processHilbertSpace s (hZ r)⟩,
      ⟨Z_Hn r, hW₀_le (Submodule.subset_span ⟨r, rfl⟩), rfl⟩, rfl⟩
  have hle1 : ‖proc.field x - W_Lp.starProjection (proc.field x)‖ ≤
      ‖proc.field x - ∑ r : Fin k, a r x • Z r‖ :=
    norm_sub_starProjection_le_of_mem W_Lp hsum_mem
  exact sq_le_sq.mpr (by
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
    exact hle1)

end CenteredSpatialProcess

end Papers.arxiv_2311_03201
