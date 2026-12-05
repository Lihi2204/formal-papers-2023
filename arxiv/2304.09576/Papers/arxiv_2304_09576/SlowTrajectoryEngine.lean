module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Marion, Raphaël Berthier,
   "Leveraging the two timescale regime to demonstrate convergence of neural networks",
   arXiv:2304.09576 (v1), https://arxiv.org/abs/2304.09576. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_09576.Defs
public import Papers.arxiv_2304_09576.HeavisideProjection
public import Papers.arxiv_2304_09576.TargetAndActivation
import Mathlib.Analysis.Calculus.MeanValue
import Papers.arxiv_2304_09576.GradientBounds
import Papers.arxiv_2304_09576.HessianSpectrum
import Papers.arxiv_2304_09576.StepGradientControl

/-!
# Perturbed Slow-System Trajectory Control Engine (`arXiv:2304.09576`)

Two-phase discontinuity attraction and non-collision gradient control for perturbed slow
trajectories $\dot{u}(\tau) = -(\nabla_u L_\eta)(a_0^*(u(\tau)), u(\tau)) + \text{perturbation}$,
shared by Proposition 3 and Phase 2 of Theorem 1 in Pierre Marion and Raphaël Berthier,
*"Leveraging the two-timescale regime
to demonstrate convergence of neural networks"* (`arXiv:2304.09576v1`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2304_09576.InitGood`: weakened initialization predicate ($\ge 4$ neurons per
  piece, gap $\ge D_0$, flanking symmetry $\ge D_0$) shared by Prop. 3 and Phase 2 of Thm. 1.
* `Papers.arxiv_2304_09576.BarrierWeak`, `Papers.arxiv_2304_09576.WeakGoodOn`: weak
  barriers around each interior target breakpoint and invariant trajectory conditions on `[0, T]`.
* `Papers.arxiv_2304_09576.block_leftCloser_control`,
  `Papers.arxiv_2304_09576.block_rightCloser_control`,
  `Papers.arxiv_2304_09576.nonactive_pair_gap_gt`,
  `Papers.arxiv_2304_09576.boundary_coords_trap`: two-phase jump attraction and non-collision
  estimates used in `SlowSystemDynamics.lean`.

## Source correspondence

- `main.tex` (`arXiv:2304.09576v1`): Appendix B.3 (`1081-1245`,
  proof of Proposition `\ref{prop:final-control-slow-system}`) and Appendix B.6 (`1488-1495`,
  Phase 2 of Theorem `\ref{thm:main}`).

## Formalization Notes

Minor factor-of-$1/2$ and phase-2 radius slips in the paper's proof (`main.tex:1156,1169,1197,
1227`) do not affect Proposition 3 (`prop_final_control_slow_system`); see formalization proofs.
-/

public section

namespace Papers.arxiv_2304_09576

open Filter Function MeasureTheory Metric Set
open scoped BigOperators Topology

/-! ## 1. Piecewise Decomposition of Initial Neurons and Order Preservation -/

private lemma pos_n_of_mem_pcc {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) : 0 < n :=
  Nat.pos_of_ne_zero fun h ↦ by
    subst h
    exact zero_ne_one ((targetBreakpoints_zero hf).symm.trans (targetBreakpoints_last hf))

lemma coord_mem_Ioo_valid0 {m : ℕ} {η : ℝ} (hη : 0 ≤ η) {u : PosVec m}
    (hu : u ∈ validPosSet η) (j : Fin m) : 0 < u j ∧ u j < 1 := by
  have h := coord_mem_Ioo_of_mem_validPosSet hη hu j; exact ⟨by linarith [h.1], by linarith [h.2]⟩

lemma validPosSet_of_gap {m : ℕ} {η D : ℝ} (hD : 2 * η < D)
    {u : PosVec m} (hc : u ∈ unitCubePos m) (hg : D ≤ neuronGap η u) : u ∈ validPosSet η :=
  mem_validPosSet_iff.mpr ⟨hc, hD.trans_le hg⟩

lemma strictMono_sorted_apply {m : ℕ} {u : PosVec m} (hu : u ∈ validPosSet 0) :
    StrictMono (fun k : Fin m ↦ u (sortedPosPerm u k)) := fun k₁ k₂ hk ↦ by
  simpa only [sortedGrid_castSucc_succ] using strictMono_sortedGrid hu
    (Fin.lt_def.mpr (by simpa using Fin.lt_def.mp hk) : k₁.castSucc.succ < k₂.castSucc.succ)

private noncomputable def pieceStartIdx {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (u₀ : PosVec m) (i : Fin (n + 1)) : ℕ :=
  (Finset.univ.filter fun k : Fin m ↦ u₀ (sortedPosPerm u₀ k) < targetBreakpoints hf i).card

private lemma pieceStartIdx_zero {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {η : ℝ} (hη : 0 ≤ η) {u₀ : PosVec m}
    (hu₀ : u₀ ∈ validPosSet η) : pieceStartIdx hf u₀ 0 = 0 := by
  rw [pieceStartIdx, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun k _ ↦ by
    rw [targetBreakpoints_zero hf]; exact not_lt_of_ge (coord_mem_Ioo_valid0 hη hu₀ _).1.le

private lemma pieceStartIdx_last {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {η : ℝ} (hη : 0 ≤ η) {u₀ : PosVec m}
    (hu₀ : u₀ ∈ validPosSet η) : pieceStartIdx hf u₀ (Fin.last n) = m := by
  rw [pieceStartIdx, Finset.filter_true_of_mem fun k _ ↦ targetBreakpoints_last hf ▸
    (coord_mem_Ioo_valid0 hη hu₀ _).2, Finset.card_univ, Fintype.card_fin]

private lemma lt_targetBreakpoints_iff_lt_pieceStartIdx {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {η : ℝ} (hη : 0 ≤ η) {u₀ : PosVec m}
    (hu₀ : u₀ ∈ validPosSet η) (i : Fin (n + 1)) (k : Fin m) :
    u₀ (sortedPosPerm u₀ k) < targetBreakpoints hf i ↔ k.1 < pieceStartIdx hf u₀ i := by
  classical
  have hmono := strictMono_sorted_apply (validPosSet_subset_zero hη hu₀)
  refine ⟨fun hk ↦ (Fin.card_Iic k ▸ Finset.card_le_card fun k' hk' ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (hmono.monotone (Finset.mem_Iic.mp hk')).trans_lt hk⟩ :
      k.1 + 1 ≤ pieceStartIdx hf u₀ i), fun hk ↦ by_contra fun hge ↦ ?_⟩
  have hle : pieceStartIdx hf u₀ i ≤ k.1 := (Finset.card_le_card (t := Finset.Iio k) fun k' hk' ↦
    Finset.mem_Iio.mpr (hmono.lt_iff_lt.mp ((Finset.mem_filter.mp hk').2.trans_le
      (not_lt.mp hge)))).trans_eq (Fin.card_Iio k)
  omega

private lemma pieceStartIdx_add_four_le {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {η : ℝ} (hη : 0 ≤ η)
    {u₀ : PosVec m} (hu₀ : u₀ ∈ validPosSet η)
    (hu₀_cnt : ∀ r : Fin n, 4 ≤ (Finset.univ.filter fun j : Fin m ↦
      targetBreakpoints hf r.castSucc < u₀ j ∧ u₀ j < targetBreakpoints hf r.succ).card)
    (r : Fin n) : pieceStartIdx hf u₀ r.castSucc + 4 ≤ pieceStartIdx hf u₀ r.succ := by
  have hle : (Finset.univ.filter fun j : Fin m ↦
      targetBreakpoints hf r.castSucc < u₀ j ∧ u₀ j < targetBreakpoints hf r.succ).card ≤
      (Finset.Ico (pieceStartIdx hf u₀ r.castSucc) (pieceStartIdx hf u₀ r.succ)).card := by
    refine Finset.card_le_card_of_injOn (fun j ↦ ((sortedPosPerm u₀).symm j).1) (fun j hj ↦ ?_)
      fun _ _ _ _ heq ↦ (sortedPosPerm u₀).symm.injective (Fin.ext heq)
    obtain ⟨hl, hr⟩ := (Finset.mem_filter.mp hj).2; let k := (sortedPosPerm u₀).symm j
    have hk_eq : u₀ (sortedPosPerm u₀ k) = u₀ j := by simp [k]
    exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨not_lt.mp fun h ↦ absurd (hk_eq ▸
      (lt_targetBreakpoints_iff_lt_pieceStartIdx hf hη hu₀ r.castSucc k).mpr h) (not_lt_of_gt hl),
      (lt_targetBreakpoints_iff_lt_pieceStartIdx hf hη hu₀ r.succ k).mp (hk_eq.symm ▸ hr)⟩)
  rw [Nat.card_Ico] at hle; have := hu₀_cnt r; omega

private lemma pieceStartIdx_mono_le {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {η : ℝ} (hη : 0 ≤ η)
    {u₀ : PosVec m} (hu₀ : u₀ ∈ validPosSet η)
    (hu₀_cnt : ∀ r : Fin n, 4 ≤ (Finset.univ.filter fun j : Fin m ↦
      targetBreakpoints hf r.castSucc < u₀ j ∧ u₀ j < targetBreakpoints hf r.succ).card)
    {i₁ i₂ : Fin (n + 1)} (hi : i₁ ≤ i₂) :
    pieceStartIdx hf u₀ i₁ + 4 * (i₂.1 - i₁.1) ≤ pieceStartIdx hf u₀ i₂ := by
  have hnat : ∀ d (ha : i₁.1 + d ≤ n), pieceStartIdx hf u₀ i₁ + 4 * d ≤
      pieceStartIdx hf u₀ ⟨i₁.1 + d, by omega⟩ := fun d ↦ by
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro ha; have := ih (by omega)
      have h2 := pieceStartIdx_add_four_le hf hη hu₀ hu₀_cnt ⟨i₁.1 + d, by omega⟩
      rw [show (⟨i₁.1 + d, by omega⟩ : Fin n).succ = ⟨i₁.1 + (d + 1), by omega⟩ from
        Fin.ext (by simp; omega)] at h2
      change pieceStartIdx hf u₀ ⟨i₁.1 + d, by omega⟩ + 4 ≤ _ at h2; omega
  simpa [show (⟨i₁.1 + (i₂.1 - i₁.1), by omega⟩ : Fin (n + 1)) = i₂ from
    Fin.ext (by simp; have := Fin.le_def.mp hi; omega)] using
    hnat (i₂.1 - i₁.1) (by have := Fin.le_def.mp hi; omega)

lemma strictMono_sorted_on_Icc {m : ℕ} {T_bar : ℝ} {u : ℝ → PosVec m}
    (hu_cont : ContinuousOn u (Icc 0 T_bar)) (hu_valid0 : ∀ τ ∈ Icc 0 T_bar, u τ ∈ validPosSet 0)
    {τ : ℝ} (hτ : τ ∈ Icc 0 T_bar) {k₁ k₂ : Fin m} (hk : k₁ < k₂) :
    u τ (sortedPosPerm (u 0) k₁) < u τ (sortedPosPerm (u 0) k₂) := by
  let j₁ := sortedPosPerm (u 0) k₁; let j₂ := sortedPosPerm (u 0) k₂
  have hj_lt : u 0 j₁ < u 0 j₂ :=
    strictMono_sorted_apply (hu_valid0 0 ⟨le_rfl, hτ.1.trans hτ.2⟩) hk
  by_contra hge; push Not at hge
  have hc j : ContinuousOn (fun t ↦ u t j) (Icc 0 τ) :=
    (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j).comp_continuousOn
      (hu_cont.mono (Icc_subset_Icc_right hτ.2))
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' hτ.1 ((hc j₂).sub (hc j₁))
    (show (0 : ℝ) ∈ Icc (u τ j₂ - u τ j₁) (u 0 j₂ - u 0 j₁) from ⟨by linarith, by linarith⟩)
  have hgap := lt_neuronGap_iff.mp (mem_validPosSet_iff.mp
    (hu_valid0 s ⟨hs.1, hs.2.trans hτ.2⟩)).2 j₁.castSucc.succ j₂.castSucc.succ
    fun h ↦ hk.ne ((sortedPosPerm (u 0)).injective (Fin.ext (by
      simpa [Fin.ext_iff] using congrArg Fin.val h)))
  simp only [extPos_castSucc_succ, mul_zero] at hgap
  rw [show u s j₁ - u s j₂ = 0 by dsimp at hs0; linarith, abs_zero] at hgap; linarith

/-! ## 2. Scalar Barrier Helpers and Static Flanking Identification -/

private lemma le_of_hasDerivWithinAt_nonpos_of_mem_Ioc {y y' : ℝ → ℝ} {a b B₁ B₂ : ℝ}
    (hB : B₁ < B₂) (hy : ContinuousOn y (Icc a b))
    (hya : y a ≤ B₁) (hyd : ∀ t ∈ Ioo a b, HasDerivWithinAt y (y' t) (Icc a b) t)
    (hdec : ∀ t ∈ Ioo a b, B₁ < y t → y t ≤ B₂ → y' t ≤ 0) : ∀ t ∈ Icc a b, y t ≤ B₁ := by
  intro t ht; by_contra hgt; push Not at hgt
  let B' := (B₁ + min B₂ (y t)) / 2
  have hB'1 : B₁ < B' := by have := lt_min hB hgt; dsimp [B']; linarith
  have hB'2 : B' ≤ B₂ := by have := min_le_left B₂ (y t); dsimp [B']; linarith
  have hB't : B' < y t := by have := min_le_right B₂ (y t); dsimp [B']; linarith
  let t₁ := sInf {s ∈ Icc a b | B' ≤ y s}
  have ht₁ : t₁ ∈ {s ∈ Icc a b | B' ≤ y s} :=
    (hy.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
      ⟨t, ht, hB't.le⟩ ⟨a, fun _ hs ↦ hs.1.1⟩
  have hat₁ : a < t₁ := lt_of_le_of_ne ht₁.1.1 fun h ↦ by linarith [h ▸ ht₁.2]
  have hlt_t₁ s (hs : s ∈ Ico a t₁) : y s < B' := not_le.mp fun hge ↦
    (not_le_of_gt hs.2) (csInf_le ⟨a, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans ht₁.1.2⟩, hge⟩)
  have hle_t₁ s (hs : s ∈ Icc a t₁) : y s ≤ B' := (eq_or_lt_of_le hs.2).elim (fun h ↦ by
    subst h
    have : (𝓝[Ioo a t₁] t₁).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT hat₁]; infer_instance
    exact le_of_tendsto ((hy t₁ ht₁.1).mono_left (nhdsWithin_mono t₁
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht₁.1.2))))
      (mem_of_superset self_mem_nhdsWithin fun u hu ↦ (hlt_t₁ u (Ioo_subset_Ico_self hu)).le))
    fun hslt ↦ (hlt_t₁ s ⟨hs.1, hslt⟩).le
  let t₀ := sSup {s ∈ Icc a t₁ | y s ≤ B₁}
  have ht₀ : t₀ ∈ {s ∈ Icc a t₁ | y s ≤ B₁} :=
    ((hy.mono (Icc_subset_Icc_right ht₁.1.2)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Iic).csSup_mem ⟨a, ⟨le_rfl, hat₁.le⟩, hya⟩ ⟨t₁, fun _ hs ↦ hs.1.2⟩
  have ht₀₁ : t₀ < t₁ := lt_of_le_of_ne ht₀.1.2 fun h ↦ by linarith [h ▸ ht₀.2, ht₁.2]
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (f' := y') (convex_Icc t₀ t₁)
    (hy.mono (Icc_subset_Icc ht₀.1.1 ht₁.1.2))
    (fun s hs ↦ by
      rw [interior_Icc] at hs
      exact (hyd s ⟨ht₀.1.1.trans_lt hs.1, hs.2.trans_le ht₁.1.2⟩).mono
        ((interior_Icc (a := t₀) (b := t₁)).symm ▸
          Ioo_subset_Icc_self.trans (Icc_subset_Icc ht₀.1.1 ht₁.1.2)))
    (fun s hs ↦ by
      rw [interior_Icc] at hs
      exact hdec s ⟨ht₀.1.1.trans_lt hs.1, hs.2.trans_le ht₁.1.2⟩ (not_le.mp fun hle ↦
        (not_le_of_gt hs.1) (le_csSup ⟨t₁, fun _ h ↦ h.1.2⟩
          ⟨⟨ht₀.1.1.trans hs.1.le, hs.2.le⟩, hle⟩))
        ((hle_t₁ s ⟨ht₀.1.1.trans hs.1.le, hs.2.le⟩).trans hB'2))
  linarith [hanti ⟨le_rfl, ht₀₁.le⟩ ⟨ht₀₁.le, le_rfl⟩ ht₀₁.le, ht₀.2, ht₁.2, hB'1]

private lemma lt_of_left_hit_hasDerivWithinAt_neg {y : ℝ → ℝ} {a b B : ℝ}
    (hy : ContinuousOn y (Icc a b)) (hya : y a < B)
    (hhit : ∀ t ∈ Ioc a b, y t = B → (∀ s ∈ Ico a t, y s < B) →
      ∃ y', HasDerivWithinAt y y' (Icc a b) t ∧ y' < 0) : ∀ t ∈ Icc a b, y t < B := by
  intro t ht; by_contra hge; push Not at hge
  let t₁ := sInf {s ∈ Icc a b | B ≤ y s}
  have ht₁ : t₁ ∈ {s ∈ Icc a b | B ≤ y s} :=
    (hy.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
      ⟨t, ht, hge⟩ ⟨a, fun _ hs ↦ hs.1.1⟩
  have hat₁ : a < t₁ := lt_of_le_of_ne ht₁.1.1 fun h ↦ by linarith [h ▸ ht₁.2]
  have hlt_b s (hs : s ∈ Ico a t₁) : y s < B := not_le.mp fun hge1 ↦
    (not_le_of_gt hs.2) (csInf_le ⟨a, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans ht₁.1.2⟩, hge1⟩)
  have : (𝓝[Ioo a t₁] t₁).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT hat₁]; infer_instance
  have hyt₁ : y t₁ = B := le_antisymm (le_of_tendsto ((hy t₁ ht₁.1).mono_left
    (nhdsWithin_mono t₁ fun _ (hs : _ ∈ Ioo a t₁) ↦ ⟨hs.1.le, hs.2.le.trans ht₁.1.2⟩))
    (mem_of_superset self_mem_nhdsWithin fun s hs ↦ (hlt_b s (Ioo_subset_Ico_self hs)).le)) ht₁.2
  obtain ⟨y', hd, hy'_neg⟩ := hhit t₁ ⟨hat₁, ht₁.1.2⟩ hyt₁ hlt_b
  have hnn : 0 ≤ y' := ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono t₁ fun _ (hs : _ ∈ Ioo a t₁) ↦ ⟨⟨hs.1.le, hs.2.le.trans ht₁.1.2⟩, hs.2.ne⟩))
    (mem_of_superset self_mem_nhdsWithin fun s hs ↦ by
      change 0 ≤ slope y t₁ s; rw [slope_def_field]
      exact div_nonneg_of_nonpos (by linarith [hlt_b s (Ioo_subset_Ico_self hs)])
        (sub_nonpos.mpr hs.2.le))
  linarith

/-- Weakened $D_0$-good initialization predicate requiring at least $4$ strictly interior neurons
per piece, minimum separation $\Delta(u_0) \ge D_0$, and at every interior breakpoint $v_i$ either
flanking symmetry $|u_i^{\mathrm{R}} + u_i^{\mathrm{L}} - 2 v_i| \ge D_0$ or a neuron located
at $v_i$. Both $D_0$-good initializations (`IsGoodInit`) and the Phase-1 endpoint in Theorem 1
satisfy `InitGood`. -/
def InitGood {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (η D₀ : ℝ) (u₀ : PosVec m) : Prop :=
  u₀ ∈ unitCubePos m ∧
    (∀ r : Fin n, 4 ≤ (Finset.univ.filter fun j : Fin m ↦
      targetBreakpoints hf r.castSucc < u₀ j ∧ u₀ j < targetBreakpoints hf r.succ).card) ∧
    D₀ ≤ neuronGap η u₀ ∧
    (∀ i : Fin (n + 1), 0 < i.1 → i.1 < n →
      D₀ ≤ |rightFlankPos u₀ (targetBreakpoints hf i) +
        leftFlankPos u₀ (targetBreakpoints hf i) - 2 * targetBreakpoints hf i| ∨
      ∃ j : Fin m, u₀ j = targetBreakpoints hf i)

/-- Defining equality for `InitGood`. -/
theorem initGood_def {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (η D₀ : ℝ) (u₀ : PosVec m) :
    InitGood hf η D₀ u₀ = (u₀ ∈ unitCubePos m ∧
      (∀ r : Fin n, 4 ≤ (Finset.univ.filter fun j : Fin m ↦
        targetBreakpoints hf r.castSucc < u₀ j ∧ u₀ j < targetBreakpoints hf r.succ).card) ∧
      D₀ ≤ neuronGap η u₀ ∧
      (∀ i : Fin (n + 1), 0 < i.1 → i.1 < n →
        D₀ ≤ |rightFlankPos u₀ (targetBreakpoints hf i) +
          leftFlankPos u₀ (targetBreakpoints hf i) - 2 * targetBreakpoints hf i| ∨
        ∃ j : Fin m, u₀ j = targetBreakpoints hf i)) := by rfl

@[simp]
theorem initGood_iff {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    {hf : fStar ∈ piecewiseConstantClass n Δv Δf M} {η D₀ : ℝ} {u₀ : PosVec m} :
    InitGood hf η D₀ u₀ ↔ u₀ ∈ unitCubePos m ∧
      (∀ r : Fin n, 4 ≤ (Finset.univ.filter fun j : Fin m ↦
        targetBreakpoints hf r.castSucc < u₀ j ∧ u₀ j < targetBreakpoints hf r.succ).card) ∧
      D₀ ≤ neuronGap η u₀ ∧
      (∀ i : Fin (n + 1), 0 < i.1 → i.1 < n →
        D₀ ≤ |rightFlankPos u₀ (targetBreakpoints hf i) +
          leftFlankPos u₀ (targetBreakpoints hf i) - 2 * targetBreakpoints hf i| ∨
        ∃ j : Fin m, u₀ j = targetBreakpoints hf i) := by rfl

theorem init_validPosSet {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    {hf : fStar ∈ piecewiseConstantClass n Δv Δf M} {η D₀ : ℝ} (hD₀ : 2 * η < D₀)
    {u₀ : PosVec m} (hinit : InitGood hf η D₀ u₀) : u₀ ∈ validPosSet η :=
  validPosSet_of_gap hD₀ hinit.1 hinit.2.2.1

private lemma pieceStartIdx_interior_bounds {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    {hf : fStar ∈ piecewiseConstantClass n Δv Δf M} {η D₀ : ℝ} (hη : 0 < η) (hD₀ : 2 * η < D₀)
    {u₀ : PosVec m} (hinit : InitGood hf η D₀ u₀) {i : Fin (n + 1)}
    (hi0 : 0 < i.1) (hin : i.1 < n) :
    4 ≤ pieceStartIdx hf u₀ i ∧ pieceStartIdx hf u₀ i + 4 ≤ m := by
  have hv := init_validPosSet hD₀ hinit
  have h1 := pieceStartIdx_mono_le hf hη.le hv hinit.2.1 (Fin.zero_le i)
  have h2 := pieceStartIdx_mono_le hf hη.le hv hinit.2.1 (Fin.le_last i)
  rw [pieceStartIdx_zero hf hη.le hv, Fin.val_zero, Nat.sub_zero] at h1
  rw [pieceStartIdx_last hf hη.le hv, Fin.val_last] at h2; omega

/-- Second-left sorted index relative to interior target breakpoint $v_i$. -/
noncomputable def flankKLL {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    {hf : fStar ∈ piecewiseConstantClass n Δv Δf M} {η D₀ : ℝ} (hη : 0 < η) (hD₀ : 2 * η < D₀)
    {u₀ : PosVec m} (hinit : InitGood hf η D₀ u₀) {i : Fin (n + 1)} (hi0 : 0 < i.1)
    (hin : i.1 < n) : Fin m :=
  ⟨pieceStartIdx hf u₀ i - 2,
    by have := pieceStartIdx_interior_bounds hη hD₀ hinit hi0 hin; omega⟩

/-- Left-flanking sorted index relative to interior target breakpoint $v_i$. -/
noncomputable def flankKL {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    {hf : fStar ∈ piecewiseConstantClass n Δv Δf M} {η D₀ : ℝ} (hη : 0 < η) (hD₀ : 2 * η < D₀)
    {u₀ : PosVec m} (hinit : InitGood hf η D₀ u₀) {i : Fin (n + 1)} (hi0 : 0 < i.1)
    (hin : i.1 < n) : Fin m :=
  ⟨pieceStartIdx hf u₀ i - 1,
    by have := pieceStartIdx_interior_bounds hη hD₀ hinit hi0 hin; omega⟩

/-- Right-flanking sorted index relative to interior target breakpoint $v_i$. -/
noncomputable def flankKR {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    {hf : fStar ∈ piecewiseConstantClass n Δv Δf M} {η D₀ : ℝ} (hη : 0 < η) (hD₀ : 2 * η < D₀)
    {u₀ : PosVec m} (hinit : InitGood hf η D₀ u₀) {i : Fin (n + 1)} (hi0 : 0 < i.1)
    (hin : i.1 < n) : Fin m :=
  ⟨pieceStartIdx hf u₀ i,
    by have := pieceStartIdx_interior_bounds hη hD₀ hinit hi0 hin; omega⟩

/-- Second-right sorted index relative to interior target breakpoint $v_i$. -/
noncomputable def flankKRR {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    {hf : fStar ∈ piecewiseConstantClass n Δv Δf M} {η D₀ : ℝ} (hη : 0 < η) (hD₀ : 2 * η < D₀)
    {u₀ : PosVec m} (hinit : InitGood hf η D₀ u₀) {i : Fin (n + 1)} (hi0 : 0 < i.1)
    (hin : i.1 < n) : Fin m :=
  ⟨pieceStartIdx hf u₀ i + 1,
    by have := pieceStartIdx_interior_bounds hη hD₀ hinit hi0 hin; omega⟩

theorem flankK_chain_lt {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    {hf : fStar ∈ piecewiseConstantClass n Δv Δf M} {η D₀ : ℝ} (hη : 0 < η) (hD₀ : 2 * η < D₀)
    {u₀ : PosVec m} (hinit : InitGood hf η D₀ u₀) {i : Fin (n + 1)}
    (hi0 : 0 < i.1) (hin : i.1 < n) :
    flankKLL hη hD₀ hinit hi0 hin < flankKL hη hD₀ hinit hi0 hin ∧
      flankKL hη hD₀ hinit hi0 hin < flankKR hη hD₀ hinit hi0 hin ∧
      flankKR hη hD₀ hinit hi0 hin < flankKRR hη hD₀ hinit hi0 hin := by
  have hb := pieceStartIdx_interior_bounds hη hD₀ hinit hi0 hin
  refine ⟨Fin.lt_def.mpr ?_, Fin.lt_def.mpr ?_, Fin.lt_def.mpr ?_⟩ <;>
    simp [flankKLL, flankKL, flankKR, flankKRR] <;> omega

private lemma flankKRR_lt_flankKLL_of_lt {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    {hf : fStar ∈ piecewiseConstantClass n Δv Δf M} {η D₀ : ℝ} (hη : 0 < η) (hD₀ : 2 * η < D₀)
    {u₀ : PosVec m} (hinit : InitGood hf η D₀ u₀) {i₁ i₂ : Fin (n + 1)}
    (hi₁0 : 0 < i₁.1) (hi₁n : i₁.1 < n) (hi₂0 : 0 < i₂.1) (hi₂n : i₂.1 < n) (h12 : i₁ < i₂) :
    flankKRR hη hD₀ hinit hi₁0 hi₁n < flankKLL hη hD₀ hinit hi₂0 hi₂n := by
  have hm := pieceStartIdx_mono_le hf hη.le (init_validPosSet hD₀ hinit) hinit.2.1 h12.le
  have hb₁ := pieceStartIdx_interior_bounds hη hD₀ hinit hi₁0 hi₁n
  have hb₂ := pieceStartIdx_interior_bounds hη hD₀ hinit hi₂0 hi₂n
  have hlt : i₁.1 < i₂.1 := Fin.lt_def.mp h12
  refine Fin.lt_def.mpr ?_; simp only [flankKRR, flankKLL]; omega

theorem init_flank_bounds {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    {hf : fStar ∈ piecewiseConstantClass n Δv Δf M} {η D₀ : ℝ} (hη : 0 < η) (hD₀ : 2 * η < D₀)
    {u₀ : PosVec m} (hinit : InitGood hf η D₀ u₀) {i : Fin (n + 1)}
    (hi0 : 0 < i.1) (hin : i.1 < n) :
    u₀ (sortedPosPerm u₀ (flankKL hη hD₀ hinit hi0 hin)) < targetBreakpoints hf i ∧
      targetBreakpoints hf i ≤ u₀ (sortedPosPerm u₀ (flankKR hη hD₀ hinit hi0 hin)) := by
  have hu₀ := init_validPosSet hD₀ hinit
  have hiff := lt_targetBreakpoints_iff_lt_pieceStartIdx hf hη.le hu₀ i
  have hb := pieceStartIdx_interior_bounds hη hD₀ hinit hi0 hin
  exact ⟨(hiff (flankKL hη hD₀ hinit hi0 hin)).mpr (by simp [flankKL]; omega),
    not_lt.mp fun h ↦ by
      have h' := (hiff (flankKR hη hD₀ hinit hi0 hin)).mp h; simp [flankKR] at h'⟩

/-- Predicate asserting that at initialization `u₀`, the left flanking neuron of interior
breakpoint $v_i$ lies closer to $v_i$ than the right flanking neuron. -/
noncomputable def isLeftCloser {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    {hf : fStar ∈ piecewiseConstantClass n Δv Δf M} {η D₀ : ℝ} (hη : 0 < η) (hD₀ : 2 * η < D₀)
    {u₀ : PosVec m} (hinit : InitGood hf η D₀ u₀) {i : Fin (n + 1)}
    (hi0 : 0 < i.1) (hin : i.1 < n) : Prop :=
  targetBreakpoints hf i - u₀ (sortedPosPerm u₀ (flankKL hη hD₀ hinit hi0 hin)) <
    u₀ (sortedPosPerm u₀ (flankKR hη hD₀ hinit hi0 hin)) - targetBreakpoints hf i

theorem init_closer_dichotomy {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    {hf : fStar ∈ piecewiseConstantClass n Δv Δf M} {η D₀ : ℝ} (hη : 0 < η) (hD₀ : 2 * η < D₀)
    {u₀ : PosVec m} (hinit : InitGood hf η D₀ u₀) {i : Fin (n + 1)}
    (hi0 : 0 < i.1) (hin : i.1 < n) :
    (isLeftCloser hη hD₀ hinit hi0 hin ∧
      D₀ ≤ (u₀ (sortedPosPerm u₀ (flankKR hη hD₀ hinit hi0 hin)) - targetBreakpoints hf i) -
        (targetBreakpoints hf i - u₀ (sortedPosPerm u₀ (flankKL hη hD₀ hinit hi0 hin)))) ∨
    (¬ isLeftCloser hη hD₀ hinit hi0 hin ∧
      D₀ ≤ (targetBreakpoints hf i - u₀ (sortedPosPerm u₀ (flankKL hη hD₀ hinit hi0 hin))) -
        (u₀ (sortedPosPerm u₀ (flankKR hη hD₀ hinit hi0 hin)) - targetBreakpoints hf i)) := by
  classical
  have hu₀ := init_validPosSet hD₀ hinit
  have hmono := strictMono_sorted_apply (validPosSet_subset_zero hη.le hu₀)
  have hiff := lt_targetBreakpoints_iff_lt_pieceStartIdx hf hη.le hu₀ i
  have hb := pieceStartIdx_interior_bounds hη hD₀ hinit hi0 hin
  obtain ⟨hjL_lt, hjR_ge⟩ := init_flank_bounds hη hD₀ hinit hi0 hin
  let p := sortedPosPerm u₀
  let kL := flankKL hη hD₀ hinit hi0 hin; let kR := flankKR hη hD₀ hinit hi0 hin
  by_cases heq : ∃ j : Fin m, u₀ j = targetBreakpoints hf i
  · obtain ⟨j, hj⟩ := heq; let k := p.symm j
    have hk_eq : u₀ (p k) = targetBreakpoints hf i := by simp [k, p, hj]
    have hkr_eq : kR = k := by
      rcases lt_trichotomy k kR with h1 | heq' | h1
      · exact absurd ((hiff k).mpr (by simpa [kR, flankKR] using Fin.lt_def.mp h1))
          (by rw [hk_eq]; exact lt_irrefl _)
      · exact heq'.symm
      · exact absurd (hk_eq ▸ hmono h1) (not_lt_of_ge hjR_ge)
    have hk_lt := (flankK_chain_lt hη hD₀ hinit hi0 hin).2.1
    have hgap := le_neuronGap_iff.mp hinit.2.2.1 (p kL).castSucc.succ (p kR).castSucc.succ
      fun h ↦ hk_lt.ne (p.injective (Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val h)))
    simp only [extPos_castSucc_succ] at hgap
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hmono hk_lt))] at hgap
    change D₀ ≤ u₀ (p kR) - u₀ (p kL) at hgap; rw [hkr_eq, hk_eq] at hgap
    have hnot : ¬ isLeftCloser hη hD₀ hinit hi0 hin := fun hc ↦ by
      dsimp only [isLeftCloser] at hc; change targetBreakpoints hf i - u₀ (p kL) <
        u₀ (p kR) - targetBreakpoints hf i at hc; rw [hkr_eq, hk_eq] at hc; linarith
    refine Or.inr ⟨hnot, ?_⟩; change D₀ ≤ (targetBreakpoints hf i - u₀ (p kL)) -
      (u₀ (p kR) - targetBreakpoints hf i); rw [hkr_eq, hk_eq]; linarith
  · push Not at heq; have hjR_gt : targetBreakpoints hf i < u₀ (p kR) :=
      lt_of_le_of_ne hjR_ge (Ne.symm (heq (p kR)))
    have hL_eq : u₀ (p kL) = leftFlankPos u₀ (targetBreakpoints hf i) := by
      obtain ⟨j', hj'_eq, _, hj'_max⟩ := exists_eq_leftFlankPos ⟨p kL, hjL_lt.le⟩
      rw [← hj'_eq]; refine le_antisymm (hj'_max _ hjL_lt.le) ?_
      obtain ⟨k', hk'⟩ := p.surjective j'; rw [← hk']
      have hk'_idx := (hiff k').mp (lt_of_le_of_ne (hk' ▸ hj'_eq.symm ▸
        leftFlankPos_le_of_nonneg (targetBreakpoints_mem_Icc hf i).1) (heq _))
      exact hmono.monotone (Fin.le_def.mpr (by change k'.1 ≤ pieceStartIdx hf u₀ i - 1; omega))
    have hR_eq : u₀ (p kR) = rightFlankPos u₀ (targetBreakpoints hf i) := by
      obtain ⟨k', hk'_eq, _, hk'_min⟩ := exists_eq_rightFlankPos ⟨p kR, hjR_gt.le⟩
      rw [← hk'_eq]; refine le_antisymm ?_ (hk'_min _ hjR_gt.le)
      obtain ⟨r', hr'⟩ := p.surjective k'; rw [← hr']
      have hr'_idx : ¬ r'.1 < pieceStartIdx hf u₀ i := fun h ↦ not_lt_of_ge (hr' ▸ hk'_eq.symm ▸
        le_rightFlankPos_of_le_one (targetBreakpoints_mem_Icc hf i).2) ((hiff r').mpr h)
      exact hmono.monotone (Fin.le_def.mpr (by change pieceStartIdx hf u₀ i ≤ r'.1; omega))
    have hsym := (hinit.2.2.2 i hi0 hin).resolve_right (by push Not; exact heq)
    rw [← hL_eq, ← hR_eq, show u₀ (p kR) + u₀ (p kL) - 2 * targetBreakpoints hf i =
      (u₀ (p kR) - targetBreakpoints hf i) - (targetBreakpoints hf i - u₀ (p kL)) by ring] at hsym
    by_cases h : isLeftCloser hη hD₀ hinit hi0 hin
    · rw [abs_of_pos (sub_pos.mpr h)] at hsym; exact Or.inl ⟨h, hsym⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr (not_lt.mp h)), neg_sub] at hsym; exact Or.inr ⟨h, hsym⟩

/-- Weak barrier separation around every interior target breakpoint $v_i$: the non-closer side
and next-outer neuron stay at distance at least $D_{\mathrm{trap}} / 2$ from $v_i$. -/
def BarrierWeak {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    {hf : fStar ∈ piecewiseConstantClass n Δv Δf M} {η D₀ : ℝ} (hη : 0 < η) (hD₀ : 2 * η < D₀)
    {u₀ : PosVec m} (hinit : InitGood hf η D₀ u₀) (D_trap : ℝ) (w : PosVec m) : Prop :=
  ∀ (i : Fin (n + 1)) (hi0 : 0 < i.1) (hin : i.1 < n),
    let p := sortedPosPerm u₀
    (isLeftCloser hη hD₀ hinit hi0 hin →
      w (p (flankKLL hη hD₀ hinit hi0 hin)) ≤ targetBreakpoints hf i - D_trap / 2 ∧
        targetBreakpoints hf i + D_trap / 2 ≤ w (p (flankKR hη hD₀ hinit hi0 hin))) ∧
    (¬ isLeftCloser hη hD₀ hinit hi0 hin →
      w (p (flankKL hη hD₀ hinit hi0 hin)) ≤ targetBreakpoints hf i - D_trap / 2 ∧
        targetBreakpoints hf i + D_trap / 2 ≤ w (p (flankKRR hη hD₀ hinit hi0 hin)))

/-- Defining equivalence for `BarrierWeak`. -/
theorem barrierWeak_iff {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    {hf : fStar ∈ piecewiseConstantClass n Δv Δf M} {η D₀ : ℝ} {hη : 0 < η} {hD₀ : 2 * η < D₀}
    {u₀ : PosVec m} {hinit : InitGood hf η D₀ u₀} {D_trap : ℝ} {w : PosVec m} :
    BarrierWeak hη hD₀ hinit D_trap w ↔
      (∀ (i : Fin (n + 1)) (hi0 : 0 < i.1) (hin : i.1 < n),
        let p := sortedPosPerm u₀
        (isLeftCloser hη hD₀ hinit hi0 hin →
          w (p (flankKLL hη hD₀ hinit hi0 hin)) ≤ targetBreakpoints hf i - D_trap / 2 ∧
            targetBreakpoints hf i + D_trap / 2 ≤ w (p (flankKR hη hD₀ hinit hi0 hin))) ∧
        (¬ isLeftCloser hη hD₀ hinit hi0 hin →
          w (p (flankKL hη hD₀ hinit hi0 hin)) ≤ targetBreakpoints hf i - D_trap / 2 ∧
            targetBreakpoints hf i + D_trap / 2 ≤ w (p (flankKRR hη hD₀ hinit hi0 hin)))) := by
  rfl

private lemma barrierWeak_left_right_sandwiched {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    {hf : fStar ∈ piecewiseConstantClass n Δv Δf M} {η D₀ D_trap : ℝ} (hη : 0 < η)
    (hD₀ : 2 * η < D₀) {u₀ : PosVec m} (hinit : InitGood hf η D₀ u₀)
    {w : PosVec m} (hw_mono : StrictMono (fun k : Fin m ↦ w (sortedPosPerm u₀ k)))
    (hw_bar : BarrierWeak hη hD₀ hinit D_trap w) {i : Fin (n + 1)} (hi0 : 0 < i.1)
    (hin : i.1 < n) :
    w (sortedPosPerm u₀ (flankKLL hη hD₀ hinit hi0 hin)) ≤
        targetBreakpoints hf i - D_trap / 2 ∧
      targetBreakpoints hf i + D_trap / 2 ≤
        w (sortedPosPerm u₀ (flankKRR hη hD₀ hinit hi0 hin)) := by
  have hc := flankK_chain_lt hη hD₀ hinit hi0 hin
  by_cases hL : isLeftCloser hη hD₀ hinit hi0 hin
  · obtain ⟨hl, hr⟩ := (hw_bar i hi0 hin).1 hL; exact ⟨hl, hr.trans (hw_mono hc.2.2).le⟩
  · obtain ⟨hl, hr⟩ := (hw_bar i hi0 hin).2 hL; exact ⟨(hw_mono hc.1).le.trans hl, hr⟩

private lemma flankPos_eq_of_strictMono_lt {m : ℕ} {p : Equiv.Perm (Fin m)} {w : PosVec m}
    (hw_mono : StrictMono (fun k : Fin m ↦ w (p k))) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    {k₁ k₂ : Fin m} (hk : k₁.1 + 1 = k₂.1) (h1 : w (p k₁) < v) (h2 : v < w (p k₂)) :
    leftFlankPos w v = w (p k₁) ∧ rightFlankPos w v = w (p k₂) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨j', hj'_eq, _, hj'_max⟩ := exists_eq_leftFlankPos (x := v) ⟨p k₁, h1.le⟩
    rw [← hj'_eq]; refine le_antisymm ?_ (hj'_max _ h1.le)
    obtain ⟨k', hk'⟩ := p.surjective j'; rw [← hk']
    have hk'_lt := hw_mono.lt_iff_lt.mp
      ((hk' ▸ hj'_eq.symm ▸ leftFlankPos_le_of_nonneg hv0).trans_lt h2)
    exact hw_mono.monotone (Fin.le_def.mpr (by have := Fin.lt_def.mp hk'_lt; omega))
  · obtain ⟨j', hj'_eq, _, hj'_min⟩ := exists_eq_rightFlankPos (x := v) ⟨p k₂, h2.le⟩
    rw [← hj'_eq]; refine le_antisymm (hj'_min _ h2.le) ?_
    obtain ⟨k', hk'⟩ := p.surjective j'; rw [← hk']
    have hk'_gt := hw_mono.lt_iff_lt.mp
      (h1.trans_le (hk' ▸ hj'_eq.symm ▸ le_rightFlankPos_of_le_one hv1))
    exact hw_mono.monotone (Fin.le_def.mpr (by have := Fin.lt_def.mp hk'_gt; omega))

private lemma flankPos_eq_of_eq {m : ℕ} {w : PosVec m} {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    {j : Fin m} (heq : w j = v) : leftFlankPos w v = w j ∧ rightFlankPos w v = w j := by
  obtain ⟨j₁, hj₁_eq, _, hj₁_max⟩ := exists_eq_leftFlankPos (x := v) ⟨j, heq.le⟩
  obtain ⟨j₂, hj₂_eq, _, hj₂_min⟩ := exists_eq_rightFlankPos (x := v) ⟨j, heq.ge⟩
  exact ⟨le_antisymm (heq.symm ▸ leftFlankPos_le_of_nonneg hv0) (hj₁_eq ▸ hj₁_max j heq.le),
    le_antisymm (hj₂_eq ▸ hj₂_min j heq.ge) (heq.symm ▸ le_rightFlankPos_of_le_one hv1)⟩

private lemma flankPos_of_barrierWeak {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    {hf : fStar ∈ piecewiseConstantClass n Δv Δf M} {η D₀ D_trap : ℝ} (hη : 0 < η)
    (hD₀ : 2 * η < D₀) (hD_trap : 0 < D_trap) {u₀ : PosVec m} (hinit : InitGood hf η D₀ u₀)
    {w : PosVec m} (hw_mono : StrictMono (fun k : Fin m ↦ w (sortedPosPerm u₀ k)))
    (hw_bar : BarrierWeak hη hD₀ hinit D_trap w) {i : Fin (n + 1)} (hi0 : 0 < i.1)
    (hin : i.1 < n) :
    let p := sortedPosPerm u₀; let v := targetBreakpoints hf i
    let kLL := flankKLL hη hD₀ hinit hi0 hin; let kL := flankKL hη hD₀ hinit hi0 hin
    let kR := flankKR hη hD₀ hinit hi0 hin; let kRR := flankKRR hη hD₀ hinit hi0 hin
    (isLeftCloser hη hD₀ hinit hi0 hin →
      (w (p kL) < v → leftFlankPos w v = w (p kL) ∧ rightFlankPos w v = w (p kR)) ∧
      (w (p kL) = v → leftFlankPos w v = w (p kL) ∧ rightFlankPos w v = w (p kL)) ∧
      (v < w (p kL) → leftFlankPos w v = w (p kLL) ∧ rightFlankPos w v = w (p kL))) ∧
    (¬ isLeftCloser hη hD₀ hinit hi0 hin →
      (v < w (p kR) → leftFlankPos w v = w (p kL) ∧ rightFlankPos w v = w (p kR)) ∧
      (w (p kR) = v → leftFlankPos w v = w (p kR) ∧ rightFlankPos w v = w (p kR)) ∧
      (w (p kR) < v → leftFlankPos w v = w (p kR) ∧ rightFlankPos w v = w (p kRR))) := by
  have hv := targetBreakpoints_mem_Icc hf i
  have hb := pieceStartIdx_interior_bounds hη hD₀ hinit hi0 hin
  refine ⟨fun hL ↦ ?_, fun hR ↦ ?_⟩
  · obtain ⟨hLL, hR⟩ := (hw_bar i hi0 hin).1 hL
    exact ⟨fun hlt ↦ flankPos_eq_of_strictMono_lt hw_mono hv.1 hv.2
        (by simp [flankKL, flankKR]; omega) hlt (by linarith),
      fun heq ↦ flankPos_eq_of_eq hv.1 hv.2 heq,
      fun hgt ↦ flankPos_eq_of_strictMono_lt hw_mono hv.1 hv.2
        (by simp [flankKLL, flankKL]; omega) (by linarith) hgt⟩
  · obtain ⟨hL, hRR⟩ := (hw_bar i hi0 hin).2 hR
    exact ⟨fun hgt ↦ flankPos_eq_of_strictMono_lt hw_mono hv.1 hv.2
        (by simp [flankKL, flankKR]; omega) (by linarith) hgt,
      fun heq ↦ flankPos_eq_of_eq hv.1 hv.2 heq,
      fun hlt ↦ flankPos_eq_of_strictMono_lt hw_mono hv.1 hv.2 (by simp [flankKR, flankKRR])
        hlt (by linarith)⟩

/-! ## 3. Drift Helpers and Gradient Bounds from `BarrierWeak` -/

private lemma sub_le_mul_of_hasDerivWithinAt_le {y y' : ℝ → ℝ} {a b C : ℝ}
    (hy : ContinuousOn y (Icc a b))
    (hyd : ∀ t ∈ Ioo a b, HasDerivWithinAt y (y' t) (Icc a b) t)
    (hle : ∀ t ∈ Ioo a b, y' t ≤ C) {s₁ s₂ : ℝ} (hs₁ : a ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ b) :
    y s₂ - y s₁ ≤ C * (s₂ - s₁) := by
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t ↦ y' t - C) (convex_Icc a b)
    (hy.sub (continuousOn_const.mul continuousOn_id))
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      exact ((hyd t ht).sub
        (((hasDerivWithinAt_id t (Icc a b)).const_mul C).congr_deriv (mul_one C))).mono
        interior_subset)
    (fun t ht ↦ by rw [interior_Icc] at ht; linarith [hle t ht])
  have h : y s₂ - C * s₂ ≤ y s₁ - C * s₁ :=
    hanti ⟨hs₁, hs₁₂.trans hs₂⟩ ⟨hs₁.trans hs₁₂, hs₂⟩ hs₁₂
  linarith

private lemma mul_le_sub_of_le_hasDerivWithinAt {y y' : ℝ → ℝ} {a b C : ℝ}
    (hy : ContinuousOn y (Icc a b))
    (hyd : ∀ t ∈ Ioo a b, HasDerivWithinAt y (y' t) (Icc a b) t)
    (hle : ∀ t ∈ Ioo a b, C ≤ y' t) {s₁ s₂ : ℝ} (hs₁ : a ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ b) :
    C * (s₂ - s₁) ≤ y s₂ - y s₁ := by
  linarith [sub_le_mul_of_hasDerivWithinAt_le (y := fun t ↦ -y t) (y' := fun t ↦ -y' t) (C := -C)
    hy.neg (fun t ht ↦ (hyd t ht).neg) (fun t ht ↦ by linarith [hle t ht]) hs₁ hs₁₂ hs₂]

lemma continuousOn_coord {m : ℕ} {u : ℝ → PosVec m} {s : Set ℝ}
    (hc : ContinuousOn u s) (j : Fin m) : ContinuousOn (fun t ↦ u t j) s :=
  (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j).comp_continuousOn hc

private lemma hasDerivWithinAt_coord {m : ℕ} {u u' : ℝ → PosVec m} {s : Set ℝ} {τ : ℝ}
    (hd : HasDerivWithinAt u (u' τ) s τ) (j : Fin m) :
    HasDerivWithinAt (fun t ↦ u t j) (u' τ j) s τ :=
  ((EuclideanSpace.proj (𝕜 := ℝ) j : PosVec m →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt τ
    hd).congr_deriv rfl

private lemma not_flank_of_ne_block {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    {hf : fStar ∈ piecewiseConstantClass n Δv Δf M} {η D₀ D_trap : ℝ} (hη : 0 < η)
    (hD₀ : 2 * η < D₀) (hD_trap : 0 < D_trap) {u₀ : PosVec m} (hinit : InitGood hf η D₀ u₀)
    {w : PosVec m} (hw_mono : StrictMono (fun k : Fin m ↦ w (sortedPosPerm u₀ k)))
    (hw_bar : BarrierWeak hη hD₀ hinit D_trap w) {i' : Fin (n + 1)} (hi'0 : 0 < i'.1)
    (hi'n : i'.1 < n) {k : Fin m}
    (hkLL : k ≠ flankKLL hη hD₀ hinit hi'0 hi'n) (hkL : k ≠ flankKL hη hD₀ hinit hi'0 hi'n)
    (hkR : k ≠ flankKR hη hD₀ hinit hi'0 hi'n) (hkRR : k ≠ flankKRR hη hD₀ hinit hi'0 hi'n) :
    w (sortedPosPerm u₀ k) ≠ leftFlankPos w (targetBreakpoints hf i') ∧
      w (sortedPosPerm u₀ k) ≠ rightFlankPos w (targetBreakpoints hf i') := by
  let p := sortedPosPerm u₀; have hinj := hw_mono.injective
  have mk {a b : Fin m} (hl : leftFlankPos w (targetBreakpoints hf i') = w (p a))
      (hr : rightFlankPos w (targetBreakpoints hf i') = w (p b)) (ha : k ≠ a) (hb : k ≠ b) :
      w (p k) ≠ leftFlankPos w (targetBreakpoints hf i') ∧
        w (p k) ≠ rightFlankPos w (targetBreakpoints hf i') :=
    ⟨fun h ↦ ha (hinj (h.trans hl)), fun h ↦ hb (hinj (h.trans hr))⟩
  have hfb := flankPos_of_barrierWeak hη hD₀ hD_trap hinit hw_mono hw_bar hi'0 hi'n
  by_cases hL : isLeftCloser hη hD₀ hinit hi'0 hi'n
  · obtain ⟨hlt, heq, hgt⟩ := hfb.1 hL
    rcases lt_trichotomy (w (p (flankKL hη hD₀ hinit hi'0 hi'n)))
        (targetBreakpoints hf i') with h | h | h
    · exact mk (hlt h).1 (hlt h).2 hkL hkR
    · exact mk (heq h).1 (heq h).2 hkL hkL
    · exact mk (hgt h).1 (hgt h).2 hkLL hkL
  · obtain ⟨hgt, heq, hlt⟩ := hfb.2 hL
    rcases lt_trichotomy (targetBreakpoints hf i')
        (w (p (flankKR hη hD₀ hinit hi'0 hi'n))) with h | h | h
    · exact mk (hgt h).1 (hgt h).2 hkL hkR
    · exact mk (heq h.symm).1 (heq h.symm).2 hkR hkR
    · exact mk (hlt h).1 (hlt h).2 hkR hkRR

private lemma ne_block_of_mem_other_block {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    {hf : fStar ∈ piecewiseConstantClass n Δv Δf M} {η D₀ : ℝ} (hη : 0 < η) (hD₀ : 2 * η < D₀)
    {u₀ : PosVec m} (hinit : InitGood hf η D₀ u₀) {i i' : Fin (n + 1)} (hi0 : 0 < i.1)
    (hin : i.1 < n) (hi'0 : 0 < i'.1) (hi'n : i'.1 < n) (hne : i' ≠ i) {k : Fin m}
    (hk_ge : flankKLL hη hD₀ hinit hi0 hin ≤ k) (hk_le : k ≤ flankKRR hη hD₀ hinit hi0 hin) :
    k ≠ flankKLL hη hD₀ hinit hi'0 hi'n ∧ k ≠ flankKL hη hD₀ hinit hi'0 hi'n ∧
      k ≠ flankKR hη hD₀ hinit hi'0 hi'n ∧ k ≠ flankKRR hη hD₀ hinit hi'0 hi'n := by
  have hc' := flankK_chain_lt hη hD₀ hinit hi'0 hi'n
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := (flankKRR_lt_flankKLL_of_lt hη hD₀ hinit hi'0 hi'n hi0 hin hlt).trans_le hk_ge
    exact ⟨(hc'.1.trans (hc'.2.1.trans (hc'.2.2.trans h))).ne',
      (hc'.2.1.trans (hc'.2.2.trans h)).ne', (hc'.2.2.trans h).ne', h.ne'⟩
  · have h := hk_le.trans_lt (flankKRR_lt_flankKLL_of_lt hη hD₀ hinit hi0 hin hi'0 hi'n hgt)
    exact ⟨h.ne, (h.trans hc'.1).ne, (h.trans (hc'.1.trans hc'.2.1)).ne,
      (h.trans (hc'.1.trans (hc'.2.1.trans hc'.2.2))).ne⟩

private lemma grad_eq_zero_of_outside_block {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η D₀ D_trap : ℝ} (hη : 0 < η)
    (hD₀ : 2 * η < D₀) (hD_trap : 0 < D_trap)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u₀ : PosVec m}
    (hinit : InitGood hf η D₀ u₀) {w : PosVec m} (hw_valid : w ∈ validPosSet η)
    (hw_mono : StrictMono (fun k : Fin m ↦ w (sortedPosPerm u₀ k)))
    (hw_bar : BarrierWeak hη hD₀ hinit D_trap w) {k : Fin m}
    (hout : ∀ (i : Fin (n + 1)) (hi0 : 0 < i.1) (hin : i.1 < n),
      k ≠ flankKLL hη hD₀ hinit hi0 hin ∧ k ≠ flankKL hη hD₀ hinit hi0 hin ∧
        k ≠ flankKR hη hD₀ hinit hi0 hin ∧ k ≠ flankKRR hη hD₀ hinit hi0 hin) :
    gradient (fun u' ↦ loss σ η fStar (aStar σ 0 fStar w) u') w (sortedPosPerm u₀ k) = 0 :=
  gradient_u_aStar_zero_eq_zero_of_not_flank hσ hη hf hw_valid fun i hi0 hin ↦
    let ⟨h1, h2, h3, h4⟩ := hout i hi0 hin
    not_flank_of_ne_block hη hD₀ hD_trap hinit hw_mono hw_bar hi0 hin h1 h2 h3 h4

private lemma grad_zero_in_block {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η D₀ D_trap : ℝ} (hη : 0 < η) (hD₀ : 2 * η < D₀)
    (hD_trap : 0 < D_trap) (hf : fStar ∈ piecewiseConstantClass n Δv Δf M)
    {u₀ : PosVec m} (hinit : InitGood hf η D₀ u₀) {w : PosVec m} (hw_valid : w ∈ validPosSet η)
    (hw_mono : StrictMono (fun k : Fin m ↦ w (sortedPosPerm u₀ k)))
    (hw_bar : BarrierWeak hη hD₀ hinit D_trap w) {i : Fin (n + 1)} (hi0 : 0 < i.1)
    (hin : i.1 < n) {k k₁ k₂ : Fin m} (hk_ge : flankKLL hη hD₀ hinit hi0 hin ≤ k)
    (hk_le : k ≤ flankKRR hη hD₀ hinit hi0 hin) (hk1 : k ≠ k₁) (hk2 : k ≠ k₂)
    (hfl : leftFlankPos w (targetBreakpoints hf i) = w (sortedPosPerm u₀ k₁))
    (hfr : rightFlankPos w (targetBreakpoints hf i) = w (sortedPosPerm u₀ k₂)) :
    gradient (fun u' ↦ loss σ η fStar (aStar σ 0 fStar w) u') w (sortedPosPerm u₀ k) = 0 :=
  gradient_u_aStar_zero_eq_zero_of_not_flank hσ hη hf hw_valid fun i' hi'0 hi'n ↦
    (eq_or_ne i' i).elim (fun e ↦ by
      subst e; exact ⟨fun h ↦ hk1 (hw_mono.injective (h.trans hfl)),
        fun h ↦ hk2 (hw_mono.injective (h.trans hfr))⟩) fun hne ↦ by
      obtain ⟨h1, h2, h3, h4⟩ :=
        ne_block_of_mem_other_block hη hD₀ hinit hi0 hin hi'0 hi'n hne hk_ge hk_le
      exact not_flank_of_ne_block hη hD₀ hD_trap hinit hw_mono hw_bar hi'0 hi'n h1 h2 h3 h4

private lemma half_ratio_sq_mul_jump_sq_le {η M D_trap a b d : ℝ} (hη : 0 ≤ η) (hD : 0 < D_trap)
    (ha0 : 0 ≤ a) (haη : a ≤ η) (hb : D_trap ≤ b) (hd : |d| ≤ 2 * M) :
    (1 / 2 : ℝ) * (a / b) ^ 2 * d ^ 2 ≤ 2 * η ^ 2 * M ^ 2 / D_trap ^ 2 := by
  have hr2 := pow_le_pow_left₀ (div_nonneg ha0 (hD.trans_le hb).le) (div_le_div₀ hη haη hD hb) 2
  have hd2 : d ^ 2 ≤ (2 * M) ^ 2 := sq_abs d ▸ pow_le_pow_left₀ (abs_nonneg d) hd 2
  calc (1 / 2 : ℝ) * (a / b) ^ 2 * d ^ 2
      ≤ (1 / 2 : ℝ) * (η / D_trap) ^ 2 * (2 * M) ^ 2 := mul_le_mul
          (mul_le_mul_of_nonneg_left hr2 (by positivity)) hd2 (sq_nonneg d) (by positivity)
    _ = 2 * η ^ 2 * M ^ 2 / D_trap ^ 2 := by ring

private lemma two_ninths_sq_le_half_ratio_sq {η D_trap Δf x d : ℝ} (hη : 0 < η)
    (hη_trap : 4 * η ≤ D_trap) (hx : D_trap / 2 ≤ x) (hΔf : 0 < Δf) (hd : Δf ≤ |d|) :
    (2 / 9 : ℝ) * Δf ^ 2 ≤ (1 / 2 : ℝ) * (x / (x + η)) ^ 2 * d ^ 2 := by
  have hr2 : (4 / 9 : ℝ) ≤ (x / (x + η)) ^ 2 := (by norm_num : (4 / 9 : ℝ) = (2 / 3) ^ 2).le.trans
    (pow_le_pow_left₀ (by norm_num) (by rw [le_div_iff₀ (by linarith)]; linarith) 2)
  have hd2 : Δf ^ 2 ≤ d ^ 2 := sq_abs d ▸ pow_le_pow_left₀ hΔf.le hd 2
  nlinarith [mul_le_mul hr2 hd2 (sq_nonneg Δf) (by positivity)]

private lemma jump_abs_bounds {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {i : Fin (n + 1)} (hi0 : 0 < i.1)
    (hin : i.1 < n) :
    Δf ≤ |targetPieceVal hf ⟨i.1, hin⟩ - targetPieceVal hf ⟨i.1 - 1, by omega⟩| ∧
      |targetPieceVal hf ⟨i.1, hin⟩ - targetPieceVal hf ⟨i.1 - 1, by omega⟩| ≤ 2 * M := by
  refine ⟨?_, ((abs_sub _ _).trans (add_le_add (abs_targetPieceVal_le hf ⟨i.1, hin⟩)
    (abs_targetPieceVal_le hf ⟨i.1 - 1, by omega⟩))).trans_eq (by ring)⟩
  have h := abs_targetPieceVal_sub_ge hf ⟨i.1 - 1, by omega⟩ (by simp; omega)
  rwa [show (⟨(⟨i.1 - 1, by omega⟩ : Fin n).1 + 1, by simp; omega⟩ : Fin n) = ⟨i.1, hin⟩ from
    Fin.ext (by simp; omega)] at h

lemma gap_ge_of_neuronGap {m : ℕ} {η D_trap : ℝ} {w : PosVec m}
    (hgap : D_trap ≤ neuronGap η w) {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂) : D_trap ≤ |w j₁ - w j₂| := by
  have h := le_neuronGap_iff.mp hgap j₁.castSucc.succ j₂.castSucc.succ fun hc ↦
    hne (Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val hc))
  simpa [extPos_castSucc_succ] using h

private lemma pair_grad_bounds {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η D_trap : ℝ} (hη : 0 < η) (hΔf : 0 < Δf)
    (hD_trap : 0 < D_trap) (hη_trap : 4 * η ≤ D_trap)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {p : Equiv.Perm (Fin m)} {w : PosVec m}
    (hw_valid : w ∈ validPosSet η) (hw_cnt : ∀ r : Fin n, 2 ≤ pieceNeuronCount hf w r)
    (hw_gap : D_trap ≤ neuronGap η w) (hw_mono : StrictMono (fun k : Fin m ↦ w (p k)))
    {i : Fin (n + 1)} (hi0 : 0 < i.1) (hin : i.1 < n) {k₁ k₂ : Fin m} (hk : k₁ < k₂)
    (hfl : leftFlankPos w (targetBreakpoints hf i) = w (p k₁))
    (hfr : rightFlankPos w (targetBreakpoints hf i) = w (p k₂)) :
    let v := targetBreakpoints hf i
    let g := fun k ↦ gradient (fun u' ↦ loss σ η fStar (aStar σ 0 fStar w) u') w (p k)
    (w (p k₁) ≤ v - η / 2 → g k₁ ≤ 0 ∧
      (w (p k₂) ≤ v + η → -(2 * η ^ 2 * M ^ 2 / D_trap ^ 2) ≤ g k₁) ∧
      (w (p k₁) = v - η → v + D_trap / 2 ≤ w (p k₂) → g k₁ ≤ -(2 / 9 : ℝ) * Δf ^ 2)) ∧
    (v + η / 2 ≤ w (p k₂) → 0 ≤ g k₂ ∧
      (v - η ≤ w (p k₁) → g k₂ ≤ 2 * η ^ 2 * M ^ 2 / D_trap ^ 2) ∧
      (w (p k₂) = v + η → w (p k₁) ≤ v - D_trap / 2 → (2 / 9 : ℝ) * Δf ^ 2 ≤ g k₂)) := by
  have hv := targetBreakpoints_mem_Icc hf i
  have hv1 : w (p k₁) ≤ targetBreakpoints hf i := hfl ▸ leftFlankPos_le_of_nonneg hv.1
  have hv2 : targetBreakpoints hf i ≤ w (p k₂) := hfr ▸ le_rightFlankPos_of_le_one hv.2
  have hdiff := gap_ge_of_neuronGap hw_gap (p.injective.ne hk.ne)
  rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hw_mono hk))] at hdiff
  obtain ⟨hjump_lb, hjump_ub⟩ := jump_abs_bounds hf hi0 hin
  refine ⟨fun hL1 ↦ ?_, fun hR2 ↦ ?_⟩
  · have hg := gradient_u_aStar_zero_leftFlank hσ hη hf hw_valid hw_cnt hi0 hin hfl.symm
      (by linarith)
    rw [hfr] at hg; dsimp only; rw [hg]
    refine ⟨by nlinarith [sq_nonneg ((w (p k₂) - targetBreakpoints hf i) / (w (p k₂) - w (p k₁)) *
        (targetPieceVal hf ⟨i.1, hin⟩ - targetPieceVal hf ⟨i.1 - 1, by omega⟩))],
      fun hhi ↦ by linarith [half_ratio_sq_mul_jump_sq_le hη.le hD_trap (a := w (p k₂) -
        targetBreakpoints hf i) (by linarith) (by linarith) hdiff hjump_ub],
      fun hveq hR_b ↦ by
        rw [hveq, show w (p k₂) - (targetBreakpoints hf i - η) =
          (w (p k₂) - targetBreakpoints hf i) + η by ring]
        linarith [two_ninths_sq_le_half_ratio_sq (x := w (p k₂) - targetBreakpoints hf i)
          hη hη_trap (by linarith) hΔf hjump_lb]⟩
  · have hg := gradient_u_aStar_zero_rightFlank hσ hη hf hw_valid hw_cnt hi0 hin hfr.symm
      (by linarith)
    rw [hfl] at hg; dsimp only; rw [hg]
    refine ⟨by positivity, fun hlo ↦ half_ratio_sq_mul_jump_sq_le hη.le hD_trap (by linarith)
        (by linarith) hdiff hjump_ub, fun hveq hL_b ↦ by
      rw [hveq, show (targetBreakpoints hf i + η) - w (p k₁) =
        (targetBreakpoints hf i - w (p k₁)) + η by ring]
      linarith [two_ninths_sq_le_half_ratio_sq (x := targetBreakpoints hf i - w (p k₁))
        hη hη_trap (by linarith) hΔf hjump_lb]⟩

private lemma grad_closer_bounds_both {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η) (hΔf : 0 < Δf)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {D₀ D_trap : ℝ} (hD₀ : 2 * η < D₀)
    (hη_trap : 4 * η ≤ D_trap) {u₀ : PosVec m} (hinit : InitGood hf η D₀ u₀)
    {w : PosVec m} (hw_valid : w ∈ validPosSet η)
    (hw_cnt : ∀ r : Fin n, 2 ≤ pieceNeuronCount hf w r) (hw_gap : D_trap ≤ neuronGap η w)
    (hw_mono : StrictMono (fun k : Fin m ↦ w (sortedPosPerm u₀ k)))
    (hw_bar : BarrierWeak hη hD₀ hinit D_trap w) {i : Fin (n + 1)} (hi0 : 0 < i.1)
    (hin : i.1 < n) :
    let p := sortedPosPerm u₀; let v := targetBreakpoints hf i
    let g := fun k ↦ gradient (fun u' ↦ loss σ η fStar (aStar σ 0 fStar w) u') w (p k)
    let kLL := flankKLL hη hD₀ hinit hi0 hin; let kL := flankKL hη hD₀ hinit hi0 hin
    let kR := flankKR hη hD₀ hinit hi0 hin; let kRR := flankKRR hη hD₀ hinit hi0 hin
    (isLeftCloser hη hD₀ hinit hi0 hin →
      g kRR = 0 ∧ (0 ≤ g kR ∧ (v - η ≤ w (p kL) → g kR ≤ 2 * η ^ 2 * M ^ 2 / D_trap ^ 2)) ∧
      (g kLL ≤ 0 ∧ (w (p kL) ≤ v + η → -(2 * η ^ 2 * M ^ 2 / D_trap ^ 2) ≤ g kLL)) ∧
      (w (p kL) ≤ v - η / 2 → g kL ≤ 0) ∧ (w (p kL) = v - η → g kL ≤ -(2 / 9 : ℝ) * Δf ^ 2) ∧
      (w (p kL) = v + η → (2 / 9 : ℝ) * Δf ^ 2 ≤ g kL)) ∧
    (¬ isLeftCloser hη hD₀ hinit hi0 hin →
      g kLL = 0 ∧ (g kL ≤ 0 ∧ (w (p kR) ≤ v + η → -(2 * η ^ 2 * M ^ 2 / D_trap ^ 2) ≤ g kL)) ∧
      (0 ≤ g kRR ∧ (v - η ≤ w (p kR) → g kRR ≤ 2 * η ^ 2 * M ^ 2 / D_trap ^ 2)) ∧
      (v + η / 2 ≤ w (p kR) → 0 ≤ g kR) ∧ (w (p kR) = v + η → (2 / 9 : ℝ) * Δf ^ 2 ≤ g kR) ∧
      (w (p kR) = v - η → g kR ≤ -(2 / 9 : ℝ) * Δf ^ 2)) := by
  have hD_trap : 0 < D_trap := by linarith
  have hc := flankK_chain_lt hη hD₀ hinit hi0 hin
  have h12 := hc.1.trans hc.2.1; have h13 := h12.trans hc.2.2; have h23 := hc.2.1.trans hc.2.2
  have hfb := flankPos_of_barrierWeak hη hD₀ hD_trap hinit hw_mono hw_bar hi0 hin
  let p := sortedPosPerm u₀; let v := targetBreakpoints hf i
  let kL := flankKL hη hD₀ hinit hi0 hin; let kR := flankKR hη hD₀ hinit hi0 hin
  have hβ : 0 ≤ 2 * η ^ 2 * M ^ 2 / D_trap ^ 2 := by positivity
  have hz {k k₁ k₂} := grad_zero_in_block (k := k) (k₁ := k₁) (k₂ := k₂)
    hσ hη hD₀ hD_trap hf hinit hw_valid hw_mono hw_bar hi0 hin
  have pb {k₁ k₂} (hk : k₁ < k₂) :=
    pair_grad_bounds hσ hη hΔf hD_trap hη_trap hf hw_valid hw_cnt hw_gap hw_mono hi0 hin hk
  refine ⟨fun hL ↦ ?_, fun hR ↦ ?_⟩
  · obtain ⟨hLL_b, hR_b⟩ := (hw_bar i hi0 hin).1 hL; obtain ⟨hlt, heq, hgt⟩ := hfb.1 hL
    rcases lt_trichotomy (w (p kL)) v with h1 | h2 | h3
    · have h0L := hz le_rfl h13.le hc.1.ne h12.ne (hlt h1).1 (hlt h1).2
      have p1 := pb hc.2.1 (hlt h1).1 (hlt h1).2
      exact ⟨hz h13.le le_rfl h23.ne' hc.2.2.ne' (hlt h1).1 (hlt h1).2,
        ⟨(p1.2 (by linarith)).1, (p1.2 (by linarith)).2.1⟩,
        ⟨h0L.le, fun _ ↦ by dsimp only; rw [h0L]; linarith⟩, fun h ↦ (p1.1 h).1,
        fun h ↦ (p1.1 (by linarith)).2.2 h hR_b, fun _ ↦ by linarith⟩
    · have h0R := hz h12.le hc.2.2.le hc.2.1.ne' hc.2.1.ne' (heq h2).1 (heq h2).2
      have h0L := hz le_rfl h13.le hc.1.ne hc.1.ne (heq h2).1 (heq h2).2
      exact ⟨hz h13.le le_rfl h23.ne' h23.ne' (heq h2).1 (heq h2).2,
        ⟨h0R.ge, fun _ ↦ by dsimp only; rw [h0R]; exact hβ⟩,
        ⟨h0L.le, fun _ ↦ by dsimp only; rw [h0L]; linarith⟩,
        fun _ ↦ by linarith, fun _ ↦ by linarith, fun _ ↦ by linarith⟩
    · have h0R := hz h12.le hc.2.2.le h12.ne' hc.2.1.ne' (hgt h3).1 (hgt h3).2
      have p2 := pb hc.1 (hgt h3).1 (hgt h3).2
      exact ⟨hz h13.le le_rfl h13.ne' h23.ne' (hgt h3).1 (hgt h3).2,
        ⟨h0R.ge, fun _ ↦ by dsimp only; rw [h0R]; exact hβ⟩,
        ⟨(p2.1 (by linarith)).1, (p2.1 (by linarith)).2.1⟩,
        fun _ ↦ by linarith, fun _ ↦ by linarith, fun h ↦ (p2.2 (by linarith)).2.2 h hLL_b⟩
  · obtain ⟨hL_b, hRR_b⟩ := (hw_bar i hi0 hin).2 hR; obtain ⟨hgt, heq, hlt⟩ := hfb.2 hR
    rcases lt_trichotomy v (w (p kR)) with h1 | h2 | h3
    · have h0RR := hz h13.le le_rfl h23.ne' hc.2.2.ne' (hgt h1).1 (hgt h1).2
      have p1 := pb hc.2.1 (hgt h1).1 (hgt h1).2
      exact ⟨hz le_rfl h13.le hc.1.ne h12.ne (hgt h1).1 (hgt h1).2,
        ⟨(p1.1 (by linarith)).1, (p1.1 (by linarith)).2.1⟩,
        ⟨h0RR.ge, fun _ ↦ by dsimp only; rw [h0RR]; exact hβ⟩, fun h ↦ (p1.2 h).1,
        fun h ↦ (p1.2 (by linarith)).2.2 h hL_b, fun _ ↦ by linarith⟩
    · have h0L := hz hc.1.le h23.le hc.2.1.ne hc.2.1.ne (heq h2.symm).1 (heq h2.symm).2
      have h0RR := hz h13.le le_rfl hc.2.2.ne' hc.2.2.ne' (heq h2.symm).1 (heq h2.symm).2
      exact ⟨hz le_rfl h13.le h12.ne h12.ne (heq h2.symm).1 (heq h2.symm).2,
        ⟨h0L.le, fun _ ↦ by dsimp only; rw [h0L]; linarith⟩,
        ⟨h0RR.ge, fun _ ↦ by dsimp only; rw [h0RR]; exact hβ⟩,
        fun _ ↦ by linarith, fun _ ↦ by linarith, fun _ ↦ by linarith⟩
    · have h0L := hz hc.1.le h23.le hc.2.1.ne h23.ne (hlt h3).1 (hlt h3).2
      have p2 := pb hc.2.2 (hlt h3).1 (hlt h3).2
      exact ⟨hz le_rfl h13.le h12.ne h13.ne (hlt h3).1 (hlt h3).2,
        ⟨h0L.le, fun _ ↦ by dsimp only; rw [h0L]; linarith⟩,
        ⟨(p2.2 (by linarith)).1, (p2.2 (by linarith)).2.1⟩,
        fun _ ↦ by linarith, fun _ ↦ by linarith, fun h ↦ (p2.1 (by linarith)).2.2 h hRR_b⟩

/-! ## 4. Single-Discontinuity Phase 1 / Phase 2 Control -/

/-- Invariant trajectory conditions along `[0, T_bar]`: domain validity, gap
$\ge D_{\mathrm{trap}}$, piece neuron count $\ge 2$, preservation of initial sorted order, and
`BarrierWeak`. -/
def WeakGoodOn {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {η D₀ : ℝ} (hη : 0 < η) (hD₀ : 2 * η < D₀)
    {u₀ : PosVec m} (hinit : InitGood hf η D₀ u₀) (D_trap : ℝ) (u : ℝ → PosVec m)
    (T_bar : ℝ) : Prop :=
  ∀ τ ∈ Icc 0 T_bar, u τ ∈ validPosSet η ∧ D_trap ≤ neuronGap η (u τ) ∧
    (∀ r : Fin n, 2 ≤ pieceNeuronCount hf (u τ) r) ∧
    StrictMono (fun k : Fin m ↦ u τ (sortedPosPerm u₀ k)) ∧ BarrierWeak hη hD₀ hinit D_trap (u τ)

/-- Defining equivalence for `WeakGoodOn`. -/
theorem weakGoodOn_iff {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    {hf : fStar ∈ piecewiseConstantClass n Δv Δf M} {η D₀ : ℝ} {hη : 0 < η} {hD₀ : 2 * η < D₀}
    {u₀ : PosVec m} {hinit : InitGood hf η D₀ u₀} {D_trap : ℝ} {u : ℝ → PosVec m}
    {T_bar : ℝ} :
    WeakGoodOn hf hη hD₀ hinit D_trap u T_bar ↔
      (∀ τ ∈ Icc 0 T_bar, u τ ∈ validPosSet η ∧ D_trap ≤ neuronGap η (u τ) ∧
        (∀ r : Fin n, 2 ≤ pieceNeuronCount hf (u τ) r) ∧
        StrictMono (fun k : Fin m ↦ u τ (sortedPosPerm u₀ k)) ∧
        BarrierWeak hη hD₀ hinit D_trap (u τ)) := by
  rfl

private lemma phase1_flank_grad_eq {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {w : PosVec m} (hw_valid : w ∈ validPosSet η)
    (hw_cnt : ∀ r : Fin n, 2 ≤ pieceNeuronCount hf w r) {p : Equiv.Perm (Fin m)}
    (hw_mono : StrictMono (fun k : Fin m ↦ w (p k))) {i : Fin (n + 1)} (hi0 : 0 < i.1)
    (hin : i.1 < n) {kL kR : Fin m} (hk : kL.1 + 1 = kR.1)
    (hL : w (p kL) ≤ targetBreakpoints hf i - η / 2)
    (hR : targetBreakpoints hf i + η / 2 ≤ w (p kR)) :
    let v := targetBreakpoints hf i; let dL := v - w (p kL); let dR := w (p kR) - v
    let δf := targetPieceVal hf ⟨i.1, hin⟩ - targetPieceVal hf ⟨i.1 - 1, by omega⟩
    let g := fun j ↦ gradient (fun u' ↦ loss σ η fStar (aStar σ 0 fStar w) u') w j
    g (p kL) + g (p kR) = (1 / 2 : ℝ) * ((dL - dR) / (dL + dR)) * δf ^ 2 ∧
      g (p kR) - g (p kL) = (1 / 2 : ℝ) * ((dL ^ 2 + dR ^ 2) / (dL + dR) ^ 2) * δf ^ 2 := by
  have hv := targetBreakpoints_mem_Icc hf i
  obtain ⟨hfl, hfr⟩ :=
    flankPos_eq_of_strictMono_lt hw_mono hv.1 hv.2 hk (by linarith) (by linarith)
  have hgL :=
    gradient_u_aStar_zero_leftFlank hσ hη hf hw_valid hw_cnt hi0 hin hfl.symm (by linarith)
  have hgR :=
    gradient_u_aStar_zero_rightFlank hσ hη hf hw_valid hw_cnt hi0 hin hfr.symm (by linarith)
  rw [hfr] at hgL; rw [hfl] at hgR; dsimp only; rw [hgL, hgR]
  have hsum_pos : 0 < (targetBreakpoints hf i - w (p kL)) + (w (p kR) - targetBreakpoints hf i) :=
    by linarith
  rw [show w (p kR) - w (p kL) =
    (targetBreakpoints hf i - w (p kL)) + (w (p kR) - targetBreakpoints hf i) by ring]
  constructor <;> (field_simp [hsum_pos.ne']; ring)

private lemma phase1_quad_bound {d_close d_far D_trap Δf δf Δg : ℝ}
    (hΔf : 0 < Δf) (hD_trap : 0 < D_trap) (hΔg_trap : 4 * Δg ≤ D_trap * Δf ^ 2)
    (hsum_pos : 0 < d_close + d_far) (hsum_le1 : d_close + d_far ≤ 1)
    (hd_ge : D_trap ≤ d_far - d_close) (hδf : Δf ≤ |δf|) :
    2 * Δg ≤ (1 / 2 : ℝ) * ((d_far - d_close) / (d_close + d_far)) * δf ^ 2 := by
  have hratio : D_trap ≤ (d_far - d_close) / (d_close + d_far) := by
    rw [le_div_iff₀ hsum_pos]; nlinarith
  have hδf2 : Δf ^ 2 ≤ δf ^ 2 := by rw [← sq_abs δf]; exact pow_le_pow_left₀ hΔf.le hδf 2
  calc 2 * Δg ≤ (1 / 2 : ℝ) * D_trap * Δf ^ 2 := by linarith
    _ ≤ (1 / 2 : ℝ) * ((d_far - d_close) / (d_close + d_far)) * δf ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hratio (by positivity)) hδf2 (sq_nonneg _)
          (mul_nonneg (by positivity) (hD_trap.le.trans hratio))

private lemma phase1_signed_diff_ge {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η D₀ D_trap Δg T_bar sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hη : 0 < η) (hΔf : 0 < Δf) (hf : fStar ∈ piecewiseConstantClass n Δv Δf M)
    (hD₀ : 2 * η < D₀) (hD_trap_gt : 0 < D_trap) (hD₀_gt : D_trap < D₀)
    (hΔg_trap : 4 * Δg ≤ D_trap * Δf ^ 2) {u₀ : PosVec m} (hinit : InitGood hf η D₀ u₀)
    {u u' : ℝ → PosVec m} (hu0 : u 0 = u₀) (hu_cont : ContinuousOn u (Icc 0 T_bar))
    (hu_deriv : ∀ τ ∈ Ioo 0 T_bar, HasDerivWithinAt u (u' τ) (Icc 0 T_bar) τ)
    (hgood : WeakGoodOn hf hη hD₀ hinit D_trap u T_bar)
    (hpert : ∀ τ ∈ Icc 0 T_bar, ∀ j : Fin m,
      |u' τ j + gradient (fun u_ ↦ loss σ η fStar (aStar σ 0 fStar (u τ)) u_) (u τ) j| ≤ Δg)
    {i : Fin (n + 1)} (hi0 : 0 < i.1) (hin : i.1 < n) {τ₁ : ℝ} (hτ₁ : τ₁ ∈ Icc 0 T_bar)
    (hy0_in : sgn * ((u₀ (sortedPosPerm u₀ (flankKR hη hD₀ hinit hi0 hin)) -
      targetBreakpoints hf i) - (targetBreakpoints hf i -
      u₀ (sortedPosPerm u₀ (flankKL hη hD₀ hinit hi0 hin)))) ≤ -D₀)
    (hphase_L : ∀ τ ∈ Ioo 0 τ₁,
      u τ (sortedPosPerm u₀ (flankKL hη hD₀ hinit hi0 hin)) ≤ targetBreakpoints hf i - η / 2)
    (hphase_R : ∀ τ ∈ Ioo 0 τ₁,
      targetBreakpoints hf i + η / 2 ≤ u τ (sortedPosPerm u₀ (flankKR hη hD₀ hinit hi0 hin))) :
    ∀ τ ∈ Icc 0 τ₁, D₀ ≤ -sgn * ((u τ (sortedPosPerm u₀ (flankKR hη hD₀ hinit hi0 hin)) -
      targetBreakpoints hf i) - (targetBreakpoints hf i -
      u τ (sortedPosPerm u₀ (flankKL hη hD₀ hinit hi0 hin)))) := by
  let p := sortedPosPerm u₀; let v := targetBreakpoints hf i
  let kL := flankKL hη hD₀ hinit hi0 hin; let kR := flankKR hη hD₀ hinit hi0 hin
  let y : ℝ → ℝ := fun τ ↦ sgn * ((u τ (p kR) - v) - (v - u τ (p kL)))
  let y' : ℝ → ℝ := fun τ ↦ sgn * (u' τ (p kR) + u' τ (p kL))
  have hyd τ (hτ : τ ∈ Ioo 0 τ₁) : HasDerivWithinAt y (y' τ) (Icc 0 τ₁) τ := by
    have hd := (hu_deriv τ ⟨hτ.1, hτ.2.trans_le hτ₁.2⟩).mono (Icc_subset_Icc_right hτ₁.2)
    exact ((((hasDerivWithinAt_coord hd (p kR)).sub (hasDerivWithinAt_const τ _ v)).sub
      ((hasDerivWithinAt_const τ _ v).sub (hasDerivWithinAt_coord hd (p kL)))).const_mul
      sgn).congr_deriv (by dsimp only [y']; ring)
  have hdec τ (hτ : τ ∈ Ioo 0 τ₁) (_ : -D₀ < y τ) (hle : y τ ≤ -D_trap) : y' τ ≤ 0 := by
    have hτ_bar : τ ∈ Icc 0 T_bar := ⟨hτ.1.le, hτ.2.le.trans hτ₁.2⟩
    obtain ⟨hw_valid, _, hw_cnt, hw_mono, _⟩ := hgood τ hτ_bar
    have hb := pieceStartIdx_interior_bounds hη hD₀ hinit hi0 hin
    have hgs := (phase1_flank_grad_eq hσ hη hf hw_valid hw_cnt hw_mono hi0 hin
      (by simp only [flankKL, flankKR]; omega) (hphase_L τ hτ) (hphase_R τ hτ)).1
    have hcube := (mem_validPosSet_iff.mp hw_valid).1
    have hpL := abs_le.mp (hpert τ hτ_bar (p kL)); have hpR := abs_le.mp (hpert τ hτ_bar (p kR))
    have hsum1 : (v - u τ (p kL)) + (u τ (p kR) - v) ≤ 1 := by
      linarith [(mem_unitCubePos_iff.mp hcube (p kL)).1, (mem_unitCubePos_iff.mp hcube (p kR)).2]
    rcases hsgn with rfl | rfl
    · have hq := phase1_quad_bound hΔf hD_trap_gt hΔg_trap (d_close := u τ (p kR) - v)
        (d_far := v - u τ (p kL)) (by linarith [hphase_L τ hτ, hphase_R τ hτ]) (by linarith)
        (by dsimp only [y] at hle; linarith) (jump_abs_bounds hf hi0 hin).1
      rw [add_comm (u τ (p kR) - v)] at hq; dsimp only [y', p, v, kL, kR] at hgs hq hpL hpR ⊢
      linarith
    · have hq := phase1_quad_bound hΔf hD_trap_gt hΔg_trap (d_close := v - u τ (p kL))
        (d_far := u τ (p kR) - v) (by linarith [hphase_L τ hτ, hphase_R τ hτ]) hsum1
        (by dsimp only [y] at hle; linarith) (jump_abs_bounds hf hi0 hin).1
      set dL := v - u τ (p kL); set dR := u τ (p kR) - v
      set δf := targetPieceVal hf ⟨i.1, hin⟩ - targetPieceVal hf ⟨i.1 - 1, by omega⟩
      have hneg : -((1 / 2 : ℝ) * ((dR - dL) / (dL + dR)) * δf ^ 2) =
          (1 / 2 : ℝ) * ((dL - dR) / (dL + dR)) * δf ^ 2 := by ring
      dsimp only [y', p, v, kL, kR, dL, dR, δf] at hgs hq hpL hpR hneg ⊢; linarith
  have hle := le_of_hasDerivWithinAt_nonpos_of_mem_Ioc (y := y) (B₁ := -D₀) (B₂ := -D_trap)
    (by linarith) (continuousOn_const.mul (((continuousOn_coord (hu_cont.mono
      (Icc_subset_Icc_right hτ₁.2)) (p kR)).sub continuousOn_const).sub (continuousOn_const.sub
      (continuousOn_coord (hu_cont.mono (Icc_subset_Icc_right hτ₁.2)) (p kL)))))
    (show y 0 ≤ -D₀ from by dsimp only [y]; rw [hu0]; exact hy0_in) hyd hdec
  intro τ hτ; have := hle τ hτ; dsimp only [y, p, v, kL, kR] at this; linarith

/-! ## 5. Non-Active Pairs, Boundaries, Piece Counts, and Block Control -/

lemma pos_m_of_initGood {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {η D₀ : ℝ} (hη : 0 < η) (hD₀ : 2 * η < D₀)
    {u₀ : PosVec m} (hinit : InitGood hf η D₀ u₀) : 4 ≤ m := by
  have hn := pos_n_of_mem_pcc hf; have hv := init_validPosSet hD₀ hinit
  have h := pieceStartIdx_mono_le hf hη.le hv hinit.2.1 (Fin.le_last (0 : Fin (n + 1)))
  rw [pieceStartIdx_zero hf hη.le hv, pieceStartIdx_last hf hη.le hv, Fin.val_last] at h
  simp only [Fin.val_zero, zero_add, Nat.sub_zero] at h; nlinarith

/-- Predicate identifying the adjacent pairs `(k, k')` belonging to an interior breakpoint's
active attracting triple `(kLL, kL, kR)` or `(kL, kR, kRR)`. -/
def isActivePair {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    {hf : fStar ∈ piecewiseConstantClass n Δv Δf M} {η D₀ : ℝ} (hη : 0 < η) (hD₀ : 2 * η < D₀)
    {u₀ : PosVec m} (hinit : InitGood hf η D₀ u₀) (k k' : Fin m) : Prop :=
  ∃ (i : Fin (n + 1)) (hi0 : 0 < i.1) (hin : i.1 < n),
    (isLeftCloser hη hD₀ hinit hi0 hin ∧
      ((k = flankKLL hη hD₀ hinit hi0 hin ∧ k' = flankKL hη hD₀ hinit hi0 hin) ∨
       (k = flankKL hη hD₀ hinit hi0 hin ∧ k' = flankKR hη hD₀ hinit hi0 hin))) ∨
    (¬ isLeftCloser hη hD₀ hinit hi0 hin ∧
      ((k = flankKL hη hD₀ hinit hi0 hin ∧ k' = flankKR hη hD₀ hinit hi0 hin) ∨
       (k = flankKR hη hD₀ hinit hi0 hin ∧ k' = flankKRR hη hD₀ hinit hi0 hin)))

/-- Defining equivalence for `isActivePair`. -/
theorem isActivePair_iff {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    {hf : fStar ∈ piecewiseConstantClass n Δv Δf M} {η D₀ : ℝ} {hη : 0 < η} {hD₀ : 2 * η < D₀}
    {u₀ : PosVec m} {hinit : InitGood hf η D₀ u₀} {k k' : Fin m} :
    isActivePair hη hD₀ hinit k k' ↔
      ∃ (i : Fin (n + 1)) (hi0 : 0 < i.1) (hin : i.1 < n),
        (isLeftCloser hη hD₀ hinit hi0 hin ∧
          ((k = flankKLL hη hD₀ hinit hi0 hin ∧ k' = flankKL hη hD₀ hinit hi0 hin) ∨
           (k = flankKL hη hD₀ hinit hi0 hin ∧ k' = flankKR hη hD₀ hinit hi0 hin))) ∨
        (¬ isLeftCloser hη hD₀ hinit hi0 hin ∧
          ((k = flankKL hη hD₀ hinit hi0 hin ∧ k' = flankKR hη hD₀ hinit hi0 hin) ∨
           (k = flankKR hη hD₀ hinit hi0 hin ∧ k' = flankKRR hη hD₀ hinit hi0 hin))) := by
  rfl

private lemma grad_signs_of_not_activePair {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η) (hΔf : 0 < Δf)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {D₀ D_trap : ℝ} (hD₀ : 2 * η < D₀)
    (hη_trap : 4 * η ≤ D_trap) {u₀ : PosVec m} (hinit : InitGood hf η D₀ u₀) {w : PosVec m}
    (hw_valid : w ∈ validPosSet η) (hw_cnt : ∀ r : Fin n, 2 ≤ pieceNeuronCount hf w r)
    (hw_gap : D_trap ≤ neuronGap η w)
    (hw_mono : StrictMono (fun k : Fin m ↦ w (sortedPosPerm u₀ k)))
    (hw_bar : BarrierWeak hη hD₀ hinit D_trap w) {k k' : Fin m} (hk : k.1 + 1 = k'.1)
    (hna : ¬ isActivePair hη hD₀ hinit k k') :
    let g := fun r ↦
      gradient (fun u' ↦ loss σ η fStar (aStar σ 0 fStar w) u') w (sortedPosPerm u₀ r)
    0 ≤ g k ∧ g k' ≤ 0 := by
  have hD_trap : 0 < D_trap := by linarith
  have gb (i : Fin (n + 1)) hi0 hin := grad_closer_bounds_both hσ hη hΔf hf hD₀ hη_trap hinit
    hw_valid hw_cnt hw_gap hw_mono hw_bar (i := i) hi0 hin
  have hout (r : Fin m) := grad_eq_zero_of_outside_block hσ hη hD₀ hD_trap hf hinit hw_valid
    hw_mono hw_bar (k := r)
  have mk {a b : Fin m} (h : a.1 + 1 = b.1) : (k = a → k' = b) ∧ (k' = b → k = a) :=
    ⟨fun e ↦ Fin.ext (by subst e; omega), fun e ↦ Fin.ext (by subst e; omega)⟩
  have h123 (i : Fin (n + 1)) (hi0 : 0 < i.1) (hin : i.1 < n) :
      ((flankKLL hη hD₀ hinit hi0 hin).1 + 1 = (flankKL hη hD₀ hinit hi0 hin).1 ∧
       (flankKL hη hD₀ hinit hi0 hin).1 + 1 = (flankKR hη hD₀ hinit hi0 hin).1) ∧
      (flankKR hη hD₀ hinit hi0 hin).1 + 1 = (flankKRR hη hD₀ hinit hi0 hin).1 := by
    have := pieceStartIdx_interior_bounds hη hD₀ hinit hi0 hin
    simp [flankKLL, flankKL, flankKR, flankKRR]; omega
  refine ⟨?_, ?_⟩
  · by_cases hex : ∃ (i : Fin (n + 1)) (hi0 : 0 < i.1) (hin : i.1 < n),
        k = flankKLL hη hD₀ hinit hi0 hin ∨ k = flankKL hη hD₀ hinit hi0 hin ∨
          k = flankKR hη hD₀ hinit hi0 hin ∨ k = flankKRR hη hD₀ hinit hi0 hin
    · rcases hex with ⟨i, hi0, hin, rfl | rfl | rfl | rfl⟩ <;>
        by_cases hL : isLeftCloser hη hD₀ hinit hi0 hin
      · exact absurd ⟨i, hi0, hin, Or.inl ⟨hL, Or.inl ⟨rfl, (mk (h123 i hi0 hin).1.1).1 rfl⟩⟩⟩
          hna
      · exact ((gb i hi0 hin).2 hL).1.ge
      · exact absurd ⟨i, hi0, hin, Or.inl ⟨hL, Or.inr ⟨rfl, (mk (h123 i hi0 hin).1.2).1 rfl⟩⟩⟩
          hna
      · exact absurd ⟨i, hi0, hin, Or.inr ⟨hL, Or.inl ⟨rfl, (mk (h123 i hi0 hin).1.2).1 rfl⟩⟩⟩
          hna
      · exact ((gb i hi0 hin).1 hL).2.1.1
      · exact absurd ⟨i, hi0, hin, Or.inr ⟨hL, Or.inr ⟨rfl, (mk (h123 i hi0 hin).2).1 rfl⟩⟩⟩ hna
      · exact ((gb i hi0 hin).1 hL).1.ge
      · exact ((gb i hi0 hin).2 hL).2.2.1.1
    · push Not at hex; exact (hout k hex).ge
  · by_cases hex : ∃ (i : Fin (n + 1)) (hi0 : 0 < i.1) (hin : i.1 < n),
        k' = flankKLL hη hD₀ hinit hi0 hin ∨ k' = flankKL hη hD₀ hinit hi0 hin ∨
          k' = flankKR hη hD₀ hinit hi0 hin ∨ k' = flankKRR hη hD₀ hinit hi0 hin
    · rcases hex with ⟨i, hi0, hin, rfl | rfl | rfl | rfl⟩ <;>
        by_cases hL : isLeftCloser hη hD₀ hinit hi0 hin
      · exact ((gb i hi0 hin).1 hL).2.2.1.1
      · exact ((gb i hi0 hin).2 hL).1.le
      · exact absurd ⟨i, hi0, hin, Or.inl ⟨hL, Or.inl ⟨(mk (h123 i hi0 hin).1.1).2 rfl, rfl⟩⟩⟩
          hna
      · exact ((gb i hi0 hin).2 hL).2.1.1
      · exact absurd ⟨i, hi0, hin, Or.inl ⟨hL, Or.inr ⟨(mk (h123 i hi0 hin).1.2).2 rfl, rfl⟩⟩⟩
          hna
      · exact absurd ⟨i, hi0, hin, Or.inr ⟨hL, Or.inl ⟨(mk (h123 i hi0 hin).1.2).2 rfl, rfl⟩⟩⟩
          hna
      · exact ((gb i hi0 hin).1 hL).1.le
      · exact absurd ⟨i, hi0, hin, Or.inr ⟨hL, Or.inr ⟨(mk (h123 i hi0 hin).2).2 rfl, rfl⟩⟩⟩
          hna
    · push Not at hex; exact (hout k' hex).le

theorem nonactive_pair_gap_gt {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η D₀ D_trap Δg T_end T_bar : ℝ}
    (hη : 0 < η) (hΔf : 0 < Δf) (hΔg : 0 ≤ Δg)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (hD₀ : 2 * η < D₀) (hD_trap : 0 < D_trap)
    (hη_trap : 4 * η ≤ D_trap) (hT_bar : T_bar ≤ T_end)
    (h_drift : 2 * η + 2 * T_end * Δg + T_end * (2 * η ^ 2 * M ^ 2 / D_trap ^ 2) < D₀ - D_trap)
    {u₀ : PosVec m} (hinit : InitGood hf η D₀ u₀) {u u' : ℝ → PosVec m} (hu0 : u 0 = u₀)
    (hu_cont : ContinuousOn u (Icc 0 T_bar))
    (hu_deriv : ∀ τ ∈ Ioc 0 T_bar, HasDerivWithinAt u (u' τ) (Icc 0 T_bar) τ)
    (hgood : WeakGoodOn hf hη hD₀ hinit D_trap u T_bar)
    (hpert : ∀ τ ∈ Icc 0 T_bar, ∀ j : Fin m,
      |u' τ j + gradient (fun u_ ↦ loss σ η fStar (aStar σ 0 fStar (u τ)) u_) (u τ) j| ≤ Δg)
    {k k' : Fin m} (hk : k.1 + 1 = k'.1) (hna : ¬ isActivePair hη hD₀ hinit k k')
    {τ : ℝ} (hτ : τ ∈ Icc 0 T_bar) :
    D_trap < u τ (sortedPosPerm u₀ k') - u τ (sortedPosPerm u₀ k) := by
  let p := sortedPosPerm u₀; have hlt : k < k' := Fin.lt_def.mpr (by omega)
  have hm0 : 0 ≤ T_end * (2 * η ^ 2 * M ^ 2 / D_trap ^ 2) :=
    mul_nonneg (hτ.1.trans (hτ.2.trans hT_bar)) (by positivity)
  have hu0_diff : D₀ ≤ u₀ (p k') - u₀ (p k) := by
    have hg := gap_ge_of_neuronGap hinit.2.2.1 (p.injective.ne hlt.ne)
    rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr (strictMono_sorted_apply
      (validPosSet_subset_zero hη.le (init_validPosSet hD₀ hinit)) hlt))] at hg
  have hsub := mul_le_sub_of_le_hasDerivWithinAt (C := -(2 * Δg))
    ((continuousOn_coord hu_cont (p k')).sub (continuousOn_coord hu_cont (p k)))
    (fun t ht ↦ (hasDerivWithinAt_coord (hu_deriv t ⟨ht.1, ht.2.le⟩) (p k')).sub
      (hasDerivWithinAt_coord (hu_deriv t ⟨ht.1, ht.2.le⟩) (p k))) (fun t ht ↦ by
      have htm : t ∈ Icc 0 T_bar := ⟨ht.1.le, ht.2.le⟩; obtain ⟨hv, hg, hc, hm, hb⟩ := hgood t htm
      have hgn :=
        grad_signs_of_not_activePair hσ hη hΔf hf hD₀ hη_trap hinit hv hc hg hm hb hk hna
      have hp1 := abs_le.mp (hpert t htm (p k)); have hp2 := abs_le.mp (hpert t htm (p k'))
      dsimp only [p] at hp1 hp2 ⊢; dsimp only at hgn; linarith) le_rfl hτ.1 hτ.2
  simp only [Pi.sub_apply] at hsub; rw [hu0] at hsub; nlinarith [hτ.2.trans hT_bar]

theorem boundary_coords_trap {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η D₀ D_trap Δg T_end T_bar : ℝ}
    (hη : 0 < η) (hΔg : 0 ≤ Δg)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (hD₀ : 2 * η < D₀) (hD_trap : 0 < D_trap)
    (hη_trap : 4 * η ≤ D_trap) (hT_bar : T_bar ≤ T_end)
    (h_drift : 2 * η + 2 * T_end * Δg + T_end * (2 * η ^ 2 * M ^ 2 / D_trap ^ 2) < D₀ - D_trap)
    {u₀ : PosVec m} (hinit : InitGood hf η D₀ u₀) {u u' : ℝ → PosVec m} (hu0 : u 0 = u₀)
    (hu_cont : ContinuousOn u (Icc 0 T_bar))
    (hu_deriv : ∀ τ ∈ Ioc 0 T_bar, HasDerivWithinAt u (u' τ) (Icc 0 T_bar) τ)
    (hgood : WeakGoodOn hf hη hD₀ hinit D_trap u T_bar)
    (hpert : ∀ τ ∈ Icc 0 T_bar, ∀ j : Fin m,
      |u' τ j + gradient (fun u_ ↦ loss σ η fStar (aStar σ 0 fStar (u τ)) u_) (u τ) j| ≤ Δg)
    {τ : ℝ} (hτ : τ ∈ Icc 0 T_bar) :
    let k₀ : Fin m := ⟨0, by have := pos_m_of_initGood hf hη hD₀ hinit; omega⟩
    let k_last : Fin m := ⟨m - 1, by have := pos_m_of_initGood hf hη hD₀ hinit; omega⟩
    D_trap < u τ (sortedPosPerm u₀ k₀) - (-η / 2) ∧
      D_trap < (1 + η / 2) - u τ (sortedPosPerm u₀ k_last) ∧
      0 < u τ (sortedPosPerm u₀ k₀) ∧ u τ (sortedPosPerm u₀ k_last) < 1 := by
  have hm4 := pos_m_of_initGood hf hη hD₀ hinit; let p := sortedPosPerm u₀
  let k₀ : Fin m := ⟨0, by omega⟩; let k_last : Fin m := ⟨m - 1, by omega⟩
  have hdrift k (hk : k = k₀ ∨ k = k_last) : |u τ (p k) - u₀ (p k)| ≤ T_end * Δg := by
    have h_out (i : Fin (n + 1)) (hi0 : 0 < i.1) (hin : i.1 < n) :
        k ≠ flankKLL hη hD₀ hinit hi0 hin ∧ k ≠ flankKL hη hD₀ hinit hi0 hin ∧
          k ≠ flankKR hη hD₀ hinit hi0 hin ∧ k ≠ flankKRR hη hD₀ hinit hi0 hin := by
      have := pieceStartIdx_interior_bounds hη hD₀ hinit hi0 hin
      rcases hk with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;>
        have hv := congrArg Fin.val heq <;>
        simp only [flankKLL, flankKL, flankKR, flankKRR, k₀, k_last] at hv <;> omega
    have hbd t (ht : t ∈ Ioo 0 T_bar) : -Δg ≤ u' t (p k) ∧ u' t (p k) ≤ Δg := by
      have htm : t ∈ Icc 0 T_bar := ⟨ht.1.le, ht.2.le⟩; obtain ⟨hv, _, _, hm, hb⟩ := hgood t htm
      have hg0 := grad_eq_zero_of_outside_block hσ hη hD₀ hD_trap hf hinit hv hm hb h_out
      have hp := abs_le.mp (hpert t htm (p k)); exact ⟨by linarith, by linarith⟩
    have hd t (ht : t ∈ Ioo 0 T_bar) := hasDerivWithinAt_coord (hu_deriv t ⟨ht.1, ht.2.le⟩) (p k)
    have h1 := mul_le_sub_of_le_hasDerivWithinAt (continuousOn_coord hu_cont (p k)) hd
      (fun t ht ↦ (hbd t ht).1) le_rfl hτ.1 hτ.2
    have h2 := sub_le_mul_of_hasDerivWithinAt_le (continuousOn_coord hu_cont (p k)) hd
      (fun t ht ↦ (hbd t ht).2) le_rfl hτ.1 hτ.2
    rw [hu0] at h1 h2
    exact abs_le.mpr ⟨by nlinarith [hτ.2.trans hT_bar], by nlinarith [hτ.2.trans hT_bar]⟩
  have h01 := coord_mem_Ioo_valid0 hη.le (init_validPosSet hD₀ hinit)
  have hg0 := le_neuronGap_iff.mp hinit.2.2.1 (p k₀).castSucc.succ 0 (by simp [Fin.ext_iff])
  have hgL := le_neuronGap_iff.mp hinit.2.2.1 (Fin.last (m + 1)) (p k_last).castSucc.succ
    (by simp [Fin.ext_iff, Fin.last]; omega)
  simp only [extPos_castSucc_succ, extPos_zero, extPos_last] at hg0 hgL
  rw [abs_of_pos (by linarith [(h01 (p k₀)).1])] at hg0
  rw [abs_of_pos (by linarith [(h01 (p k_last)).2])] at hgL
  have hb0 := (abs_le.mp (hdrift k₀ (Or.inl rfl))).1
  have hbl := (abs_le.mp (hdrift k_last (Or.inr rfl))).2
  have hm0 : 0 ≤ T_end * (2 * η ^ 2 * M ^ 2 / D_trap ^ 2) :=
    mul_nonneg (hτ.1.trans (hτ.2.trans hT_bar)) (by positivity)
  have hm1 : 0 ≤ T_end * Δg := mul_nonneg (hτ.1.trans (hτ.2.trans hT_bar)) hΔg
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma pieceNeuronCount_ge_two_of_barrier {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {η D₀ D_trap : ℝ} (hη : 0 < η)
    (hD₀ : 2 * η < D₀) (hD_trap : 0 < D_trap) {u₀ : PosVec m} (hinit : InitGood hf η D₀ u₀)
    {w : PosVec m} (hw_01 : ∀ j : Fin m, 0 < w j ∧ w j < 1)
    (hw_mono : StrictMono (fun k : Fin m ↦ w (sortedPosPerm u₀ k)))
    (hw_bar : BarrierWeak hη hD₀ hinit D_trap w) (r : Fin n) : 2 ≤ pieceNeuronCount hf w r := by
  let p := sortedPosPerm u₀; have hv0 := init_validPosSet hD₀ hinit
  have hb := pieceStartIdx_add_four_le hf hη.le hv0 hinit.2.1 r
  have hlast := pieceStartIdx_mono_le hf hη.le hv0 hinit.2.1 (Fin.le_last r.succ)
  rw [pieceStartIdx_last hf hη.le hv0] at hlast
  let k₁ : Fin m := ⟨pieceStartIdx hf u₀ r.castSucc + 1, by omega⟩
  let k₂ : Fin m := ⟨pieceStartIdx hf u₀ r.succ - 2, by omega⟩
  have hk12 : k₁ < k₂ := Fin.lt_def.mpr (by simp [k₁, k₂]; omega)
  have hlo : targetBreakpoints hf r.castSucc ≤ w (p k₁) := (eq_or_ne r.1 0).elim
    (fun h ↦ (show r.castSucc = 0 from Fin.ext h) ▸ targetBreakpoints_zero hf ▸
      (hw_01 (p k₁)).1.le)
    fun h ↦ by have hs := (barrierWeak_left_right_sandwiched hη hD₀ hinit hw_mono hw_bar
                 (i := r.castSucc) (Nat.pos_of_ne_zero h) r.isLt).2
               change targetBreakpoints hf r.castSucc + D_trap / 2 ≤ w (p k₁) at hs; linarith
  have hhi : w (p k₂) ≤ targetBreakpoints hf r.succ := (eq_or_lt_of_le (Fin.is_le r.succ)).elim
    (fun h ↦ (show r.succ = Fin.last n from Fin.ext h) ▸ targetBreakpoints_last hf ▸
      (hw_01 (p k₂)).2.le)
    fun h ↦ by have hs := (barrierWeak_left_right_sandwiched hη hD₀ hinit hw_mono hw_bar
                 (i := r.succ) (Nat.succ_pos r.1) h).1
               change w (p k₂) ≤ targetBreakpoints hf r.succ - D_trap / 2 at hs; linarith
  have hmem k (h1 : k₁ ≤ k) (h2 : k ≤ k₂) : p k ∈ Finset.univ.filter fun j : Fin m ↦
      targetBreakpoints hf r.castSucc ≤ w j ∧ w j ≤ targetBreakpoints hf r.succ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo.trans (hw_mono.monotone h1),
      (hw_mono.monotone h2).trans hhi⟩
  rw [pieceNeuronCount_apply, ← Finset.card_pair (p.injective.ne hk12.ne)]
  exact Finset.card_le_card (Finset.insert_subset_iff.mpr
    ⟨hmem k₁ le_rfl hk12.le, Finset.singleton_subset_iff.mpr (hmem k₂ hk12.le le_rfl)⟩)

private lemma phase1_not_stay_to_end {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η D₀ D_trap Δg T_bar : ℝ}
    (hη : 0 < η) (hΔf : 0 < Δf) (hΔg_df : 40 * Δg ≤ Δf ^ 2)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (hD₀ : 2 * η < D₀)
    {u₀ : PosVec m} (hinit : InitGood hf η D₀ u₀) {u u' : ℝ → PosVec m}
    (hu_cont : ContinuousOn u (Icc 0 T_bar))
    (hu_deriv : ∀ τ ∈ Ioo 0 T_bar, HasDerivWithinAt u (u' τ) (Icc 0 T_bar) τ)
    (hgood : WeakGoodOn hf hη hD₀ hinit D_trap u T_bar)
    (hpert : ∀ τ ∈ Icc 0 T_bar, ∀ j : Fin m,
      |u' τ j + gradient (fun u_ ↦ loss σ η fStar (aStar σ 0 fStar (u τ)) u_) (u τ) j| ≤ Δg)
    (hT_bar : 5 / Δf ^ 2 < T_bar) {i : Fin (n + 1)} (hi0 : 0 < i.1) (hin : i.1 < n)
    (hL : ∀ τ ∈ Ioo 0 T_bar,
      u τ (sortedPosPerm u₀ (flankKL hη hD₀ hinit hi0 hin)) ≤ targetBreakpoints hf i - η / 2)
    (hR : ∀ τ ∈ Ioo 0 T_bar,
      targetBreakpoints hf i + η / 2 ≤ u τ (sortedPosPerm u₀ (flankKR hη hD₀ hinit hi0 hin))) :
    False := by
  let p := sortedPosPerm u₀; let kL := flankKL hη hD₀ hinit hi0 hin
  let kR := flankKR hη hD₀ hinit hi0 hin
  have hk : kL.1 + 1 = kR.1 := by
    have := pieceStartIdx_interior_bounds hη hD₀ hinit hi0 hin; simp [kL, kR, flankKL, flankKR]
    omega
  have hT_pos : 0 < T_bar := (div_pos (by norm_num) (sq_pos_of_pos hΔf)).trans hT_bar
  have hdiff_le t (ht : t ∈ Ioo 0 T_bar) : u' t (p kR) - u' t (p kL) ≤ -Δf ^ 2 / 5 := by
    have htm : t ∈ Icc 0 T_bar := ⟨ht.1.le, ht.2.le⟩; obtain ⟨hv, _, hc, hm, _⟩ := hgood t htm
    have hg := (phase1_flank_grad_eq hσ hη hf hv hc hm hi0 hin hk (hL t ht) (hR t ht)).2
    set dL := targetBreakpoints hf i - u t (p kL); set dR := u t (p kR) - targetBreakpoints hf i
    set δf := targetPieceVal hf ⟨i.1, hin⟩ - targetPieceVal hf ⟨i.1 - 1, by omega⟩
    have hsum_pos : 0 < dL + dR := by dsimp [dL, dR]; linarith [hL t ht, hR t ht]
    have hratio : (1 / 2 : ℝ) ≤ (dL ^ 2 + dR ^ 2) / (dL + dR) ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hsum_pos)]; nlinarith [sq_nonneg (dL - dR)]
    have hd2 : Δf ^ 2 ≤ δf ^ 2 := by
      rw [← sq_abs δf]; exact pow_le_pow_left₀ hΔf.le (jump_abs_bounds hf hi0 hin).1 2
    have hg_ge :
        (1 / 4 : ℝ) * Δf ^ 2 ≤ (1 / 2 : ℝ) * ((dL ^ 2 + dR ^ 2) / (dL + dR) ^ 2) * δf ^ 2 :=
      (by ring : (1 / 4 : ℝ) * Δf ^ 2 = (1 / 2) * (1 / 2) * Δf ^ 2).symm ▸ mul_le_mul
        (mul_le_mul_of_nonneg_left hratio (by positivity)) hd2 (sq_nonneg _) (by positivity)
    have hpL := abs_le.mp (hpert t htm (p kL)); have hpR := abs_le.mp (hpert t htm (p kR))
    dsimp only at hg hpL hpR hg_ge ⊢; linarith
  have hsub := sub_le_mul_of_hasDerivWithinAt_le
    ((continuousOn_coord hu_cont (p kR)).sub (continuousOn_coord hu_cont (p kL)))
    (fun t ht ↦ (hasDerivWithinAt_coord (hu_deriv t ht) (p kR)).sub
      (hasDerivWithinAt_coord (hu_deriv t ht) (p kL))) hdiff_le le_rfl hT_pos.le le_rfl
  simp only [Pi.sub_apply] at hsub
  have hu0_01 := coord_mem_Ioo_valid0 hη.le (hgood 0 ⟨le_rfl, hT_pos.le⟩).1
  have hT_pos_diff : 0 < u T_bar (p kR) - u T_bar (p kL) :=
    sub_pos.mpr ((hgood T_bar ⟨hT_pos.le, le_rfl⟩).2.2.2.1 (Fin.lt_def.mpr (by omega)))
  have h1 : 5 < T_bar * Δf ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hΔf)).mp hT_bar
  nlinarith [(hu0_01 (p kL)).1, (hu0_01 (p kR)).2]

private lemma scalar_closer_block_control {n m : ℕ} {Δv Δf M : ℝ} {fStar σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η D₀ D_trap Δg T_end T_bar sgn : ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1) (hη : 0 < η) (hΔf : 0 < Δf) (hΔg : 0 ≤ Δg)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (hD₀ : 2 * η < D₀)
    (hD_trap : 0 < D_trap) (hD₀_trap : D_trap < D₀) (hη_trap : 4 * η ≤ D_trap)
    (hΔg_df : 40 * Δg ≤ Δf ^ 2) (hΔg_trap : 4 * Δg ≤ D_trap * Δf ^ 2) (hT_bar : T_bar ≤ T_end)
    (h_drift : 2 * η + 2 * T_end * Δg + T_end * (2 * η ^ 2 * M ^ 2 / D_trap ^ 2) < D₀ - D_trap)
    {u₀ : PosVec m} (hinit : InitGood hf η D₀ u₀) {u u' : ℝ → PosVec m} (hu0 : u 0 = u₀)
    (hu_cont : ContinuousOn u (Icc 0 T_bar))
    (hu_deriv : ∀ τ ∈ Ioc 0 T_bar, HasDerivWithinAt u (u' τ) (Icc 0 T_bar) τ)
    (hgood : WeakGoodOn hf hη hD₀ hinit D_trap u T_bar)
    (hpert : ∀ τ ∈ Icc 0 T_bar, ∀ j : Fin m,
      |u' τ j + gradient (fun u_ ↦ loss σ η fStar (aStar σ 0 fStar (u τ)) u_) (u τ) j| ≤ Δg)
    {i : Fin (n + 1)} (hi0 : 0 < i.1) (hin : i.1 < n) (k_back k_close k_far : Fin m)
    (hk_pair : (sgn = 1 ∧ k_close = flankKL hη hD₀ hinit hi0 hin ∧
        k_far = flankKR hη hD₀ hinit hi0 hin) ∨
      (sgn = -1 ∧ k_close = flankKR hη hD₀ hinit hi0 hin ∧
        k_far = flankKL hη hD₀ hinit hi0 hin))
    (hy0_back : sgn * (u₀ (sortedPosPerm u₀ k_back) - targetBreakpoints hf i) ≤
      sgn * (u₀ (sortedPosPerm u₀ k_close) - targetBreakpoints hf i) - D₀)
    (hy0_close : sgn * (u₀ (sortedPosPerm u₀ k_close) - targetBreakpoints hf i) < η / 2)
    (hy0_diff : D₀ ≤ sgn * ((u₀ (sortedPosPerm u₀ k_far) - targetBreakpoints hf i) +
      (u₀ (sortedPosPerm u₀ k_close) - targetBreakpoints hf i)))
    (hbar_far : ∀ w, BarrierWeak hη hD₀ hinit D_trap w →
      D_trap / 2 ≤ sgn * (w (sortedPosPerm u₀ k_far) - targetBreakpoints hf i))
    (hgrad_ctrl : ∀ {w}, w ∈ validPosSet η → (∀ r, 2 ≤ pieceNeuronCount hf w r) →
      D_trap ≤ neuronGap η w → StrictMono (fun k ↦ w (sortedPosPerm u₀ k)) →
      BarrierWeak hη hD₀ hinit D_trap w →
      let p := sortedPosPerm u₀; let v := targetBreakpoints hf i
      let g := fun k ↦ gradient (fun u_ ↦ loss σ η fStar (aStar σ 0 fStar w) u_) w (p k)
      (sgn * (w (p k_close) - v) ≤ -η / 2 → sgn * g k_close ≤ 0) ∧
      (sgn * (w (p k_close) - v) ≤ η →
        -(2 * η ^ 2 * M ^ 2 / D_trap ^ 2) ≤ sgn * g k_back ∧ sgn * g k_back ≤ 0) ∧
      (-η ≤ sgn * (w (p k_close) - v) →
        0 ≤ sgn * g k_far ∧ sgn * g k_far ≤ 2 * η ^ 2 * M ^ 2 / D_trap ^ 2) ∧
      (sgn * (w (p k_close) - v) = -η → sgn * g k_close ≤ -(2 / 9 : ℝ) * Δf ^ 2) ∧
      (sgn * (w (p k_close) - v) = η → (2 / 9 : ℝ) * Δf ^ 2 ≤ sgn * g k_close)) :
    let p := sortedPosPerm u₀; let v := targetBreakpoints hf i
    (∀ τ ∈ Icc 0 T_bar, D_trap < sgn * (u τ (p k_close) - u τ (p k_back)) ∧
      D_trap < sgn * (u τ (p k_far) - u τ (p k_close)) ∧
      sgn * (u τ (p k_back) - v) < -D_trap / 2 ∧ D_trap / 2 < sgn * (u τ (p k_far) - v)) ∧
    (5 / Δf ^ 2 < T_bar → |u T_bar (p k_close) - v| < η) := by
  by_cases hT0 : 0 ≤ T_bar
  · let p := sortedPosPerm u₀; let v := targetBreakpoints hf i
    let β := 2 * η ^ 2 * M ^ 2 / D_trap ^ 2; have hβ : 0 ≤ β := by positivity
    let yb : ℝ → ℝ := fun τ ↦ sgn * (u τ (p k_back) - v)
    let yc : ℝ → ℝ := fun τ ↦ sgn * (u τ (p k_close) - v)
    let yf : ℝ → ℝ := fun τ ↦ sgn * (u τ (p k_far) - v)
    let y' : Fin m → ℝ → ℝ := fun k τ ↦ sgn * u' τ (p k)
    have hyd_sub k {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T_bar) {t} (ht : t ∈ Ioc a b) :
        HasDerivWithinAt (fun τ ↦ sgn * (u τ (p k) - v)) (y' k t) (Icc a b) t :=
      ((((hasDerivWithinAt_coord (hu_deriv t ⟨ha.trans_lt ht.1, ht.2.trans hb⟩) (p k)).sub
        (hasDerivWithinAt_const t _ v)).const_mul sgn).congr_deriv
        (by dsimp only [y']; ring)).mono (Icc_subset_Icc ha hb)
    have hy_cont k : ContinuousOn (fun τ ↦ sgn * (u τ (p k) - v)) (Icc 0 T_bar) :=
      continuousOn_const.mul ((continuousOn_coord hu_cont (p k)).sub continuousOn_const)
    have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hyc_lt_of s (hs : s ∈ Icc 0 T_bar) (h : ∀ r ∈ Ioo 0 s, yc r < -η / 2) : yc s < η / 2 :=
      (eq_or_lt_of_le hs.1).elim (fun e ↦ by subst e; dsimp only [yc]; rw [hu0]; exact hy0_close)
        fun hp ↦ by
          have : (𝓝[Ioo 0 s] s).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT hp]; infer_instance
          linarith [le_of_tendsto (((hy_cont k_close) s hs).mono_left (nhdsWithin_mono s
            (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hs.2))))
            (mem_of_superset self_mem_nhdsWithin fun r hr ↦ (h r hr).le)]
    have hyb0_lt : yb 0 < η / 2 - D₀ := by dsimp [yb]; rw [hu0]; linarith [hy0_back, hy0_close]
    have hphase1 τ₁ (hτ₁ : τ₁ ∈ Icc 0 T_bar) (hsub : ∀ s ∈ Ioo 0 τ₁, yc s < -η / 2) :
        ∀ τ ∈ Icc 0 τ₁, D_trap < yc τ - yb τ ∧ D_trap < yf τ - yc τ ∧
          yb τ < -D_trap / 2 ∧ D_trap / 2 < yf τ ∧ D₀ ≤ yf τ + yc τ ∧
          yb τ ≤ yb 0 + τ * (β + Δg) := by
      have hdiff τ (hτ : τ ∈ Icc 0 τ₁) : D₀ ≤ yf τ + yc τ := by
        have hy0_sgn : -sgn * ((u₀ (p (flankKR hη hD₀ hinit hi0 hin)) - v) -
            (v - u₀ (p (flankKL hη hD₀ hinit hi0 hin)))) ≤ -D₀ := by
          rcases hk_pair with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> linarith [hy0_diff]
        have hL_p1 (τ : ℝ) (hτ : τ ∈ Ioo 0 τ₁) :
            u τ (p (flankKL hη hD₀ hinit hi0 hin)) ≤ v - η / 2 := by
          rcases hk_pair with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · dsimp only [yc] at hsub; linarith [hsub τ hτ]
          · linarith [hbar_far (u τ) (hgood τ ⟨hτ.1.le, hτ.2.le.trans hτ₁.2⟩).2.2.2.2, hη_trap]
        have hR_p1 (τ : ℝ) (hτ : τ ∈ Ioo 0 τ₁) :
            v + η / 2 ≤ u τ (p (flankKR hη hD₀ hinit hi0 hin)) := by
          rcases hk_pair with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · linarith [hbar_far (u τ) (hgood τ ⟨hτ.1.le, hτ.2.le.trans hτ₁.2⟩).2.2.2.2, hη_trap]
          · dsimp only [yc] at hsub; linarith [hsub τ hτ]
        have h1 := phase1_signed_diff_ge hσ
          (hsgn.elim (fun h ↦ Or.inr (by linarith)) (fun h ↦ Or.inl (by linarith)))
          hη hΔf hf hD₀ hD_trap hD₀_trap hΔg_trap hinit hu0 hu_cont
          (fun τ hτ ↦ hu_deriv τ ⟨hτ.1, hτ.2.le⟩) hgood hpert hi0 hin hτ₁ hy0_sgn
          hL_p1 hR_p1 τ hτ
        rcases hk_pair with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> dsimp only [yf, yc] <;> linarith
      have hyb_ub t (ht : t ∈ Ioo 0 τ₁) : y' k_back t ≤ β + Δg ∧ -Δg ≤ y' k_close t := by
        have htm : t ∈ Icc 0 T_bar := ⟨ht.1.le, ht.2.le.trans hτ₁.2⟩
        obtain ⟨hv, hg, hc', hm, hb⟩ := hgood t htm; have hgc := hgrad_ctrl hv hc' hg hm hb
        have h1 := hgc.1 (by dsimp only [yc] at hsub; linarith [hsub t ht])
        have h2 := hgc.2.1 (by dsimp only [yc] at hsub; linarith [hsub t ht])
        have hpb := abs_le.mp (hpert t htm (p k_back))
        have hpc := abs_le.mp (hpert t htm (p k_close)); dsimp only [β] at h2
        rcases hsgn with rfl | rfl <;> dsimp only [y'] <;> constructor <;> linarith
      intro τ hτ
      have hb_ub := sub_le_mul_of_hasDerivWithinAt_le
        ((hy_cont k_back).mono (Icc_subset_Icc_right hτ₁.2))
        (fun t ht ↦ hyd_sub k_back le_rfl hτ₁.2 ⟨ht.1, ht.2.le⟩)
        (fun t ht ↦ (hyb_ub t ht).1) le_rfl hτ.1 hτ.2
      have hcb := mul_le_sub_of_le_hasDerivWithinAt (C := -(β + 2 * Δg))
        (((hy_cont k_close).sub (hy_cont k_back)).mono (Icc_subset_Icc_right hτ₁.2))
        (fun t ht ↦ (hyd_sub k_close le_rfl hτ₁.2 ⟨ht.1, ht.2.le⟩).sub
          (hyd_sub k_back le_rfl hτ₁.2 ⟨ht.1, ht.2.le⟩))
        (fun t ht ↦ by linarith [(hyb_ub t ht).1, (hyb_ub t ht).2]) le_rfl hτ.1 hτ.2
      simp only [Pi.sub_apply] at hcb; rw [hu0] at hb_ub hcb
      have hyc_lt :=
        hyc_lt_of τ ⟨hτ.1, hτ.2.trans hτ₁.2⟩ fun s hs ↦ hsub s ⟨hs.1, hs.2.trans_le hτ.2⟩
      have hle_end : τ ≤ T_end := hτ.2.trans (hτ₁.2.trans hT_bar)
      have hmul1 : τ * (β + Δg) ≤ T_end * (β + Δg) :=
        mul_le_mul_of_nonneg_right hle_end (by positivity)
      have hmul2 : τ * (β + 2 * Δg) ≤ T_end * (β + 2 * Δg) :=
        mul_le_mul_of_nonneg_right hle_end (by positivity)
      have hm_nn : 0 ≤ T_end * Δg := mul_nonneg (hτ.1.trans hle_end) hΔg
      have hm_b : 0 ≤ T_end * β := mul_nonneg (hτ.1.trans hle_end) hβ
      have hd_τ := hdiff τ hτ
      dsimp only [yb, yc, yf, β] at hb_ub hcb hyc_lt hyb0_lt hm_b hd_τ hmul1 hmul2 ⊢
      rw [hu0] at hyb0_lt ⊢
      exact ⟨by linarith, by linarith, by linarith, by linarith, hd_τ, by linarith⟩
    let S : Set ℝ := {τ ∈ Icc 0 T_bar | -η / 2 ≤ yc τ}
    by_cases hS : S.Nonempty
    · let τ_i := sInf S
      have hτ_i : τ_i ∈ S := ((hy_cont k_close).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_Ici).csInf_mem hS ⟨0, fun _ hs ↦ hs.1.1⟩
      have hbefore s (hs : s ∈ Ioo 0 τ_i) : yc s < -η / 2 := not_le.mp fun hge ↦
        (not_le_of_gt hs.2)
          (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1.le, hs.2.le.trans hτ_i.1.2⟩, hge⟩)
      have hτi_lt := hyc_lt_of τ_i hτ_i.1 hbefore; have hp1 := hphase1 τ_i hτ_i.1 hbefore
      have hsub : Icc τ_i T_bar ⊆ Icc 0 T_bar := Icc_subset_Icc_left hτ_i.1.1
      have hcd t (ht : t ∈ Ioc τ_i T_bar) := hyd_sub k_close hτ_i.1.1 le_rfl ht
      have hyc_stay τ (hτ : τ ∈ Icc τ_i T_bar) : -η < yc τ ∧ yc τ < η := by
        have hlow := lt_of_left_hit_hasDerivWithinAt_neg (y := fun t ↦ -yc t) (B := η)
          ((hy_cont k_close).mono hsub).neg (by linarith [hτ_i.2]) fun t ht hyt _ ↦ by
          have htm := hsub ⟨ht.1.le, ht.2⟩; obtain ⟨hv, hg, hc', hm, hb⟩ := hgood t htm
          have hg4 := (hgrad_ctrl hv hc' hg hm hb).2.2.2.1 (by dsimp only [yc] at hyt; linarith)
          have hpc := abs_le.mp (hpert t htm (p k_close))
          refine ⟨-y' k_close t, (hcd t ht).neg, ?_⟩
          rcases hsgn with rfl | rfl <;> dsimp only [y'] <;> linarith [sq_pos_of_pos hΔf]
        have hupp := lt_of_left_hit_hasDerivWithinAt_neg (y := yc) (B := η)
          ((hy_cont k_close).mono hsub) (by linarith) fun t ht hyt _ ↦ by
          have htm := hsub ⟨ht.1.le, ht.2⟩; obtain ⟨hv, hg, hc', hm, hb⟩ := hgood t htm
          have hg5 := (hgrad_ctrl hv hc' hg hm hb).2.2.2.2 (by dsimp only [yc] at hyt; exact hyt)
          have hpc := abs_le.mp (hpert t htm (p k_close)); refine ⟨y' k_close t, hcd t ht, ?_⟩
          rcases hsgn with rfl | rfl <;> dsimp only [y'] <;> linarith [sq_pos_of_pos hΔf]
        exact ⟨by linarith [hlow τ hτ], hupp τ hτ⟩
      have hτi_all := hp1 τ_i ⟨hτ_i.1.1, le_rfl⟩
      refine ⟨fun τ hτ ↦ ?_, fun _ ↦ by
        rw [show |u T_bar (p k_close) - v| = |yc T_bar| by
          dsimp only [yc]; rw [abs_mul, hsgn_abs, one_mul]]
        exact abs_lt.mpr (hyc_stay T_bar ⟨hτ_i.1.2, le_rfl⟩)⟩
      rcases le_total τ τ_i with h1 | h2
      · have hτ1 := hp1 τ ⟨hτ.1, h1⟩; dsimp [yc, yb, yf] at hτ1 ⊢
        exact ⟨by linarith, by linarith, hτ1.2.2.1, hτ1.2.2.2.1⟩
      · have hbd2 t (ht : t ∈ Ioo τ_i T_bar) :
            y' k_back t ≤ β + Δg ∧ -(β + Δg) ≤ y' k_far t := by
          have htm := hsub ⟨ht.1.le, ht.2.le⟩; obtain ⟨hv, hg, hc', hm, hb⟩ := hgood t htm
          have hgc := hgrad_ctrl hv hc' hg hm hb; have hwin := hyc_stay t ⟨ht.1.le, ht.2.le⟩
          have h2a := hgc.2.1 hwin.2.le; have h2b := hgc.2.2.1 hwin.1.le
          have hpb := abs_le.mp (hpert t htm (p k_back))
          have hpf := abs_le.mp (hpert t htm (p k_far)); dsimp only [β] at h2a h2b
          rcases hsgn with rfl | rfl <;> dsimp only [y'] <;> constructor <;> linarith
        have hb_ub := sub_le_mul_of_hasDerivWithinAt_le ((hy_cont k_back).mono hsub)
          (fun t ht ↦ hyd_sub k_back hτ_i.1.1 le_rfl ⟨ht.1, ht.2.le⟩)
          (fun t ht ↦ (hbd2 t ht).1) le_rfl h2 hτ.2
        have hf_lb := mul_le_sub_of_le_hasDerivWithinAt (C := -(β + Δg))
          ((hy_cont k_far).mono hsub) (fun t ht ↦ hyd_sub k_far hτ_i.1.1 le_rfl ⟨ht.1, ht.2.le⟩)
          (fun t ht ↦ (hbd2 t ht).2) le_rfl h2 hτ.2
        have hwin := hyc_stay τ ⟨h2, hτ.2⟩; have hβΔ : 0 ≤ β + Δg := add_nonneg hβ hΔg
        have hmul_tot : τ_i * (β + Δg) + (τ - τ_i) * (β + Δg) ≤ T_end * (β + Δg) := by
          rw [← add_mul, add_sub_cancel]; exact mul_le_mul_of_nonneg_right (hτ.2.trans hT_bar) hβΔ
        have hmul2 : (τ - τ_i) * (β + Δg) ≤ T_end * (β + Δg) :=
          mul_le_mul_of_nonneg_right (by linarith [hτ_i.1.1, hτ.2.trans hT_bar]) hβΔ
        have hm_nn : 0 ≤ T_end * Δg := mul_nonneg (hτ.1.trans (hτ.2.trans hT_bar)) hΔg
        dsimp only [yb, yc, yf, β] at hb_ub hf_lb hwin hτi_all hτi_lt hyb0_lt hmul_tot hmul2 ⊢
        exact ⟨by linarith [hτi_all.2.2.2.2.2], by linarith [hτi_all.2.2.2.2.1],
          by linarith [hτi_all.2.2.2.2.2], by linarith [hτi_all.2.2.2.2.1]⟩
    · have hnone τ (hτ : τ ∈ Ioo 0 T_bar) : yc τ < -η / 2 := not_le.mp fun hge ↦
        hS ⟨τ, ⟨hτ.1.le, hτ.2.le⟩, hge⟩
      have hp1 := hphase1 T_bar ⟨hT0, le_rfl⟩ hnone
      refine ⟨fun τ hτ ↦ ?_,
        fun h5 ↦ False.elim (phase1_not_stay_to_end hσ hη hΔf hΔg_df hf hD₀ hinit hu_cont
          (fun τ hτ ↦ hu_deriv τ ⟨hτ.1, hτ.2.le⟩) hgood hpert h5 hi0 hin ?_ ?_)⟩
      · have hτ1 := hp1 τ hτ; dsimp [yc, yb, yf] at hτ1 ⊢
        exact ⟨by linarith, by linarith, hτ1.2.2.1, hτ1.2.2.2.1⟩
      · intro τ hτ; have hf_τ := (hp1 τ ⟨hτ.1.le, hτ.2.le⟩).2.2.2.1
        rcases hk_pair with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · have h1 := hnone τ hτ; dsimp only [yc, v] at h1; linarith
        · dsimp only [yf, v] at hf_τ; linarith [hη_trap]
      · intro τ hτ; have hf_τ := (hp1 τ ⟨hτ.1.le, hτ.2.le⟩).2.2.2.1
        rcases hk_pair with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · dsimp only [yf, v] at hf_τ; linarith [hη_trap]
        · have h1 := hnone τ hτ; dsimp only [yc, v] at h1; linarith
  · exact ⟨fun _ hτ ↦ absurd (hτ.1.trans hτ.2) hT0, fun h5 ↦ absurd h5 (not_lt.mpr
      ((not_le.mp hT0).le.trans (div_pos (by norm_num : (0 : ℝ) < 5) (sq_pos_of_pos hΔf)).le))⟩

theorem block_leftCloser_control {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η D₀ D_trap Δg T_end T_bar : ℝ}
    (hη : 0 < η) (hΔf : 0 < Δf) (hΔg : 0 ≤ Δg)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (hD₀ : 2 * η < D₀) (hD_trap : 0 < D_trap)
    (hD₀_trap : D_trap < D₀) (hη_trap : 4 * η ≤ D_trap) (hΔg_df : 40 * Δg ≤ Δf ^ 2)
    (hΔg_trap : 4 * Δg ≤ D_trap * Δf ^ 2) (hT_bar : T_bar ≤ T_end)
    (h_drift : 2 * η + 2 * T_end * Δg + T_end * (2 * η ^ 2 * M ^ 2 / D_trap ^ 2) < D₀ - D_trap)
    {u₀ : PosVec m} (hinit : InitGood hf η D₀ u₀) {u u' : ℝ → PosVec m} (hu0 : u 0 = u₀)
    (hu_cont : ContinuousOn u (Icc 0 T_bar))
    (hu_deriv : ∀ τ ∈ Ioc 0 T_bar, HasDerivWithinAt u (u' τ) (Icc 0 T_bar) τ)
    (hgood : WeakGoodOn hf hη hD₀ hinit D_trap u T_bar)
    (hpert : ∀ τ ∈ Icc 0 T_bar, ∀ j : Fin m,
      |u' τ j + gradient (fun u_ ↦ loss σ η fStar (aStar σ 0 fStar (u τ)) u_) (u τ) j| ≤ Δg)
    {i : Fin (n + 1)} (hi0 : 0 < i.1) (hin : i.1 < n)
    (hL : isLeftCloser hη hD₀ hinit hi0 hin) :
    let p := sortedPosPerm u₀; let v := targetBreakpoints hf i
    let kLL := flankKLL hη hD₀ hinit hi0 hin; let kL := flankKL hη hD₀ hinit hi0 hin
    let kR := flankKR hη hD₀ hinit hi0 hin
    (∀ τ ∈ Icc 0 T_bar, D_trap < u τ (p kL) - u τ (p kLL) ∧
      D_trap < u τ (p kR) - u τ (p kL) ∧
      u τ (p kLL) < v - D_trap / 2 ∧ v + D_trap / 2 < u τ (p kR)) ∧
    (5 / Δf ^ 2 < T_bar → |u T_bar (p kL) - v| < η) := by
  have hc := flankK_chain_lt hη hD₀ hinit hi0 hin
  have hgap_LL := gap_ge_of_neuronGap hinit.2.2.1 ((sortedPosPerm u₀).injective.ne hc.1.ne)
  rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (strictMono_sorted_apply
    (validPosSet_subset_zero hη.le (init_validPosSet hD₀ hinit)) hc.1))] at hgap_LL
  obtain ⟨hL_lt, _⟩ := init_flank_bounds hη hD₀ hinit hi0 hin
  have hdich := (init_closer_dichotomy hη hD₀ hinit hi0 hin).resolve_right fun h ↦ h.1 hL
  have hres := scalar_closer_block_control hσ (Or.inl rfl) hη hΔf hΔg hf hD₀ hD_trap hD₀_trap
    hη_trap hΔg_df hΔg_trap hT_bar h_drift hinit hu0 hu_cont hu_deriv hgood hpert hi0 hin
    (flankKLL hη hD₀ hinit hi0 hin) (flankKL hη hD₀ hinit hi0 hin) (flankKR hη hD₀ hinit hi0 hin)
    (Or.inl ⟨rfl, rfl, rfl⟩) (by linarith) (by linarith) (by linarith [hdich.2])
    (fun w hb ↦ by linarith [((hb i hi0 hin).1 hL).2]) (fun {w} hwv hwc hwg hwm hwb ↦ by
      have gl := (grad_closer_bounds_both hσ hη hΔf hf hD₀ hη_trap hinit hwv hwc hwg hwm hwb
        hi0 hin).1 hL; dsimp only at gl ⊢
      exact ⟨fun h ↦ by linarith [gl.2.2.2.1 (by linarith)],
        fun h ↦ ⟨by linarith [gl.2.2.1.2 (by linarith)], by linarith [gl.2.2.1.1]⟩,
        fun h ↦ ⟨by linarith [gl.2.1.1], by linarith [gl.2.1.2 (by linarith)]⟩,
        fun h ↦ by linarith [gl.2.2.2.2.1 (by linarith)],
        fun h ↦ by linarith [gl.2.2.2.2.2 (by linarith)]⟩)
  exact ⟨fun τ hτ ↦ by obtain ⟨h1, h2, h3, h4⟩ := hres.1 τ hτ
                       exact ⟨by linarith, by linarith, by linarith, by linarith⟩, hres.2⟩

theorem block_rightCloser_control {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η D₀ D_trap Δg T_end T_bar : ℝ}
    (hη : 0 < η) (hΔf : 0 < Δf) (hΔg : 0 ≤ Δg)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (hD₀ : 2 * η < D₀) (hD_trap : 0 < D_trap)
    (hD₀_trap : D_trap < D₀) (hη_trap : 4 * η ≤ D_trap) (hΔg_df : 40 * Δg ≤ Δf ^ 2)
    (hΔg_trap : 4 * Δg ≤ D_trap * Δf ^ 2) (hT_bar : T_bar ≤ T_end)
    (h_drift : 2 * η + 2 * T_end * Δg + T_end * (2 * η ^ 2 * M ^ 2 / D_trap ^ 2) < D₀ - D_trap)
    {u₀ : PosVec m} (hinit : InitGood hf η D₀ u₀) {u u' : ℝ → PosVec m} (hu0 : u 0 = u₀)
    (hu_cont : ContinuousOn u (Icc 0 T_bar))
    (hu_deriv : ∀ τ ∈ Ioc 0 T_bar, HasDerivWithinAt u (u' τ) (Icc 0 T_bar) τ)
    (hgood : WeakGoodOn hf hη hD₀ hinit D_trap u T_bar)
    (hpert : ∀ τ ∈ Icc 0 T_bar, ∀ j : Fin m,
      |u' τ j + gradient (fun u_ ↦ loss σ η fStar (aStar σ 0 fStar (u τ)) u_) (u τ) j| ≤ Δg)
    {i : Fin (n + 1)} (hi0 : 0 < i.1) (hin : i.1 < n)
    (hR : ¬ isLeftCloser hη hD₀ hinit hi0 hin) :
    let p := sortedPosPerm u₀; let v := targetBreakpoints hf i
    let kL := flankKL hη hD₀ hinit hi0 hin; let kR := flankKR hη hD₀ hinit hi0 hin
    let kRR := flankKRR hη hD₀ hinit hi0 hin
    (∀ τ ∈ Icc 0 T_bar, D_trap < u τ (p kR) - u τ (p kL) ∧
      D_trap < u τ (p kRR) - u τ (p kR) ∧
      u τ (p kL) < v - D_trap / 2 ∧ v + D_trap / 2 < u τ (p kRR)) ∧
    (5 / Δf ^ 2 < T_bar → |u T_bar (p kR) - v| < η) := by
  have hc := flankK_chain_lt hη hD₀ hinit hi0 hin
  have hgap_RR := gap_ge_of_neuronGap hinit.2.2.1 ((sortedPosPerm u₀).injective.ne hc.2.2.ne')
  rw [abs_of_pos (sub_pos.mpr (strictMono_sorted_apply
    (validPosSet_subset_zero hη.le (init_validPosSet hD₀ hinit)) hc.2.2))] at hgap_RR
  obtain ⟨_, hR_ge⟩ := init_flank_bounds hη hD₀ hinit hi0 hin
  have hdich := (init_closer_dichotomy hη hD₀ hinit hi0 hin).resolve_left fun h ↦ hR h.1
  have hres := scalar_closer_block_control hσ (Or.inr rfl) hη hΔf hΔg hf hD₀ hD_trap hD₀_trap
    hη_trap hΔg_df hΔg_trap hT_bar h_drift hinit hu0 hu_cont hu_deriv hgood hpert hi0 hin
    (flankKRR hη hD₀ hinit hi0 hin) (flankKR hη hD₀ hinit hi0 hin) (flankKL hη hD₀ hinit hi0 hin)
    (Or.inr ⟨rfl, rfl, rfl⟩) (by linarith) (by linarith) (by linarith [hdich.2])
    (fun w hb ↦ by linarith [((hb i hi0 hin).2 hR).1]) (fun {w} hwv hwc hwg hwm hwb ↦ by
      have gr := (grad_closer_bounds_both hσ hη hΔf hf hD₀ hη_trap hinit hwv hwc hwg hwm hwb
        hi0 hin).2 hR; dsimp only at gr ⊢
      exact ⟨fun h ↦ by linarith [gr.2.2.2.1 (by linarith)],
        fun h ↦ ⟨by linarith [gr.2.2.1.2 (by linarith)], by linarith [gr.2.2.1.1]⟩,
        fun h ↦ ⟨by linarith [gr.2.1.1], by linarith [gr.2.1.2 (by linarith)]⟩,
        fun h ↦ by linarith [gr.2.2.2.2.1 (by linarith)],
        fun h ↦ by linarith [gr.2.2.2.2.2 (by linarith)]⟩)
  exact ⟨fun τ hτ ↦ by obtain ⟨h1, h2, h3, h4⟩ := hres.1 τ hτ
                       exact ⟨by linarith, by linarith, by linarith, by linarith⟩, hres.2⟩

end Papers.arxiv_2304_09576
