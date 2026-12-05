module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Ciaci, "On the transfinite
   symmetric strong diameter two property", arXiv:2302.14414, https://arxiv.org/abs/2302.14414v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_14414.Defs
public import PaperLib.Analysis.NormedSpace.BourgainSlice

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Data.List.TFAE

/-!
# Equivalent Characterizations of $\mathrm{SSD2P}$

This module formalizes Fact 2.6 (`\label{fact: equivalent characterization SSD2P}`,
Haller–Langemets–Lima–Nadel 2019, Theorem 2.1) from Section 2.2 of Stefano Ciaci,
*On the transfinite symmetric strong diameter two property* (`arXiv:2302.14414`), together with
shared weak-neighborhood basis helpers:

- `Papers.arxiv_2302_14414.weakSpace_zero_nhds_basis`: weak-neighborhood zero-basis helper.
- `hasSSD2P_tfae`: the classical equivalence between $\mathrm{SSD2P}$, the relatively
  weakly open sets characterization, and the weak net characterization.

## Source correspondence

- `main.tex`, `\label{fact: equivalent characterization SSD2P}`
  (lines 246–257).

## Formalization notes

None.
-/

public section

open Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2302_14414

universe u

/-! ### Shared weak-neighborhood basis helpers -/

section WeakHelpers

/-- Directed index type consisting of a weakly open neighborhood `U` of `0` together with a
natural-number precision level `n`. -/
private structure WeakNbhdIdx (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  U : Set (WeakSpace ℝ X)
  n : ℕ
  isOpen : IsOpen U
  zero_mem : (0 : WeakSpace ℝ X) ∈ U

/-- Every weakly open neighborhood `V` of `0` in `WeakSpace ℝ X` contains the preimage of a
finite intersection of sublevel sets `|g j w| < δ` for unit-norm functionals `g j`. -/
theorem weakSpace_zero_nhds_basis {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {V : Set (WeakSpace ℝ X)} (hV : IsOpen V) (h0 : (0 : WeakSpace ℝ X) ∈ V) :
    ∃ (m : ℕ) (g : Fin m → StrongDual ℝ X) (δ : ℝ),
      (∀ j, ‖g j‖ = 1) ∧ 0 < δ ∧
      ∀ w : X, (∀ j, |g j w| < δ) → toWeakSpace ℝ X w ∈ V := by
  classical
  obtain ⟨W_pi, hW_open, rfl⟩ :=
    (WeakBilin.isEmbedding (B := (topDualPairing ℝ X).flip) fun _ _ h ↦ by
      by_contra hne
      obtain ⟨f, hf⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) hne
      exact hf congr($h f)).isInducing.isOpen_iff.mp hV
  have h0' : (0 : StrongDual ℝ X → ℝ) ∈ W_pi := by
    have heq : (fun y : StrongDual ℝ X ↦ ((topDualPairing ℝ X).flip (0 : WeakSpace ℝ X)) y) = 0 :=
      funext fun f ↦ map_zero f
    rw [← heq]; exact h0
  obtain ⟨F, U, hU, hsub⟩ := isOpen_pi_iff.mp hW_open 0 h0'
  let Fnz : Finset (StrongDual ℝ X) := F.filter (fun f ↦ f ≠ 0)
  let m : ℕ := Fnz.card
  let e : Fin m ≃ Fnz := (Finset.equivFin Fnz).symm
  let g : Fin m → StrongDual ℝ X := fun j ↦ ‖(e j).1‖⁻¹ • (e j).1
  have hg_norm : ∀ j, ‖g j‖ = 1 := fun j ↦ by
    have hne : (e j).1 ≠ 0 := (Finset.mem_filter.mp (e j).2).2
    dsimp [g]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  have hδ_ex : ∀ f ∈ F, ∃ δf : ℝ, 0 < δf ∧ ∀ t : ℝ, |t| < δf → t ∈ U f := fun f hf ↦ by
    obtain ⟨δf, hδf, hball⟩ := Metric.isOpen_iff.mp (hU f hf).1 0 (hU f hf).2
    exact ⟨δf, hδf, fun t ht ↦ hball (by simpa [Real.dist_eq] using ht)⟩
  choose δf hδf_pos hδf_mem using fun f : F ↦ hδ_ex f.1 f.2
  by_cases hF : F.Nonempty
  · have hF_fin : (Finset.univ : Finset F).Nonempty :=
      ⟨⟨hF.choose, hF.choose_spec⟩, Finset.mem_univ _⟩
    let δ0 : ℝ := Finset.univ.inf' hF_fin fun f : F ↦ δf f / (‖f.1‖ + 1)
    have hδ0_pos : 0 < δ0 := (Finset.lt_inf'_iff hF_fin).mpr fun f _ ↦
      div_pos (hδf_pos f) (by linarith [norm_nonneg f.1])
    let δ : ℝ := min 1 δ0
    refine ⟨m, g, δ, hg_norm, lt_min zero_lt_one hδ0_pos, fun w hw ↦ hsub fun f hf ↦ ?_⟩
    by_cases hf0 : f = 0
    · subst hf0; simpa using (hU 0 hf).2
    · have hmem_nz : f ∈ Fnz := Finset.mem_filter.mpr ⟨hf, hf0⟩
      let j : Fin m := e.symm ⟨f, hmem_nz⟩
      have hej : (e j).1 = f := congrArg Subtype.val (e.apply_symm_apply ⟨f, hmem_nz⟩)
      have hgw : g j w = ‖f‖⁻¹ * f w := by
        dsimp [g]; rw [hej]; rfl
      have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
      have hw_lt : |f w| < δf ⟨f, hf⟩ := by
        have hj := hw j
        rw [hgw, abs_mul, abs_of_pos (inv_pos.mpr hf_pos), inv_mul_lt_iff₀ hf_pos] at hj
        have hδ_le_f : δ ≤ δf ⟨f, hf⟩ / (‖f‖ + 1) :=
          (min_le_right 1 δ0).trans (Finset.inf'_le _ (Finset.mem_univ (⟨f, hf⟩ : F)))
        have hmul_le : ‖f‖ * δ ≤ ‖f‖ * (δf ⟨f, hf⟩ / (‖f‖ + 1)) :=
          mul_le_mul_of_nonneg_left hδ_le_f hf_pos.le
        have hfrac_lt : ‖f‖ * (δf ⟨f, hf⟩ / (‖f‖ + 1)) < δf ⟨f, hf⟩ := by
          rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
          nlinarith [hδf_pos ⟨f, hf⟩]
        linarith
      exact hδf_mem ⟨f, hf⟩ (f w) hw_lt
  · rw [Finset.not_nonempty_iff_eq_empty] at hF
    refine ⟨m, g, 1, hg_norm, zero_lt_one, fun w _ ↦ hsub fun f hf ↦ ?_⟩
    rw [hF] at hf; exact absurd hf (Finset.notMem_empty f)

/-- Every unit-norm continuous linear functional `f` attains values strictly above any `r < 1`
on the unit sphere `Metric.sphere (0 : X) 1`. -/
private theorem exists_sphere_eval_ge_of_unit {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : StrongDual ℝ X} (hf : ‖f‖ = 1) {r : ℝ} (hr : r < 1) :
    ∃ x ∈ Metric.sphere (0 : X) 1, r < f x := by
  let r' : ℝ := max r 0
  obtain ⟨w, hw⟩ :=
    f.exists_mul_lt_of_lt_opNorm (le_max_right r 0) (by rw [hf]; exact max_lt hr zero_lt_one)
  have hw_pos : 0 < ‖w‖ := by
    by_contra hle
    have hw0 : ‖w‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg w)
    rw [hw0, norm_eq_zero.mp hw0, map_zero, norm_zero, mul_zero] at hw
    exact lt_irrefl 0 hw
  let sgn : ℝ := if 0 ≤ f w then 1 else -1
  have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  refine ⟨(sgn * ‖w‖⁻¹) • w, ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_mul, Real.norm_eq_abs, hsgn_abs, one_mul,
      Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  · have hmul : sgn * f w = |f w| := by
      dsimp [sgn]; split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · rw [neg_one_mul, abs_of_neg (not_le.mp h0)]
    have hfx : f ((sgn * ‖w‖⁻¹) • w) = |f w| * ‖w‖⁻¹ := by
      rw [map_smul, smul_eq_mul, mul_comm sgn ‖w‖⁻¹, mul_assoc, hmul, mul_comm]
    have hlt : r' < |f w| * ‖w‖⁻¹ := by
      rw [← Real.norm_eq_abs]; exact (lt_mul_inv_iff₀ hw_pos).mpr hw
    exact (le_max_left r 0).trans_lt (hfx ▸ hlt)

end WeakHelpers

/-! ### Fact 2.6 -/

section FactEquivalentSSD2P

/-- Equivalence of the three characterizations of the symmetric strong diameter two property
$\mathrm{SSD2P}$ (`\label{fact: equivalent characterization SSD2P}`, Haller–Langemets–Lima–Nadel
2019, Theorem 2.1). -/
theorem hasSSD2P_tfae (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    [ HasSSD2P X,
      ∀ (n : ℕ) (U : Fin n → Set X) (ε : ℝ),
        0 < ε →
        (∀ i, (U i).Nonempty ∧ NormedSpace.IsRelWeaklyOpen X (Metric.closedBall (0 : X) 1) (U i)) →
        ∃ (x : Fin n → X) (y : X),
          (∀ i, x i ∈ U i) ∧
          y ∈ Metric.closedBall (0 : X) 1 ∧
          1 - ε ≤ ‖y‖ ∧
          (∀ i, x i + y ∈ Metric.closedBall (0 : X) 1 ∧ x i - y ∈ Metric.closedBall (0 : X) 1),
      ∀ (n : ℕ) (x : Fin n → X),
        (∀ i, x i ∈ Metric.sphere (0 : X) 1) →
        ∃ (ι : Type u) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι)
          (y : Fin n → ι → X) (z : ι → X),
          (∀ i α, y i α ∈ Metric.sphere (0 : X) 1) ∧
          (∀ α, z α ∈ Metric.sphere (0 : X) 1) ∧
          (∀ i, Filter.Tendsto (fun α ↦ ‖y i α + z α‖) Filter.atTop (𝓝 1) ∧
                Filter.Tendsto (fun α ↦ ‖y i α - z α‖) Filter.atTop (𝓝 1)) ∧
          Filter.Tendsto (fun α ↦ toWeakSpace ℝ X (z α)) Filter.atTop (𝓝 0) ∧
          (∀ i, Filter.Tendsto (fun α ↦ toWeakSpace ℝ X (y i α)) Filter.atTop
            (𝓝 (toWeakSpace ℝ X (x i))))
    ].TFAE := by
  classical
  tfae_have 1 → 2 := by
    intro h1 n U ε hε hU
    by_cases hn : n = 0
    · subst hn
      obtain ⟨_, u₀, _, hy₀_ball, hy₀_norm, _⟩ := h1 0 Fin.elim0 ε hε (fun i ↦ Fin.elim0 i)
      exact ⟨Fin.elim0, u₀, fun i ↦ Fin.elim0 i, hy₀_ball, hy₀_norm, fun i ↦ Fin.elim0 i⟩
    have : Nontrivial X := by
      obtain ⟨_, u₀, _, _, hu₀_norm, _⟩ :=
        h1 0 Fin.elim0 (1 / 2) (by norm_num) (fun i ↦ Fin.elim0 i)
      exact ⟨⟨u₀, 0, fun h0 ↦ by simp [h0] at hu₀_norm; linarith⟩⟩
    choose m hm_pos xStar r δ hxStar_norm hδ_pos hr_pos hr_sum hslice using
      fun i : Fin n ↦ NormedSpace.bourgain_slice_lt (hU i).1 (hU i).2
    let e : (Σ i : Fin n, Fin (m i)) ≃ Fin (Fintype.card (Σ i : Fin n, Fin (m i))) :=
      Fintype.equivFin _
    let N : ℕ := Fintype.card (Σ i : Fin n, Fin (m i))
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hfin_n : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
    let δ_min : ℝ := min ε (Finset.univ.inf' hfin_n δ)
    have hδ_min_pos : 0 < δ_min :=
      lt_min hε ((Finset.lt_inf'_iff hfin_n).mpr fun i _ ↦ hδ_pos i)
    obtain ⟨w, y, hw_ball, hy_ball, hy_norm, hwy_ball, hw_eval⟩ :=
      h1 N (fun k ↦ xStar (e.symm k).1 (e.symm k).2) (δ_min / 2) (half_pos hδ_min_pos)
        (fun k ↦ by rw [mem_sphere_zero_iff_norm]; exact hxStar_norm _ _)
    let x : Fin n → X := fun i ↦ ∑ j : Fin (m i), r i j • w (e ⟨i, j⟩)
    refine ⟨x, y, fun i ↦ hslice i (fun j ↦ w (e ⟨i, j⟩)) (fun j ↦ ?_), hy_ball, ?_, fun i ↦ ?_⟩
    · refine ⟨hw_ball _, ?_⟩
      have h1 : 1 - δ_min / 2 ≤ xStar i j (w (e ⟨i, j⟩)) := by
        have h := hw_eval (e ⟨i, j⟩)
        rwa [Equiv.symm_apply_apply] at h
      have hδ_le : δ_min ≤ δ i :=
        (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
      linarith
    · have hδ_le_ε : δ_min ≤ ε := min_le_left _ _
      linarith
    · refine ⟨?_, ?_⟩
      · rw [mem_closedBall_zero_iff]
        have hsum : x i + y = ∑ j : Fin (m i), r i j • (w (e ⟨i, j⟩) + y) := by
          simp only [x, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hr_sum i, one_smul]
        rw [hsum]
        calc ‖∑ j : Fin (m i), r i j • (w (e ⟨i, j⟩) + y)‖
            ≤ ∑ j : Fin (m i), ‖r i j • (w (e ⟨i, j⟩) + y)‖ := norm_sum_le _ _
          _ = ∑ j : Fin (m i), r i j * ‖w (e ⟨i, j⟩) + y‖ := Finset.sum_congr rfl fun j _ ↦ by
              rw [norm_smul, Real.norm_of_nonneg (hr_pos i j).le]
          _ ≤ ∑ j : Fin (m i), r i j * 1 := Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (by simpa using (hwy_ball (e ⟨i, j⟩)).1) (hr_pos i j).le
          _ = 1 := by simp [hr_sum i]
      · rw [mem_closedBall_zero_iff]
        have hsub : x i - y = ∑ j : Fin (m i), r i j • (w (e ⟨i, j⟩) - y) := by
          simp only [x, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hr_sum i, one_smul]
        rw [hsub]
        calc ‖∑ j : Fin (m i), r i j • (w (e ⟨i, j⟩) - y)‖
            ≤ ∑ j : Fin (m i), ‖r i j • (w (e ⟨i, j⟩) - y)‖ := norm_sum_le _ _
          _ = ∑ j : Fin (m i), r i j * ‖w (e ⟨i, j⟩) - y‖ := Finset.sum_congr rfl fun j _ ↦ by
              rw [norm_smul, Real.norm_of_nonneg (hr_pos i j).le]
          _ ≤ ∑ j : Fin (m i), r i j * 1 := Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (by simpa using (hwy_ball (e ⟨i, j⟩)).2) (hr_pos i j).le
          _ = 1 := by simp [hr_sum i]
  tfae_have 2 → 3 := by
    intro h2 n x hx
    let instPre : Preorder (WeakNbhdIdx X) :=
      { le := fun a b ↦ b.U ⊆ a.U ∧ a.n ≤ b.n
        lt := fun a b ↦ (b.U ⊆ a.U ∧ a.n ≤ b.n) ∧ ¬(a.U ⊆ b.U ∧ b.n ≤ a.n)
        le_refl := fun _ ↦ ⟨Subset.rfl, le_rfl⟩
        le_trans := fun _ _ _ h1 h2 ↦ ⟨h2.1.trans h1.1, h1.2.trans h2.2⟩
        lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl }
    let instDir : IsDirected (WeakNbhdIdx X) (· ≤ ·) :=
      { directed := fun a b ↦
          ⟨{ U := a.U ∩ b.U, n := max a.n b.n
             isOpen := a.isOpen.inter b.isOpen, zero_mem := ⟨a.zero_mem, b.zero_mem⟩ },
           ⟨inter_subset_left, le_max_left _ _⟩, ⟨inter_subset_right, le_max_right _ _⟩⟩ }
    let instNE : Nonempty (WeakNbhdIdx X) :=
      ⟨{ U := Set.univ, n := 0, isOpen := isOpen_univ, zero_mem := Set.mem_univ _ }⟩
    choose φ hφ_norm hφ_eval using fun i : Fin n ↦
      exists_dual_vector ℝ (x i) (by rw [show ‖x i‖ = 1 by simpa using hx i]; exact one_ne_zero)
    have step : ∀ α : WeakNbhdIdx X, ∃ (yα : Fin n → X) (zα : X),
        (∀ i, yα i ∈ Metric.sphere (0 : X) 1) ∧
        zα ∈ Metric.sphere (0 : X) 1 ∧
        (∀ i, ‖yα i + zα‖ ≤ 1 + 2 * ((α.n + 3 : ℝ)⁻¹) ∧
              1 - 2 * ((α.n + 3 : ℝ)⁻¹) ≤ ‖yα i + zα‖ ∧
              ‖yα i - zα‖ ≤ 1 + 2 * ((α.n + 3 : ℝ)⁻¹) ∧
              1 - 2 * ((α.n + 3 : ℝ)⁻¹) ≤ ‖yα i - zα‖) ∧
        toWeakSpace ℝ X (zα) ∈
          {w : WeakSpace ℝ X | ∃ v ∈ α.U, ∃ d : X, ‖d‖ ≤ ((α.n + 3 : ℝ)⁻¹) ∧
            w = v + toWeakSpace ℝ X d} ∧
        (∀ i, toWeakSpace ℝ X (yα i) - toWeakSpace ℝ X (x i) ∈
          {w : WeakSpace ℝ X | ∃ v ∈ α.U, ∃ d : X, ‖d‖ ≤ ((α.n + 3 : ℝ)⁻¹) ∧
            w = v + toWeakSpace ℝ X d}) := by
      intro α
      obtain ⟨m, g, δ, hg_norm, hδ_pos, hg_mem⟩ := weakSpace_zero_nhds_basis α.isOpen α.zero_mem
      let η : ℝ := min ((α.n + 3 : ℝ)⁻¹) (min (δ / 2) (1 / 2))
      have hη_pos : 0 < η := lt_min (by positivity) (lt_min (half_pos hδ_pos) (by norm_num))
      have hη_le_inv : η ≤ (α.n + 3 : ℝ)⁻¹ := min_le_left _ _
      have hη_le_δ : η ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hη_le_half : η ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
      choose wg hwg_sph hwg_eval using fun j : Fin m ↦
        exists_sphere_eval_ge_of_unit (hg_norm j) (by linarith : 1 - η < 1)
      let U : Fin (n + m) → Set X := Fin.addCases
        (fun i : Fin n ↦ Metric.closedBall (0 : X) 1 ∩
          toWeakSpace ℝ X ⁻¹' ((fun w : WeakSpace ℝ X ↦ w - toWeakSpace ℝ X (x i)) ⁻¹' α.U ∩
            {w : WeakSpace ℝ X | 1 - η < φ i ((toWeakSpace ℝ X).symm w)}))
        (fun j : Fin m ↦ {u ∈ Metric.closedBall (0 : X) 1 | 1 - η < g j u})
      have hU_prop : ∀ k : Fin (n + m), (U k).Nonempty ∧
          NormedSpace.IsRelWeaklyOpen X (Metric.closedBall (0 : X) 1) (U k) := by
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_)
        · simp only [U, Fin.addCases_left]
          refine ⟨⟨x i, ?_, ?_, ?_⟩, NormedSpace.isRelWeaklyOpen_inter_preimage _ ?_⟩
          · rw [mem_closedBall_zero_iff, show ‖x i‖ = 1 by simpa using hx i]
          · simp [α.zero_mem]
          · simp [hφ_eval i, show ‖x i‖ = 1 by simpa using hx i, hη_pos]
          · refine (α.isOpen.preimage (continuous_id.sub continuous_const)).inter ?_
            exact isOpen_lt continuous_const
              (WeakBilin.eval_continuous (topDualPairing ℝ X).flip (φ i))
        · simp only [U, Fin.addCases_right]
          have hset : {u ∈ Metric.closedBall (0 : X) 1 | 1 - η < g j u} =
              {u ∈ Metric.closedBall (0 : X) 1 | ∀ _ : Unit, 1 - η < g j u} := by ext; simp
          rw [hset]
          exact ⟨⟨wg j, mem_closedBall_zero_iff.mpr (le_of_eq (by simpa using hwg_sph j)),
            fun _ ↦ hwg_eval j⟩,
            NormedSpace.isRelWeaklyOpen_closedBall_gt (fun _ : Unit ↦ g j) (fun _ : Unit ↦ 1 - η)⟩
      obtain ⟨u, y₀, hu_mem, hy₀_ball, hy₀_norm, huy₀_ball⟩ := h2 (n + m) U η hη_pos hU_prop
      let ui : Fin n → X := fun i ↦ u (Fin.castAdd m i)
      let uj : Fin m → X := fun j ↦ u (Fin.natAdd n j)
      have hui_mem : ∀ i, ui i ∈ U (Fin.castAdd m i) := fun i ↦ hu_mem (Fin.castAdd m i)
      have huj_mem : ∀ j, uj j ∈ U (Fin.natAdd n j) := fun j ↦ hu_mem (Fin.natAdd n j)
      have hui_pos : ∀ i, 0 < ‖ui i‖ := fun i ↦ by
        have hmem := hui_mem i
        simp only [U, Fin.addCases_left, mem_inter_iff, mem_preimage, mem_ofPred_eq,
          LinearEquiv.symm_apply_apply] at hmem
        have hle : 1 - η < ‖ui i‖ :=
          hmem.2.2.trans_le ((Real.le_norm_self _).trans
            (((φ i).le_opNorm _).trans (by rw [hφ_norm i, one_mul])))
        linarith
      have hy₀_pos : 0 < ‖y₀‖ := by linarith
      let yα : Fin n → X := fun i ↦ ‖ui i‖⁻¹ • ui i
      let zα : X := ‖y₀‖⁻¹ • y₀
      have hyα_diff : ∀ i, ‖yα i - ui i‖ ≤ η := fun i ↦ by
        have h1 : yα i - ui i = (‖ui i‖⁻¹ - 1) • ui i := by dsimp [yα]; rw [sub_smul, one_smul]
        have hu_le1 : ‖ui i‖ ≤ 1 := by
          have hmem := hui_mem i
          simp only [U, Fin.addCases_left, mem_inter_iff, mem_closedBall_zero_iff] at hmem
          exact hmem.1
        have hu_gt : 1 - η < ‖ui i‖ := by
          have hmem := hui_mem i
          simp only [U, Fin.addCases_left, mem_inter_iff, mem_preimage, mem_ofPred_eq,
            LinearEquiv.symm_apply_apply] at hmem
          exact hmem.2.2.trans_le ((Real.le_norm_self _).trans
            (((φ i).le_opNorm _).trans (by rw [hφ_norm i, one_mul])))
        rw [h1, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr
          (one_le_inv₀ (hui_pos i) |>.mpr hu_le1)), sub_mul, inv_mul_cancel₀ (hui_pos i).ne',
          one_mul]
        linarith
      have hzα_diff : ‖zα - y₀‖ ≤ η := by
        have h1 : zα - y₀ = (‖y₀‖⁻¹ - 1) • y₀ := by dsimp [zα]; rw [sub_smul, one_smul]
        have hy_le1 : ‖y₀‖ ≤ 1 := by simpa using hy₀_ball
        rw [h1, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr
          (one_le_inv₀ hy₀_pos |>.mpr hy_le1)), sub_mul, inv_mul_cancel₀ hy₀_pos.ne', one_mul]
        linarith
      have hy₀_V : toWeakSpace ℝ X y₀ ∈ α.U := by
        refine hg_mem y₀ fun j ↦ ?_
        have hmem := huj_mem j
        simp only [U, Fin.addCases_right, mem_ofPred_eq] at hmem
        have hadd1 : g j (uj j) + g j y₀ ≤ 1 := by
          have hb : ‖uj j + y₀‖ ≤ 1 := by simpa using (huy₀_ball (Fin.natAdd n j)).1
          calc g j (uj j) + g j y₀ = g j (uj j + y₀) := (map_add _ _ _).symm
            _ ≤ ‖g j (uj j + y₀)‖ := Real.le_norm_self _
            _ ≤ ‖g j‖ * ‖uj j + y₀‖ := (g j).le_opNorm _
            _ ≤ 1 * 1 := by rw [hg_norm j]; exact mul_le_mul_of_nonneg_left hb zero_le_one
            _ = 1 := mul_one 1
        have hsub1 : g j (uj j) - g j y₀ ≤ 1 := by
          have hb : ‖uj j - y₀‖ ≤ 1 := by simpa using (huy₀_ball (Fin.natAdd n j)).2
          calc g j (uj j) - g j y₀ = g j (uj j - y₀) := (map_sub _ _ _).symm
            _ ≤ ‖g j (uj j - y₀)‖ := Real.le_norm_self _
            _ ≤ ‖g j‖ * ‖uj j - y₀‖ := (g j).le_opNorm _
            _ ≤ 1 * 1 := by rw [hg_norm j]; exact mul_le_mul_of_nonneg_left hb zero_le_one
            _ = 1 := mul_one 1
        rw [abs_lt]
        have hgj := hmem.2
        refine ⟨?_, ?_⟩ <;> linarith
      refine ⟨yα, zα, fun i ↦ ?_, ?_, fun i ↦ ?_, ?_, fun i ↦ ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (hui_pos i).le), inv_mul_cancel₀ (hui_pos i).ne']
      · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy₀_pos.le),
          inv_mul_cancel₀ hy₀_pos.ne']
      · have hadd_le : ‖yα i + zα‖ ≤ 1 + 2 * ((α.n + 3 : ℝ)⁻¹) := by
          have hb : ‖ui i + y₀‖ ≤ 1 := by simpa using (huy₀_ball (Fin.castAdd m i)).1
          have ht1 : ‖yα i + zα‖ ≤ ‖(ui i + y₀) + (yα i - ui i)‖ + ‖zα - y₀‖ := by
            rw [show yα i + zα = (ui i + y₀) + (yα i - ui i) + (zα - y₀) by abel]
            exact norm_add_le _ _
          have ht2 := norm_add_le (ui i + y₀) (yα i - ui i)
          linarith [hyα_diff i, hzα_diff]
        have hsub_le : ‖yα i - zα‖ ≤ 1 + 2 * ((α.n + 3 : ℝ)⁻¹) := by
          have hb : ‖ui i - y₀‖ ≤ 1 := by simpa using (huy₀_ball (Fin.castAdd m i)).2
          have ht1 : ‖yα i - zα‖ ≤ ‖(ui i - y₀) + (yα i - ui i)‖ + ‖zα - y₀‖ := by
            rw [show yα i - zα = (ui i - y₀) + (yα i - ui i) - (zα - y₀) by abel]
            exact norm_sub_le _ _
          have ht2 := norm_add_le (ui i - y₀) (yα i - ui i)
          linarith [hyα_diff i, hzα_diff]
        have h2 : (2 : ℝ) ≤ ‖yα i + zα‖ + ‖yα i - zα‖ := by
          have hyi_norm : ‖yα i‖ = 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hui_pos i).le),
              inv_mul_cancel₀ (hui_pos i).ne']
          calc (2 : ℝ) = ‖(2 : ℝ) • yα i‖ := by
                rw [norm_smul, Real.norm_of_nonneg (by norm_num), hyi_norm, mul_one]
            _ = ‖(yα i + zα) + (yα i - zα)‖ := by congr 1; rw [two_smul]; abel
            _ ≤ ‖yα i + zα‖ + ‖yα i - zα‖ := norm_add_le _ _
        exact ⟨hadd_le, by linarith, hsub_le, by linarith⟩
      · refine ⟨toWeakSpace ℝ X y₀, hy₀_V, zα - y₀, hzα_diff.trans hη_le_inv, ?_⟩
        rw [← map_add, add_sub_cancel]
      · have hmem := hui_mem i
        simp only [U, Fin.addCases_left, mem_inter_iff, mem_preimage, mem_ofPred_eq] at hmem
        refine ⟨toWeakSpace ℝ X (ui i) - toWeakSpace ℝ X (x i), hmem.2.1, yα i - ui i,
          (hyα_diff i).trans hη_le_inv, ?_⟩
        rw [map_sub]; abel
    choose y z hy_sph hz_sph hnorm_bounds hz_weak hy_weak using step
    have ht_inv : Tendsto (fun α : WeakNbhdIdx X ↦ ((α.n + 3 : ℝ)⁻¹)) atTop (𝓝 0) := by
      rw [tendsto_def]; intro S hS
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hS
      obtain ⟨k₀, hk₀⟩ := exists_nat_gt ε⁻¹
      rw [Filter.mem_atTop_sets]
      refine ⟨{ U := Set.univ, n := k₀, isOpen := isOpen_univ, zero_mem := Set.mem_univ _ },
        fun α hα ↦ hball ?_⟩
      have hk_le : (k₀ : ℝ) ≤ α.n := Nat.cast_le.mpr hα.2
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity),
        inv_lt_comm₀ (by positivity) hε]
      linarith
    have hweak_conv : ∀ (W₀ : Set (WeakSpace ℝ X)), IsOpen W₀ → (0 : WeakSpace ℝ X) ∈ W₀ →
        ∃ α₀ : WeakNbhdIdx X, ∀ α : WeakNbhdIdx X, α₀ ≤ α →
          {w : WeakSpace ℝ X | ∃ v ∈ α.U, ∃ d : X, ‖d‖ ≤ ((α.n + 3 : ℝ)⁻¹) ∧
            w = v + toWeakSpace ℝ X d} ⊆ W₀ := by
      intro W₀ hW₀ h0W₀
      obtain ⟨W₁, W₂, hW₁, hW₂, h0W₁, h0W₂, hsum_sub⟩ :=
        isOpen_prod_iff.mp (continuous_add.isOpen_preimage W₀ hW₀) 0 0 (by simpa using h0W₀)
      obtain ⟨r, hr_pos, hr_ball⟩ :=
        Metric.isOpen_iff.mp ((toWeakSpaceCLM ℝ X).continuous.isOpen_preimage W₂ hW₂) 0
          (by simpa using h0W₂)
      obtain ⟨k₀, hk₀⟩ := exists_nat_gt r⁻¹
      refine ⟨{ U := W₁, n := k₀, isOpen := hW₁, zero_mem := h0W₁ },
        fun α hα w ⟨v, hv, d, hd, hw_eq⟩ ↦ ?_⟩
      have hk_le : (k₀ : ℝ) ≤ α.n := Nat.cast_le.mpr hα.2
      have hd_lt : ‖d‖ < r := hd.trans_lt (by rw [inv_lt_comm₀ (by positivity) hr_pos]; linarith)
      have hmem2 : toWeakSpaceCLM ℝ X d ∈ W₂ :=
        hr_ball (by simpa [dist_zero_right] using hd_lt : dist d 0 < r)
      exact hw_eq ▸ hsum_sub (Set.mk_mem_prod (hα.1 hv) hmem2)
    refine ⟨WeakNbhdIdx X, instPre, instDir, instNE, fun i α ↦ y α i, z,
      fun i α ↦ hy_sph α i, hz_sph, fun i ↦ ⟨?_, ?_⟩, ?_, fun i ↦ ?_⟩
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun α : WeakNbhdIdx X ↦ 1 - 2 * ((α.n + 3 : ℝ)⁻¹))
        (h := fun α : WeakNbhdIdx X ↦ 1 + 2 * ((α.n + 3 : ℝ)⁻¹)) ?_ ?_
        (fun α ↦ (hnorm_bounds α i).2.1) (fun α ↦ (hnorm_bounds α i).1)
      · simpa using tendsto_const_nhds.sub (ht_inv.const_mul 2)
      · simpa using tendsto_const_nhds.add (ht_inv.const_mul 2)
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun α : WeakNbhdIdx X ↦ 1 - 2 * ((α.n + 3 : ℝ)⁻¹))
        (h := fun α : WeakNbhdIdx X ↦ 1 + 2 * ((α.n + 3 : ℝ)⁻¹)) ?_ ?_
        (fun α ↦ (hnorm_bounds α i).2.2.2) (fun α ↦ (hnorm_bounds α i).2.2.1)
      · simpa using tendsto_const_nhds.sub (ht_inv.const_mul 2)
      · simpa using tendsto_const_nhds.add (ht_inv.const_mul 2)
    · rw [_root_.tendsto_nhds]; intro W₀ hW₀ h0W₀
      obtain ⟨α₀, hα₀⟩ := hweak_conv W₀ hW₀ h0W₀
      exact Filter.eventually_atTop.mpr ⟨α₀, fun α hα ↦ hα₀ α hα (hz_weak α)⟩
    · rw [_root_.tendsto_nhds]; intro W₀ hW₀ hxW₀
      let W₀' : Set (WeakSpace ℝ X) := (fun w ↦ w + toWeakSpace ℝ X (x i)) ⁻¹' W₀
      obtain ⟨α₀, hα₀⟩ := hweak_conv W₀' (hW₀.preimage (continuous_id.add continuous_const))
        (by simpa [W₀'] using hxW₀)
      exact Filter.eventually_atTop.mpr ⟨α₀, fun α hα ↦ by
        simpa [W₀', sub_add_cancel] using hα₀ α hα (hy_weak α i)⟩
  tfae_have 3 → 1 := by
    intro h3 n xStar ε hε hxStar
    by_cases hε1 : 1 ≤ ε
    · exact ⟨fun _ ↦ 0, 0, fun _ ↦ by simp, by simp, by simp; linarith,
        fun _ ↦ ⟨by simp, by simp⟩, fun _ ↦ by simp; linarith⟩
    push Not at hε1
    let δ : ℝ := ε / 4
    have hδ : 0 < δ := by dsimp [δ]; linarith
    choose x hx_sph hx_eval using fun i : Fin n ↦
      exists_sphere_eval_ge_of_unit (by simpa using hxStar i) (by linarith : 1 - δ < 1)
    obtain ⟨ι, _, _, _, y, z, hy_sph, hz_sph, hnorm_lim, _, hy_weak⟩ := h3 n x hx_sph
    have hev_all : ∀ᶠ α : ι in atTop,
        ∀ i : Fin n, ‖y i α + z α‖ ≤ 1 + δ ∧ ‖y i α - z α‖ ≤ 1 + δ ∧
          |xStar i (y i α) - xStar i (x i)| < δ := by
      rw [eventually_all]
      intro i
      have h1 : ∀ᶠ α : ι in atTop, ‖y i α + z α‖ < 1 + δ :=
        (tendsto_order.mp (hnorm_lim i).1).2 (1 + δ) (by linarith)
      have h2 : ∀ᶠ α : ι in atTop, ‖y i α - z α‖ < 1 + δ :=
        (tendsto_order.mp (hnorm_lim i).2).2 (1 + δ) (by linarith)
      have hcont : Continuous (fun w : WeakSpace ℝ X ↦ xStar i ((toWeakSpace ℝ X).symm w)) :=
        WeakBilin.eval_continuous (topDualPairing ℝ X).flip (xStar i)
      have h3i : Tendsto (fun α : ι ↦ xStar i (y i α)) atTop (𝓝 (xStar i (x i))) :=
        (hcont.tendsto (toWeakSpace ℝ X (x i))).comp (hy_weak i)
      have h4 : ∀ᶠ α : ι in atTop, |xStar i (y i α) - xStar i (x i)| < δ := by
        simpa [Real.dist_eq] using Metric.tendsto_nhds.mp h3i δ hδ
      filter_upwards [h1, h2, h4] with α ha1 ha2 ha3
      exact ⟨ha1.le, ha2.le, ha3⟩
    obtain ⟨α, hα⟩ := hev_all.exists
    let c : ℝ := (1 + δ)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (by linarith)
    have hc_le : c ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    refine ⟨fun i ↦ c • y i α, c • z α, fun i ↦ ?_, ?_, ?_, fun i ↦ ⟨?_, ?_⟩, fun i ↦ ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hc_pos.le,
        show ‖y i α‖ = 1 by simpa using hy_sph i α, mul_one]
      exact hc_le
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hc_pos.le,
        show ‖z α‖ = 1 by simpa using hz_sph α, mul_one]
      exact hc_le
    · rw [norm_smul, Real.norm_of_nonneg hc_pos.le,
        show ‖z α‖ = 1 by simpa using hz_sph α, mul_one]
      dsimp [c, δ]
      rw [inv_eq_one_div, le_div_iff₀ (by linarith)]
      nlinarith
    · rw [mem_closedBall_zero_iff, ← smul_add, norm_smul, Real.norm_of_nonneg hc_pos.le,
        inv_mul_le_iff₀ (by linarith), mul_one]
      exact (hα i).1
    · rw [mem_closedBall_zero_iff, ← smul_sub, norm_smul, Real.norm_of_nonneg hc_pos.le,
        inv_mul_le_iff₀ (by linarith), mul_one]
      exact (hα i).2.1
    · rw [map_smul, smul_eq_mul]
      have hy_ge : 1 - 2 * δ ≤ xStar i (y i α) := by
        have habs := abs_lt.mp (hα i).2.2
        have hxge := hx_eval i
        linarith
      have hprod : 1 - ε ≤ c * (1 - 2 * δ) := by
        dsimp [c, δ]
        rw [inv_mul_eq_div, le_div_iff₀ (by linarith)]
        nlinarith
      exact hprod.trans (mul_le_mul_of_nonneg_left hy_ge hc_pos.le)
  tfae_finish

end FactEquivalentSSD2P

end Papers.arxiv_2302_14414
