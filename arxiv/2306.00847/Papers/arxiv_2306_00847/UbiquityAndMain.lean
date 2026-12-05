module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taehyeong Kim, "On a Kurzweil type theorem
   via ubiquity", arXiv:2306.00847v2 (v1: 2023-06-01), https://arxiv.org/abs/2306.00847, DOI:
   https://doi.org/10.4064/aa230609-27-1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import PaperLib.MeasureTheory.Covering.LocalDoublingDensity
public import PaperLib.MeasureTheory.Geometric.MassTransference
public import Papers.arxiv_2306_00847.Basic
public import Papers.arxiv_2306_00847.TransferenceAndWeyl
public import Papers.arxiv_2306_00847.TransferencePrinciple
public import Papers.arxiv_2306_00847.UbiquityCore

/-!
# Local Ubiquity and Mass Transference for `arXiv:2306.00847v2`

This module formalizes the Beresnevich–Velani Hausdorff measure criterion of
Subsection 3.1 of Taehyeong Kim, *On a Kurzweil type theorem via ubiquity* (`arXiv:2306.00847v2`),
re-exporting the dyadic annulus ubiquity and full torus measure API from
`Papers.arxiv_2306_00847.UbiquityCore`:

- **Mass transference reduction**: proves
  `hausdorffMeasure_psiApproximableSet_eq_of_torusMeasure_rpow_eq_one`, deducing full
  `s`-dimensional Hausdorff measure (`0 < s < m`) of `psiApproximableSet A ψ` from full torus
  Haar measure of `torusPsiApproximableSet A (fun r ↦ ψ(r)^(s/m))`.
- **BDV06 Hausdorff measure criterion**: proves
  `bdv_local_ubiquity_full_measure`, establishing
  `μH[s] (psiApproximableSet A ψ) = μH[s] ([0, 1]^m)` for all `0 ≤ s ≤ m` under local ubiquity
  and `u`-regularity whenever `s = 0` or `lim sup_{i → ∞} ψ(u_i)^s / ρ(u_i)^m > 0`.

## Main declarations

- `hausdorffMeasure_psiApproximableSet_eq_of_torusMeasure_rpow_eq_one`
- `bdv_local_ubiquity_full_measure`

## Source correspondence

- `main.tex` (`\label{subsec3.1}`, lines 575–624):
  `bdv_local_ubiquity_full_measure` (together with `UbiquityCore`).
-/

@[expose] public section

namespace Papers.arxiv_2306_00847

open scoped ENNReal Matrix NNReal Pointwise Topology
open Filter Function MeasureTheory Set

noncomputable section

/-- Mass Transference Principle reduction: for `1 ≤ m`, `1 ≤ n`, `0 < s < m`, and a decreasing
positive weight `ψ` with `ψ(k + 1) → 0`, if `torusPsiApproximableSet A (fun r ↦ ψ(r)^(s/m))` has
full torus Haar measure `1`, then `μH[s] (psiApproximableSet A ψ) = μH[s] ([0, 1]^m)`. -/
theorem hausdorffMeasure_psiApproximableSet_eq_of_torusMeasure_rpow_eq_one {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ) {ψ : ℝ → ℝ}
    (hψ : IsDecreasingWeight ψ) {s : ℝ} (hs_pos : 0 < s) (hs_lt_m : s < (m : ℝ))
    (htend : Tendsto (fun k : ℕ ↦ ψ ((k : ℝ) + 1)) atTop (𝓝 0))
    (htorus_tilde : torusMeasure m
      (torusPsiApproximableSet A (fun r ↦ (ψ r) ^ (s / (m : ℝ)))) = 1) :
    μH[s] (psiApproximableSet A ψ) = μH[s] (Set.Icc (0 : Fin m → ℝ) 1) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hs0 : 0 ≤ s := hs_pos.le
  have hsm : s ≤ (m : ℝ) := hs_lt_m.le
  let ψ_tilde : ℝ → ℝ := fun r ↦ (ψ r) ^ (s / (m : ℝ))
  let QType := {q : Fin n → ℤ // q ≠ 0}
  have hQ_inf : Infinite QType := Infinite.of_injective
    (fun k : ℕ ↦ (⟨fun _ : Fin n ↦ (k : ℤ) + 1, fun h0 ↦ by
      have hval := congr_fun h0 ⟨0, hn⟩; dsimp at hval; omega⟩ : QType)) fun a b hab ↦ by
    have hval := congr_fun (congr_arg Subtype.val hab) ⟨0, hn⟩; dsimp at hval; omega
  classical
  let _instDen : Denumerable QType := Denumerable.ofEncodableOfInfinite QType
  let equivNat : QType ≃ ℕ := Denumerable.eqv QType
  let q_seq : ℕ → QType := equivNat.symm
  let x_seq : ℕ → UnitAddTorus (Fin m) := fun k ↦ torusProj (A *ᵥ (fun j ↦ ((q_seq k).1 j : ℝ)))
  let r_seq : ℕ → ℝ := fun k ↦ ψ ‖(q_seq k).1‖
  have hr_pos : ∀ k, 0 < r_seq k := fun k ↦ hψ.2 _ (norm_pos_iff.mpr (q_seq k).2)
  have hr_tend : Tendsto r_seq atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
    let badQ : Finset (Fin n → ℤ) :=
      Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ)
    let badK : Finset ℕ := badQ.biUnion fun q ↦ if hq : q ≠ 0 then {equivNat ⟨q, hq⟩} else ∅
    refine ⟨badK.sup id + 1, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (hr_pos k)]
    have hu_le_q : ((N : ℝ) + 1) ≤ ‖(q_seq k).1‖ := by
      by_contra! hlt
      have hq_mem : (q_seq k).1 ∈ badQ := Fintype.mem_piFinset.mpr fun j ↦ by
        have hj : ‖(q_seq k).1 j‖ ≤ ((N + 1 : ℕ) : ℝ) := by
          push_cast; exact (norm_le_pi_norm (q_seq k).1 j).trans hlt.le
        rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.cast_natCast] at hj
        exact Finset.mem_Icc.mpr (abs_le.mp (by exact_mod_cast hj))
      have hk_bad : k ∈ badK := by
        simp only [badK, Finset.mem_biUnion]; refine ⟨(q_seq k).1, hq_mem, ?_⟩
        split_ifs with hnot
        · exact Finset.mem_singleton.mpr (equivNat.apply_symm_apply k).symm
        · exact absurd (q_seq k).2 hnot
      have hle : k ≤ badK.sup id := Finset.le_sup (f := id) hk_bad; omega
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    exact (hψ.1 hN1 (norm_pos_iff.mpr (q_seq k).2) hu_le_q).trans_lt (hN N le_rfl)
  have hlimsup_eq_psi : ∀ (w : ℝ → ℝ),
      Filter.limsup (fun k ↦ Metric.ball (x_seq k) (w ‖(q_seq k).1‖)) atTop =
        torusPsiApproximableSet A w := by
    intro w; rw [Set.ext_iff]; intro x
    simp only [Filter.limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter,
      Set.iSup_eq_iUnion, mem_iInter, mem_iUnion, Metric.mem_ball,
      torusPsiApproximableSet_def, mem_ofPred_eq, ge_iff_le, exists_prop]
    rw [← Filter.frequently_atTop, Nat.frequently_atTop_iff_infinite]
    have himg_eq :
        (fun k : ℕ ↦ (q_seq k).1) '' {k : ℕ | dist x (x_seq k) < w ‖(q_seq k).1‖} =
          {q : Fin n → ℤ | dist (torusProj (A *ᵥ (fun j ↦ (q j : ℝ)))) x < w ‖q‖} \ {0} := by
      ext q; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
      refine ⟨fun ⟨k, hk, hq⟩ ↦ hq ▸ ⟨by rwa [dist_comm] at hk, (q_seq k).2⟩,
        fun ⟨hd, hne⟩ ↦ ⟨equivNat ⟨q, hne⟩, ?_, ?_⟩⟩
      · dsimp only [x_seq, q_seq]; rw [equivNat.symm_apply_apply, dist_comm]; exact hd
      · dsimp only [q_seq]; rw [equivNat.symm_apply_apply]
    have hinj_q : Function.Injective (fun k : ℕ ↦ (q_seq k).1) :=
      Subtype.val_injective.comp equivNat.symm.injective
    refine ⟨fun hinf ↦ ?_, fun hinf ↦ ?_⟩
    · have hi := hinf.image hinj_q.injOn; rw [himg_eq] at hi; exact hi.mono Set.sdiff_subset
    · have hd := hinf.sdiff (Set.finite_singleton 0); rw [← himg_eq] at hd
      exact (Set.infinite_image_iff hinj_q.injOn).mp hd
  have hlimsup_sub : Filter.limsup (fun k ↦ Metric.ball (x_seq k) (r_seq k)) atTop ⊆
      torusPsiApproximableSet A ψ := (hlimsup_eq_psi ψ).subset
  have hfull_enlarged : ∀ (z : UnitAddTorus (Fin m)) (_ : z ∈ Set.univ) (ρ₀ : ℝ), 0 < ρ₀ →
      (torusMeasure m) (Metric.ball z ρ₀ ∩
        Filter.limsup (fun k ↦ Metric.ball (x_seq k) ((r_seq k ^ s) ^ (m : ℝ)⁻¹)) atTop) =
        (torusMeasure m) (Metric.ball z ρ₀) := by
    intro z _ ρ₀ hρ₀
    have hr_rpow : (fun k ↦ Metric.ball (x_seq k) ((r_seq k ^ s) ^ (m : ℝ)⁻¹)) =
        (fun k ↦ Metric.ball (x_seq k) (ψ_tilde ‖(q_seq k).1‖)) := by
      funext k; congr 1; dsimp only [r_seq, ψ_tilde]
      rw [← Real.rpow_mul (hψ.2 _ (norm_pos_iff.mpr (q_seq k).2)).le, div_eq_mul_inv]
    let L_enlarged :=
      Filter.limsup (fun k ↦ Metric.ball (x_seq k) ((r_seq k ^ s) ^ (m : ℝ)⁻¹)) atTop
    have hL_eq : L_enlarged = torusPsiApproximableSet A ψ_tilde := by
      dsimp only [L_enlarged]; rw [hr_rpow]; exact hlimsup_eq_psi ψ_tilde
    have hmeas_lim : MeasurableSet L_enlarged := by
      dsimp only [L_enlarged]; rw [Filter.limsup_eq_iInf_iSup_of_nat]
      exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
        MeasurableSet.iUnion fun _ ↦ Metric.isOpen_ball.measurableSet
    have hcompl_zero : (torusMeasure m) L_enlargedᶜ = 0 := by
      rw [measure_compl hmeas_lim (measure_ne_top _ _), hL_eq, htorus_tilde,
        measure_univ, tsub_self]
    have hpart := measure_inter_add_sdiff (Metric.ball z ρ₀) hmeas_lim (μ := torusMeasure m)
    have hdiff0 : (torusMeasure m) (Metric.ball z ρ₀ \ L_enlarged) = 0 :=
      le_antisymm ((measure_mono (Set.sdiff_subset_compl _ _)).trans_eq hcompl_zero) zero_le
    rw [hdiff0, add_zero] at hpart; exact hpart
  have hanti_rpow : AntitoneOn (fun t : ℝ ↦ t ^ s / t ^ (m : ℝ)) (Set.Ioi 0) := by
    intro a ha b hb hab; dsimp only
    rw [← Real.rpow_sub ha s (m : ℝ), ← Real.rpow_sub hb s (m : ℝ)]
    exact Real.rpow_le_rpow_of_nonpos ha hab (by linarith)
  have hmtp := (isAhlforsRegularUpTo_torusMeasure m)
      |>.gaugeHausdorffMeasure_limsup_inter_eq_of_antitoneOn_div
      hmR (by simp) (isDimensionFunction_rpow hs_pos) hanti_rpow
      (fun z _ ↦ ⟨1, zero_lt_one, isCompact_univ.of_isClosed_subset
        (isClosed_univ.inter Metric.isClosed_closedBall) Set.inter_subset_left⟩)
      (fun _ ↦ Set.mem_univ _) hr_pos hr_tend hfull_enlarged
  rw [gaugeHausdorffMeasure_rpow hs_pos, Set.univ_inter] at hmtp
  have hfull_tor : μH[s] (torusPsiApproximableSet A ψ) =
      μH[s] (Set.univ : Set (UnitAddTorus (Fin m))) :=
    le_antisymm (measure_mono (Set.subset_univ _)) (hmtp ▸ measure_mono hlimsup_sub)
  rw [hausdorffMeasure_psiApproximableSet_eq_torus A ψ hs0 hsm (Or.inr (Or.inr hfull_tor)),
    hausdorffMeasure_Icc_eq_torus hsm, hfull_tor]

/-- **BDV06 local ubiquity full Hausdorff measure criterion**:
if `(R, β)` is locally ubiquitous on `(ℝ ⧸ ℤ)ᵐ` relative to `u`-regular `(ρ, l, u)` and
`ψ : ℝ → ℝ` is a decreasing positive weight with `0 ≤ s ≤ m`, then
`μH[s] (psiApproximableSet A ψ) = μH[s] ([0, 1]^m)` whenever either `s = 0` or
`lim sup_{i → ∞} ψ(u_i)^s / ρ(u_i)^m > 0`. -/
theorem bdv_local_ubiquity_full_measure {m n : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) {ψ ρ : ℝ → ℝ}
    (hψ : IsDecreasingWeight ψ) {l u : ℕ → ℕ}
    (hub : IsLocallyUbiquitous A ρ l u) (hreg : IsURegular ρ u)
    {s : ℝ} (hs0 : 0 ≤ s) (hsm : s ≤ (m : ℝ))
    (hdiv : s = 0 ∨ ∃ c > 0, ∃ᶠ i in atTop, c ≤ (ψ (u i)) ^ s / (ρ (u i)) ^ m) :
    μH[s] (psiApproximableSet A ψ) = μH[s] (Set.Icc (0 : Fin m → ℝ) 1) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have ⟨hρ_tend, hlu, hl_tend, κ, hκ, hball_ub⟩ := hub
  have ⟨_, _, _, I_reg, hρ_reg⟩ := hreg
  have hρu_tend : Tendsto (fun i ↦ ρ (u i)) atTop (𝓝 0) :=
    hρ_tend.comp (tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun i ↦ (hlu i).le) hl_tend))
  have hu_pos : ∀ i, 0 < (u i : ℝ) := fun i ↦ Nat.cast_pos.mpr (by have := hlu i; omega)
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · -- Case `s = 0`: `μH[0]` is counting measure, and `torusPsiApproximableSet A ψ` is infinite.
    have hex_in_ball : ∀ (x₀ : UnitAddTorus (Fin m)) (r₀ : ℝ), 0 < r₀ → r₀ < 1 →
        ∃ x_star ∈ Metric.ball x₀ r₀, x_star ∈ torusPsiApproximableSet A ψ := by
      intro x₀ r₀ hr₀ hr₀1
      have hstep_ball : ∀ (k : ℕ) (x : UnitAddTorus (Fin m)) (r : ℝ), 0 < r → r < 1 →
          ∃ (q : Fin n → ℤ) (r' : ℝ),
            (k : ℝ) < ‖q‖ ∧ 0 < r' ∧ r' < r / 2 ∧ r' < ψ ‖q‖ ∧
            Metric.closedBall (torusProj (A *ᵥ (fun j ↦ (q j : ℝ)))) r' ⊆
              Metric.closedBall x r := by
        intro k x r hr hr1
        obtain ⟨i₀, hi₀⟩ := hball_ub x (half_pos hr)
        obtain ⟨i_l, hi_l⟩ := eventually_atTop.mp (hl_tend.eventually (eventually_gt_atTop k))
        obtain ⟨i_rho, hi_rho⟩ := eventually_atTop.mp
          (hρu_tend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < r / 4)))
        let i : ℕ := max i₀ (max i_l (max i_rho I_reg))
        have hpos_m : 0 < κ * (torusMeasure m).real (Metric.ball x (r / 2)) := by
          rw [measureReal_def, torusMeasure_ball x (half_pos hr) (by linarith),
            ENNReal.toReal_ofReal (by positivity)]; positivity
        have hne_inter :
            (Metric.ball x (r / 2) ∩ dyadicAnnulusUbiquityUnion A ρ l u i).Nonempty := by
          by_contra hemp_inter; rw [Set.not_nonempty_iff_eq_empty] at hemp_inter
          have hle := hi₀ i (le_max_left _ _); rw [hemp_inter, measureReal_empty] at hle; linarith
        obtain ⟨y, hy_ball, hy_ub⟩ := hne_inter
        rw [mem_dyadicAnnulusUbiquityUnion_iff] at hy_ub
        obtain ⟨q, ⟨hql, _⟩, hdist_q⟩ := hy_ub
        have hq_gt_k : (k : ℝ) < ‖q‖ :=
          lt_trans (Nat.cast_lt.mpr (hi_l i (le_trans (le_max_left _ _) (le_max_right _ _)))) hql
        have hψ_pos : 0 < ψ ‖q‖ := hψ.2 ‖q‖ ((Nat.cast_nonneg k).trans_lt hq_gt_k)
        refine ⟨q, min (r / 4) (ψ ‖q‖ / 2), hq_gt_k, by positivity,
          (min_le_left _ _).trans_lt (by linarith),
          (min_le_right _ _).trans_lt (half_lt_self hψ_pos), fun z hz ↦ ?_⟩
        rw [Metric.mem_closedBall] at hz ⊢
        have hd1 : dist z (torusProj (A *ᵥ (fun j ↦ (q j : ℝ)))) ≤ r / 4 :=
          hz.trans (min_le_left _ _)
        have hd2 : dist (torusProj (A *ᵥ (fun j ↦ (q j : ℝ)))) y < r / 4 :=
          hdist_q.trans
            (hi_rho i (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
        have hd3 : dist y x < r / 2 := Metric.mem_ball.mp hy_ball
        linarith [dist_triangle z (torusProj (A *ᵥ (fun j ↦ (q j : ℝ)))) x,
          dist_triangle (torusProj (A *ᵥ (fun j ↦ (q j : ℝ)))) y x]
      have hex0 := hstep_ball 0 x₀ (r₀ / 2) (half_pos hr₀) (by linarith)
      let step : ℕ → (Fin n → ℤ) × ℝ := fun k ↦
        Nat.recOn k
          (Classical.choose hex0, Classical.choose (Classical.choose_spec hex0))
          fun k prev ↦
            if hprev : 0 < prev.2 ∧ prev.2 < 1 then
              let h := hstep_ball (k + 1) (torusProj (A *ᵥ (fun j ↦ (prev.1 j : ℝ))))
                prev.2 hprev.1 hprev.2
              (Classical.choose h, Classical.choose (Classical.choose_spec h))
            else prev
      have hstep_succ : ∀ k : ℕ, 0 < (step k).2 ∧ (step k).2 < 1 →
          ((k + 1 : ℕ) : ℝ) < ‖(step (k + 1)).1‖ ∧
          0 < (step (k + 1)).2 ∧ (step (k + 1)).2 < 1 ∧ (step (k + 1)).2 < ψ ‖(step (k + 1)).1‖ ∧
          Metric.closedBall (torusProj (A *ᵥ (fun j ↦ ((step (k + 1)).1 j : ℝ)))) (step (k + 1)).2 ⊆
            Metric.closedBall (torusProj (A *ᵥ (fun j ↦ ((step k).1 j : ℝ)))) (step k).2 := by
        intro k hprev
        let h := hstep_ball (k + 1) (torusProj (A *ᵥ (fun j ↦ ((step k).1 j : ℝ))))
          (step k).2 hprev.1 hprev.2
        have hsk :
            step (k + 1) = (Classical.choose h, Classical.choose (Classical.choose_spec h)) := by
          dsimp only [step]
          split_ifs with hnot
          · rfl
          · exact absurd hprev hnot
        rw [hsk]; have hs' := Classical.choose_spec (Classical.choose_spec h)
        exact ⟨hs'.1, hs'.2.1, by linarith [hs'.2.2.1], hs'.2.2.2.1, hs'.2.2.2.2⟩
      have hstep_spec : ∀ k : ℕ, (k : ℝ) < ‖(step k).1‖ ∧
          0 < (step k).2 ∧ (step k).2 < 1 ∧ (step k).2 < ψ ‖(step k).1‖ := by
        intro k; induction k with
        | zero =>
          have hs0' := Classical.choose_spec (Classical.choose_spec hex0)
          have hstep0 : step 0 =
              (Classical.choose hex0, Classical.choose (Classical.choose_spec hex0)) := rfl
          rw [hstep0]; exact ⟨hs0'.1, hs0'.2.1, by linarith [hs0'.2.2.1, hr₀1], hs0'.2.2.2.1⟩
        | succ k ih =>
          have hs := hstep_succ k ⟨ih.2.1, ih.2.2.1⟩; exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
      have hanti_ball : ∀ k : ℕ,
          Metric.closedBall (torusProj (A *ᵥ (fun j ↦ ((step (k + 1)).1 j : ℝ)))) (step (k + 1)).2 ⊆
            Metric.closedBall (torusProj (A *ᵥ (fun j ↦ ((step k).1 j : ℝ)))) (step k).2 :=
        fun k ↦ (hstep_succ k ⟨(hstep_spec k).2.1, (hstep_spec k).2.2.1⟩).2.2.2.2
      obtain ⟨x_star, hx_star⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        (fun k ↦ Metric.closedBall (torusProj (A *ᵥ (fun j ↦ ((step k).1 j : ℝ)))) (step k).2)
        hanti_ball
        (fun k ↦ ⟨torusProj (A *ᵥ (fun j ↦ ((step k).1 j : ℝ))),
          Metric.mem_closedBall_self (hstep_spec k).2.1.le⟩)
        (isCompact_univ.of_isClosed_subset Metric.isClosed_closedBall (Set.subset_univ _))
        (fun _ ↦ Metric.isClosed_closedBall)
      refine ⟨x_star, by
        have h0 := (Classical.choose_spec (Classical.choose_spec hex0)).2.2.2.2
          (mem_iInter.mp hx_star 0)
        rw [Metric.mem_closedBall] at h0; rw [Metric.mem_ball]; linarith, ?_⟩
      rw [torusPsiApproximableSet_def, mem_ofPred_eq]; intro hfin; classical
      let B : ℝ := hfin.toFinset.sup' ⟨(step 0).1, hfin.mem_toFinset.mpr (by
        rw [mem_ofPred_eq, dist_comm]
        exact (Metric.mem_closedBall.mp (mem_iInter.mp hx_star 0)).trans_lt
          (hstep_spec 0).2.2.2)⟩ fun q ↦ ‖q‖
      obtain ⟨K, hK⟩ := exists_nat_gt B
      have hK_mem := Metric.mem_closedBall.mp (mem_iInter.mp hx_star K)
      have hK_lt :
          dist (torusProj (A *ᵥ (fun j ↦ ((step K).1 j : ℝ)))) x_star < ψ ‖(step K).1‖ := by
        rw [dist_comm]; exact hK_mem.trans_lt (hstep_spec K).2.2.2
      have hle_B : ‖(step K).1‖ ≤ B :=
        Finset.le_sup' (fun q : Fin n → ℤ ↦ ‖q‖) (hfin.mem_toFinset.mpr hK_lt)
      linarith [(hstep_spec K).1]
    have htor_top : μH[(0 : ℝ)] (torusPsiApproximableSet A ψ) = ⊤ := by
      refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (r : ℝ)
      let x₀ : Fin N → UnitAddTorus (Fin m) := fun k ↦
        torusProj (fun _ : Fin m ↦ ((k : ℝ) + 1) / (2 * ((N : ℝ) + 1)))
      let rad : ℝ := 1 / (6 * ((N : ℝ) + 1))
      have hrad_pos : 0 < rad := by positivity
      have hrad_lt1 : rad < 1 := by dsimp only [rad]; rw [div_lt_one (by positivity)]; linarith
      choose x_star hx_ball hx_mem using fun k : Fin N ↦ hex_in_ball (x₀ k) rad hrad_pos hrad_lt1
      have hx_inj : Function.Injective x_star := by
        intro a b hab; by_contra hne
        have hne_val : (a : ℕ) ≠ (b : ℕ) := Fin.val_ne_of_ne hne
        have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        let d : ℝ := ((a : ℝ) + 1) / (2 * ((N : ℝ) + 1)) - ((b : ℝ) + 1) / (2 * ((N : ℝ) + 1))
        have hbound : ∀ k : Fin N, 0 < ((k : ℝ) + 1) / (2 * ((N : ℝ) + 1)) ∧
            ((k : ℝ) + 1) / (2 * ((N : ℝ) + 1)) < 1 / 2 := fun k ↦ by
          have hk_lt : ((k : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
          exact ⟨by positivity, by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith⟩
        have hd_round : round d = 0 := round_eq_zero_iff.mpr
          ⟨by linarith [(hbound a).1, (hbound b).2], by linarith [(hbound a).2, (hbound b).1]⟩
        have hdist_x₀ : 1 / (2 * ((N : ℝ) + 1)) ≤ dist (x₀ a) (x₀ b) := by
          rw [dist_torusProj_eq]
          refine le_trans ?_ (norm_le_pi_norm (torusProj
            ((fun _ : Fin m ↦ ((a : ℝ) + 1) / (2 * ((N : ℝ) + 1))) -
              (fun _ : Fin m ↦ ((b : ℝ) + 1) / (2 * ((N : ℝ) + 1))))) ⟨0, hm⟩)
          simp only [torusProj_apply, Pi.sub_apply, UnitAddCircle.norm_eq]
          change 1 / (2 * ((N : ℝ) + 1)) ≤ |d - (round d : ℝ)|
          rw [hd_round, Int.cast_zero, sub_zero]
          have hd_eq : d = ((a : ℝ) - (b : ℝ)) / (2 * ((N : ℝ) + 1)) := by dsimp only [d]; ring
          rw [hd_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * ((N : ℝ) + 1))]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Int.one_le_abs
            (sub_ne_zero.mpr (Nat.cast_injective.ne hne_val : (a : ℤ) ≠ (b : ℤ)))
        have htri : dist (x₀ a) (x₀ b) < 2 * rad := by
          have hd1 : dist (x₀ a) (x_star b) < rad := by
            rw [← hab, dist_comm]; exact Metric.mem_ball.mp (hx_ball a)
          have h1 := dist_triangle (x₀ a) (x_star b) (x₀ b)
          linarith [Metric.mem_ball.mp (hx_ball b)]
        have hrad2 : 2 * rad < 1 / (2 * ((N : ℝ) + 1)) := by
          have h2 : 2 * rad = 2 / (6 * ((N : ℝ) + 1)) := by dsimp only [rad]; ring
          rw [h2, div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
        linarith
      have hdisj : ((Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint
          (fun k ↦ ({x_star k} : Set (UnitAddTorus (Fin m)))) := fun a _ b _ hab ↦
        Set.disjoint_singleton.mpr (hx_inj.ne hab)
      have hsum : (N : ℝ≥0∞) ≤ μH[(0 : ℝ)] (torusPsiApproximableSet A ψ) := by
        calc (N : ℝ≥0∞)
            = ∑ _k ∈ (Finset.univ : Finset (Fin N)),
                μH[(0 : ℝ)] ({x_star _k} : Set (UnitAddTorus (Fin m))) := by
              simp [MeasureTheory.Measure.hausdorffMeasure_zero_singleton]
          _ = μH[(0 : ℝ)] (⋃ k ∈ (Finset.univ : Finset (Fin N)),
                ({x_star k} : Set (UnitAddTorus (Fin m)))) :=
              (measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _)).symm
          _ ≤ μH[(0 : ℝ)] (torusPsiApproximableSet A ψ) :=
              measure_mono (iUnion₂_subset fun k _ ↦ Set.singleton_subset_iff.mpr (hx_mem k))
      exact (ENNReal.coe_le_coe.mpr (by exact_mod_cast hN.le)).trans hsum
    have huniv_top : μH[(0 : ℝ)] (Set.univ : Set (UnitAddTorus (Fin m))) = ⊤ :=
      le_antisymm le_top (htor_top ▸ measure_mono (Set.subset_univ _))
    have hIcc_top : μH[(0 : ℝ)] (Set.Icc (0 : Fin m → ℝ) 1) = ⊤ := by
      rw [hausdorffMeasure_Icc_eq_torus hsm, huniv_top]
    rw [hIcc_top,
      hausdorffMeasure_psiApproximableSet_eq_torus A ψ hs0 hsm
        (Or.inr (Or.inr (htor_top.trans huniv_top.symm))),
      htor_top]
  · -- Case `0 < s ≤ m`:
    obtain hzero | ⟨c_ratio, hc_ratio, hfreq_ratio⟩ := hdiv
    · exact absurd hzero hs_pos.ne'
    have hH_tor_of_lim : ∀ (c' : ℝ), 0 < c' →
        (∃ᶠ i in atTop, c' ≤ (ψ (u i) / ρ (u i)) ^ m) →
        μH[(m : ℝ)] (torusPsiApproximableSet A ψ) = 1 := by
      intro c' hc' hfreq'
      let L_ball := Filter.limsup (dyadicAnnulusBallUnion A ψ l u) atTop
      have hL_meas : MeasurableSet L_ball := by
        dsimp only [L_ball]; rw [Filter.limsup_eq_iInf_iSup_of_nat]
        exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
          MeasurableSet.iUnion fun _ ↦ measurableSet_dyadicAnnulusBallUnion A ψ l u _
      have hL_one : torusMeasure m L_ball = 1 :=
        torusMeasure_limsup_dyadicAnnulusBallUnion_eq_one_of_limSup_pos hm A
          hψ.toIsNonnegDecreasingWeight hub hreg ⟨c', hc', hfreq'⟩
      have hL_H : μH[(m : ℝ)] L_ball = 1 :=
        hausdorffMeasure_eq_one_of_torusMeasure_eq_one hL_meas hL_one
      exact le_antisymm
        ((measure_mono (Set.subset_univ _)).trans_eq (hausdorffMeasure_torus_univ_eq_one m))
        (hL_H ▸ measure_mono
          (limsup_dyadicAnnulusBallUnion_subset_torusPsiApproximableSet A ψ hl_tend))
    rcases eq_or_lt_of_le hsm with rfl | hs_lt_m
    · have hH_one : μH[(m : ℝ)] (torusPsiApproximableSet A ψ) = 1 :=
        hH_tor_of_lim c_ratio hc_ratio (hfreq_ratio.mono fun i hi ↦ by
          simpa [Real.rpow_natCast, div_pow] using hi)
      rw [hausdorffMeasure_psiApproximableSet_eq_torus_of_dim A ψ,
        hausdorffMeasure_Icc_eq_one m, hH_one]
    · have htop_of_pos : ∀ {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
          (S : Set X), (0 : ℝ≥0∞) < μH[(m : ℝ)] S → μH[s] S = ⊤ := fun S hm_pos ↦
        (MeasureTheory.Measure.hausdorffMeasure_zero_or_top hs_lt_m S).resolve_left hm_pos.ne'
      let ψ_tilde : ℝ → ℝ := fun r ↦ (ψ r) ^ (s / (m : ℝ))
      have hsm_pos : 0 < s / (m : ℝ) := div_pos hs_pos hmR
      have hψ_tilde : IsDecreasingWeight ψ_tilde := by
        refine ⟨fun a ha b hb hab ↦ ?_, fun r hr ↦ ?_⟩
        · exact Real.rpow_le_rpow (hψ.2 b hb).le (hψ.1 ha hb hab) hsm_pos.le
        · exact Real.rpow_pos_of_pos (hψ.2 r hr) _
      by_cases hfreq_ge : ∃ᶠ i in atTop, ρ (u i) ≤ ψ (u i)
      · have hH_one : μH[(m : ℝ)] (torusPsiApproximableSet A ψ) = 1 :=
          hH_tor_of_lim 1 zero_lt_one
            ((hfreq_ge.and_eventually (eventually_ge_atTop I_reg)).mono fun i ⟨hi_le, hi_r⟩ ↦
              one_le_pow₀ ((one_le_div (hρ_reg i hi_r).1).mpr hi_le))
        have hIcc_top : μH[s] (Set.Icc (0 : Fin m → ℝ) 1) = ⊤ :=
          htop_of_pos _ (hausdorffMeasure_Icc_eq_one m ▸ zero_lt_one)
        have htor_top : μH[s] (torusPsiApproximableSet A ψ) = ⊤ :=
          htop_of_pos _ (hH_one ▸ zero_lt_one)
        have huniv_top : μH[s] (Set.univ : Set (UnitAddTorus (Fin m))) = ⊤ := by
          rw [← hausdorffMeasure_Icc_eq_torus hsm, hIcc_top]
        rw [hIcc_top,
          hausdorffMeasure_psiApproximableSet_eq_torus A ψ hs0 hsm
            (Or.inr (Or.inr (htor_top.trans huniv_top.symm))),
          htor_top]
      · rw [not_frequently] at hfreq_ge
        obtain ⟨I_lt, hI_lt⟩ := eventually_atTop.mp hfreq_ge
        have htorus_tilde_set : torusMeasure m (torusPsiApproximableSet A ψ_tilde) = 1 := by
          refine torusMeasure_torusPsiApproximableSet_eq_one_of_limSup_pos hm A
            hψ_tilde.toIsNonnegDecreasingWeight hub hreg ⟨c_ratio, hc_ratio, ?_⟩
          refine (hfreq_ratio.and_eventually (eventually_ge_atTop I_reg)).mono
            fun i ⟨hi_c, hi_reg⟩ ↦ ?_
          have hψ_nn : 0 ≤ ψ (u i) := (hψ.2 (u i) (hu_pos i)).le
          have hpow_eq : (ψ_tilde (u i) / ρ (u i)) ^ m = (ψ (u i)) ^ s / (ρ (u i)) ^ m := by
            dsimp only [ψ_tilde]
            rw [div_pow, ← Real.rpow_natCast ((ψ (u i)) ^ (s / (m : ℝ))) m,
              ← Real.rpow_mul hψ_nn, div_mul_cancel₀ s hmR.ne']
          rwa [hpow_eq]
        have hn_pos : 0 < n := by
          rcases Nat.eq_zero_or_pos n with rfl | hn_pos
          · obtain ⟨i₀, hi₀⟩ := hball_ub (0 : UnitAddTorus (Fin m)) (by norm_num : (0 : ℝ) < 1 / 4)
            have hpos_m : 0 < κ * (torusMeasure m).real
                (Metric.ball (0 : UnitAddTorus (Fin m)) (1 / 4)) := by
              rw [measureReal_def, torusMeasure_ball 0 (by norm_num) (by norm_num),
                ENNReal.toReal_ofReal (by positivity)]; positivity
            have hemp : dyadicAnnulusUbiquityUnion A ρ l u i₀ = ∅ := by
              ext y; simp only [mem_dyadicAnnulusUbiquityUnion_iff, Set.mem_empty_iff_false,
                iff_false, not_exists, not_and]
              intro q hql _; rw [Subsingleton.eq_zero q, norm_zero] at hql
              linarith [Nat.cast_nonneg (α := ℝ) (l i₀)]
            have hle := hi₀ i₀ le_rfl; rw [hemp, inter_empty, measureReal_empty] at hle; linarith
          · exact hn_pos
        have htend : Tendsto (fun k : ℕ ↦ ψ ((k : ℝ) + 1)) atTop (𝓝 0) := by
          rw [Metric.tendsto_atTop]; intro ε hε
          obtain ⟨i_rho, hi_rho⟩ := eventually_atTop.mp (hρu_tend.eventually (gt_mem_nhds hε))
          let i₀ : ℕ := max (max I_reg I_lt) i_rho
          have hψ_i₀_lt : ψ (u i₀) < ε :=
            (not_le.mp (hI_lt i₀ (le_trans (le_max_right _ _) (le_max_left _ _)))).trans
              (hi_rho i₀ (le_max_right _ _))
          refine ⟨u i₀, fun k hk ↦ ?_⟩
          rw [Real.dist_eq, sub_zero, abs_of_pos (hψ.2 _ (by positivity))]
          have hle : (u i₀ : ℝ) ≤ (k : ℝ) + 1 := by
            have : u i₀ ≤ k + 1 := by omega
            exact_mod_cast this
          exact (hψ.1 (hu_pos i₀) ((hu_pos i₀).trans_le hle) hle).trans_lt hψ_i₀_lt
        exact hausdorffMeasure_psiApproximableSet_eq_of_torusMeasure_rpow_eq_one hm hn_pos A
          hψ hs_pos hs_lt_m htend htorus_tilde_set

end

end Papers.arxiv_2306_00847
