module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Yuling Yan, Yuxin Chen, Jianqing
   Fan, "Minimax-Optimal Reward-Agnostic Exploration in Reinforcement Learning",
   arXiv:2304.07278v2, https://arxiv.org/abs/2304.07278v2, DOI:
   https://doi.org/10.1287/moor.2024.0538. Original paper copyright (c) 2023–2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07278.OfflineRL
public import Papers.arxiv_2304_07278.FrankWolfe

import Papers.arxiv_2304_07278.CategoricalConcentration
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Transition-Tape Probability Space and Offline RL Concentration

This module formalizes the canonical transition-tape probability model, subsampled empirical
kernel, single-reward offline RL concentration, and reward-free uniform `‖V‖_∞ ≤ H` concentration
bounds from `arXiv:2304.07278`:

1. **Transition-tape probability space and coordinate-slice bound**:
   `Papers.arxiv_2304_07278.transitionTapeMeasure`,
   `Papers.arxiv_2304_07278.tapeEmpiricalKernel`,
   `Papers.arxiv_2304_07278.measureReal_transitionTapeMeasure_slice_le`, and
   `Papers.arxiv_2304_07278.lowerSampleBoundNat_schedule_spec`.
2. **Single-reward offline RL tape concentration (`lem:model-based-offline-prior`)**:
   `Papers.arxiv_2304_07278.measureReal_singleReward_tape_concentration_le` and
   `Papers.arxiv_2304_07278.measureReal_singleReward_pessimism_and_variance_le`.
3. **Reward-free uniform `‖V‖_∞ ≤ H` tape concentration (`lemma:reward-free-concentration`)**:
   `Papers.arxiv_2304_07278.measureReal_rewardFree_uniform_tape_concentration_le_half`,
   `Papers.arxiv_2304_07278.measureReal_rewardFree_uniform_tape_concentration_le`,
   `Papers.arxiv_2304_07278.rewardFree_pessimism_and_bellman_err_of_uniform_concentration`, and
   `Papers.arxiv_2304_07278.measureReal_rewardFree_all_rewards_pessimism_le`.
4. **Non-vacuity `[Nontrivial]` witness**:
   `Papers.arxiv_2304_07278.exists_nontrivial_offlineRL_witness`.

## Main declarations

- `Papers.arxiv_2304_07278.transitionTapeMeasure`,
  `Papers.arxiv_2304_07278.tapeEmpiricalKernel`,
  `Papers.arxiv_2304_07278.measureReal_transitionTapeMeasure_slice_le`,
  `Papers.arxiv_2304_07278.lowerSampleBoundNat_schedule_spec`,
  `Papers.arxiv_2304_07278.measureReal_singleReward_tape_concentration_le`,
  `Papers.arxiv_2304_07278.measureReal_singleReward_pessimism_and_variance_le`,
  `Papers.arxiv_2304_07278.measureReal_rewardFree_uniform_tape_concentration_le_half`,
  `Papers.arxiv_2304_07278.measureReal_rewardFree_uniform_tape_concentration_le`,
  `Papers.arxiv_2304_07278.rewardFree_pessimism_and_bellman_err_of_uniform_concentration`,
  `Papers.arxiv_2304_07278.measureReal_rewardFree_all_rewards_pessimism_le`,
  `Papers.arxiv_2304_07278.exists_nontrivial_offlineRL_witness`.

## Source correspondence

Source files in `arXiv:2304.07278`:

- `offline-algorithm.tex`:
  `transitionTapeMeasure`, `tapeEmpiricalKernel`.
- `analysis.tex`:
  `measureReal_singleReward_tape_concentration_le`,
  `measureReal_singleReward_pessimism_and_variance_le`.
- `analysis_free.tex`:
  `measureReal_rewardFree_uniform_tape_concentration_le_half`,
  `measureReal_rewardFree_uniform_tape_concentration_le`,
  `rewardFree_pessimism_and_bellman_err_of_uniform_concentration`,
  `measureReal_rewardFree_all_rewards_pessimism_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2304_07278

/-! ### 4. Transition-tape probability space and product-slice probability bound -/

section TransitionTapeModel

/-- Product probability measure on transition tapes `Z : Fin H → S → A → Fin K → S`, where each
entry `Z h s a i` is drawn independently from `(P h s a).toMeasure`. -/
def transitionTapeMeasure {H K : ℕ} {S A : Type*} [Fintype S] [Fintype A] [MeasurableSpace S]
    (P : Fin H → S → A → PMF S) : Measure (Fin H → S → A → Fin K → S) :=
  Measure.pi fun h ↦ Measure.pi fun s ↦ Measure.pi fun a ↦ Measure.pi fun _ : Fin K ↦
    (P h s a).toMeasure

/-- Definitional unfolding of `Papers.arxiv_2304_07278.transitionTapeMeasure`. -/
theorem transitionTapeMeasure_def {H K : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [MeasurableSpace S] (P : Fin H → S → A → PMF S) :
    transitionTapeMeasure (K := K) P =
      Measure.pi fun h ↦ Measure.pi fun s ↦ Measure.pi fun a ↦ Measure.pi fun _ : Fin K ↦
        (P h s a).toMeasure := by
  rfl

/-- `transitionTapeMeasure P` is a probability measure. -/
instance instIsProbabilityMeasureTransitionTapeMeasure {H K : ℕ} {S A : Type*}
    [Fintype S] [Fintype A] [MeasurableSpace S] (P : Fin H → S → A → PMF S) :
    IsProbabilityMeasure (transitionTapeMeasure (K := K) P) := by
  rw [transitionTapeMeasure_def]; infer_instance

/-- Empirical transition kernel extracted from the first `m h s a` samples (`m h s a ≤ K`) of a
transition tape `Z : Fin H → S → A → Fin K → S`. -/
def tapeEmpiricalKernel {H K : ℕ} {S A : Type*} [DecidableEq S]
    (m : Fin H → S → A → ℕ) (hm : ∀ h s a, m h s a ≤ K)
    (Z : Fin H → S → A → Fin K → S) (h : Fin H) (s : S) (a : A) : S → ℝ :=
  empiricalCatWeight (fun i : Fin (m h s a) ↦ Z h s a (Fin.castLE (hm h s a) i))

/-- Definitional unfolding of `Papers.arxiv_2304_07278.tapeEmpiricalKernel`. -/
theorem tapeEmpiricalKernel_def {H K : ℕ} {S A : Type*} [DecidableEq S]
    (m : Fin H → S → A → ℕ) (hm : ∀ h s a, m h s a ≤ K)
    (Z : Fin H → S → A → Fin K → S) (h : Fin H) (s : S) (a : A) :
    tapeEmpiricalKernel m hm Z h s a =
      empiricalCatWeight (fun i : Fin (m h s a) ↦ Z h s a (Fin.castLE (hm h s a) i)) := by
  rfl

theorem tapeEmpiricalKernel_nonneg {H K : ℕ} {S A : Type*} [DecidableEq S]
    (m : Fin H → S → A → ℕ) (hm : ∀ h s a, m h s a ≤ K)
    (Z : Fin H → S → A → Fin K → S) (h : Fin H) (s : S) (a : A) (s' : S) :
    0 ≤ tapeEmpiricalKernel m hm Z h s a s' := by
  rw [tapeEmpiricalKernel_def]; exact empiricalCatWeight_nonneg _ s'

theorem tapeEmpiricalKernel_eq_zero_of_eq_zero {H K : ℕ} {S A : Type*} [DecidableEq S]
    {m : Fin H → S → A → ℕ} (hm : ∀ h s a, m h s a ≤ K)
    (Z : Fin H → S → A → Fin K → S) {h : Fin H} {s : S} {a : A}
    (hm0 : m h s a = 0) (s' : S) :
    tapeEmpiricalKernel m hm Z h s a s' = 0 := by
  rw [tapeEmpiricalKernel_def, empiricalCatWeight_def]; simp [hm0]

theorem sum_tapeEmpiricalKernel {H K : ℕ} {S A : Type*} [Fintype S] [DecidableEq S]
    {m : Fin H → S → A → ℕ} (hm : ∀ h s a, m h s a ≤ K)
    (Z : Fin H → S → A → Fin K → S) {h : Fin H} {s : S} {a : A} (hm1 : 1 ≤ m h s a) :
    ∑ s' : S, tapeEmpiricalKernel m hm Z h s a s' = 1 := by
  rw [tapeEmpiricalKernel_def]; exact sum_empiricalCatWeight hm1 _

/-- `tapeEmpiricalKernel` satisfies the empirical kernel validity hypotheses of `offlineValue` for
every transition tape `Z`. -/
theorem tapeEmpiricalKernel_valid {H K : ℕ} {S A : Type*} [Fintype S] [DecidableEq S]
    (m : Fin H → S → A → ℕ) (hm : ∀ h s a, m h s a ≤ K)
    (Z : Fin H → S → A → Fin K → S) (h : Fin H) (s : S) (a : A) :
    (m h s a = 0 → ∀ s', tapeEmpiricalKernel m hm Z h s a s' = 0) ∧
      (1 ≤ m h s a →
        (∀ s', 0 ≤ tapeEmpiricalKernel m hm Z h s a s') ∧
          ∑ s', tapeEmpiricalKernel m hm Z h s a s' = 1) :=
  ⟨fun hm0 s' ↦ tapeEmpiricalKernel_eq_zero_of_eq_zero hm Z hm0 s',
    fun hm1 ↦ ⟨fun s' ↦ tapeEmpiricalKernel_nonneg m hm Z h s a s',
      sum_tapeEmpiricalKernel hm Z hm1⟩⟩

private lemma measureReal_pi_slice_le {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i₀ : ι) {E : Set (∀ i, α i)} (hE : MeasurableSet E) {p_fail : ℝ}
    (hslice : ∀ z : ∀ i, α i, (μ i₀).real {u : α i₀ | Function.update z i₀ u ∈ E} ≤ p_fail) :
    (Measure.pi μ).real E ≤ p_fail := by
  have hne : Nonempty (∀ i, α i) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have h0 := Measure.eq_zero_of_isEmpty (Measure.pi μ)
    have h1 : (Measure.pi μ) Set.univ = 1 := measure_univ
    simp [h0] at h1
  obtain ⟨z₀⟩ := hne
  have hp_nn : 0 ≤ p_fail := measureReal_nonneg.trans (hslice z₀)
  let e₁ := MeasurableEquiv.piEquivPiSubtypeProd α (fun i ↦ i = i₀)
  have mp₁ := measurePreserving_piEquivPiSubtypeProd μ (fun i ↦ i = i₀)
  let μ₁ := @Measure.pi {i : ι // i = i₀} (fun j ↦ α j.1) (Subtype.fintype (fun i ↦ i = i₀))
    _ (fun j ↦ μ j.1)
  let ν : Measure (∀ j : {i : ι // ¬ i = i₀}, α j.1) := Measure.pi fun j ↦ μ j.1
  have mp_eval : MeasurePreserving (fun w : ∀ j : {i : ι // i = i₀}, α j.1 ↦ w ⟨i₀, rfl⟩)
      μ₁ (μ i₀) :=
    @measurePreserving_eval {i : ι // i = i₀} (fun j ↦ α j.1) (Subtype.fintype (fun i ↦ i = i₀))
      _ (fun j ↦ μ j.1) _ ⟨i₀, rfl⟩
  have hpre : (Measure.pi μ) E = (μ₁.prod ν) (e₁.symm ⁻¹' E) := by
    rw [← mp₁.symm.map_eq, Measure.map_apply e₁.symm.measurable hE]
  have hprod : (μ₁.prod ν) (e₁.symm ⁻¹' E) =
      ∫⁻ r, μ₁ ((fun w ↦ (w, r)) ⁻¹' (e₁.symm ⁻¹' E)) ∂ν :=
    Measure.prod_apply_symm (e₁.symm.measurable hE)
  let liftU : α i₀ → ∀ j : {i : ι // i = i₀}, α j.1 := fun u j ↦ j.2.symm ▸ u
  have hlift_meas : Measurable liftU :=
    measurable_pi_iff.mpr fun ⟨_, hi⟩ ↦ by subst hi; exact measurable_id
  have h_upd : ∀ (r : ∀ j : {i : ι // ¬ i = i₀}, α j.1) (u₀ u : α i₀),
      e₁.symm (liftU u, r) = Function.update (e₁.symm (liftU u₀, r)) i₀ u := by
    intro r u₀ u; ext i
    by_cases hi : i = i₀
    · subst hi; simp [e₁, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, liftU]
    · simp [e₁, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hi]
  have h_le : (μ₁.prod ν) (e₁.symm ⁻¹' E) ≤ ENNReal.ofReal p_fail := by
    rw [hprod]
    have : IsProbabilityMeasure ν := Measure.pi.instIsProbabilityMeasure _
    refine (lintegral_mono fun r ↦ ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
    let T_r : Set (α i₀) := (fun u ↦ (liftU u, r)) ⁻¹' (e₁.symm ⁻¹' E)
    have hTr_meas : MeasurableSet T_r :=
      (hlift_meas.prodMk measurable_const) (e₁.symm.measurable hE)
    have hpre_eval : (fun w ↦ (w, r)) ⁻¹' (e₁.symm ⁻¹' E) =
        (fun w : ∀ j : {i : ι // i = i₀}, α j.1 ↦ w ⟨i₀, rfl⟩) ⁻¹' T_r := by
      ext w
      have hw : liftU (w ⟨i₀, rfl⟩) = w := by ext ⟨i, hi⟩; subst hi; rfl
      simp [T_r, hw]
    rw [hpre_eval, mp_eval.measure_preimage hTr_meas.nullMeasurableSet]
    by_cases hTr : T_r.Nonempty
    · obtain ⟨u₀, _⟩ := hTr
      have hT_eq : T_r = {u : α i₀ | Function.update (e₁.symm (liftU u₀, r)) i₀ u ∈ E} := by
        ext u; simp only [T_r, Set.mem_preimage, Set.mem_ofPred_eq, h_upd r u₀ u]
      rw [hT_eq, ← ofReal_measureReal (by finiteness)]
      exact ENNReal.ofReal_le_ofReal (hslice (e₁.symm (liftU u₀, r)))
    · rw [Set.not_nonempty_iff_eq_empty.mp hTr, measure_empty]; exact bot_le
  rw [measureReal_def, hpre]
  exact ENNReal.toReal_le_of_le_ofReal hp_nn h_le

/-- **Product-slice probability bound on `transitionTapeMeasure`**: if a random vector
`V : (Fin H → S → A → Fin K → S) → (S → ℝ)` is invariant under modifying coordinate `(h₀, s₀, a₀)`
of `Z` and every fixed vector `v` in `Set.range V` has slice failure probability at most `p_fail`,
then `{Z | Bad (Z h₀ s₀ a₀) (V Z)}` has `transitionTapeMeasure` probability at most `p_fail`. -/
theorem measureReal_transitionTapeMeasure_slice_le {H K : ℕ} {S A : Type*}
    [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (P : Fin H → S → A → PMF S) (h₀ : Fin H) (s₀ : S) (a₀ : A)
    {V : (Fin H → S → A → Fin K → S) → (S → ℝ)} {Bad : (Fin K → S) → (S → ℝ) → Prop}
    (hV_inv : ∀ (Z : Fin H → S → A → Fin K → S) (u : Fin K → S),
      V (Function.update Z h₀ (Function.update (Z h₀) s₀ (Function.update (Z h₀ s₀) a₀ u))) = V Z)
    {p_fail : ℝ}
    (hBad : ∀ v ∈ Set.range V,
      (Measure.pi fun _ : Fin K ↦ (P h₀ s₀ a₀).toMeasure).real {u | Bad u v} ≤ p_fail) :
    (transitionTapeMeasure (K := K) P).real {Z | Bad (Z h₀ s₀ a₀) (V Z)} ≤ p_fail := by
  let E : Set (Fin H → S → A → Fin K → S) := {Z | Bad (Z h₀ s₀ a₀) (V Z)}
  rw [transitionTapeMeasure_def]
  refine measureReal_pi_slice_le _ h₀ MeasurableSet.of_discrete fun Z ↦ ?_
  refine measureReal_pi_slice_le _ s₀ MeasurableSet.of_discrete fun f ↦ ?_
  refine measureReal_pi_slice_le _ a₀ MeasurableSet.of_discrete fun g ↦ ?_
  let Z₀ : Fin H → S → A → Fin K → S := Function.update Z h₀ (Function.update f s₀ g)
  have hupd_eq : ∀ u : Fin K → S,
      Function.update Z h₀ (Function.update f s₀ (Function.update g a₀ u)) =
        Function.update Z₀ h₀ (Function.update (Z₀ h₀) s₀ (Function.update (Z₀ h₀ s₀) a₀ u)) := by
    intro u
    have hZ₀_h : Z₀ h₀ = Function.update f s₀ g := Function.update_self h₀ _ Z
    have hZ₀_hs : Z₀ h₀ s₀ = g := by rw [hZ₀_h, Function.update_self]
    rw [hZ₀_hs, hZ₀_h, Function.update_idem, Function.update_idem]
  have hset_eq :
      {u : Fin K → S | Function.update Z h₀ (Function.update f s₀ (Function.update g a₀ u)) ∈ E} =
        {u : Fin K → S | Bad u (V Z₀)} := by
    ext u
    simp only [E, Set.mem_ofPred_eq, hupd_eq u, hV_inv Z₀ u, Function.update_self]
  change (Measure.pi fun _ : Fin K ↦ (P h₀ s₀ a₀).toMeasure).real
    {u : Fin K → S | Function.update Z h₀ (Function.update f s₀ (Function.update g a₀ u)) ∈ E} ≤
    p_fail
  rw [hset_eq]
  exact hBad (V Z₀) ⟨Z₀, rfl⟩

/-- Updating a transition tape `Z` at `(h₀, s₀, a₀)` leaves `offlineValue ... h₀.succ` completely
unchanged, because `h₀.succ` depends only on steps `k` with `h₀.val < k.val`. -/
theorem offlineValue_succ_tapeEmpiricalKernel_update {H K : ℕ} {S A : Type*}
    [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (m : Fin H → S → A → ℕ) (hm : ∀ h s a, m h s a ≤ K)
    (r : Fin H → S → A → ℝ) (αVar αLin : ℝ)
    (h₀ : Fin H) (s₀ : S) (a₀ : A) (Z : Fin H → S → A → Fin K → S) (u : Fin K → S) :
    offlineValue
        (tapeEmpiricalKernel m hm
          (Function.update Z h₀ (Function.update (Z h₀) s₀ (Function.update (Z h₀ s₀) a₀ u))))
        m r αVar αLin h₀.succ =
      offlineValue (tapeEmpiricalKernel m hm Z) m r αVar αLin h₀.succ := by
  refine offlineValue_succ_congr_of_lt (fun k hk ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hne : k ≠ h₀ := fun heq ↦ by subst heq; omega
  ext s a s'; simp [tapeEmpiricalKernel_def, Function.update_of_ne hne]

private lemma measureReal_forall_active_le {H K : ℕ} {S A Ω : Type*}
    [Fintype S] [Fintype A] [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Nhat : Fin H → S → A → ℕ}
    (hAct : (Finset.univ.filter (fun x : Fin H × S × A ↦ 1 ≤ Nhat x.1 x.2.1 x.2.2)).card ≤
      K * H / 4)
    {Good : Fin H → S → A → Ω → Prop} {c : ℝ} (hc : 0 ≤ c)
    (hBad : ∀ h s a, 1 ≤ Nhat h s a → μ.real {ω | ¬ Good h s a ω} ≤ c) :
    μ.real {ω | ¬ ∀ h s a, 1 ≤ Nhat h s a → Good h s a ω} ≤ ((K * H : ℝ) / 4) * c := by
  let sAct := Finset.univ.filter (fun x : Fin H × S × A ↦ 1 ≤ Nhat x.1 x.2.1 x.2.2)
  let BadAt : Fin H × S × A → Set Ω := fun x ↦ {ω | ¬ Good x.1 x.2.1 x.2.2 ω}
  have hcover : {ω | ¬ ∀ h s a, 1 ≤ Nhat h s a → Good h s a ω} ⊆ ⋃ x ∈ sAct, BadAt x := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, not_forall, exists_prop] at hω
    obtain ⟨h, s, a, hm1, hfail⟩ := hω
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (h, s, a), hm1⟩) hfail
  have hcard4 : (sAct.card : ℝ) ≤ (K * H : ℝ) / 4 := by
    have h4 : 4 * sAct.card ≤ K * H :=
      (Nat.mul_le_mul_left 4 hAct).trans (Nat.mul_div_le (K * H) 4)
    have h4r : (4 : ℝ) * (sAct.card : ℝ) ≤ (K * H : ℝ) := by exact_mod_cast h4
    linarith
  calc μ.real {ω | ¬ ∀ h s a, 1 ≤ Nhat h s a → Good h s a ω}
      ≤ μ.real (⋃ x ∈ sAct, BadAt x) := measureReal_mono hcover (measure_ne_top _ _)
    _ ≤ ∑ x ∈ sAct, μ.real (BadAt x) := measureReal_biUnion_finset_le sAct BadAt
    _ ≤ ∑ _x ∈ sAct, c := Finset.sum_le_sum fun x hx ↦ hBad _ _ _ (Finset.mem_filter.mp hx).2
    _ = (sAct.card : ℝ) * c := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((K * H : ℝ) / 4) * c := mul_le_mul_of_nonneg_right hcard4 hc

/-- **Schedule bridge from `lowerSampleBoundNat` to transition-tape concentration**: any occupancy
mixture `meanDHat : Fin H → S → A → ℝ` with `0 ≤ meanDHat` and step-wise sum `≤ 1` induces an
active sample-count schedule `lowerSampleBoundNat` satisfying all four structural preconditions
(`≤ K`, active count `≤ K * H / 4`, `12 ≤ K * H`, and `9 ≤ K * H`) of the single-reward and
reward-free transition-tape concentration theorems. -/
theorem lowerSampleBoundNat_schedule_spec {K N H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    (hH : 1 ≤ H) {ξ δ₀ : ℝ} (hξ : 0 ≤ ξ) (hδ₀0 : 0 < δ₀) (hδ₀1 : δ₀ < 1)
    {meanDHat : Fin H → S → A → ℝ} (hnn : ∀ h s a, 0 ≤ meanDHat h s a)
    (hsum : ∀ h : Fin H, (∑ s : S, ∑ a : A, meanDHat h s a) ≤ 1) :
    let Nhat : Fin H → S → A → ℕ := fun h s a ↦
      lowerSampleBoundNat K N ξ δ₀ H (Fintype.card S) (Fintype.card A) (meanDHat h s a)
    (∀ h s a, Nhat h s a ≤ K) ∧
      (Finset.univ.filter (fun x : Fin H × S × A ↦ 1 ≤ Nhat x.1 x.2.1 x.2.2)).card ≤ K * H / 4 ∧
      (2 ≤ Fintype.card S → ∀ h s a, 1 ≤ Nhat h s a → 12 ≤ K * H) ∧
      (2 ≤ Fintype.card S → ∀ h s a, 1 ≤ Nhat h s a → 9 ≤ K * H) := by
  intro Nhat
  have hm_le_one : ∀ h s a, meanDHat h s a ≤ 1 := fun h s a ↦
    (Finset.single_le_sum (fun a' _ ↦ hnn h s a') (Finset.mem_univ a)).trans
      ((Finset.single_le_sum (fun s' _ ↦ Finset.sum_nonneg fun a' _ ↦ hnn h s' a')
        (Finset.mem_univ s)).trans (hsum h))
  have h12 : 2 ≤ Fintype.card S → ∀ h s a, 1 ≤ Nhat h s a → 12 ≤ K * H := by
    intro hS2 h s a h1
    have hA1 : 1 ≤ Fintype.card A := Fintype.card_pos_iff.mpr ⟨a⟩
    have hHSA2 : 2 ≤ H * Fintype.card S * Fintype.card A :=
      calc 2 = 1 * 2 * 1 := by ring
        _ ≤ H * Fintype.card S * Fintype.card A := Nat.mul_le_mul (Nat.mul_le_mul hH hS2) hA1
    have h12K := twelve_le_of_one_le_lowerSampleBoundNat hHSA2 hξ hδ₀0 hδ₀1 (hm_le_one h s a) h1
    calc 12 ≤ K := h12K
      _ = K * 1 := (Nat.mul_one K).symm
      _ ≤ K * H := Nat.mul_le_mul_left K hH
  refine ⟨fun h s a ↦ ?_, ?_, h12, fun hS2 h s a h1 ↦ (by decide : 9 ≤ 12).trans (h12 hS2 h s a h1)⟩
  · have hHSA1 : 1 ≤ H * Fintype.card S * Fintype.card A :=
      Nat.mul_pos (Nat.mul_pos hH (Fintype.card_pos_iff.mpr ⟨s⟩)) (Fintype.card_pos_iff.mpr ⟨a⟩)
    have hle := lowerSampleBoundReal_le_mul (K := K) (N := N) hξ hδ₀0 hδ₀1.le hHSA1 (meanDHat h s a)
    have hK : max ((K : ℝ) / 4 * meanDHat h s a) 0 ≤ (K : ℝ) := by
      refine max_le ?_ (Nat.cast_nonneg K)
      calc (K : ℝ) / 4 * meanDHat h s a ≤ (K : ℝ) / 4 * 1 :=
            mul_le_mul_of_nonneg_left (hm_le_one h s a) (by positivity)
        _ ≤ (K : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) K]
    dsimp only [Nhat]; rw [lowerSampleBoundNat_def]
    exact Nat.floor_le_of_le (hle.trans hK)
  · by_cases hSA : 1 ≤ Fintype.card S ∧ 1 ≤ Fintype.card A
    · exact card_activeTriples_le hξ hδ₀0 hδ₀1.le
        (Nat.mul_pos (Nat.mul_pos hH hSA.1) hSA.2) hnn hsum
    · have hcard0 : Fintype.card (Fin H × S × A) = 0 := by
        simp only [Fintype.card_prod, Fintype.card_fin]
        rcases not_and_or.mp hSA with hS0 | hA0
        · have : Fintype.card S = 0 := by omega
          simp [this]
        · have : Fintype.card A = 0 := by omega
          simp [this]
      have hle := Finset.card_filter_le (Finset.univ : Finset (Fin H × S × A))
        (fun x ↦ 1 ≤ Nhat x.1 x.2.1 x.2.2)
      rw [Finset.card_univ, hcard0] at hle; omega

end TransitionTapeModel

/-! ### 5. Single-reward offline transition-tape concentration -/

section SingleRewardConcentration

private lemma singleReward_slice_prob_le {K m H : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (s₀ : S) (hm1 : 1 ≤ m) (hmK : m ≤ K) (hH : 1 ≤ H)
    (hKH12 : 2 ≤ Fintype.card S → 12 ≤ K * H)
    {δ cb : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hcb : 10 ≤ cb) (p : PMF S)
    {v : S → ℝ} (hv : ∀ s', 0 ≤ v s' ∧ v s' ≤ (H : ℝ)) :
    let L : ℝ := Real.log ((K * H : ℝ) / δ)
    let ew := fun u : Fin K → S ↦ empiricalCatWeight (fun i : Fin m ↦ u (Fin.castLE hmK i))
    let pw : S → ℝ := fun s' ↦ (p s').toReal
    (Measure.pi fun _ : Fin K ↦ p.toMeasure).real {u : Fin K → S |
      ¬ (|weightMean (ew u) v - weightMean pw v| ≤
          bernsteinPenalty (cb * L) (cb * (H : ℝ) * L) (H : ℝ) m (weightVariance (ew u) v) ∧
        weightVariance (ew u) v ≤
          2 * weightVariance pw v + 5 * (H : ℝ) ^ 2 * L / (m : ℝ))} ≤
      4 * δ / (K * H : ℝ) := by
  intro L ew pw
  let μU : Measure (Fin K → S) := Measure.pi fun _ : Fin K ↦ p.toMeasure
  set Fail : Set (Fin K → S) := {u : Fin K → S |
    ¬ (|weightMean (ew u) v - weightMean pw v| ≤
        bernsteinPenalty (cb * L) (cb * (H : ℝ) * L) (H : ℝ) m (weightVariance (ew u) v) ∧
      weightVariance (ew u) v ≤
        2 * weightVariance pw v + 5 * (H : ℝ) ^ 2 * L / (m : ℝ))}
  have hK_pos : 0 < K := lt_of_lt_of_le (by omega) hmK
  have hKH_pos : (0 : ℝ) < (K * H : ℝ) := by exact_mod_cast Nat.mul_pos hK_pos hH
  have hKH1 : (1 : ℝ) ≤ (K * H : ℝ) := by exact_mod_cast Nat.mul_pos hK_pos hH
  have hL_pos : 0 < L := Real.log_pos ((one_lt_div hδ0).mpr (hδ1.trans_le hKH1))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  by_cases hS2 : 2 ≤ Fintype.card S
  · have h12 : (12 : ℝ) ≤ (K * H : ℝ) := by exact_mod_cast hKH12 hS2
    let X : Fin m → (Fin K → S) → S := fun i u ↦ u (Fin.castLE hmK i)
    have hX_meas : ∀ i : Fin m, Measurable (X i) := fun _ ↦ measurable_pi_apply _
    have hX_indep : iIndepFun X μU :=
      (iIndepFun_pi (fun _ : Fin K ↦ aemeasurable_id)).precomp (Fin.castLE_injective hmK)
    have hX_p : ∀ i : Fin m, ∀ s' : S, μU.real {u | X i u = s'} = (p s').toReal := fun i s' ↦
      measureReal_eq_pmf_toReal_of_map_eq (hX_meas i)
        (measurePreserving_eval (fun _ : Fin K ↦ p.toMeasure) (Fin.castLE hmK i)).map_eq s'
    let δ₁ : ℝ := 2 * δ / (K * H : ℝ)
    have hδ₁_pos : 0 < δ₁ := by positivity
    have hδ₁_le_one : δ₁ ≤ 1 := by dsimp only [δ₁]; rw [div_le_one hKH_pos]; linarith
    have hlog_δ₁ : Real.log (4 / δ₁) ≤ 2 * L := by
      have h4_eq : 4 / δ₁ = 2 * ((K * H : ℝ) / δ) := by
        dsimp only [δ₁]; field_simp [hKH_pos.ne', hδ0.ne']; ring
      have h2_le : (2 : ℝ) ≤ (K * H : ℝ) / δ := by
        linarith [le_div_self hKH_pos.le hδ0 hδ1.le]
      rw [h4_eq, Real.log_mul two_pos.ne' (div_pos hKH_pos hδ0).ne']
      linarith [Real.log_le_log two_pos h2_le]
    let BadM : Set (Fin K → S) := {u |
      √(4 * weightVariance (ew u) v * Real.log (4 / δ₁) / (m : ℝ)) +
        5 * (H : ℝ) * Real.log (4 / δ₁) / (m : ℝ) < |weightMean (ew u) v - weightMean pw v|}
    let BadV : Set (Fin K → S) := {u |
      2 * weightVariance pw v + (5 / 6) * (H : ℝ) ^ 2 * L / (m : ℝ) < weightVariance (ew u) v}
    have hBadM_le : μU.real BadM ≤ δ₁ :=
      iIndepFun.measureReal_abs_weightMean_sub_gt_empiricalBernstein_le hm1 hX_meas hX_indep hX_p
        (Nat.cast_nonneg H) hv hδ₁_pos hδ₁_le_one
    have hBadV_le : μU.real BadV ≤ δ / (K * H : ℝ) := by
      have h := iIndepFun.measureReal_weightVariance_gt_le hm1 hX_meas hX_indep hX_p
        (Nat.cast_nonneg H) hv hL_pos.le
      have hexp : Real.exp (-L) = δ / (K * H : ℝ) := by
        dsimp only [L]; rw [Real.exp_neg, Real.exp_log (div_pos hKH_pos hδ0), inv_div]
      rwa [hexp] at h
    have hsub : Fail ⊆ BadM ∪ BadV := by
      intro u hu
      simp only [Fail, Set.mem_ofPred_eq, not_and_or, not_le] at hu
      rcases hu with huM | huV
      · left
        simp only [BadM, Set.mem_ofPred_eq]
        have hunclip : √(cb * L / (m : ℝ) * weightVariance (ew u) v) +
            cb * (H : ℝ) * L / (m : ℝ) < |weightMean (ew u) v - weightMean pw v| := by
          by_contra! hle
          exact huM.not_ge (abs_weightMean_sub_le_bernsteinPenalty
            (fun s' ↦ empiricalCatWeight_nonneg _ s') (sum_empiricalCatWeight hm1 _)
            (fun _ ↦ ENNReal.toReal_nonneg) (PMF.sum_toReal_eq_one p) hv hm1 hle)
        have hvar_nn : 0 ≤ weightVariance (ew u) v :=
          weightVariance_nonneg (fun s' ↦ empiricalCatWeight_nonneg _ s') v
        have hsqrt_le : √(4 * weightVariance (ew u) v * Real.log (4 / δ₁) / (m : ℝ)) ≤
            √(cb * L / (m : ℝ) * weightVariance (ew u) v) := by
          refine Real.sqrt_le_sqrt ?_
          have h1 : 4 * weightVariance (ew u) v * Real.log (4 / δ₁) ≤
              4 * weightVariance (ew u) v * (2 * L) :=
            mul_le_mul_of_nonneg_left hlog_δ₁ (by positivity)
          have h2 : 8 * (L * weightVariance (ew u) v) ≤ cb * (L * weightVariance (ew u) v) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          calc 4 * weightVariance (ew u) v * Real.log (4 / δ₁) / (m : ℝ)
              ≤ (cb * L * weightVariance (ew u) v) / (m : ℝ) :=
                div_le_div_of_nonneg_right (by linarith) hm_pos.le
            _ = cb * L / (m : ℝ) * weightVariance (ew u) v := by ring
        have hlin_le : 5 * (H : ℝ) * Real.log (4 / δ₁) / (m : ℝ) ≤
            cb * (H : ℝ) * L / (m : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hm_pos.le
          have h1 : 5 * (H : ℝ) * Real.log (4 / δ₁) ≤ 5 * (H : ℝ) * (2 * L) :=
            mul_le_mul_of_nonneg_left hlog_δ₁ (by positivity)
          have h2 : 10 * ((H : ℝ) * L) ≤ cb * ((H : ℝ) * L) :=
            mul_le_mul_of_nonneg_right hcb (by positivity)
          linarith
        linarith
      · right
        simp only [BadV, Set.mem_ofPred_eq]
        have h56 : (5 / 6 : ℝ) * (H : ℝ) ^ 2 * L / (m : ℝ) ≤
            5 * (H : ℝ) ^ 2 * L / (m : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hm_pos.le
          have : 0 ≤ (H : ℝ) ^ 2 * L := by positivity
          linarith
        linarith
    calc μU.real Fail ≤ μU.real (BadM ∪ BadV) := measureReal_mono hsub
      _ ≤ μU.real BadM + μU.real BadV := measureReal_union_le _ _
      _ ≤ δ₁ + δ / (K * H : ℝ) := add_le_add hBadM_le hBadV_le
      _ ≤ 4 * δ / (K * H : ℝ) := by
          dsimp only [δ₁]
          have hq : 0 ≤ δ / (K * H : ℝ) := by positivity
          have h3 : 2 * δ / (K * H : ℝ) + δ / (K * H : ℝ) = 3 * (δ / (K * H : ℝ)) := by ring
          have h4 : 4 * δ / (K * H : ℝ) = 4 * (δ / (K * H : ℝ)) := by ring
          linarith
  · have : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hempty : Fail = ∅ := by
      ext u
      simp only [Fail, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      have hv_const : v = fun _ ↦ v s₀ := funext fun s' ↦ congrArg v (Subsingleton.elim s' s₀)
      have hew_sum : ∑ s' : S, ew u s' = 1 := sum_empiricalCatWeight hm1 _
      have hpw_sum : ∑ s' : S, pw s' = 1 := PMF.sum_toReal_eq_one p
      have hmean_eq : weightMean (ew u) v - weightMean pw v = 0 := by
        rw [hv_const, weightMean_def, weightMean_def, ← Finset.sum_mul, ← Finset.sum_mul,
          hew_sum, hpw_sum]; ring
      rw [hmean_eq, abs_zero,
        show weightVariance (ew u) v = 0 from hv_const ▸ weightVariance_const _ (v s₀) hew_sum,
        show weightVariance pw v = 0 from hv_const ▸ weightVariance_const _ (v s₀) hpw_sum]
      exact ⟨bernsteinPenalty_nonneg (Nat.cast_nonneg H) (by positivity) _ _ _, by positivity⟩
    rw [hempty, measureReal_empty]; positivity

/-- **Single-reward offline transition-tape concentration**: for `1 ≤ H`, `1 ≤ K`, `0 < δ < 1`,
any active sample-count schedule `Nhat ≤ K` with at most `K * H / 4` active triples (`1 ≤ Nhat`)
and `12 ≤ K * H` when `2 ≤ |S|` and `1 ≤ Nhat`, `10 ≤ cb`, and unit reward `r ∈ [0, 1]`, the
empirical transition kernel `Phat Z = tapeEmpiricalKernel Nhat hNhat Z` and backward-induction
value `Vhat Z` satisfy empirical Bernstein mean concentration and empirical-to-population variance
control simultaneously across all active triples outside an event of probability at most `δ`. -/
theorem measureReal_singleReward_tape_concentration_le {H K : ℕ} {S A : Type*}
    [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (hH : 1 ≤ H) (hK : 1 ≤ K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {Nhat : Fin H → S → A → ℕ} (hNhat : ∀ h s a, Nhat h s a ≤ K)
    (hAct : (Finset.univ.filter (fun x : Fin H × S × A ↦ 1 ≤ Nhat x.1 x.2.1 x.2.2)).card ≤
      K * H / 4)
    (hKH12 : 2 ≤ Fintype.card S → ∀ h s a, 1 ≤ Nhat h s a → 12 ≤ K * H)
    {cb : ℝ} (hcb : 10 ≤ cb)
    {r : Fin H → S → A → ℝ} (hr : ∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1)
    (P : Fin H → S → A → PMF S) :
    let L : ℝ := Real.log ((K * H : ℝ) / δ)
    let Phat := tapeEmpiricalKernel Nhat hNhat
    let Vhat := fun Z ↦ offlineValue (Phat Z) Nhat r (cb * L) (cb * (H : ℝ) * L)
    (transitionTapeMeasure (K := K) P).real {Z | ¬ (∀ (h : Fin H) (s : S) (a : A),
      1 ≤ Nhat h s a →
        |weightMean (Phat Z h s a) (Vhat Z h.succ) -
          weightMean (fun s' ↦ (P h s a s').toReal) (Vhat Z h.succ)| ≤
            offlinePenalty (Phat Z) Nhat r (cb * L) (cb * (H : ℝ) * L) h s a ∧
        weightVariance (Phat Z h s a) (Vhat Z h.succ) ≤
          2 * weightVariance (fun s' ↦ (P h s a s').toReal) (Vhat Z h.succ) +
            5 * (H : ℝ) ^ 2 * L / (Nhat h s a : ℝ))} ≤ δ := by
  intro L Phat Vhat
  classical
  have hKH_pos : (0 : ℝ) < (K * H : ℝ) := by exact_mod_cast Nat.mul_pos hK hH
  have hKH1 : (1 : ℝ) ≤ (K * H : ℝ) := by exact_mod_cast Nat.mul_pos hK hH
  have hL_pos : 0 < L := Real.log_pos ((one_lt_div hδ0).mpr (hδ1.trans_le hKH1))
  have hLin_nn : 0 ≤ cb * (H : ℝ) * L := by positivity
  have hVhat_mem : ∀ Z (h : Fin H) (s' : S),
      0 ≤ Vhat Z h.succ s' ∧ Vhat Z h.succ s' ≤ (H : ℝ) := fun Z h s' ↦
    ⟨offlineValue_nonneg _ _ _ _ _ _ _,
      offlineValue_le_horizon hr hLin_nn (tapeEmpiricalKernel_valid Nhat hNhat Z) h.succ s'⟩
  refine (measureReal_forall_active_le hAct (c := 4 * δ / (K * H : ℝ)) (by positivity)
    fun h s a hm1 ↦ ?_).trans_eq (by field_simp [hKH_pos.ne'])
  let BadSlice : (Fin K → S) → (S → ℝ) → Prop := fun u v ↦
    ¬ (|weightMean (empiricalCatWeight (fun i : Fin (Nhat h s a) ↦
            u (Fin.castLE (hNhat h s a) i))) v -
          weightMean (fun s' ↦ (P h s a s').toReal) v| ≤
        bernsteinPenalty (cb * L) (cb * (H : ℝ) * L) (H : ℝ) (Nhat h s a)
          (weightVariance (empiricalCatWeight (fun i : Fin (Nhat h s a) ↦
            u (Fin.castLE (hNhat h s a) i))) v) ∧
      weightVariance (empiricalCatWeight (fun i : Fin (Nhat h s a) ↦
            u (Fin.castLE (hNhat h s a) i))) v ≤
        2 * weightVariance (fun s' ↦ (P h s a s').toReal) v +
          5 * (H : ℝ) ^ 2 * L / (Nhat h s a : ℝ))
  simp only [offlinePenalty_def, Phat, tapeEmpiricalKernel_def]
  change (transitionTapeMeasure (K := K) P).real {Z | BadSlice (Z h s a) (Vhat Z h.succ)} ≤ _
  refine measureReal_transitionTapeMeasure_slice_le P h s a
    (offlineValue_succ_tapeEmpiricalKernel_update Nhat hNhat r (cb * L) (cb * (H : ℝ) * L) h s a)
    fun v hv_range ↦ ?_
  rcases hv_range with ⟨Z₀, rfl⟩
  exact singleReward_slice_prob_le s hm1 (hNhat h s a) hH
    (fun hS2 ↦ hKH12 hS2 h s a hm1) hδ0 hδ1 hcb (P h s a) (hVhat_mem Z₀ h)

/-- **Single-reward VI-LCB high-probability pessimism, Bellman error, and variance bound**:
under the hypotheses of `measureReal_singleReward_tape_concentration_le`, outside an event of
`transitionTapeMeasure` probability at most `δ`, EVERY `(h, s, a)` (both `Nhat = 0` and `1 ≤ Nhat`)
satisfies pointwise Q-pessimism, V-pessimism at `offlinePolicy`, and the `≤ 2 * offlinePenalty`
upper Bellman error bound, while every active `(h, s, a)` (`1 ≤ Nhat h s a`) also satisfies the
empirical-to-population variance bound. -/
theorem measureReal_singleReward_pessimism_and_variance_le {H K : ℕ} {S A : Type*}
    [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (hH : 1 ≤ H) (hK : 1 ≤ K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {Nhat : Fin H → S → A → ℕ} (hNhat : ∀ h s a, Nhat h s a ≤ K)
    (hAct : (Finset.univ.filter (fun x : Fin H × S × A ↦ 1 ≤ Nhat x.1 x.2.1 x.2.2)).card ≤
      K * H / 4)
    (hKH12 : 2 ≤ Fintype.card S → ∀ h s a, 1 ≤ Nhat h s a → 12 ≤ K * H)
    {cb : ℝ} (hcb : 10 ≤ cb)
    {r : Fin H → S → A → ℝ} (hr : ∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1)
    (P : Fin H → S → A → PMF S) :
    let L : ℝ := Real.log ((K * H : ℝ) / δ)
    let αVar : ℝ := cb * L
    let αLin : ℝ := cb * (H : ℝ) * L
    let Phat := tapeEmpiricalKernel Nhat hNhat
    let Vhat := fun Z ↦ offlineValue (Phat Z) Nhat r αVar αLin
    let πhat := fun Z ↦ offlinePolicy (Phat Z) Nhat r αVar αLin
    (transitionTapeMeasure (K := K) P).real {Z | ¬ (
      (∀ (h : Fin H) (s : S) (a : A),
        offlineQValue (Phat Z) Nhat r αVar αLin h s a ≤
          r h s a + weightMean (fun s' ↦ (P h s a s').toReal) (Vhat Z h.succ) ∧
        Vhat Z h.castSucc s ≤
          r h s (πhat Z h s) +
            weightMean (fun s' ↦ (P h s (πhat Z h s) s').toReal) (Vhat Z h.succ) ∧
        r h s a + weightMean (fun s' ↦ (P h s a s').toReal) (Vhat Z h.succ) -
            offlineQValue (Phat Z) Nhat r αVar αLin h s a ≤
          2 * offlinePenalty (Phat Z) Nhat r αVar αLin h s a) ∧
      (∀ (h : Fin H) (s : S) (a : A), 1 ≤ Nhat h s a →
        weightVariance (Phat Z h s a) (Vhat Z h.succ) ≤
          2 * weightVariance (fun s' ↦ (P h s a s').toReal) (Vhat Z h.succ) +
            5 * (H : ℝ) ^ 2 * L / (Nhat h s a : ℝ)))} ≤ δ := by
  intro L αVar αLin Phat Vhat πhat
  have hKH1 : (1 : ℝ) ≤ (K * H : ℝ) := by exact_mod_cast Nat.mul_pos hK hH
  have hL_pos : 0 < L := Real.log_pos ((one_lt_div hδ0).mpr (hδ1.trans_le hKH1))
  have hLin_nn : 0 ≤ αLin := by dsimp only [αLin]; positivity
  have hmain := measureReal_singleReward_tape_concentration_le hH hK hδ0 hδ1 hNhat hAct hKH12 hcb
    hr P
  refine (measureReal_mono (fun Z hZ ↦ ?_) (measure_ne_top _ _)).trans hmain
  intro hgood
  simp only [Set.mem_ofPred_eq] at hZ hgood
  refine hZ ⟨fun h s a ↦ ?_, fun h s a hm1 ↦ (hgood h s a hm1).2⟩
  have hval := tapeEmpiricalKernel_valid Nhat hNhat Z
  have hV_le : ∀ s', Vhat Z h.succ s' ≤ (H : ℝ) := offlineValue_le_horizon hr hLin_nn hval h.succ
  have hQ_pess : ∀ a' : A, offlineQValue (Phat Z) Nhat r αVar αLin h s a' ≤
      r h s a' + weightMean (fun s' ↦ (P h s a' s').toReal) (Vhat Z h.succ) := fun a' ↦
    offlineQValue_le_bellman_of_penalty_bound (hr h s a').1 (hval h s a').1
      fun hm1 ↦ (hgood h s a' hm1).1
  refine ⟨hQ_pess a, ?_,
    bellman_sub_offlineQValue_le_two_mul_offlinePenalty_of_penalty_bound (hr h s a).2
      hV_le fun hm1 ↦ (hgood h s a hm1).1⟩
  dsimp only [Vhat, πhat]
  rw [← offlineQValue_offlinePolicy_eq_offlineValue]
  exact hQ_pess (offlinePolicy (Phat Z) Nhat r αVar αLin h s)

end SingleRewardConcentration

/-! ### 6. Reward-free uniform `‖V‖_∞ ≤ H` transition-tape concentration -/

section RewardFreeConcentration

/-- **Sharper `δ / 2` reward-free uniform `‖V‖_∞ ≤ H` transition-tape concentration**:
for `1 ≤ H`, `1 ≤ K`, `0 < δ < 1`, active sample counts `Nhat ≤ K` with at most `K * H / 4` active
triples and `9 ≤ K * H` when `2 ≤ |S|` and `1 ≤ Nhat`, outside an event of probability at most
`δ / 2` under `transitionTapeMeasure P`, simultaneously for ALL `(h, s, a)` with `1 ≤ Nhat h s a`
and ALL `V : S → ℝ` with `‖V‖_∞ ≤ H`:
- `|weightMean (Phat Z h s a) V - weightMean p V| ≤
    √(48 * |S| / Nhat * weightVariance (Phat Z h s a) V * L) + 64 * H * |S| / Nhat * L`,
- `weightVariance (Phat Z h s a) V ≤ 8 * weightVariance p V + 10 * H ^ 2 * |S| / Nhat * L`. -/
theorem measureReal_rewardFree_uniform_tape_concentration_le_half {H K : ℕ} {S A : Type*}
    [Fintype S] [Fintype A] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (hH : 1 ≤ H) (hK : 1 ≤ K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {Nhat : Fin H → S → A → ℕ} (hNhat : ∀ h s a, Nhat h s a ≤ K)
    (hAct : (Finset.univ.filter (fun x : Fin H × S × A ↦ 1 ≤ Nhat x.1 x.2.1 x.2.2)).card ≤
      K * H / 4)
    (hKH9 : 2 ≤ Fintype.card S → ∀ h s a, 1 ≤ Nhat h s a → 9 ≤ K * H)
    (P : Fin H → S → A → PMF S) :
    let L : ℝ := Real.log ((K * H : ℝ) / δ)
    let Phat := tapeEmpiricalKernel Nhat hNhat
    (transitionTapeMeasure (K := K) P).real {Z | ¬ (∀ (h : Fin H) (s : S) (a : A),
      1 ≤ Nhat h s a → ∀ V : S → ℝ, (∀ s', |V s'| ≤ (H : ℝ)) →
        |weightMean (Phat Z h s a) V - weightMean (fun s' ↦ (P h s a s').toReal) V| ≤
            √(48 * (Fintype.card S : ℝ) / (Nhat h s a : ℝ) *
              weightVariance (Phat Z h s a) V * L) +
            64 * (H : ℝ) * (Fintype.card S : ℝ) / (Nhat h s a : ℝ) * L ∧
        weightVariance (Phat Z h s a) V ≤
          8 * weightVariance (fun s' ↦ (P h s a s').toReal) V +
            10 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) / (Nhat h s a : ℝ) * L)} ≤ δ / 2 := by
  intro L Phat
  classical
  have hKH_pos : (0 : ℝ) < (K * H : ℝ) := by exact_mod_cast Nat.mul_pos hK hH
  refine (measureReal_forall_active_le hAct (c := 2 * δ / (K * H : ℝ)) (by positivity)
    fun h s a hm1 ↦ ?_).trans_eq (by field_simp [hKH_pos.ne']; ring)
  have : Nonempty S := ⟨s⟩
  let μU : Measure (Fin K → S) := Measure.pi fun _ : Fin K ↦ (P h s a).toMeasure
  let X : Fin (Nhat h s a) → (Fin K → S) → S := fun i u ↦ u (Fin.castLE (hNhat h s a) i)
  have hX_meas : ∀ i : Fin (Nhat h s a), Measurable (X i) := fun _ ↦ measurable_pi_apply _
  have hX_indep : iIndepFun X μU :=
    (iIndepFun_pi (fun _ : Fin K ↦ aemeasurable_id)).precomp (Fin.castLE_injective (hNhat h s a))
  have hX_p : ∀ i : Fin (Nhat h s a), ∀ s' : S,
      μU.real {u | X i u = s'} = (P h s a s').toReal := fun i s' ↦
    measureReal_eq_pmf_toReal_of_map_eq (hX_meas i)
      (measurePreserving_eval (fun _ : Fin K ↦ (P h s a).toMeasure)
        (Fin.castLE (hNhat h s a) i)).map_eq s'
  let BadU : (Fin K → S) → (S → ℝ) → Prop := fun u _ ↦
    ¬ (∀ V : S → ℝ, (∀ s', |V s'| ≤ (H : ℝ)) →
        |weightMean (empiricalCatWeight (fun i ↦ X i u)) V -
            weightMean (fun s' ↦ (P h s a s').toReal) V| ≤
          √(48 * (Fintype.card S : ℝ) / (Nhat h s a : ℝ) *
              weightVariance (empiricalCatWeight (fun i ↦ X i u)) V * L) +
            64 * (H : ℝ) * (Fintype.card S : ℝ) / (Nhat h s a : ℝ) * L ∧
        weightVariance (empiricalCatWeight (fun i ↦ X i u)) V ≤
          8 * weightVariance (fun s' ↦ (P h s a s').toReal) V +
            10 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) / (Nhat h s a : ℝ) * L)
  change (transitionTapeMeasure (K := K) P).real {Z | BadU (Z h s a) ((fun _ _ ↦ 0) Z)} ≤ _
  refine measureReal_transitionTapeMeasure_slice_le P h s a (fun _ _ ↦ rfl) fun _ _ ↦ ?_
  exact iIndepFun.measureReal_uniform_linf_concentration_le hm1 (hNhat h s a) hH
    (fun hS2 ↦ hKH9 hS2 h s a hm1) hX_meas hX_indep
    hX_p (Nat.cast_nonneg H) hδ0 hδ1

/-- **Reward-free uniform `‖V‖_∞ ≤ H` transition-tape concentration (`≤ δ` form)**:
outside an event of probability at most `δ` under `transitionTapeMeasure P`, the `48, 64, 8, 10`
uniform concentration bounds hold simultaneously across all active `(h, s, a)` and all `V : S → ℝ`
with `‖V‖_∞ ≤ H`. -/
theorem measureReal_rewardFree_uniform_tape_concentration_le {H K : ℕ} {S A : Type*}
    [Fintype S] [Fintype A] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (hH : 1 ≤ H) (hK : 1 ≤ K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {Nhat : Fin H → S → A → ℕ} (hNhat : ∀ h s a, Nhat h s a ≤ K)
    (hAct : (Finset.univ.filter (fun x : Fin H × S × A ↦ 1 ≤ Nhat x.1 x.2.1 x.2.2)).card ≤
      K * H / 4)
    (hKH9 : 2 ≤ Fintype.card S → ∀ h s a, 1 ≤ Nhat h s a → 9 ≤ K * H)
    (P : Fin H → S → A → PMF S) :
    let L : ℝ := Real.log ((K * H : ℝ) / δ)
    let Phat := tapeEmpiricalKernel Nhat hNhat
    (transitionTapeMeasure (K := K) P).real {Z | ¬ (∀ (h : Fin H) (s : S) (a : A),
      1 ≤ Nhat h s a → ∀ V : S → ℝ, (∀ s', |V s'| ≤ (H : ℝ)) →
        |weightMean (Phat Z h s a) V - weightMean (fun s' ↦ (P h s a s').toReal) V| ≤
            √(48 * (Fintype.card S : ℝ) / (Nhat h s a : ℝ) *
              weightVariance (Phat Z h s a) V * L) +
            64 * (H : ℝ) * (Fintype.card S : ℝ) / (Nhat h s a : ℝ) * L ∧
        weightVariance (Phat Z h s a) V ≤
          8 * weightVariance (fun s' ↦ (P h s a s').toReal) V +
            10 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) / (Nhat h s a : ℝ) * L)} ≤ δ :=
  (measureReal_rewardFree_uniform_tape_concentration_le_half hH hK hδ0 hδ1 hNhat hAct hKH9
    P).trans (by linarith)

/-- **Deterministic all-reward transfer on the uniform concentration event**: whenever `Z` satisfies
the uniform `‖V‖_∞ ≤ H` concentration event (`0 ≤ L`, `64 ≤ cb`), EVERY unit reward function
`r : Fin H → S → A → ℝ` (`0 ≤ r ≤ 1`) simultaneously enjoys pointwise Q-pessimism, V-pessimism
along `offlinePolicy`, and the `≤ 2 * offlinePenalty` upper Bellman error bound at ALL `(h, s, a)`
(both `Nhat = 0` and `1 ≤ Nhat`), plus empirical-to-population variance control at active triples.
-/
theorem rewardFree_pessimism_and_bellman_err_of_uniform_concentration {H K : ℕ} {S A : Type*}
    [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S]
    {Nhat : Fin H → S → A → ℕ} (hNhat : ∀ h s a, Nhat h s a ≤ K)
    (P : Fin H → S → A → PMF S) {L cb : ℝ} (hL : 0 ≤ L) (hcb : 64 ≤ cb)
    {Z : Fin H → S → A → Fin K → S}
    (hZ : ∀ (h : Fin H) (s : S) (a : A), 1 ≤ Nhat h s a →
      ∀ V : S → ℝ, (∀ s', |V s'| ≤ (H : ℝ)) →
        |weightMean (tapeEmpiricalKernel Nhat hNhat Z h s a) V -
            weightMean (fun s' ↦ (P h s a s').toReal) V| ≤
          √(48 * (Fintype.card S : ℝ) / (Nhat h s a : ℝ) *
              weightVariance (tapeEmpiricalKernel Nhat hNhat Z h s a) V * L) +
            64 * (H : ℝ) * (Fintype.card S : ℝ) / (Nhat h s a : ℝ) * L ∧
        weightVariance (tapeEmpiricalKernel Nhat hNhat Z h s a) V ≤
          8 * weightVariance (fun s' ↦ (P h s a s').toReal) V +
            10 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) / (Nhat h s a : ℝ) * L)
    {r : Fin H → S → A → ℝ} (hr : ∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1) :
    let αVar : ℝ := cb * (Fintype.card S : ℝ) * L
    let αLin : ℝ := cb * (Fintype.card S : ℝ) * (H : ℝ) * L
    let Phat := tapeEmpiricalKernel Nhat hNhat Z
    let Vhat := offlineValue Phat Nhat r αVar αLin
    let πhat := offlinePolicy Phat Nhat r αVar αLin
    (∀ (h : Fin H) (s : S) (a : A),
      offlineQValue Phat Nhat r αVar αLin h s a ≤
        r h s a + weightMean (fun s' ↦ (P h s a s').toReal) (Vhat h.succ) ∧
      Vhat h.castSucc s ≤
        r h s (πhat h s) +
          weightMean (fun s' ↦ (P h s (πhat h s) s').toReal) (Vhat h.succ) ∧
      r h s a + weightMean (fun s' ↦ (P h s a s').toReal) (Vhat h.succ) -
          offlineQValue Phat Nhat r αVar αLin h s a ≤
        2 * offlinePenalty Phat Nhat r αVar αLin h s a) ∧
    (∀ (h : Fin H) (s : S) (a : A), 1 ≤ Nhat h s a →
      weightVariance (Phat h s a) (Vhat h.succ) ≤
        8 * weightVariance (fun s' ↦ (P h s a s').toReal) (Vhat h.succ) +
          10 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) / (Nhat h s a : ℝ) * L) := by
  intro αVar αLin Phat Vhat πhat
  have hLin_nn : 0 ≤ αLin := by dsimp only [αLin]; positivity
  have hval := tapeEmpiricalKernel_valid Nhat hNhat Z
  have hV_mem : ∀ (h : Fin H) (s' : S), 0 ≤ Vhat h.succ s' ∧ Vhat h.succ s' ≤ (H : ℝ) :=
    fun h s' ↦ ⟨offlineValue_nonneg _ _ _ _ _ _ _,
      offlineValue_le_horizon hr hLin_nn hval h.succ s'⟩
  have hV_abs : ∀ (h : Fin H) (s' : S), |Vhat h.succ s'| ≤ (H : ℝ) := fun h s' ↦
    abs_le.mpr ⟨by linarith [(hV_mem h s').1, Nat.cast_nonneg (α := ℝ) H], (hV_mem h s').2⟩
  have hconc : ∀ (h : Fin H) (s : S) (a : A), 1 ≤ Nhat h s a →
      |weightMean (Phat h s a) (Vhat h.succ) -
          weightMean (fun s' ↦ (P h s a s').toReal) (Vhat h.succ)| ≤
        √(αVar / (Nhat h s a : ℝ) * weightVariance (Phat h s a) (Vhat h.succ)) +
          αLin / (Nhat h s a : ℝ) := by
    intro h s a hm1
    have hmean := (hZ h s a hm1 (Vhat h.succ) (hV_abs h)).1
    have hm_nn : (0 : ℝ) ≤ (Nhat h s a : ℝ) := Nat.cast_nonneg _
    have hvar_nn : 0 ≤ weightVariance (Phat h s a) (Vhat h.succ) :=
      weightVariance_nonneg (fun s' ↦ tapeEmpiricalKernel_nonneg Nhat hNhat Z h s a s') _
    have hsqrt_le : √(48 * (Fintype.card S : ℝ) / (Nhat h s a : ℝ) *
          weightVariance (Phat h s a) (Vhat h.succ) * L) ≤
        √(αVar / (Nhat h s a : ℝ) * weightVariance (Phat h s a) (Vhat h.succ)) := by
      refine Real.sqrt_le_sqrt ?_; dsimp only [αVar]
      have h48_cb : 48 * ((Fintype.card S : ℝ) * L * weightVariance (Phat h s a) (Vhat h.succ)) ≤
          cb * ((Fintype.card S : ℝ) * L * weightVariance (Phat h s a) (Vhat h.succ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc 48 * (Fintype.card S : ℝ) / (Nhat h s a : ℝ) *
              weightVariance (Phat h s a) (Vhat h.succ) * L
          = 48 * ((Fintype.card S : ℝ) * L * weightVariance (Phat h s a) (Vhat h.succ)) /
              (Nhat h s a : ℝ) := by ring
        _ ≤ cb * ((Fintype.card S : ℝ) * L * weightVariance (Phat h s a) (Vhat h.succ)) /
              (Nhat h s a : ℝ) := div_le_div_of_nonneg_right h48_cb hm_nn
        _ = cb * (Fintype.card S : ℝ) * L / (Nhat h s a : ℝ) *
              weightVariance (Phat h s a) (Vhat h.succ) := by ring
    have hlin_le : 64 * (H : ℝ) * (Fintype.card S : ℝ) / (Nhat h s a : ℝ) * L ≤
        αLin / (Nhat h s a : ℝ) := by
      dsimp only [αLin]
      have h64_cb : 64 * ((Fintype.card S : ℝ) * (H : ℝ) * L) ≤
          cb * ((Fintype.card S : ℝ) * (H : ℝ) * L) :=
        mul_le_mul_of_nonneg_right hcb (by positivity)
      exact (show 64 * (H : ℝ) * (Fintype.card S : ℝ) / (Nhat h s a : ℝ) * L =
          64 * ((Fintype.card S : ℝ) * (H : ℝ) * L) / (Nhat h s a : ℝ) by ring).trans_le
        ((div_le_div_of_nonneg_right h64_cb hm_nn).trans_eq (by ring))
    linarith
  exact ⟨fun h s a ↦ ⟨offlineQValue_le_bellman (hr h) (hval h) (hV_mem h) (hconc h) s a,
    offlineValue_le_bellman_offlinePolicy (hr h) (hval h) (hV_mem h) (hconc h) s,
    bellman_sub_offlineQValue_le_two_mul_offlinePenalty (hr h) (hval h) (hV_mem h) (hconc h) s a⟩,
    fun h s a hm1 ↦ (hZ h s a hm1 (Vhat h.succ) (hV_abs h)).2⟩

/-- **High-probability simultaneous all-reward VI-LCB guarantee**: for `64 ≤ cb`, outside an event
of `transitionTapeMeasure` probability at most `δ` (in fact `≤ δ / 2`), reward-free VI-LCB satisfies
pointwise pessimism, the `≤ 2 * offlinePenalty` Bellman error bound, and empirical-to-population
variance control simultaneously for EVERY unit reward function `r : Fin H → S → A → [0, 1]`. -/
theorem measureReal_rewardFree_all_rewards_pessimism_le {H K : ℕ} {S A : Type*}
    [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (hH : 1 ≤ H) (hK : 1 ≤ K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {Nhat : Fin H → S → A → ℕ} (hNhat : ∀ h s a, Nhat h s a ≤ K)
    (hAct : (Finset.univ.filter (fun x : Fin H × S × A ↦ 1 ≤ Nhat x.1 x.2.1 x.2.2)).card ≤
      K * H / 4)
    (hKH9 : 2 ≤ Fintype.card S → ∀ h s a, 1 ≤ Nhat h s a → 9 ≤ K * H)
    {cb : ℝ} (hcb : 64 ≤ cb) (P : Fin H → S → A → PMF S) :
    let L : ℝ := Real.log ((K * H : ℝ) / δ)
    let αVar : ℝ := cb * (Fintype.card S : ℝ) * L
    let αLin : ℝ := cb * (Fintype.card S : ℝ) * (H : ℝ) * L
    let Phat := tapeEmpiricalKernel Nhat hNhat
    (transitionTapeMeasure (K := K) P).real {Z | ¬ (∀ r : Fin H → S → A → ℝ,
      (∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1) →
        let Vhat := offlineValue (Phat Z) Nhat r αVar αLin
        let πhat := offlinePolicy (Phat Z) Nhat r αVar αLin
        (∀ (h : Fin H) (s : S) (a : A),
          offlineQValue (Phat Z) Nhat r αVar αLin h s a ≤
            r h s a + weightMean (fun s' ↦ (P h s a s').toReal) (Vhat h.succ) ∧
          Vhat h.castSucc s ≤
            r h s (πhat h s) +
              weightMean (fun s' ↦ (P h s (πhat h s) s').toReal) (Vhat h.succ) ∧
          r h s a + weightMean (fun s' ↦ (P h s a s').toReal) (Vhat h.succ) -
              offlineQValue (Phat Z) Nhat r αVar αLin h s a ≤
            2 * offlinePenalty (Phat Z) Nhat r αVar αLin h s a) ∧
        (∀ (h : Fin H) (s : S) (a : A), 1 ≤ Nhat h s a →
          weightVariance (Phat Z h s a) (Vhat h.succ) ≤
            8 * weightVariance (fun s' ↦ (P h s a s').toReal) (Vhat h.succ) +
              10 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) / (Nhat h s a : ℝ) * L))} ≤ δ := by
  intro L αVar αLin Phat
  have hKH1 : (1 : ℝ) ≤ (K * H : ℝ) := by exact_mod_cast Nat.mul_pos hK hH
  have hL_nn : 0 ≤ L := Real.log_nonneg ((one_le_div hδ0).mpr (hδ1.le.trans hKH1))
  have hmain := measureReal_rewardFree_uniform_tape_concentration_le hH hK hδ0 hδ1 hNhat hAct
    hKH9 P
  refine (measureReal_mono (fun Z hZ ↦ ?_) (measure_ne_top _ _)).trans hmain
  intro hgood
  simp only [Set.mem_ofPred_eq] at hZ hgood
  exact hZ fun r hr ↦
    rewardFree_pessimism_and_bellman_err_of_uniform_concentration hNhat P hL_nn hcb hgood hr

end RewardFreeConcentration

/-! ### 7. Non-vacuity `[Nontrivial]` witness -/

section Witnesses

/-- Active `[Nontrivial]` witness on `S = Fin 2`, `A = Fin 2`, `H = 2`, `K = 1000` instantiating
`transitionTapeMeasure`, `tapeEmpiricalKernel`, `offlineValue`, `offlinePolicy`, strict positivity
vs clamping to zero across visited vs unvisited states, and both single-reward (`cb = 10`) and
reward-free uniform (`cb = 64`) concentration bounds. -/
theorem exists_nontrivial_offlineRL_witness :
    ∃ (S A : Type) (_ : Fintype S) (_ : Fintype A) (_ : Nontrivial S) (_ : Nontrivial A)
      (_ : Nonempty A) (_ : DecidableEq S) (_ : MeasurableSpace S)
      (_ : MeasurableSingletonClass S)
      (P : Fin 2 → S → A → PMF S) (Nhat : Fin 2 → S → A → ℕ)
      (hNhat : ∀ h s a, Nhat h s a ≤ 1000)
      (r : Fin 2 → S → A → ℝ) (Z₀ : Fin 2 → S → A → Fin 1000 → S) (s₀ s₁ : S),
      let L : ℝ := Real.log (((1000 : ℕ) * (2 : ℕ) : ℝ) / (1 / 2 : ℝ))
      let Phat := tapeEmpiricalKernel Nhat hNhat
      let Vhat := fun Z ↦ offlineValue (Phat Z) Nhat r (10 * L) (10 * (2 : ℕ) * L)
      let h₁ : Fin 2 := ⟨1, by decide⟩
      (∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1) ∧
      0 < Vhat Z₀ h₁.castSucc s₀ ∧
      Vhat Z₀ h₁.castSucc s₁ = 0 ∧
      offlineQValue (Phat Z₀) Nhat r (10 * L) (10 * (2 : ℕ) * L) h₁ s₀
        (offlinePolicy (Phat Z₀) Nhat r (10 * L) (10 * (2 : ℕ) * L) h₁ s₀) =
          Vhat Z₀ h₁.castSucc s₀ ∧
      (transitionTapeMeasure (K := 1000) P).real {Z | ¬ (∀ (h : Fin 2) (s : S) (a : A),
        1 ≤ Nhat h s a →
          |weightMean (Phat Z h s a) (Vhat Z h.succ) -
            weightMean (fun s' ↦ (P h s a s').toReal) (Vhat Z h.succ)| ≤
              offlinePenalty (Phat Z) Nhat r (10 * L) (10 * (2 : ℕ) * L) h s a ∧
          weightVariance (Phat Z h s a) (Vhat Z h.succ) ≤
            2 * weightVariance (fun s' ↦ (P h s a s').toReal) (Vhat Z h.succ) +
              5 * ((2 : ℕ) : ℝ) ^ 2 * L / (Nhat h s a : ℝ))} ≤ (1 / 2 : ℝ) ∧
      (transitionTapeMeasure (K := 1000) P).real {Z | ¬ (∀ (h : Fin 2) (s : S) (a : A),
        1 ≤ Nhat h s a → ∀ V : S → ℝ, (∀ s', |V s'| ≤ ((2 : ℕ) : ℝ)) →
          |weightMean (Phat Z h s a) V - weightMean (fun s' ↦ (P h s a s').toReal) V| ≤
              √(48 * (Fintype.card S : ℝ) / (Nhat h s a : ℝ) *
                weightVariance (Phat Z h s a) V * L) +
              64 * ((2 : ℕ) : ℝ) * (Fintype.card S : ℝ) / (Nhat h s a : ℝ) * L ∧
          weightVariance (Phat Z h s a) V ≤
            8 * weightVariance (fun s' ↦ (P h s a s').toReal) V +
              10 * ((2 : ℕ) : ℝ) ^ 2 * (Fintype.card S : ℝ) / (Nhat h s a : ℝ) * L)} ≤
        (1 / 2 : ℝ) / 2 := by
  let P : Fin 2 → Fin 2 → Fin 2 → PMF (Fin 2) := fun _ _ _ ↦ PMF.pure 0
  let Nhat : Fin 2 → Fin 2 → Fin 2 → ℕ := fun _ s a ↦ if s = 0 ∧ a = 0 then 500 else 0
  have hNhat : ∀ h s a, Nhat h s a ≤ 1000 := fun _ s a ↦ by dsimp [Nhat]; split_ifs <;> omega
  let r : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ s a ↦ if s = 0 ∧ a = 0 then 1 else 1 / 2
  have hr : ∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1 := fun _ s a ↦ by
    dsimp [r]; split_ifs <;> constructor <;> norm_num
  let Z₀ : Fin 2 → Fin 2 → Fin 2 → Fin 1000 → Fin 2 := fun _ _ _ _ ↦ 0
  have hAct : (Finset.univ.filter (fun x : Fin 2 × Fin 2 × Fin 2 ↦
      1 ≤ Nhat x.1 x.2.1 x.2.2)).card ≤ 1000 * 2 / 4 := by
    have hle := Finset.card_filter_le (Finset.univ : Finset (Fin 2 × Fin 2 × Fin 2))
      (fun x ↦ 1 ≤ Nhat x.1 x.2.1 x.2.2)
    have hcard : (Finset.univ : Finset (Fin 2 × Fin 2 × Fin 2)).card = 8 := by decide
    omega
  refine ⟨Fin 2, Fin 2, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, P, Nhat, hNhat, r, Z₀, 0, 1, ?_⟩
  let L₀ : ℝ := Real.log (((1000 : ℕ) * (2 : ℕ) : ℝ) / (1 / 2 : ℝ))
  have hL_lt : L₀ < 9 := by
    have harg : (((1000 : ℕ) * (2 : ℕ) : ℝ) / (1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (12 : ℕ) := by norm_num
    have hle := Real.log_le_log (by norm_num) harg
    rw [Real.log_pow] at hle
    have h2 : Real.log 2 < (0.7 : ℝ) := by linarith [Real.log_two_lt_d9]
    have h12 : ((12 : ℕ) : ℝ) = 12 := by norm_num
    rw [h12] at hle
    dsimp only [L₀]
    linarith
  let h₁ : Fin 2 := ⟨1, by decide⟩
  have hV_last : offlineValue (tapeEmpiricalKernel Nhat hNhat Z₀) Nhat r
      (10 * L₀) (10 * (2 : ℕ) * L₀) h₁.succ = fun _ ↦ 0 := by
    ext s'; exact offlineValue_last _ _ _ _ _ s'
  refine ⟨hr, ?_, ?_,
    offlineQValue_offlinePolicy_eq_offlineValue _ _ _ _ _ h₁ 0,
    measureReal_singleReward_tape_concentration_le (by decide) (by decide)
      (by norm_num) (by norm_num) hNhat hAct (fun _ _ _ _ _ ↦ by omega) le_rfl hr P,
    measureReal_rewardFree_uniform_tape_concentration_le_half (by decide) (by decide)
      (by norm_num) (by norm_num) hNhat hAct (fun _ _ _ _ _ ↦ by omega) P⟩
  · refine lt_of_lt_of_le ?_ (offlineQValue_le_offlineValue
      (tapeEmpiricalKernel Nhat hNhat Z₀) Nhat r (10 * L₀) (10 * (2 : ℕ) * L₀) h₁ 0 0)
    rw [offlineQValue_def, offlinePenalty_def, hV_last]
    have hm00 : Nhat h₁ 0 0 = 500 := rfl
    have hr00 : r h₁ 0 0 = 1 := rfl
    have hmean0 : weightMean (tapeEmpiricalKernel Nhat hNhat Z₀ h₁ 0 0) (fun _ ↦ 0) = 0 := by
      simp [weightMean_def]
    have hvar0 : weightVariance (tapeEmpiricalKernel Nhat hNhat Z₀ h₁ 0 0) (fun _ ↦ 0) = 0 := by
      simp [weightVariance_def, hmean0]
    rw [hr00, hmean0, hvar0, hm00, bernsteinPenalty_ne_zero (by decide)]
    simp only [mul_zero, Real.sqrt_zero, zero_add, Nat.cast_ofNat]
    have hpen_lt : min (10 * 2 * L₀ / 500) 2 < 1 := (min_le_left _ _).trans_lt (by linarith)
    exact lt_max_of_lt_left (by linarith)
  · refine le_antisymm ?_ (offlineValue_nonneg _ _ _ _ _ h₁.castSucc 1)
    dsimp only
    rw [offlineValue_castSucc]
    refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
    rw [offlineQValue_def, offlinePenalty_def, hV_last]
    have hm1a : Nhat h₁ 1 a = 0 := by simp [Nhat]
    have hr1a : r h₁ 1 a = 1 / 2 := by simp [r]
    have hmean0 : weightMean (tapeEmpiricalKernel Nhat hNhat Z₀ h₁ 1 a) (fun _ ↦ 0) = 0 := by
      simp [weightMean_def]
    rw [hr1a, hmean0, hm1a, bernsteinPenalty_zero]
    norm_num

end Witnesses

end Papers.arxiv_2304_07278
