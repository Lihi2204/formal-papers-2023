module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xilin Zhang, Wang Chi Cheung, "Online
   Stochastic Allocation of Reusable Resources", arXiv:2308.00281,
   https://arxiv.org/abs/2308.00281. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00281.StaticPotential

/-!
# Single-Step Monotonicity of the Adaptive Hybrid Potential (Lemma 3.5)

Formalizes the restricted stage-`r` hybrid MGF potential `\mathbb{E}[\mathbf{1}_{G_r}
\mathcal{F}_r(A^s S^{t^{(r)} - s})]` and proves its single-step non-increase
`\mathcal{F}_r(A^{s+1} S^{t^{(r)} - s - 1}) \le \mathcal{F}_r(A^s S^{t^{(r)} - s})`
(`\label{olem:3.5}`, lines 821–834) of Zhang and Cheung (`arXiv:2308.00281`).

## Main declarations

- `restrictedHybridPotential`, `causalRestrictedHybridPotential`: expected stage-`r` hybrid
  potentials restricted to a stage-initial good LP event `goodSet`.
- `restrictedHybridPotential_zero_le`, `causalRestrictedHybridPotential_zero_eq`,
  `causalRestrictedHybridPotential_zero_le`: deterministic upper bounds at step `s = 0`.
- `pointwise_resPotentialTerm_step_le`, `pointwise_causalResPotentialTerm_step_le`: pointwise
  single-step linearizations of resource potential terms.
- `pointwise_rewPotentialTerm_step_le`: pointwise single-step linearization of a reward
  potential term.

## Source correspondence

- `ieee_revision.tex`:
  - Appendix C (`\label{olem:3.5}`, lines 810–834): `restrictedHybridPotential`,
    `causalRestrictedHybridPotential`, `restrictedHybridPotential_zero_le`,
    `causalRestrictedHybridPotential_zero_le`, `pointwise_resPotentialTerm_step_le`,
    `pointwise_causalResPotentialTerm_step_le`, `pointwise_rewPotentialTerm_step_le`.
-/

public section

namespace Papers.arxiv_2308_00281

open MeasureTheory ProbabilityTheory TauCeti.Probability

section AdaptivePotentialMonotonicity

variable {Ir Ic J K : Type*} [Fintype Ir] [Fintype Ic] [Fintype J] [Fintype K]

/-- Expected stage-`r` hybrid MGF potential restricted to an event `goodSet`
(`\label{olem:3.5}`, lines 810–819). -/
noncomputable def restrictedHybridPotential
    {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P)
    (S : StageSchedule M.T) (δ γ η_sub : ℝ) (dBar : ℕ) {r : ℕ} (hr : r < S.l)
    (goodSet : Set Ω)
    (actHist : Ω → Fin (S.stageLen r) → K) (lamFn : Ω → ℝ) (s : ℕ) : ℝ :=
  ∫ ω, goodSet.indicator (fun ω ↦
    (∑ t₀ : Fin (S.stageLen r), ∑ i : Ic,
        resPotentialTerm inst S δ γ hr (actHist ω) s i t₀ ω) +
     (∑ i : Ir, rewPotentialTerm inst S η_sub dBar hr (actHist ω) s (lamFn ω) i ω)) ω ∂P

theorem restrictedHybridPotential_def
    {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P)
    (S : StageSchedule M.T) (δ γ η_sub : ℝ) (dBar : ℕ) {r : ℕ} (hr : r < S.l)
    (goodSet : Set Ω)
    (actHist : Ω → Fin (S.stageLen r) → K) (lamFn : Ω → ℝ) (s : ℕ) :
    restrictedHybridPotential inst S δ γ η_sub dBar hr goodSet actHist lamFn s =
      ∫ ω, goodSet.indicator (fun ω ↦
        (∑ t₀ : Fin (S.stageLen r), ∑ i : Ic,
            resPotentialTerm inst S δ γ hr (actHist ω) s i t₀ ω) +
         (∑ i : Ir, rewPotentialTerm inst S η_sub dBar hr (actHist ω) s (lamFn ω) i ω)) ω ∂P := by
  rfl

/-- Deterministic upper bound on `restrictedHybridPotential` at step `s = 0` when every
`ω ∈ goodSet` satisfies `0 < lamFn ω ≤ M.wMax` and `epsZ M S η_sub r (lamFn ω) ≤ 1 / 2`. -/
theorem restrictedHybridPotential_zero_le [Nonempty Ir] [Nonempty Ic]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (S : StageSchedule M.T)
    {δ γ η_sub : ℝ} (hδ0 : 0 ≤ δ)
    (hγ_scale : 5 * (1 + S.eps) *
        Real.log (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ) / S.eps) /
        S.eps ^ 2 + 5 * δ ≤ γ)
    (hη0 : 0 < η_sub) (hη1 : η_sub < 1)
    {dBar : ℕ} (hdBar_le : 2 * dBar ≤ S.tBase)
    {r : ℕ} (hr : r < S.l)
    {goodSet : Set Ω} {actHist : Ω → Fin (S.stageLen r) → K} {lamFn : Ω → ℝ}
    (hgood_lam : ∀ ω ∈ goodSet,
      0 < lamFn ω ∧ lamFn ω ≤ M.wMax ∧ epsZ M S η_sub r (lamFn ω) ≤ 1 / 2) :
    restrictedHybridPotential inst S δ γ η_sub dBar hr goodSet actHist lamFn 0 ≤
      ((S.stageLen r : ℝ) / (2 * (M.T : ℝ))) * S.eps * (1 + S.eps) ^ δ +
      (Fintype.card Ir : ℝ) *
        (η_sub / (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (S.l : ℝ))) ^
          ((1 / 4 : ℝ)) := by
  have _ : IsProbabilityMeasure P := inst.hP
  rw [restrictedHybridPotential_def]
  let B := ((S.stageLen r : ℝ) / (2 * (M.T : ℝ))) * S.eps * (1 + S.eps) ^ δ +
    (Fintype.card Ir : ℝ) *
      (η_sub / (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (S.l : ℝ))) ^
        ((1 / 4 : ℝ))
  have h1eps : 0 < 1 + S.eps := by linarith [S.eps_pos]
  have hNI_pos : (0 : ℝ) < ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) := by
    have : 2 ≤ Fintype.card Ir + Fintype.card Ic :=
      Nat.add_le_add Fintype.card_pos Fintype.card_pos
    have : (2 : ℝ) ≤ ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hl_pos : (0 : ℝ) < (S.l : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one S.hl
  have hT_pos : (0 : ℝ) < (M.T : ℝ) := by exact_mod_cast M.hT
  have hB_nn : 0 ≤ B := by
    dsimp only [B]
    have h1 : 0 ≤ ((S.stageLen r : ℝ) / (2 * (M.T : ℝ))) * S.eps * (1 + S.eps) ^ δ :=
      mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) S.eps_pos.le)
        (Real.rpow_nonneg h1eps.le _)
    have h2 : 0 ≤ (Fintype.card Ir : ℝ) *
        (η_sub / (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (S.l : ℝ))) ^
          ((1 / 4 : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg _)
        (Real.rpow_nonneg (div_nonneg hη0.le (by positivity)) _)
    linarith
  have hpt : ∀ ω, goodSet.indicator (fun ω ↦
      (∑ t₀ : Fin (S.stageLen r), ∑ i : Ic,
        resPotentialTerm inst S δ γ hr (actHist ω) 0 i t₀ ω) +
      (∑ i : Ir, rewPotentialTerm inst S η_sub dBar hr (actHist ω) 0 (lamFn ω) i ω)) ω ≤ B := by
    intro ω
    by_cases hω : ω ∈ goodSet
    · rw [Set.indicator_of_mem hω]
      obtain ⟨hlam0, hlam_le, hez_le⟩ := hgood_lam ω hω
      exact add_le_add
        (resPotential_zero_sum_le inst S hδ0 hγ_scale hr (actHist ω) ω)
        (rewPotential_zero_sum_le inst S hη0 hη1 hdBar_le hr hlam0 hlam_le hez_le (actHist ω) ω)
    · rw [Set.indicator_of_notMem hω]
      exact hB_nn
  by_cases hint : Integrable (goodSet.indicator (fun ω ↦
      (∑ t₀ : Fin (S.stageLen r), ∑ i : Ic,
        resPotentialTerm inst S δ γ hr (actHist ω) 0 i t₀ ω) +
      (∑ i : Ir, rewPotentialTerm inst S η_sub dBar hr (actHist ω) 0 (lamFn ω) i ω))) P
  · calc ∫ ω, goodSet.indicator (fun ω ↦
            (∑ t₀ : Fin (S.stageLen r), ∑ i : Ic,
              resPotentialTerm inst S δ γ hr (actHist ω) 0 i t₀ ω) +
            (∑ i : Ir, rewPotentialTerm inst S η_sub dBar hr (actHist ω) 0 (lamFn ω) i ω)) ω ∂P
        ≤ ∫ _ω, B ∂P := integral_mono hint (integrable_const B) hpt
      _ = B := by simp [integral_const, probReal_univ]
  · rw [integral_undef hint]
    exact hB_nn

/-- Expected stage-`r` causal hybrid MGF potential restricted to an event `goodSet`,
using duration-free conditional MGFs `causalResPotentialTerm`. -/
noncomputable def causalRestrictedHybridPotential
    {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P)
    (S : StageSchedule M.T) (δ γ η_sub : ℝ) (dBar : ℕ) {r : ℕ} (hr : r < S.l)
    (goodSet : Set Ω)
    (actHist : Ω → Fin (S.stageLen r) → K) (lamFn : Ω → ℝ) (s : ℕ) : ℝ :=
  ∫ ω, goodSet.indicator (fun ω ↦
    (∑ t₀ : Fin (S.stageLen r), ∑ i : Ic,
        causalResPotentialTerm inst S δ γ hr (actHist ω) s i t₀ ω) +
     (∑ i : Ir, rewPotentialTerm inst S η_sub dBar hr (actHist ω) s (lamFn ω) i ω)) ω ∂P

theorem causalRestrictedHybridPotential_def
    {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P)
    (S : StageSchedule M.T) (δ γ η_sub : ℝ) (dBar : ℕ) {r : ℕ} (hr : r < S.l)
    (goodSet : Set Ω)
    (actHist : Ω → Fin (S.stageLen r) → K) (lamFn : Ω → ℝ) (s : ℕ) :
    causalRestrictedHybridPotential inst S δ γ η_sub dBar hr goodSet actHist lamFn s =
      ∫ ω, goodSet.indicator (fun ω ↦
        (∑ t₀ : Fin (S.stageLen r), ∑ i : Ic,
            causalResPotentialTerm inst S δ γ hr (actHist ω) s i t₀ ω) +
         (∑ i : Ir, rewPotentialTerm inst S η_sub dBar hr (actHist ω) s (lamFn ω) i ω))
        ω ∂P := by
  rfl

lemma causalRestrictedHybridPotential_zero_eq
    {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P)
    (S : StageSchedule M.T) (δ γ η_sub : ℝ) (dBar : ℕ) {r : ℕ} (hr : r < S.l)
    (goodSet : Set Ω)
    (actHist : Ω → Fin (S.stageLen r) → K) (lamFn : Ω → ℝ) :
    causalRestrictedHybridPotential inst S δ γ η_sub dBar hr goodSet actHist lamFn 0 =
      restrictedHybridPotential inst S δ γ η_sub dBar hr goodSet actHist lamFn 0 := by
  rw [causalRestrictedHybridPotential_def, restrictedHybridPotential_def]
  congr 1; ext ω
  simp_rw [causalResPotentialTerm_zero_eq]

/-- Deterministic upper bound on `causalRestrictedHybridPotential` at step `s = 0` when every
`ω ∈ goodSet` satisfies `0 < lamFn ω ≤ M.wMax` and `epsZ M S η_sub r (lamFn ω) ≤ 1 / 2`. -/
theorem causalRestrictedHybridPotential_zero_le [Nonempty Ir] [Nonempty Ic]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (S : StageSchedule M.T)
    {δ γ η_sub : ℝ} (hδ0 : 0 ≤ δ)
    (hγ_scale : 5 * (1 + S.eps) *
        Real.log (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ) / S.eps) /
        S.eps ^ 2 + 5 * δ ≤ γ)
    (hη0 : 0 < η_sub) (hη1 : η_sub < 1)
    {dBar : ℕ} (hdBar_le : 2 * dBar ≤ S.tBase)
    {r : ℕ} (hr : r < S.l)
    {goodSet : Set Ω} {actHist : Ω → Fin (S.stageLen r) → K} {lamFn : Ω → ℝ}
    (hgood_lam : ∀ ω ∈ goodSet,
      0 < lamFn ω ∧ lamFn ω ≤ M.wMax ∧ epsZ M S η_sub r (lamFn ω) ≤ 1 / 2) :
    causalRestrictedHybridPotential inst S δ γ η_sub dBar hr goodSet actHist lamFn 0 ≤
      ((S.stageLen r : ℝ) / (2 * (M.T : ℝ))) * S.eps * (1 + S.eps) ^ δ +
      (Fintype.card Ir : ℝ) *
        (η_sub / (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (S.l : ℝ))) ^
          ((1 / 4 : ℝ)) := by
  rw [causalRestrictedHybridPotential_zero_eq]
  exact restrictedHybridPotential_zero_le inst S hδ0 hγ_scale hη0 hη1 hdBar_le hr hgood_lam

/-! ### Pointwise Single-Step Linearization of Resource & Reward Potential Terms -/

/-- Pointwise single-step linearization upper bound for a resource potential term
(`\label{olem:3.5}`, lines 821–826). -/
lemma pointwise_resPotentialTerm_step_le
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (S : StageSchedule M.T)
    {δ γ : ℝ} (hγ0 : 0 ≤ γ) (hγ_cap : ∀ i : Ic, γ ≤ M.c i / M.aMax)
    {r : ℕ} (hr : r < S.l) (actHist : Fin (S.stageLen r) → K)
    {s : ℕ} (hs : s < S.stageLen r) (i : Ic) (t₀ : Fin (S.stageLen r)) (ω : Ω) :
    resPotentialTerm inst S δ γ hr actHist (s + 1) i t₀ ω ≤
      resPotentialTerm inst S δ γ hr actHist s i t₀ ω +
      if s ≤ t₀.val then
        (stageY inst S hr actHist i ⟨s, hs⟩ t₀ ω -
          (M.c i / (M.d i * (1 + S.eps))) * M.tailProb i (t₀.val - s + 1)) *
        phiWeight M S δ γ i s t₀.val
          ((1 + S.eps) ^ ((γ / M.c i) *
            ∑ τ ∈ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < s ∧ τ.val ≤ t₀.val),
              stageY inst S hr actHist i τ t₀ ω))
      else 0 := by
  have h1eps : 0 < 1 + S.eps := by linarith [S.eps_pos]
  have hci : 0 < M.c i := M.hc_pos i
  have hdi : 0 < M.d i := M.hd_pos i
  by_cases hst : s ≤ t₀.val
  · simp only [hst, ↓reduceIte]
    let curS : Fin (S.stageLen r) := ⟨s, hs⟩
    have hfilt_split :
        Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < s + 1 ∧ τ.val ≤ t₀.val) =
        insert curS
          (Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < s ∧ τ.val ≤ t₀.val)) := by
      ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, curS]
      omega
    have hnot_mem : curS ∉
        Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < s ∧ τ.val ≤ t₀.val) := by
      simp [curS]
    have hico_split : Finset.Ico s (t₀.val + 1) =
        insert s (Finset.Ico (s + 1) (t₀.val + 1)) := by
      ext u
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot_ico : s ∉ Finset.Ico (s + 1) (t₀.val + 1) := by simp
    set cumY :=
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < s ∧ τ.val ≤ t₀.val),
        stageY inst S hr actHist i τ t₀ ω
    set yCur := stageY inst S hr actHist i curS t₀ ω
    have hy0 : 0 ≤ yCur := by
      dsimp only [yCur]
      rw [stageY_def]
      split_ifs
      · exact (inst.usage_bounds _ i _ _ ω).1
      · exact le_rfl
    have hy_cap : (γ / M.c i) * yCur ≤ 1 := by
      have hy_le : yCur ≤ M.aMax := by
        dsimp only [yCur]
        rw [stageY_def]
        split_ifs
        · exact (inst.usage_bounds _ i _ _ ω).2
        · exact M.haMax.le
      calc (γ / M.c i) * yCur ≤ (M.c i / M.aMax / M.c i) * M.aMax :=
            mul_le_mul (div_le_div_of_nonneg_right (hγ_cap i) hci.le) hy_le hy0
              (div_nonneg (div_nonneg hci.le M.haMax.le) hci.le)
        _ = 1 := by field_simp [hci.ne', M.haMax.ne']
    have hlin := rpow_le_one_add_mul_of_mem_Icc h1eps
      (mul_nonneg (div_nonneg hγ0 hci.le) hy0) hy_cap
    set pref := (1 + S.eps) ^ (δ - γ) * (1 + S.eps) ^ ((γ / M.c i) * cumY) *
      ∏ τ ∈ Finset.Ico (s + 1) (t₀.val + 1),
        (1 + S.eps * (γ * M.tailProb i (t₀.val - τ + 1) / (M.d i * (1 + S.eps))))
    have hpref_nn : 0 ≤ pref := by
      dsimp only [pref]
      refine mul_nonneg (mul_nonneg (Real.rpow_nonneg h1eps.le _) (Real.rpow_nonneg h1eps.le _))
        (Finset.prod_nonneg fun τ _ ↦ ?_)
      have : 0 ≤ S.eps * (γ * M.tailProb i (t₀.val - τ + 1) / (M.d i * (1 + S.eps))) :=
        mul_nonneg S.eps_pos.le (div_nonneg (mul_nonneg hγ0 (M.htail_nonneg i _))
          (mul_nonneg hdi.le h1eps.le))
      linarith
    have hlhs_eq : resPotentialTerm inst S δ γ hr actHist (s + 1) i t₀ ω =
        pref * (1 + S.eps) ^ ((γ / M.c i) * yCur) := by
      rw [resPotentialTerm_def, hfilt_split, Finset.sum_insert hnot_mem]
      have hexp : (γ / M.c i) * (yCur + cumY) = (γ / M.c i) * cumY + (γ / M.c i) * yCur := by
        ring
      dsimp only [pref, cumY, yCur]
      rw [hexp, Real.rpow_add h1eps]
      ring
    have hrhs_eq : resPotentialTerm inst S δ γ hr actHist s i t₀ ω =
        pref * (1 + S.eps * (γ * M.tailProb i (t₀.val - s + 1) / (M.d i * (1 + S.eps)))) := by
      rw [resPotentialTerm_def, hico_split, Finset.prod_insert hnot_ico]
      dsimp only [pref, cumY]
      ring
    have hrpow_inv : (1 + S.eps) ^ (δ - γ) * (1 + S.eps) ^ (γ - δ) = 1 := by
      rw [← Real.rpow_add h1eps]
      have : δ - γ + (γ - δ) = 0 := by ring
      rw [this, Real.rpow_zero]
    have hphi_eq : pref * (S.eps * ((γ / M.c i) * yCur)) =
        yCur * phiWeight M S δ γ i s t₀.val ((1 + S.eps) ^ ((γ / M.c i) * cumY)) := by
      rw [phiWeight_def]
      dsimp only [pref]
      rw [eq_inv_of_mul_eq_one_left hrpow_inv]
      field_simp [hci.ne']
    have hdrift_eq : pref * (S.eps * (γ * M.tailProb i (t₀.val - s + 1) / (M.d i * (1 + S.eps)))) =
        ((M.c i / (M.d i * (1 + S.eps))) * M.tailProb i (t₀.val - s + 1)) *
          phiWeight M S δ γ i s t₀.val ((1 + S.eps) ^ ((γ / M.c i) * cumY)) := by
      rw [phiWeight_def]
      dsimp only [pref]
      rw [eq_inv_of_mul_eq_one_left hrpow_inv]
      field_simp [hci.ne', hdi.ne', h1eps.ne']
    calc resPotentialTerm inst S δ γ hr actHist (s + 1) i t₀ ω
        = pref * (1 + S.eps) ^ ((γ / M.c i) * yCur) := hlhs_eq
      _ ≤ pref * (1 + S.eps * ((γ / M.c i) * yCur)) :=
          mul_le_mul_of_nonneg_left (by simpa only [add_sub_cancel_left] using hlin) hpref_nn
      _ = pref * (1 + S.eps * (γ * M.tailProb i (t₀.val - s + 1) / (M.d i * (1 + S.eps)))) +
            pref * (S.eps * ((γ / M.c i) * yCur)) -
            pref * (S.eps * (γ * M.tailProb i (t₀.val - s + 1) / (M.d i * (1 + S.eps)))) := by
          ring
      _ = resPotentialTerm inst S δ γ hr actHist s i t₀ ω +
            (yCur - (M.c i / (M.d i * (1 + S.eps))) * M.tailProb i (t₀.val - s + 1)) *
              phiWeight M S δ γ i s t₀.val ((1 + S.eps) ^ ((γ / M.c i) * cumY)) := by
          rw [hrhs_eq, hphi_eq, hdrift_eq]
          ring
  · simp only [hst, ↓reduceIte, add_zero]
    have hfilt_eq :
        Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < s + 1 ∧ τ.val ≤ t₀.val) =
        Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < s ∧ τ.val ≤ t₀.val) := by
      ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hico_eq : Finset.Ico (s + 1) (t₀.val + 1) = Finset.Ico s (t₀.val + 1) := by
      ext u
      simp only [Finset.mem_Ico]
      omega
    rw [resPotentialTerm_def, resPotentialTerm_def, hfilt_eq, hico_eq]

/-- Pointwise single-step linearization upper bound for a causal resource potential term
(`\label{olem:3.5}`, lines 821–826). -/
lemma pointwise_causalResPotentialTerm_step_le
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (S : StageSchedule M.T)
    {δ γ : ℝ} (hγ0 : 0 ≤ γ) (hγ_cap : ∀ i : Ic, γ ≤ M.c i / M.aMax)
    {r : ℕ} (hr : r < S.l) (actHist : Fin (S.stageLen r) → K)
    {s : ℕ} (hs : s < S.stageLen r) (i : Ic) (t₀ : Fin (S.stageLen r)) (ω : Ω) :
    causalResPotentialTerm inst S δ γ hr actHist (s + 1) i t₀ ω ≤
      causalResPotentialTerm inst S δ γ hr actHist s i t₀ ω +
      if s ≤ t₀.val then
        (stageA inst S hr actHist i ⟨s, hs⟩ ω * M.tailProb i (t₀.val - s + 1) -
          (M.c i / (M.d i * (1 + S.eps))) * M.tailProb i (t₀.val - s + 1)) *
        phiWeight M S δ γ i s t₀.val (stageHistProd inst S γ hr actHist s i t₀.val ω)
      else 0 := by
  have h1eps : 0 < 1 + S.eps := by linarith [S.eps_pos]
  have hci : 0 < M.c i := M.hc_pos i
  have hdi : 0 < M.d i := M.hd_pos i
  by_cases hst : s ≤ t₀.val
  · simp only [hst, ↓reduceIte]
    let curS : Fin (S.stageLen r) := ⟨s, hs⟩
    have hfilt_split :
        Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < s + 1 ∧ τ.val ≤ t₀.val) =
        insert curS
          (Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < s ∧ τ.val ≤ t₀.val)) := by
      ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, curS]
      omega
    have hnot_mem : curS ∉
        Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < s ∧ τ.val ≤ t₀.val) := by
      simp [curS]
    have hico_split : Finset.Ico s (t₀.val + 1) =
        insert s (Finset.Ico (s + 1) (t₀.val + 1)) := by
      ext u
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot_ico : s ∉ Finset.Ico (s + 1) (t₀.val + 1) := by simp
    set histProd := stageHistProd inst S γ hr actHist s i t₀.val ω
    set aCur := stageA inst S hr actHist i curS ω
    have ha0 : 0 ≤ aCur := by
      dsimp only [aCur]; rw [stageA_def]; exact (inst.usage_bounds _ i _ _ ω).1
    have ha_cap : (γ / M.c i) * aCur ≤ 1 := by
      have ha_le : aCur ≤ M.aMax := by
        dsimp only [aCur]; rw [stageA_def]; exact (inst.usage_bounds _ i _ _ ω).2
      calc (γ / M.c i) * aCur ≤ (M.c i / M.aMax / M.c i) * M.aMax :=
            mul_le_mul (div_le_div_of_nonneg_right (hγ_cap i) hci.le) ha_le ha0
              (div_nonneg (div_nonneg hci.le M.haMax.le) hci.le)
        _ = 1 := by field_simp [hci.ne', M.haMax.ne']
    have hmgf := mgfFactor_le_one_add M S hγ0 i (t₀.val - s + 1) ha0 ha_cap
    set pref := (1 + S.eps) ^ (δ - γ) * histProd *
      ∏ τ ∈ Finset.Ico (s + 1) (t₀.val + 1),
        (1 + S.eps * (γ * M.tailProb i (t₀.val - τ + 1) / (M.d i * (1 + S.eps))))
    have hpref_nn : 0 ≤ pref := by
      dsimp only [pref]
      refine mul_nonneg (mul_nonneg (Real.rpow_nonneg h1eps.le _)
        (stageHistProd_nonneg inst S hγ0 hr actHist s i t₀.val ω))
        (Finset.prod_nonneg fun τ _ ↦ ?_)
      have : 0 ≤ S.eps * (γ * M.tailProb i (t₀.val - τ + 1) / (M.d i * (1 + S.eps))) :=
        mul_nonneg S.eps_pos.le (div_nonneg (mul_nonneg hγ0 (M.htail_nonneg i _))
          (mul_nonneg hdi.le h1eps.le))
      linarith
    have hlhs_eq : causalResPotentialTerm inst S δ γ hr actHist (s + 1) i t₀ ω =
        pref * mgfFactor M S γ i (t₀.val - s + 1) aCur := by
      rw [causalResPotentialTerm_def, stageHistProd_def, hfilt_split, Finset.prod_insert hnot_mem]
      dsimp only [pref, histProd, aCur]
      rw [stageHistProd_def]
      change _ = _ * mgfFactor M S γ i (t₀.val - curS.val + 1) _
      ring
    have hrhs_eq : causalResPotentialTerm inst S δ γ hr actHist s i t₀ ω =
        pref * (1 + S.eps * (γ * M.tailProb i (t₀.val - s + 1) / (M.d i * (1 + S.eps)))) := by
      rw [causalResPotentialTerm_def, hico_split, Finset.prod_insert hnot_ico]
      dsimp only [pref, histProd]
      ring
    have hrpow_inv : (1 + S.eps) ^ (δ - γ) * (1 + S.eps) ^ (γ - δ) = 1 := by
      rw [← Real.rpow_add h1eps]
      have : δ - γ + (γ - δ) = 0 := by ring
      rw [this, Real.rpow_zero]
    have hphi_eq : pref * (M.tailProb i (t₀.val - s + 1) * (S.eps * ((γ / M.c i) * aCur))) =
        (aCur * M.tailProb i (t₀.val - s + 1)) * phiWeight M S δ γ i s t₀.val histProd := by
      rw [phiWeight_def]
      dsimp only [pref]
      rw [eq_inv_of_mul_eq_one_left hrpow_inv]
      field_simp [hci.ne']
    have hdrift_eq : pref * (S.eps * (γ * M.tailProb i (t₀.val - s + 1) / (M.d i * (1 + S.eps)))) =
        ((M.c i / (M.d i * (1 + S.eps))) * M.tailProb i (t₀.val - s + 1)) *
          phiWeight M S δ γ i s t₀.val histProd := by
      rw [phiWeight_def]
      dsimp only [pref]
      rw [eq_inv_of_mul_eq_one_left hrpow_inv]
      field_simp [hci.ne', hdi.ne', h1eps.ne']
    calc causalResPotentialTerm inst S δ γ hr actHist (s + 1) i t₀ ω
        = pref * mgfFactor M S γ i (t₀.val - s + 1) aCur := hlhs_eq
      _ ≤ pref * (1 + M.tailProb i (t₀.val - s + 1) * (S.eps * ((γ / M.c i) * aCur))) :=
          mul_le_mul_of_nonneg_left hmgf hpref_nn
      _ = pref * (1 + S.eps * (γ * M.tailProb i (t₀.val - s + 1) / (M.d i * (1 + S.eps)))) +
            pref * (M.tailProb i (t₀.val - s + 1) * (S.eps * ((γ / M.c i) * aCur))) -
            pref * (S.eps * (γ * M.tailProb i (t₀.val - s + 1) / (M.d i * (1 + S.eps)))) := by
          ring
      _ = causalResPotentialTerm inst S δ γ hr actHist s i t₀ ω +
            (aCur * M.tailProb i (t₀.val - s + 1) -
              (M.c i / (M.d i * (1 + S.eps))) * M.tailProb i (t₀.val - s + 1)) *
              phiWeight M S δ γ i s t₀.val histProd := by
          rw [hrhs_eq, hphi_eq, hdrift_eq]
          ring
  · simp only [hst, ↓reduceIte, add_zero]
    have hfilt_eq :
        Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < s + 1 ∧ τ.val ≤ t₀.val) =
        Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < s ∧ τ.val ≤ t₀.val) := by
      ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hico_eq : Finset.Ico (s + 1) (t₀.val + 1) = Finset.Ico s (t₀.val + 1) := by
      ext u
      simp only [Finset.mem_Ico]
      omega
    rw [causalResPotentialTerm_def, causalResPotentialTerm_def, stageHistProd_def,
      stageHistProd_def, hfilt_eq, hico_eq]

/-- Pointwise single-step linearization upper bound for a reward potential term
(`\label{olem:3.5}`, lines 826–831). -/
lemma pointwise_rewPotentialTerm_step_le
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (S : StageSchedule M.T)
    (η_sub : ℝ) {dBar : ℕ} {r : ℕ} (hr : r < S.l)
    (actHist : Fin (S.stageLen r) → K)
    {s : ℕ} (hs : s < S.stageLen r) (hbuf : s + dBar < S.stageLen r)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam_le : lam ≤ M.wMax) (i : Ir) (ω : Ω) :
    rewPotentialTerm inst S η_sub dBar hr actHist (s + 1) lam i ω ≤
      rewPotentialTerm inst S η_sub dBar hr actHist s lam i ω +
      (stageZ inst S hr actHist i ⟨s, hs⟩ ω - lam / (1 + S.eps)) *
        psiWeight M S dBar r (epsZEff M S η_sub r lam) lam s
          (∑ τ ∈ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < s),
            stageZ inst S hr actHist i τ ω) := by
  have h1eps : 0 < 1 + S.eps := by linarith [S.eps_pos]
  have hwMax : 0 < M.wMax := M.hwMax
  set ez := epsZEff M S η_sub r lam
  have hez0 : 0 ≤ ez := epsZEff_nonneg M S η_sub r lam
  have hez1 : ez ≤ 1 / 2 := epsZEff_le_half M S η_sub r lam
  have h1ez : 0 < 1 - ez := by linarith
  let curS : Fin (S.stageLen r) := ⟨s, hs⟩
  have hfilt_split : Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < s + 1) =
      insert curS (Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < s)) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, curS]
    omega
  have hnot_mem : curS ∉ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < s) := by
    simp [curS]
  have hico_split : Finset.Ico s (S.stageLen r - dBar) =
      insert s (Finset.Ico (s + 1) (S.stageLen r - dBar)) := by
    ext u
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hnot_ico : s ∉ Finset.Ico (s + 1) (S.stageLen r - dBar) := by simp
  set cumZ := ∑ τ ∈ Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < s),
    stageZ inst S hr actHist i τ ω
  set zCur := stageZ inst S hr actHist i curS ω
  have hz0 : 0 ≤ zCur := by
    dsimp only [zCur]; rw [stageZ_def]; exact (inst.reward_bounds _ i _ _ ω).1
  have hz1 : (1 / M.wMax) * zCur ≤ 1 := by
    have hz_le : zCur ≤ M.wMax := by
      dsimp only [zCur]; rw [stageZ_def]; exact (inst.reward_bounds _ i _ _ ω).2
    calc (1 / M.wMax) * zCur ≤ (1 / M.wMax) * M.wMax :=
          mul_le_mul_of_nonneg_left hz_le (div_nonneg zero_le_one hwMax.le)
      _ = 1 := by field_simp [hwMax.ne']
  have hlin : (1 - ez) ^ ((1 / M.wMax) * zCur) ≤ 1 - ez * ((1 / M.wMax) * zCur) := by
    have hbase : 1 - ez = 1 + (-ez) := by ring
    rw [hbase]
    have h1 := rpow_le_one_add_mul_of_mem_Icc (by linarith : 0 < 1 + (-ez))
      (mul_nonneg (div_nonneg zero_le_one hwMax.le) hz0) hz1
    linarith
  set pref :=
    (1 - ez) ^ (-((1 - ez) * ((S.stageLen r - dBar : ℕ) : ℝ) * lam / (M.wMax * (1 + S.eps)))) *
    (1 - ez) ^ ((1 / M.wMax) * cumZ) *
    ∏ _τ ∈ Finset.Ico (s + 1) (S.stageLen r - dBar),
      (1 - ez * (lam / (M.wMax * (1 + S.eps))))
  have hpref_nn : 0 ≤ pref := by
    dsimp only [pref]
    refine mul_nonneg (mul_nonneg (Real.rpow_nonneg h1ez.le _) (Real.rpow_nonneg h1ez.le _))
      (Finset.prod_nonneg fun _ _ ↦ ?_)
    have hfrac : lam / (M.wMax * (1 + S.eps)) ≤ 1 := by
      rw [div_le_one (mul_pos hwMax h1eps)]
      nlinarith [S.eps_pos]
    have hmul : ez * (lam / (M.wMax * (1 + S.eps))) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hfrac hez0).trans (by linarith)
    linarith
  have hlhs_eq : rewPotentialTerm inst S η_sub dBar hr actHist (s + 1) lam i ω =
      pref * (1 - ez) ^ ((1 / M.wMax) * zCur) := by
    rw [rewPotentialTerm_def]
    dsimp only
    rw [hfilt_split, Finset.sum_insert hnot_mem]
    have hexp : (1 / M.wMax) * (zCur + cumZ) = (1 / M.wMax) * cumZ + (1 / M.wMax) * zCur := by
      ring
    dsimp only [pref, ez, cumZ, zCur]
    rw [hexp, Real.rpow_add h1ez]
    ring
  have hrhs_eq : rewPotentialTerm inst S η_sub dBar hr actHist s lam i ω =
      pref * (1 - ez * (lam / (M.wMax * (1 + S.eps)))) := by
    rw [rewPotentialTerm_def]
    dsimp only
    rw [hico_split, Finset.prod_insert hnot_ico]
    dsimp only [pref, ez, cumZ]
    ring
  have hpsi_eq : pref * (-ez * ((1 / M.wMax) * zCur)) =
      zCur * psiWeight M S dBar r ez lam s cumZ := by
    rw [psiWeight_def]
    dsimp only [pref]
    have hrp : (1 - ez) ^ (-((1 - ez) * ((S.stageLen r - dBar : ℕ) : ℝ) * lam /
        (M.wMax * (1 + S.eps)))) =
        ((1 - ez) ^ ((1 - ez) * ((S.stageLen r - dBar : ℕ) : ℝ) * lam /
          (M.wMax * (1 + S.eps))))⁻¹ :=
      Real.rpow_neg h1ez.le _
    have hdiv : cumZ / M.wMax = (1 / M.wMax) * cumZ := by ring
    rw [hrp, hdiv]
    field_simp [hwMax.ne']
  have hdrift_eq : pref * (-ez * (lam / (M.wMax * (1 + S.eps)))) =
      (lam / (1 + S.eps)) * psiWeight M S dBar r ez lam s cumZ := by
    rw [psiWeight_def]
    dsimp only [pref]
    have hrp : (1 - ez) ^ (-((1 - ez) * ((S.stageLen r - dBar : ℕ) : ℝ) * lam /
        (M.wMax * (1 + S.eps)))) =
        ((1 - ez) ^ ((1 - ez) * ((S.stageLen r - dBar : ℕ) : ℝ) * lam /
          (M.wMax * (1 + S.eps))))⁻¹ :=
      Real.rpow_neg h1ez.le _
    have hdiv : cumZ / M.wMax = (1 / M.wMax) * cumZ := by ring
    rw [hrp, hdiv]
    field_simp [hwMax.ne', h1eps.ne']
  calc rewPotentialTerm inst S η_sub dBar hr actHist (s + 1) lam i ω
      = pref * (1 - ez) ^ ((1 / M.wMax) * zCur) := hlhs_eq
    _ ≤ pref * (1 - ez * ((1 / M.wMax) * zCur)) :=
        mul_le_mul_of_nonneg_left hlin hpref_nn
    _ = pref * (1 - ez * (lam / (M.wMax * (1 + S.eps)))) +
          pref * (-ez * ((1 / M.wMax) * zCur)) -
          pref * (-ez * (lam / (M.wMax * (1 + S.eps)))) := by
        ring
    _ = rewPotentialTerm inst S η_sub dBar hr actHist s lam i ω +
          (zCur - lam / (1 + S.eps)) * psiWeight M S dBar r ez lam s cumZ := by
        rw [hrhs_eq, hpsi_eq, hdrift_eq]
        ring

end AdaptivePotentialMonotonicity

end Papers.arxiv_2308_00281
