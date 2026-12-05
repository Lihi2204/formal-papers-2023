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

public import Papers.arxiv_2308_00281.CarryoverMGF
public import Papers.arxiv_2308_00281.Concentration

/-!
# Initial Stage Hybrid Potential Bounds (`s = 0`)

Formalizes the deterministic upper bounds on the stage-`r` resource, reward, and hybrid MGF
potentials `\mathcal{F}_r(S^{t^{(r)}})` at step `s = 0` (`\label{olem:A.2}`, lines 758–770), as
well as block-filtration measurability of the auxiliary offline static policy `S`.

## Main declarations

- `resPotential_zero_sum_le`, `rewPotential_zero_sum_le`, `hybridPotential_zero_bound`:
  deterministic upper bounds on the stage-`r` hybrid MGF potential at step `s = 0`.
- `measurable_staticPolicy_X`: block-filtration measurability of `(staticPolicy ...).X`.

## Source correspondence

- `ieee_revision.tex`:
  - Appendix C (`\label{olem:A.2}`, lines 758–770): `resPotential_zero_sum_le`,
    `rewPotential_zero_sum_le`, `hybridPotential_zero_bound`.
-/

public section

namespace Papers.arxiv_2308_00281

open MeasureTheory ProbabilityTheory TauCeti.Probability

section StaticInitialPotential

variable {Ir Ic J K : Type*} [Fintype Ir] [Fintype Ic] [Fintype J] [Fintype K]

/-! ### Initial Stage Potential Bounds (`s = 0`) -/

private lemma finset_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- Upper bound on the stage-`r` resource potential at `s = 0` (`\label{olem:A.2}`, lines 758–761).
-/
lemma resPotential_zero_sum_le [Nonempty Ir] [Nonempty Ic]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (S : StageSchedule M.T)
    {δ γ : ℝ} (hδ0 : 0 ≤ δ)
    (hγ_scale : 5 * (1 + S.eps) *
        Real.log (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ) / S.eps) /
        S.eps ^ 2 + 5 * δ ≤ γ)
    {r : ℕ} (hr : r < S.l) (actHist : Fin (S.stageLen r) → K) (ω : Ω) :
    ∑ t₀ : Fin (S.stageLen r), ∑ i : Ic,
      resPotentialTerm inst S δ γ hr actHist 0 i t₀ ω ≤
    ((S.stageLen r : ℝ) / (2 * (M.T : ℝ))) * S.eps * (1 + S.eps) ^ δ := by
  have h1eps : 0 < 1 + S.eps := by linarith [S.eps_pos]
  have hT_pos : (0 : ℝ) < (M.T : ℝ) := by exact_mod_cast M.hT
  have hNI_ge : (2 : ℝ) ≤ ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) := by
    have : 2 ≤ Fintype.card Ir + Fintype.card Ic :=
      Nat.add_le_add Fintype.card_pos Fintype.card_pos
    exact_mod_cast this
  have hNI_pos : (0 : ℝ) < ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) := by linarith
  have hγ_pos : 0 < γ := by
    have hlog_pos : 0 < Real.log
        (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ) / S.eps) := by
      refine Real.log_pos ?_
      rw [one_lt_div S.eps_pos]
      have hT1 : (1 : ℝ) ≤ (M.T : ℝ) := by exact_mod_cast M.hT
      nlinarith [S.eps_le_half]
    have h1 : 0 < 5 * (1 + S.eps) *
        Real.log (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ) / S.eps) /
        S.eps ^ 2 :=
      div_pos (mul_pos (mul_pos (by norm_num) h1eps) hlog_pos) (sq_pos_of_pos S.eps_pos)
    linarith
  have hterm_le : ∀ (t₀ : Fin (S.stageLen r)) (i : Ic),
      resPotentialTerm inst S δ γ hr actHist 0 i t₀ ω ≤
        (1 + S.eps) ^ δ *
          (S.eps / (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ))) := by
    intro t₀ i
    rw [resPotentialTerm_def]
    have hemp :
        Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < 0 ∧ τ.val ≤ t₀.val) = ∅ := by
      ext τ; simp
    simp only [hemp, Finset.sum_empty, mul_zero, Real.rpow_zero, mul_one]
    have hdi : 0 < M.d i := M.hd_pos i
    have hprod_le :
        (∏ τ ∈ Finset.Ico 0 (t₀.val + 1),
          (1 + S.eps * (γ * M.tailProb i (t₀.val - τ + 1) / (M.d i * (1 + S.eps))))) ≤
        Real.exp (S.eps * γ / (1 + S.eps)) := by
      calc _ ≤ ∏ τ ∈ Finset.Ico 0 (t₀.val + 1),
            Real.exp (S.eps * (γ * M.tailProb i (t₀.val - τ + 1) / (M.d i * (1 + S.eps)))) := by
            refine finset_prod_le_prod_of_nonneg _ _ _ (fun τ _ ↦ ?_) (fun τ _ ↦ ?_)
            · have : 0 ≤ S.eps * (γ * M.tailProb i (t₀.val - τ + 1) / (M.d i * (1 + S.eps))) :=
                mul_nonneg S.eps_pos.le (div_nonneg (mul_nonneg hγ_pos.le (M.htail_nonneg i _))
                  (mul_nonneg hdi.le h1eps.le))
              linarith
            · linarith [Real.add_one_le_exp
                (S.eps * (γ * M.tailProb i (t₀.val - τ + 1) / (M.d i * (1 + S.eps))))]
        _ = Real.exp (∑ τ ∈ Finset.Ico 0 (t₀.val + 1),
              S.eps * (γ * M.tailProb i (t₀.val - τ + 1) / (M.d i * (1 + S.eps)))) :=
            (Real.exp_sum _ _).symm
        _ ≤ Real.exp (S.eps * γ / (1 + S.eps)) := by
            rw [Real.exp_le_exp]
            have hsum_eq : ∑ τ ∈ Finset.Ico 0 (t₀.val + 1),
                S.eps * (γ * M.tailProb i (t₀.val - τ + 1) / (M.d i * (1 + S.eps))) =
                (S.eps * γ / (M.d i * (1 + S.eps))) *
                  ∑ τ ∈ Finset.Ico 0 (t₀.val + 1), M.tailProb i (t₀.val - τ + 1) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun τ _ ↦ by ring
            rw [hsum_eq]
            have htail_sum : ∑ τ ∈ Finset.Ico 0 (t₀.val + 1), M.tailProb i (t₀.val - τ + 1) ≤
                M.d i := by
              rw [M.hd_eq i]
              let f : ℕ → ℕ := fun τ ↦ t₀.val - τ + 1
              have hinj : Set.InjOn f (Finset.Ico 0 (t₀.val + 1)) := by
                intro a ha b hb hab
                simp only [Finset.coe_Ico, Set.mem_Ico] at ha hb
                dsimp only [f] at hab
                omega
              rw [← Finset.sum_image hinj]
              have hsplit : ∑ u ∈ (Finset.Ico 0 (t₀.val + 1)).image f, M.tailProb i u =
                  (∑ u ∈ ((Finset.Ico 0 (t₀.val + 1)).image f).filter (· ≤ M.dMax),
                    M.tailProb i u) +
                  (∑ u ∈ ((Finset.Ico 0 (t₀.val + 1)).image f).filter (fun u ↦ ¬ u ≤ M.dMax),
                    M.tailProb i u) :=
                (Finset.sum_filter_add_sum_filter_not _ _ _).symm
              rw [hsplit]
              have hz : ∑ u ∈ ((Finset.Ico 0 (t₀.val + 1)).image f).filter (fun u ↦ ¬ u ≤ M.dMax),
                  M.tailProb i u = 0 :=
                Finset.sum_eq_zero fun u hu ↦ M.htail_zero i u
                  (Nat.lt_of_not_le (Finset.mem_filter.mp hu).2)
              rw [hz, add_zero]
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun u _ _ ↦ M.htail_nonneg i u
              intro u hu
              rw [Finset.mem_filter, Finset.mem_image] at hu
              rcases hu with ⟨⟨τ, hτ, rfl⟩, hle_d⟩
              rw [Finset.mem_Ico] at hτ
              rw [Finset.mem_Icc]
              exact ⟨by dsimp only [f]; omega, hle_d⟩
            calc (S.eps * γ / (M.d i * (1 + S.eps))) *
                  ∑ τ ∈ Finset.Ico 0 (t₀.val + 1), M.tailProb i (t₀.val - τ + 1)
                ≤ (S.eps * γ / (M.d i * (1 + S.eps))) * M.d i :=
                  mul_le_mul_of_nonneg_left htail_sum
                    (div_nonneg (mul_nonneg S.eps_pos.le hγ_pos.le) (mul_nonneg hdi.le h1eps.le))
              _ = S.eps * γ / (1 + S.eps) := by field_simp [hdi.ne']
    have hrpow_split : (1 + S.eps) ^ (δ - γ) =
        (1 + S.eps) ^ δ * Real.exp (-γ * Real.log (1 + S.eps)) := by
      rw [sub_eq_add_neg, Real.rpow_add h1eps]
      rw [Real.rpow_def_of_pos h1eps, Real.rpow_def_of_pos h1eps]
      ring_nf
    have hexp_bound : Real.exp (-γ * Real.log (1 + S.eps)) * Real.exp (S.eps * γ / (1 + S.eps)) ≤
        S.eps / (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ)) := by
      rw [← Real.exp_add]
      have hlog_bd := eps_div_add_sq_le_log_one_add S.eps_pos.le S.eps_le_half
      have hγ_sub : 5 * (1 + S.eps) *
          Real.log (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ) / S.eps) /
          S.eps ^ 2 ≤ γ := by linarith
      have hexp_le : -γ * Real.log (1 + S.eps) + S.eps * γ / (1 + S.eps) ≤
          -Real.log (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ) / S.eps) := by
        have h1 : -γ * Real.log (1 + S.eps) + S.eps * γ / (1 + S.eps) =
            -γ * (Real.log (1 + S.eps) - S.eps / (1 + S.eps)) := by ring
        rw [h1]
        have h2 : S.eps ^ 2 / (5 * (1 + S.eps)) ≤ Real.log (1 + S.eps) - S.eps / (1 + S.eps) := by
          linarith
        have h3 : γ * (S.eps ^ 2 / (5 * (1 + S.eps))) ≤
            γ * (Real.log (1 + S.eps) - S.eps / (1 + S.eps)) :=
          mul_le_mul_of_nonneg_left h2 hγ_pos.le
        have hcancel : (5 * (1 + S.eps) *
            Real.log (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ) / S.eps) /
            S.eps ^ 2) * (S.eps ^ 2 / (5 * (1 + S.eps))) =
            Real.log (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ) / S.eps) := by
          field_simp [S.eps_pos.ne', h1eps.ne']
        have h4 : Real.log (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ) / S.eps) ≤
            γ * (S.eps ^ 2 / (5 * (1 + S.eps))) := by
          calc Real.log (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ) / S.eps)
              = (5 * (1 + S.eps) *
                  Real.log (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ) / S.eps) /
                  S.eps ^ 2) * (S.eps ^ 2 / (5 * (1 + S.eps))) := hcancel.symm
            _ ≤ γ * (S.eps ^ 2 / (5 * (1 + S.eps))) :=
                mul_le_mul_of_nonneg_right hγ_sub
                  (div_nonneg (sq_nonneg S.eps) (mul_nonneg (by norm_num) h1eps.le))
        linarith
      calc Real.exp (-γ * Real.log (1 + S.eps) + S.eps * γ / (1 + S.eps))
          ≤ Real.exp (-Real.log
              (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ) / S.eps)) :=
            Real.exp_le_exp.mpr hexp_le
        _ = S.eps / (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ)) := by
            rw [Real.exp_neg, Real.exp_log (div_pos (by positivity) S.eps_pos), inv_div]
    calc (1 + S.eps) ^ (δ - γ) *
          ∏ τ ∈ Finset.Ico 0 (t₀.val + 1),
            (1 + S.eps * (γ * M.tailProb i (t₀.val - τ + 1) / (M.d i * (1 + S.eps))))
        ≤ (1 + S.eps) ^ (δ - γ) * Real.exp (S.eps * γ / (1 + S.eps)) :=
          mul_le_mul_of_nonneg_left hprod_le (Real.rpow_nonneg h1eps.le _)
      _ = (1 + S.eps) ^ δ *
            (Real.exp (-γ * Real.log (1 + S.eps)) * Real.exp (S.eps * γ / (1 + S.eps))) := by
          rw [hrpow_split]; ring
      _ ≤ (1 + S.eps) ^ δ *
            (S.eps / (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_bound (Real.rpow_nonneg h1eps.le _)
  have hfrac_nn : 0 ≤ S.eps / (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ)) :=
    div_nonneg S.eps_pos.le (by positivity)
  calc ∑ t₀ : Fin (S.stageLen r), ∑ i : Ic,
        resPotentialTerm inst S δ γ hr actHist 0 i t₀ ω
      ≤ ∑ _t₀ : Fin (S.stageLen r), ∑ _i : Ic,
          (1 + S.eps) ^ δ *
            (S.eps / (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ))) :=
        Finset.sum_le_sum fun t₀ _ ↦ Finset.sum_le_sum fun i _ ↦ hterm_le t₀ i
    _ = (S.stageLen r : ℝ) * (Fintype.card Ic : ℝ) * (1 + S.eps) ^ δ *
          (S.eps / (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ))) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (S.stageLen r : ℝ) * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (1 + S.eps) ^ δ *
          (S.eps / (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ))) := by
        have hcard_le : (Fintype.card Ic : ℝ) ≤ ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_add_left (Fintype.card Ic) (Fintype.card Ir)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcard_le (Nat.cast_nonneg _))
            (Real.rpow_nonneg h1eps.le _)) hfrac_nn
    _ = ((S.stageLen r : ℝ) / (2 * (M.T : ℝ))) * S.eps * (1 + S.eps) ^ δ := by
        field_simp [hNI_pos.ne', hT_pos.ne']

/-- Upper bound on the stage-`r` reward potential at `s = 0` when `epsZ ≤ 1 / 2`
(`\label{olem:A.2}`, lines 765–770). -/
lemma rewPotential_zero_sum_le [Nonempty Ir] [Nonempty Ic]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (S : StageSchedule M.T)
    {η_sub : ℝ} (hη0 : 0 < η_sub) (hη1 : η_sub < 1)
    {dBar : ℕ} (hdBar_le : 2 * dBar ≤ S.tBase)
    {r : ℕ} (hr : r < S.l) {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ M.wMax)
    (hez_le : epsZ M S η_sub r lam ≤ 1 / 2)
    (actHist : Fin (S.stageLen r) → K) (ω : Ω) :
    ∑ i : Ir, rewPotentialTerm inst S η_sub dBar hr actHist 0 lam i ω ≤
      (Fintype.card Ir : ℝ) *
        (η_sub / (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (S.l : ℝ))) ^
          ((1 / 4 : ℝ)) := by
  have h1eps : 0 < 1 + S.eps := by linarith [S.eps_pos]
  have hwMax : 0 < M.wMax := M.hwMax
  have hl_pos : (0 : ℝ) < (S.l : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one S.hl
  have hNI_ge : (2 : ℝ) ≤ ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) := by
    have : 2 ≤ Fintype.card Ir + Fintype.card Ic :=
      Nat.add_le_add Fintype.card_pos Fintype.card_pos
    exact_mod_cast this
  have hNI_pos : (0 : ℝ) < ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) := by linarith
  have hM0_gt : 1 < 2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (S.l : ℝ) / η_sub := by
    rw [one_lt_div hη0]
    have hl1 : (1 : ℝ) ≤ (S.l : ℝ) := by exact_mod_cast S.hl
    nlinarith
  have hlog_pos : 0 < Real.log
      (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (S.l : ℝ) / η_sub) :=
    Real.log_pos hM0_gt
  have hez_eq : epsZEff M S η_sub r lam = epsZ M S η_sub r lam := by
    rw [epsZEff_def, min_eq_right hez_le]
  set ez := epsZEff M S η_sub r lam
  have hez0 : 0 ≤ ez := epsZEff_nonneg M S η_sub r lam
  have hez1 : ez ≤ 1 / 2 := epsZEff_le_half M S η_sub r lam
  have h1ez : 0 < 1 - ez := by linarith
  have hlen_pos : (0 : ℝ) < (S.stageLen r : ℝ) := by exact_mod_cast S.stageLen_pos r
  have hez_sq : ez ^ 2 = 2 * M.wMax * (1 + S.eps) *
      Real.log (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (S.l : ℝ) / η_sub) /
      ((S.stageLen r : ℝ) * lam) := by
    rw [hez_eq, epsZ_def, ite_eq_left_of_eq_true _ _ (eq_true hlam0)]
    exact Real.sq_sqrt (by positivity)
  have hactive_ge : (S.stageLen r : ℝ) / 2 ≤ ((S.stageLen r - dBar : ℕ) : ℝ) := by
    have h1 : S.stageLen r ≤ 2 * (S.stageLen r - dBar) := by
      have ht : S.tBase ≤ S.stageLen r := by
        simp only [StageSchedule.stageLen_def]
        exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
      have hd : 2 * dBar ≤ S.stageLen r := hdBar_le.trans ht
      omega
    have h2 : (S.stageLen r : ℝ) ≤ 2 * ((S.stageLen r - dBar : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  have hterm_le : ∀ i : Ir,
      rewPotentialTerm inst S η_sub dBar hr actHist 0 lam i ω ≤
        (η_sub / (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (S.l : ℝ))) ^
          ((1 / 4 : ℝ)) := by
    intro i
    rw [rewPotentialTerm_def]
    dsimp only
    have hemp : Finset.univ.filter (fun τ : Fin (S.stageLen r) ↦ τ.val < 0) = ∅ := by
      ext τ; simp
    simp only [hemp, Finset.sum_empty, mul_zero, Real.rpow_zero, mul_one]
    set N_act := ((S.stageLen r - dBar : ℕ) : ℝ)
    have hprod_le :
        (∏ _τ ∈ Finset.Ico 0 (S.stageLen r - dBar),
          (1 - ez * (lam / (M.wMax * (1 + S.eps))))) ≤
        Real.exp (-ez * N_act * lam / (M.wMax * (1 + S.eps))) := by
      rw [Finset.prod_const, Nat.card_Ico, tsub_zero]
      have hbase_nn : 0 ≤ 1 - ez * (lam / (M.wMax * (1 + S.eps))) := by
        have hfrac : lam / (M.wMax * (1 + S.eps)) ≤ 1 := by
          rw [div_le_one (mul_pos hwMax h1eps)]
          nlinarith [S.eps_pos]
        have hmul : ez * (lam / (M.wMax * (1 + S.eps))) ≤ 1 / 2 :=
          (mul_le_mul_of_nonneg_left hfrac hez0).trans (by linarith)
        linarith
      calc (1 - ez * (lam / (M.wMax * (1 + S.eps)))) ^ (S.stageLen r - dBar)
          ≤ (Real.exp (-(ez * (lam / (M.wMax * (1 + S.eps)))))) ^ (S.stageLen r - dBar) := by
            refine pow_le_pow_left₀ hbase_nn ?_ _
            linarith [Real.add_one_le_exp (-(ez * (lam / (M.wMax * (1 + S.eps)))))]
        _ = Real.exp (-ez * N_act * lam / (M.wMax * (1 + S.eps))) := by
            rw [← Real.exp_nat_mul]
            congr 1
            dsimp only [N_act]
            ring
    have hrpow_eq :
        (1 - ez) ^ (-((1 - ez) * N_act * lam / (M.wMax * (1 + S.eps)))) =
        Real.exp ((1 - ez) * (-Real.log (1 - ez)) * N_act * lam / (M.wMax * (1 + S.eps))) := by
      rw [Real.rpow_def_of_pos h1ez]
      congr 1
      ring
    have hexp_le :
        (1 - ez) * (-Real.log (1 - ez)) * N_act * lam / (M.wMax * (1 + S.eps)) +
          (-ez * N_act * lam / (M.wMax * (1 + S.eps))) ≤
        -((1 / 4 : ℝ) *
          Real.log (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (S.l : ℝ) / η_sub)) := by
      have hlog_bd := one_sub_mul_neg_log_sub_le hez0 hez1
      have h1 : (1 - ez) * (-Real.log (1 - ez)) * N_act * lam / (M.wMax * (1 + S.eps)) +
          (-ez * N_act * lam / (M.wMax * (1 + S.eps))) =
          ((1 - ez) * (-Real.log (1 - ez)) - ez) * (N_act * lam / (M.wMax * (1 + S.eps))) := by
        ring
      rw [h1]
      have hfac_nn : 0 ≤ N_act * lam / (M.wMax * (1 + S.eps)) := by positivity
      have h2 : ((1 - ez) * (-Real.log (1 - ez)) - ez) * (N_act * lam / (M.wMax * (1 + S.eps))) ≤
          (-ez ^ 2 / 4) * (N_act * lam / (M.wMax * (1 + S.eps))) :=
        mul_le_mul_of_nonneg_right hlog_bd hfac_nn
      have h3 : (1 / 4 : ℝ) *
          Real.log (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (S.l : ℝ) / η_sub) ≤
          (ez ^ 2 / 4) * (N_act * lam / (M.wMax * (1 + S.eps))) := by
        have hsub : (ez ^ 2 / 4) * ((S.stageLen r : ℝ) / 2 * lam / (M.wMax * (1 + S.eps))) ≤
            (ez ^ 2 / 4) * (N_act * lam / (M.wMax * (1 + S.eps))) := by
          gcongr
        have heval : (ez ^ 2 / 4) * ((S.stageLen r : ℝ) / 2 * lam / (M.wMax * (1 + S.eps))) =
            (1 / 4 : ℝ) *
              Real.log (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (S.l : ℝ) / η_sub) := by
          rw [hez_sq]
          field_simp [hwMax.ne', h1eps.ne', hlen_pos.ne', hlam0.ne']
        linarith
      linarith
    have hlog_inv :
        -Real.log (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (S.l : ℝ) / η_sub) =
        Real.log (η_sub / (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (S.l : ℝ))) := by
      rw [← Real.log_inv, inv_div]
    calc (1 - ez) ^ (-((1 - ez) * N_act * lam / (M.wMax * (1 + S.eps)))) *
          ∏ _τ ∈ Finset.Ico 0 (S.stageLen r - dBar),
            (1 - ez * (lam / (M.wMax * (1 + S.eps))))
        ≤ Real.exp ((1 - ez) * (-Real.log (1 - ez)) * N_act * lam / (M.wMax * (1 + S.eps))) *
            Real.exp (-ez * N_act * lam / (M.wMax * (1 + S.eps))) := by
          rw [hrpow_eq]
          exact mul_le_mul_of_nonneg_left hprod_le (Real.exp_nonneg _)
      _ = Real.exp ((1 - ez) * (-Real.log (1 - ez)) * N_act * lam / (M.wMax * (1 + S.eps)) +
            (-ez * N_act * lam / (M.wMax * (1 + S.eps)))) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-((1 / 4 : ℝ) *
            Real.log (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (S.l : ℝ) / η_sub))) :=
          Real.exp_le_exp.mpr hexp_le
      _ = (η_sub / (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (S.l : ℝ))) ^
            ((1 / 4 : ℝ)) := by
          rw [Real.rpow_def_of_pos (by positivity)]
          congr 1
          linarith
  calc ∑ i : Ir, rewPotentialTerm inst S η_sub dBar hr actHist 0 lam i ω
      ≤ ∑ _i : Ir,
          (η_sub / (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (S.l : ℝ))) ^
            ((1 / 4 : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦ hterm_le i
    _ = (Fintype.card Ir : ℝ) *
          (η_sub / (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (S.l : ℝ))) ^
            ((1 / 4 : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- Deterministic upper bound on the expected stage-`r` hybrid MGF potential `\mathcal{F}_r(0)`
at step `s = 0` (`\label{olem:A.2}`, lines 758–770). -/
theorem hybridPotential_zero_bound [Nonempty Ir] [Nonempty Ic]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (S : StageSchedule M.T)
    {δ γ η_sub : ℝ} (hδ0 : 0 ≤ δ)
    (hγ_scale : 5 * (1 + S.eps) *
        Real.log (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (M.T : ℝ) / S.eps) /
        S.eps ^ 2 + 5 * δ ≤ γ)
    (hη0 : 0 < η_sub) (hη1 : η_sub < 1)
    {dBar : ℕ} (hdBar_le : 2 * dBar ≤ S.tBase)
    {r : ℕ} (hr : r < S.l) {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ M.wMax)
    (hez_le : epsZ M S η_sub r lam ≤ 1 / 2)
    (actHist : Ω → Fin (S.stageLen r) → K) :
    hybridPotential inst S δ γ η_sub dBar hr actHist (fun _ ↦ lam) 0 ≤
      ((S.stageLen r : ℝ) / (2 * (M.T : ℝ))) * S.eps * (1 + S.eps) ^ δ +
      (Fintype.card Ir : ℝ) *
        (η_sub / (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (S.l : ℝ))) ^
          ((1 / 4 : ℝ)) := by
  have _ : IsProbabilityMeasure P := inst.hP
  rw [hybridPotential_def]
  let B := ((S.stageLen r : ℝ) / (2 * (M.T : ℝ))) * S.eps * (1 + S.eps) ^ δ +
    (Fintype.card Ir : ℝ) *
      (η_sub / (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (S.l : ℝ))) ^
        ((1 / 4 : ℝ))
  have hpt : ∀ ω,
      (∑ t₀ : Fin (S.stageLen r), ∑ i : Ic,
        resPotentialTerm inst S δ γ hr (actHist ω) 0 i t₀ ω) +
      (∑ i : Ir, rewPotentialTerm inst S η_sub dBar hr (actHist ω) 0 lam i ω) ≤ B := by
    intro ω
    exact add_le_add
      (resPotential_zero_sum_le inst S hδ0 hγ_scale hr (actHist ω) ω)
      (rewPotential_zero_sum_le inst S hη0 hη1 hdBar_le hr hlam0 hlam_le hez_le (actHist ω) ω)
  have hint_const : Integrable (fun _ : Ω ↦ B) P := integrable_const B
  by_cases hint : Integrable (fun ω ↦
      (∑ t₀ : Fin (S.stageLen r), ∑ i : Ic,
        resPotentialTerm inst S δ γ hr (actHist ω) 0 i t₀ ω) +
      (∑ i : Ir, rewPotentialTerm inst S η_sub dBar hr (actHist ω) 0 lam i ω)) P
  · calc ∫ ω, ((∑ t₀ : Fin (S.stageLen r), ∑ i : Ic,
            resPotentialTerm inst S δ γ hr (actHist ω) 0 i t₀ ω) +
          (∑ i : Ir, rewPotentialTerm inst S η_sub dBar hr (actHist ω) 0 lam i ω)) ∂P
        ≤ ∫ _ω, B ∂P := integral_mono hint hint_const hpt
      _ = B := by simp [integral_const, probReal_univ]
  · rw [integral_undef hint]
    have h1eps : 0 < 1 + S.eps := by linarith [S.eps_pos]
    have hNI_pos : (0 : ℝ) < ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) := by
      have : 2 ≤ Fintype.card Ir + Fintype.card Ic :=
        Nat.add_le_add Fintype.card_pos Fintype.card_pos
      have : (2 : ℝ) ≤ ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hl_pos : (0 : ℝ) < (S.l : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one S.hl
    have hT_pos : (0 : ℝ) < (M.T : ℝ) := by exact_mod_cast M.hT
    have h1 : 0 ≤ ((S.stageLen r : ℝ) / (2 * (M.T : ℝ))) * S.eps * (1 + S.eps) ^ δ :=
      mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) S.eps_pos.le)
        (Real.rpow_nonneg h1eps.le _)
    have h2 : 0 ≤ (Fintype.card Ir : ℝ) *
        (η_sub / (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (S.l : ℝ))) ^
          ((1 / 4 : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg _)
        (Real.rpow_nonneg (div_nonneg hη0.le (by positivity)) _)
    linarith

/-! ### Helper Properties of `staticPolicy` -/

lemma measurable_staticPolicy_X [DecidableEq J] [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) (dBar : ℕ) (xStar : J → K → ℝ)
    (t : Fin M.T) (k : K) :
    Measurable[blockSigma (atomBlock inst pIndep.coin) (histBlockSet M.T t)]
      (fun ω ↦ (staticPolicy inst pIndep S dBar xStar).X t ω k) := by
  classical
  simp_rw [staticPolicy_X_eq, staticActionAt_def]
  by_cases hwin : ∃ (r : ℕ) (hr : r < S.l) (s : Fin (S.stageLen r)),
      S.stageTime hr s = t ∧ s.val + dBar < S.stageLen r
  · simp only [hwin, ↓reduceIte]
    have hm_arr : Measurable[blockSigma (atomBlock inst pIndep.coin) (histBlockSet M.T t)]
        (inst.arrival t) :=
      measurable_arrival_blockSigma inst pIndep.coin
        (by simp : (t, AtomKind.arrival) ∈ histBlockSet M.T t)
    have hm_coin : Measurable[blockSigma (atomBlock inst pIndep.coin) (histBlockSet M.T t)]
        (pIndep.coin t) :=
      measurable_coin_blockSigma inst pIndep.coin
        (by simp : (t, AtomKind.coin) ∈ histBlockSet M.T t)
    have heq : (fun ω ↦ if staticAction M (staticDist M xStar S.eps (inst.arrival t ω))
          (pIndep.coin t ω) = k then (1 : ℝ) else 0) =
        fun ω ↦ ∑ j : J, if inst.arrival t ω = j then
          (if staticAction M (staticDist M xStar S.eps j) (pIndep.coin t ω) = k
           then (1 : ℝ) else 0) else 0 := by
      ext ω
      rw [Finset.sum_eq_single (inst.arrival t ω)]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    exact Measurable.ite (hm_arr (measurableSet_singleton j))
      ((measurable_staticAction_eq_ind M (staticDist M xStar S.eps j) k).comp hm_coin)
      measurable_const
  · simp only [hwin, ↓reduceIte]
    exact measurable_const

lemma finset_measureReal_biUnion_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ι : Type*} (s : Finset ι) (E : ι → Set Ω) :
    P.real (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, P.real (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)

end StaticInitialPotential

end Papers.arxiv_2308_00281
