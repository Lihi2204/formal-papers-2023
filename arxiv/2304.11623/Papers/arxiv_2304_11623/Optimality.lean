module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Abolpour, MohammadJavad Salehi, Antti
   Tölli, "Cache-Aided Communications in MISO Networks with Dynamic User Behavior: A Universal
   Solution", arXiv:2304.11623 (v1), https://arxiv.org/abs/2304.11623. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11623.StrategyADoF
public import Papers.arxiv_2304_11623.StrategyBDoF

import PaperLib.Algebra.Order.FloorDiv
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Regime Feasibility, Uniform Optimality, DoF Loss, and Errata Counterexamples

Formalization of Section 3 regime feasibility (`Strategy A` regimes 1–2 and `Strategy B`),
Remark `\label{rem: optimal}` (Appendix `\label{apx: proof DoF alphaleta uniform}`), Section 4
non-uniform DoF loss and no-SIC uniform comparison, Remark `\label{rem: DoF max alphaleta}`
(Appendix `\label{apx: Proof DoF max alphaleta}`), verified errata boundary counterexamples, and
standing-hypothesis non-vacuity on `EuclideanSpace ℂ (Fin 5)` for `arXiv:2304.11623v1`, verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2304_11623.strategyA_regime1_feasible`, `strategyA_regime2_feasible`,
  `strategyB_regime_feasible`: Section 3 parameter admissibility and interference-set bounds.
- `Papers.arxiv_2304_11623.rem_optimal_alpha_le_etaHat`, `rem_optimal_alpha_gt_etaHat_int`,
  `rem_optimal_alpha_gt_etaHat_nonint`, `strategyA_lt_strategyB_uniform_nonint`,
  `strategyA_lt_strategyB_nonuniform_nonint`: uniform optimality across all three regimes and
  Section 3.B Footnote 2 Strategy A vs. Strategy B comparisons.
- `Papers.arxiv_2304_11623.strategyA_dof_loss_nonuniform`,
  `strategyA_no_sic_uniform_comparison`: Section 4 DoF loss and no-SIC unicast comparison.
- `Papers.arxiv_2304_11623.rem_dof_max_etaHat_le_alpha`, `rem_dof_max_etaHat_global_opt`,
  `rem_dof_max_etaHat_le_alpha_of_le`: optimality of `η̂ = η₀` for `Q = t + 1`, `η₀ ≤ α`.
- `Papers.arxiv_2304_11623.errata_strategyA_slot_ne_rate_of_uc_pos`,
  `errata_strategyB_slot_ne_rate_of_uc_pos`, `errata_rem_optimal_requires_Q_le_P`,
  `errata_dof_loss_requires_pos_profiles`, `errata_dof_loss_requires_pos_profiles_strict`,
  `errata_footnote2_strategyB_lt_strategyA_of_empty_profile`,
  `errata_footnote2_strategyB_infeasible_of_Q_gt_P`, `errata_footnote2_slot_lt_of_uc_pos`,
  `standing_hypotheses_nonvacuous`: verified counterexamples and joint non-vacuity witness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.11623v1`):
- Sections 3.A.1, 3.A.2, 3.B (including Footnote 2): `strategyA_regime1_feasible`,
  `strategyA_regime2_feasible`, `strategyB_regime_feasible`,
  `strategyA_lt_strategyB_uniform_nonint`, `strategyA_lt_strategyB_nonuniform_nonint`.
- Remark `\label{rem: optimal}` and Appendix `\label{apx: proof DoF alphaleta uniform}`:
  `rem_optimal_alpha_le_etaHat`, `rem_optimal_alpha_gt_etaHat_int`,
  `rem_optimal_alpha_gt_etaHat_nonint`.
- Section 4 DoF loss and no-SIC comparison: `strategyA_dof_loss_nonuniform`,
  `strategyA_no_sic_uniform_comparison`.
- Remark `\label{rem: DoF max alphaleta}` and Appendix `\label{apx: Proof DoF max alphaleta}`:
  `rem_dof_max_etaHat_le_alpha`, `rem_dof_max_etaHat_global_opt`.

## Formalization Notes

See `README.md#formalization-notes` for verified counterexamples covering the `K_U ≠ 0`
subpacket-rate vs. slot-count mismatch, the `Q ≤ P` uniform feasibility bound, the non-empty
leading-profile requirement in the Section 4 DoF-loss formula, and the feasibility, non-empty
profile, and `K_U = 0` requirements for Section 3.B Footnote 2.
-/

namespace Papers.arxiv_2304_11623

public section

section PrivateHelpers

private theorem antitone_of_forall_eq {P etaHat : ℕ} {eta : Fin P → ℕ}
    (heta : ∀ p : Fin P, eta p = etaHat) : Antitone eta := fun a b _ ↦ by rw [heta a, heta b]

private theorem ucCount_eq_zero_of_forall_eq {P etaHat : ℕ} {eta : Fin P → ℕ}
    (heta : ∀ p : Fin P, eta p = etaHat) : ucCount etaHat eta = 0 := by
  rw [ucCount_def]
  exact Finset.sum_eq_zero fun p _ ↦ by rw [delta_apply, heta p, min_self, Nat.sub_self]

private theorem totalUsers_of_forall_eq {P etaHat : ℕ} {eta : Fin P → ℕ}
    (heta : ∀ p : Fin P, eta p = etaHat) : totalUsers eta = P * etaHat := by
  rw [totalUsers_def]; simp only [heta, Finset.sum_const, Finset.card_fin, smul_eq_mul]

private theorem strategyAD_of_forall_eq {P beta etaHat : ℕ} {eta : Fin P → ℕ}
    (heta : ∀ p : Fin P, eta p = etaHat) (hpos : 0 < etaHat) (hbeta : beta ≤ etaHat)
    (r : Fin P) : strategyAD beta etaHat eta r = etaHat := by
  have hd : delta etaHat eta r = etaHat := by rw [delta_apply, heta r, min_self]
  rw [strategyAD_apply, ite_eq_right_iff.mpr (fun h ↦ absurd (hd ▸ h) hpos.ne'),
    phiA_apply, hd, max_eq_right hbeta]

private theorem sum_strategyAD_choose_const {P Q beta etaHat : ℕ} {eta : Fin P → ℕ}
    (hQ : 1 ≤ Q) (hQP : Q ≤ P)
    (hAD : ∀ r : Fin (P - Q + 1), strategyAD beta etaHat eta ⟨r.1, by omega⟩ = etaHat) :
    (∑ r : Fin (P - Q + 1),
      (strategyAD beta etaHat eta ⟨r.1, by omega⟩ : ℝ) *
        ((P - r.1 - 1).choose (Q - 1) : ℝ)) = (etaHat : ℝ) * (P.choose Q : ℝ) := by
  rw [Finset.sum_congr rfl (fun r _ ↦ by rw [hAD r]), ← Finset.mul_sum]
  congr 1; exact_mod_cast sum_fin_choose_sub_eq hQ hQP

private theorem choose_pred_div_choose {P Q : ℕ} (hQ : 1 ≤ Q) (hQP : Q ≤ P) :
    ((P - 1).choose (Q - 1) : ℝ) / (P.choose Q : ℝ) = (Q : ℝ) / (P : ℝ) := by
  have hid : (P : ℝ) * ((P - 1).choose (Q - 1) : ℝ) = (Q : ℝ) * (P.choose Q : ℝ) := by
    exact_mod_cast mul_choose_eq hQ (le_trans hQ hQP)
  field_simp [Nat.cast_ne_zero.mpr (by omega : P ≠ 0),
    Nat.cast_ne_zero.mpr (Nat.choose_pos hQP).ne']; linarith

private theorem le_etaHat_of_ucCount_eq_zero {P etaHat : ℕ} {eta : Fin P → ℕ}
    (hKU : ucCount etaHat eta = 0) (p : Fin P) : eta p ≤ etaHat := by
  rw [ucCount_def, Finset.sum_eq_zero_iff] at hKU
  have hp := hKU p (Finset.mem_univ p); rw [delta_apply] at hp; omega

private theorem le_head_of_antitone {P : ℕ} (hP : 1 ≤ P) {eta : Fin P → ℕ}
    (hAnt : Antitone eta) (p : Fin P) : eta p ≤ eta ⟨0, hP⟩ :=
  hAnt (Fin.mk_le_mk.mpr (Nat.zero_le p.1))

private theorem ucCount_eq_zero_of_head_le {P etaHat : ℕ} (hP : 1 ≤ P) {eta : Fin P → ℕ}
    (hAnt : Antitone eta) (hle : eta ⟨0, hP⟩ ≤ etaHat) : ucCount etaHat eta = 0 := by
  rw [ucCount_def]
  exact Finset.sum_eq_zero fun p _ ↦ by
    rw [delta_apply, min_eq_right (le_trans (le_head_of_antitone hP hAnt p) hle), Nat.sub_self]

private theorem eta_eq_zero_iff_delta_eq_zero {P etaHat : ℕ} (hetaHat : 1 ≤ etaHat)
    (eta : Fin P → ℕ) (p : Fin P) : eta p = 0 ↔ delta etaHat eta p = 0 := by
  rw [delta_apply]; omega

private theorem strategyAD_div_ge_div_head {P beta etaHat : ℕ} (hP : 1 ≤ P)
    {eta : Fin P → ℕ} (hAnt : Antitone eta) (hbeta1 : 1 ≤ beta) (hetaHat : 1 ≤ etaHat)
    (hhead : 1 ≤ eta ⟨0, hP⟩) (r : Fin P) :
    (strategyAD (eta ⟨0, hP⟩) (eta ⟨0, hP⟩) eta r : ℝ) / ((eta ⟨0, hP⟩ : ℕ) : ℝ) ≤
      (strategyAD beta etaHat eta r : ℝ) / (beta : ℝ) := by
  by_cases hr : eta r = 0
  · rw [strategyAD_apply, ite_eq_left_iff.mpr
        (fun h ↦ absurd ((eta_eq_zero_iff_delta_eq_zero hhead eta r).mp hr) h),
      strategyAD_apply, ite_eq_left_iff.mpr
        (fun h ↦ absurd ((eta_eq_zero_iff_delta_eq_zero hetaHat eta r).mp hr) h)]; simp
  · have hle := le_head_of_antitone hP hAnt r
    have hdp : delta (eta ⟨0, hP⟩) eta r = eta r := by rw [delta_apply, min_eq_right hle]
    have hr1 : strategyAD (eta ⟨0, hP⟩) (eta ⟨0, hP⟩) eta r = eta ⟨0, hP⟩ := by
      rw [strategyAD_apply, ite_eq_right_iff.mpr (fun h ↦ absurd (hdp ▸ h) hr),
        phiA_apply, hdp, max_eq_left hle]
    have hr2 : beta ≤ strategyAD beta etaHat eta r := by
      rw [strategyAD_apply, ite_eq_right_iff.mpr
        (fun h ↦ absurd h fun h' ↦ hr ((eta_eq_zero_iff_delta_eq_zero hetaHat eta r).mpr h'))]
      exact beta_le_phiA beta etaHat eta r
    rw [hr1, div_self (Nat.cast_ne_zero.mpr (by omega))]
    exact (one_le_div (Nat.cast_pos.mpr hbeta1)).mpr (by exact_mod_cast hr2)

private theorem sum_strategyAD_head_pos {P t : ℕ} (hP : 1 ≤ P) (htP : t < P)
    {eta : Fin P → ℕ} (hhead : 0 < eta ⟨0, hP⟩) :
    0 < ∑ r : Fin (P - (t + 1) + 1),
      (strategyAD (eta ⟨0, hP⟩) (eta ⟨0, hP⟩) eta ⟨r.1, by omega⟩ : ℝ) *
        ((P - r.1 - 1).choose t : ℝ) := by
  refine Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _, ?_⟩
  have hAD0 : 0 < strategyAD (eta ⟨0, hP⟩) (eta ⟨0, hP⟩) eta ⟨0, by omega⟩ := by
    change 0 < strategyAD (eta ⟨0, hP⟩) (eta ⟨0, hP⟩) eta ⟨0, hP⟩
    rw [strategyAD_apply, ite_eq_right_iff.mpr
        (fun h ↦ absurd h (by rw [delta_apply, min_self]; exact hhead.ne')), phiA_apply]
    exact lt_of_lt_of_le hhead (le_max_left _ _)
  exact mul_pos (Nat.cast_pos.mpr hAD0) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))

private theorem linearIndepOn_vandermonde {ι : Type*} [Fintype ι] {L : ℕ}
    (S : Finset ι) (hS : S.card ≤ L) :
    let b := EuclideanSpace.basisFun (Fin L) ℂ
    let x : ι → ℂ := fun u ↦ ((Fintype.equivFin ι u : ℕ) : ℂ)
    let h : ι → EuclideanSpace ℂ (Fin L) := fun u ↦ ∑ j : Fin L, (x u ^ j.1) • b j
    LinearIndepOn ℂ h (S : Set ι) := by
  intro b x h; rw [linearIndepOn_iff]; intro l hl_supp hl_sum
  have hswap : (∑ j : Fin L, (∑ w ∈ S, l w * x w ^ j.1) • b j) = 0 := by
    simp_rw [Finset.sum_smul]; rw [Finset.sum_comm]
    calc ∑ w ∈ S, ∑ j : Fin L, (l w * x w ^ j.1) • b j
        = ∑ w ∈ S, l w • h w := Finset.sum_congr rfl fun w _ ↦ by
          simp only [h, Finset.smul_sum, smul_smul]
      _ = 0 := by
          rw [← hl_sum, Finsupp.linearCombination_apply, Finsupp.sum]
          exact (Finset.sum_subset (fun w hw ↦ hl_supp hw) fun w _ hw ↦ by
            rw [Finsupp.notMem_support_iff.mp hw, zero_smul]).symm
  have hcoeff := Fintype.linearIndependent_iff.mp b.toBasis.linearIndependent
    (fun j ↦ ∑ w ∈ S, l w * x w ^ j.1) hswap
  let e : Fin S.card ≃ S := S.equivFin.symm
  have hv0 : (fun k : Fin S.card ↦ l (e k).1) = 0 :=
    Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (fun k₁ k₂ hEq ↦ e.injective <|
      Subtype.ext <| (Fintype.equivFin ι).injective <| Fin.ext <| Nat.cast_injective hEq)
      fun i ↦ by
        rw [Fintype.sum_equiv e (fun k ↦ l (e k).1 * x (e k).1 ^ (i : ℕ))
            (fun w ↦ l w.1 * x w.1 ^ i.1) (fun _ ↦ rfl), Finset.univ_eq_attach,
          Finset.sum_attach S (fun w ↦ l w * x w ^ i.1)]
        exact hcoeff (Fin.castLE hS i)
  ext u
  by_cases hu : u ∈ S
  · have hval := congrArg (fun fn : Fin S.card → ℂ ↦ fn (e.symm ⟨u, hu⟩)) hv0
    rwa [← (e.apply_symm_apply ⟨u, hu⟩).symm] at hval
  · exact Finsupp.notMem_support_iff.mp (fun hmem ↦ hu (hl_supp hmem))

end PrivateHelpers

section RegimeFeasibility

/-- Strategy A Regime 1 (`1 ≤ α ≤ η̂`, `t < P`): `Q := t + 1` and `β := α` satisfy
`t + 1 ≤ Q ≤ P`, `β ≤ min α η̂`, `(Q - t) * β ≤ α`, and interference cardinality `≤ α`. -/
theorem strategyA_regime1_feasible {P alpha etaHat t : ℕ}
    (halpha : 1 ≤ alpha) (haeta : alpha ≤ etaHat) (htP : t < P)
    (eta : Fin P → ℕ) (r : Fin P) (c : ℕ) {M Λ : Finset (Fin P)}
    (hM : M ∈ strategyATailProfiles (t + 1) r)
    (hΛ : Λ ∈ (strategyAProfileGroup r M).powersetCard t) :
    let Q := t + 1; let beta := alpha
    1 ≤ beta ∧ t + 1 ≤ Q ∧ Q ≤ P ∧ beta ≤ min alpha etaHat ∧
      (Q - t) * beta ≤ alpha ∧
      (strategyAInterferenceSet beta etaHat eta r c M Λ).card ≤ alpha := by
  refine ⟨halpha, le_rfl, by omega, le_min le_rfl haeta, by simp, ?_⟩
  simpa using card_strategyAInterferenceSet_le (t + 1) t (by omega) alpha etaHat eta r c hM hΛ

/-- Strategy A Regime 2 (`1 ≤ η̂ < α`, `t + 1 ≤ Q ≤ t + ⌊α / η̂⌋`, `Q ≤ P`): `β := η̂`
satisfies `β ≤ min α η̂`, `(Q - t) * β ≤ α`, and interference cardinality `≤ α`. -/
theorem strategyA_regime2_feasible {P alpha etaHat t Q : ℕ}
    (hetaHat : 1 ≤ etaHat) (hlt : etaHat < alpha) (htQ : t + 1 ≤ Q)
    (hQle : Q ≤ t + alpha / etaHat) (hQP : Q ≤ P)
    (eta : Fin P → ℕ) (r : Fin P) (c : ℕ) {M Λ : Finset (Fin P)}
    (hM : M ∈ strategyATailProfiles Q r)
    (hΛ : Λ ∈ (strategyAProfileGroup r M).powersetCard t) :
    let beta := etaHat
    1 ≤ beta ∧ t + 1 ≤ Q ∧ Q ≤ P ∧ beta ≤ min alpha etaHat ∧
      (Q - t) * beta ≤ alpha ∧
      (strategyAInterferenceSet beta etaHat eta r c M Λ).card ≤ alpha := by
  have hinterf : (Q - t) * etaHat ≤ alpha := le_trans
    (Nat.mul_le_mul_right etaHat (by omega : Q - t ≤ alpha / etaHat))
    (Nat.div_mul_le_self alpha etaHat)
  exact ⟨hetaHat, htQ, hQP, le_min (le_of_lt hlt) le_rfl, hinterf,
    le_trans (card_strategyAInterferenceSet_le Q t (by omega) etaHat etaHat eta r c hM hΛ)
      hinterf⟩

/-- Strategy B regime (`0 < η̂ < α`, `¬ η̂ ∣ α`, `Q = t + ⌊α / η̂⌋ + 1 ≤ P`): `Q` equals
`t + ⌈α / η̂⌉₊`, `2 ≤ Q`, and every active user set has cardinality `≤ α`. -/
theorem strategyB_regime_feasible {P alpha etaHat t Q : ℕ}
    (hetaHat : 0 < etaHat) (hlt : etaHat < alpha) (hndiv : ¬ etaHat ∣ alpha)
    (hQeq : Q = t + alpha / etaHat + 1) (hQP : Q ≤ P)
    (eta : Fin P → ℕ) (r : Fin P) (m : Fin etaHat) (B : Finset (Fin P))
    (n : Fin (nu2 Q t)) :
    Q = t + ⌈(alpha : ℝ) / (etaHat : ℝ)⌉₊ ∧ 2 ≤ Q ∧ Q ≤ P ∧
      (strategyBActiveUsers Q t etaHat (theta alpha etaHat) eta r m B n).card ≤ alpha := by
  have hdiv : 1 ≤ alpha / etaHat := Nat.div_pos (le_of_lt hlt) hetaHat
  exact ⟨by rw [hQeq, ceil_div_eq_div_add_one hetaHat hndiv, add_assoc], by omega, hQP,
    card_strategyBActiveUsers_le hQeq eta r m B n⟩

end RegimeFeasibility

section UniformOptimality

/-- Remark `\ref{rem: optimal}`, Regime 1 (`α ≤ η̂`): for uniform `η ≡ η̂`, `1 ≤ α ≤ η̂`, and
`1 ≤ t < P`, Strategy A with `Q = t + 1` and `β = α` achieves `α * (Pγ + 1)` under both DoFs. -/
theorem rem_optimal_alpha_le_etaHat {P alpha etaHat t : ℕ} {eta : Fin P → ℕ}
    (heta : ∀ p : Fin P, eta p = etaHat)
    (halpha : 1 ≤ alpha) (haeta : alpha ≤ etaHat) (ht : 1 ≤ t) (htP : t < P) :
    strategyADoFSlot alpha alpha etaHat t (t + 1) eta (by omega) (by omega) =
      (alpha : ℝ) * ((P : ℝ) * cacheRatio t P + 1) ∧
    strategyADoFRate alpha alpha etaHat t (t + 1) eta (by omega) (by omega) =
      (alpha : ℝ) * ((P : ℝ) * cacheRatio t P + 1) := by
  have hKU := ucCount_eq_zero_of_forall_eq heta
  have hetaPos : 0 < etaHat := lt_of_lt_of_le halpha haeta
  have heta_ne : (etaHat : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hetaPos.ne'
  have hPne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch := choose_pred_div_choose (P := P) (Q := t + 1) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at hch
  have hslot : strategyADoFSlot alpha alpha etaHat t (t + 1) eta (by omega) (by omega) =
      (alpha : ℝ) * ((P : ℝ) * cacheRatio t P + 1) := by
    rw [thm_dof_strategyA_slot_of_ucCount_eq_zero alpha alpha etaHat t (t + 1)
        (antitone_of_forall_eq heta) (by omega) (by omega) hKU,
      sum_strategyAD_choose_const (by omega) (by omega)
        (fun r ↦ strategyAD_of_forall_eq heta hetaPos haeta ⟨r.1, by omega⟩),
      totalUsers_of_forall_eq heta, cacheRatio_def]
    push_cast
    rw [show ((P : ℝ) * (etaHat : ℝ) * ((P - 1).choose t : ℝ) * (alpha : ℝ)) /
          ((etaHat : ℝ) * (P.choose (t + 1) : ℝ)) =
        (P : ℝ) * (alpha : ℝ) * (((P - 1).choose t : ℝ) / (P.choose (t + 1) : ℝ)) from by
      field_simp [heta_ne], hch]
    push_cast; field_simp [hPne]
  exact ⟨hslot, by rw [strategyADoFRate_eq_slot_of_eq alpha alpha etaHat t (t + 1) eta
    (by omega) (by omega) (Or.inl hKU), hslot]⟩

/-- Remark `\ref{rem: optimal}`, Regime 2 (`α > η̂`, `η̂ ∣ α`): for uniform `η ≡ η̂`, `1 ≤ t`, and
`Q = t + α / η̂ ≤ P`, Strategy A (`β = η̂`) achieves `Kγ + α` under both DoFs. -/
theorem rem_optimal_alpha_gt_etaHat_int {P alpha etaHat t Q : ℕ} {eta : Fin P → ℕ}
    (heta : ∀ p : Fin P, eta p = etaHat)
    (hetaHat : 0 < etaHat) (hlt : etaHat < alpha) (hdvd : etaHat ∣ alpha)
    (ht : 1 ≤ t) (hQeq : Q = t + alpha / etaHat) (hQP : Q ≤ P) :
    strategyADoFSlot alpha etaHat etaHat t Q eta (hQeq ▸ Nat.le_add_right_of_le ht) hQP =
      (totalUsers eta : ℝ) * cacheRatio t P + (alpha : ℝ) ∧
    strategyADoFRate alpha etaHat etaHat t Q eta (hQeq ▸ Nat.le_add_right_of_le ht) hQP =
      (totalUsers eta : ℝ) * cacheRatio t P + (alpha : ℝ) := by
  have hdiv : 1 ≤ alpha / etaHat := Nat.div_pos (le_of_lt hlt) hetaHat
  have htQ : t + 1 ≤ Q := hQeq ▸ Nat.add_le_add_left hdiv t
  have hQ : 1 ≤ Q := le_trans (Nat.le_add_left 1 t) htQ
  have hKU := ucCount_eq_zero_of_forall_eq heta
  have heta_ne : (etaHat : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hetaHat.ne'
  have hPne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hslot : strategyADoFSlot alpha etaHat etaHat t Q eta
        (hQeq ▸ Nat.le_add_right_of_le ht) hQP =
      (totalUsers eta : ℝ) * cacheRatio t P + (alpha : ℝ) := by
    rw [thm_dof_strategyA_slot_of_ucCount_eq_zero alpha etaHat etaHat t Q
        (antitone_of_forall_eq heta) hQ hQP hKU, sum_strategyAD_choose_const hQ hQP
        (fun r ↦ strategyAD_of_forall_eq heta hetaHat le_rfl ⟨r.1, by omega⟩),
      totalUsers_of_forall_eq heta, cacheRatio_def]
    push_cast
    rw [show ((P : ℝ) * (etaHat : ℝ) * ((P - 1).choose (Q - 1) : ℝ) * (etaHat : ℝ)) /
          ((etaHat : ℝ) * (P.choose Q : ℝ)) =
        (P : ℝ) * (etaHat : ℝ) * (((P - 1).choose (Q - 1) : ℝ) / (P.choose Q : ℝ)) from by
      field_simp [heta_ne], choose_pred_div_choose hQ hQP,
      show (P : ℝ) * (etaHat : ℝ) * ((Q : ℝ) / (P : ℝ)) = (Q : ℝ) * (etaHat : ℝ) from by
        field_simp [hPne], hQeq, Nat.cast_add, add_mul,
      show ((alpha / etaHat : ℕ) : ℝ) * (etaHat : ℝ) = (alpha : ℝ) from by
        exact_mod_cast Nat.div_mul_cancel hdvd]
    field_simp [hPne]
  exact ⟨hslot, by rw [strategyADoFRate_eq_slot_of_eq alpha etaHat etaHat t Q eta
    htQ hQP (Or.inl hKU), hslot]⟩

/-- Remark `\ref{rem: optimal}`, Regime 3 (`α > η̂`, `¬ η̂ ∣ α`): for uniform `η ≡ η̂` and
`Q = t + ⌈α / η̂⌉₊ ≤ P`, Strategy B achieves `Kγ + α` under both DoFs. -/
theorem rem_optimal_alpha_gt_etaHat_nonint {P alpha etaHat t Q : ℕ} {eta : Fin P → ℕ}
    (heta : ∀ p : Fin P, eta p = etaHat)
    (hetaHat : 0 < etaHat) (hlt : etaHat < alpha) (hndiv : ¬ etaHat ∣ alpha)
    (hQeq : Q = t + ⌈(alpha : ℝ) / (etaHat : ℝ)⌉₊) (hQP : Q ≤ P) :
    strategyBDoFSlot Q t etaHat alpha eta =
      (totalUsers eta : ℝ) * cacheRatio t P + (alpha : ℝ) ∧
    strategyBDoFRate Q t etaHat alpha eta =
      (totalUsers eta : ℝ) * cacheRatio t P + (alpha : ℝ) := by
  have hQeq' : Q = t + alpha / etaHat + 1 := by
    rw [hQeq, ceil_div_eq_div_add_one hetaHat hndiv, add_assoc]
  have hdiv : 1 ≤ alpha / etaHat := Nat.div_pos (le_of_lt hlt) hetaHat
  have hQ2 : 2 ≤ Q := by rw [hQeq']; omega
  have hKU := ucCount_eq_zero_of_forall_eq heta
  have hPne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heta_ne : (etaHat : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hetaHat.ne'
  have hch_ne : (((P - 1).choose (Q - 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hnu_ne : ((nu2 Q t : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (nu2_pos Q t).ne'
  have hslot : strategyBDoFSlot Q t etaHat alpha eta =
      (totalUsers eta : ℝ) * cacheRatio t P + (alpha : ℝ) := by
    rw [(thm_dof_strategyB_slot Q t etaHat alpha eta hQ2 hQP hetaHat hQeq'
        (antitone_of_forall_eq heta)).2.1 hKU,
      strategyBNM_eq_of_forall_pos (t := t) hQ2 hQP hetaHat (alpha := alpha) eta
        (fun p ↦ by rw [heta p]; exact hetaHat),
      totalUsers_of_forall_eq heta, cacheRatio_def]
    push_cast; field_simp [hPne, heta_ne, hch_ne, hnu_ne]
  exact ⟨hslot, by rw [strategyBDoFRate_eq_slot_of_eq Q t etaHat alpha eta (Or.inl hKU), hslot]⟩

/-- Uniform case of Section 3.B Footnote 2 (`α > η̂`, `¬ η̂ ∣ α`): for uniform `η ≡ η̂`, any
Strategy A choice `t + 1 ≤ Q_A ≤ t + ⌊α / η̂⌋` (`β = η̂`) achieves strictly smaller DoF than
Strategy B with `Q_B = t + ⌈α / η̂⌉₊ ≤ P`. See `strategyA_lt_strategyB_nonuniform_nonint` for the
sharp non-uniform repair (`K_U = 0`, `∀ p, 0 < η p`, `Q_B ≤ P`) and `README.md#formalization-notes`
for boundary
counterexamples when these hypotheses are omitted. -/
theorem strategyA_lt_strategyB_uniform_nonint {P alpha etaHat t Q_A Q_B : ℕ}
    {eta : Fin P → ℕ} (heta : ∀ p : Fin P, eta p = etaHat)
    (hetaHat : 0 < etaHat) (hlt : etaHat < alpha) (hndiv : ¬ etaHat ∣ alpha)
    (htQ_A : t + 1 ≤ Q_A) (hQ_Ale : Q_A ≤ t + alpha / etaHat)
    (hQ_Beq : Q_B = t + ⌈(alpha : ℝ) / (etaHat : ℝ)⌉₊) (hQ_BP : Q_B ≤ P) :
    strategyADoFSlot alpha etaHat etaHat t Q_A eta (by omega)
        (le_trans hQ_Ale (le_trans (by
          rw [hQ_Beq, ceil_div_eq_div_add_one hetaHat hndiv]
          omega) hQ_BP)) <
      strategyBDoFSlot Q_B t etaHat alpha eta ∧
    strategyADoFRate alpha etaHat etaHat t Q_A eta (by omega)
        (le_trans hQ_Ale (le_trans (by
          rw [hQ_Beq, ceil_div_eq_div_add_one hetaHat hndiv]
          omega) hQ_BP)) <
      strategyBDoFRate Q_B t etaHat alpha eta := by
  have hQ_AP : Q_A ≤ P := le_trans hQ_Ale (le_trans (by
    rw [hQ_Beq, ceil_div_eq_div_add_one hetaHat hndiv]; omega) hQ_BP)
  have hQ_Apos : 1 ≤ Q_A := by omega
  have hKU := ucCount_eq_zero_of_forall_eq heta
  have heta_ne : (etaHat : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hetaHat.ne'
  have hPne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hA_slot : strategyADoFSlot alpha etaHat etaHat t Q_A eta hQ_Apos hQ_AP =
      (Q_A : ℝ) * (etaHat : ℝ) := by
    rw [thm_dof_strategyA_slot_of_ucCount_eq_zero alpha etaHat etaHat t Q_A
        (antitone_of_forall_eq heta) hQ_Apos hQ_AP hKU,
      sum_strategyAD_choose_const hQ_Apos hQ_AP
        (fun r ↦ strategyAD_of_forall_eq heta hetaHat le_rfl ⟨r.1, by omega⟩),
      totalUsers_of_forall_eq heta, Nat.cast_mul,
      show ((P : ℝ) * (etaHat : ℝ) * ((P - 1).choose (Q_A - 1) : ℝ) * (etaHat : ℝ)) /
          ((etaHat : ℝ) * (P.choose Q_A : ℝ)) =
        (P : ℝ) * (etaHat : ℝ) * (((P - 1).choose (Q_A - 1) : ℝ) / (P.choose Q_A : ℝ)) from by
        field_simp [heta_ne],
      choose_pred_div_choose hQ_Apos hQ_AP]
    field_simp [hPne]
  have hA_rate : strategyADoFRate alpha etaHat etaHat t Q_A eta hQ_Apos hQ_AP =
      (Q_A : ℝ) * (etaHat : ℝ) := by
    rw [strategyADoFRate_eq_slot_of_eq alpha etaHat etaHat t Q_A eta htQ_A hQ_AP (Or.inl hKU),
      hA_slot]
  have hB := rem_optimal_alpha_gt_etaHat_nonint heta hetaHat hlt hndiv hQ_Beq hQ_BP
  have hmod_pos : 0 < alpha % etaHat :=
    Nat.pos_of_ne_zero (fun h ↦ hndiv (Nat.dvd_of_mod_eq_zero h))
  have hlt_nat : Q_A * etaHat < t * etaHat + alpha := by
    have h1 : Q_A * etaHat ≤ (t + alpha / etaHat) * etaHat :=
      Nat.mul_le_mul_right etaHat hQ_Ale
    have hdiv := Nat.div_add_mod alpha etaHat
    nlinarith
  have hlt_real : (Q_A : ℝ) * (etaHat : ℝ) <
      (totalUsers eta : ℝ) * cacheRatio t P + (alpha : ℝ) := by
    rw [totalUsers_of_forall_eq heta, cacheRatio_def]
    have hltR : ((Q_A * etaHat : ℕ) : ℝ) < ((t * etaHat + alpha : ℕ) : ℝ) :=
      Nat.cast_lt.mpr hlt_nat
    push_cast at hltR ⊢
    have hKeq : ((P : ℝ) * (etaHat : ℝ)) * ((t : ℝ) / (P : ℝ)) = (t : ℝ) * (etaHat : ℝ) := by
      field_simp [hPne]
    rw [hKeq]
    exact hltR
  exact ⟨by rw [hA_slot, hB.1]; exact hlt_real, by rw [hA_rate, hB.2]; exact hlt_real⟩

/-- Sharp non-uniform repair of Section 3.B Footnote 2 (`α > η̂`, `¬ η̂ ∣ α`): whenever `K_U = 0`,
all caching profiles are non-empty (`∀ p, 0 < η p`), and Strategy B is feasible (`Q_B ≤ P`), any
Strategy A choice `t + 1 ≤ Q_A ≤ t + ⌊α / η̂⌋` (`β = η̂`) achieves strictly smaller DoF than
Strategy B with `Q_B = t + ⌈α / η̂⌉₊` under both slot-count and subpacket-rate normalizations
(specifically `(K / P) * Q_A < (K / P) * (t + α / η̂)`). -/
theorem strategyA_lt_strategyB_nonuniform_nonint {P alpha etaHat t Q_A Q_B : ℕ}
    {eta : Fin P → ℕ} (hetaHat : 0 < etaHat) (hlt : etaHat < alpha) (hndiv : ¬ etaHat ∣ alpha)
    (htQ_A : t + 1 ≤ Q_A) (hQ_Ale : Q_A ≤ t + alpha / etaHat)
    (hQ_Beq : Q_B = t + ⌈(alpha : ℝ) / (etaHat : ℝ)⌉₊) (hQ_BP : Q_B ≤ P)
    (hanti : Antitone eta) (hKU : ucCount etaHat eta = 0) (hpos : ∀ p : Fin P, 0 < eta p) :
    strategyADoFSlot alpha etaHat etaHat t Q_A eta (by omega)
        (le_trans hQ_Ale (le_trans (by
          rw [hQ_Beq, ceil_div_eq_div_add_one hetaHat hndiv]
          omega) hQ_BP)) <
      strategyBDoFSlot Q_B t etaHat alpha eta ∧
    strategyADoFRate alpha etaHat etaHat t Q_A eta (by omega)
        (le_trans hQ_Ale (le_trans (by
          rw [hQ_Beq, ceil_div_eq_div_add_one hetaHat hndiv]
          omega) hQ_BP)) <
      strategyBDoFRate Q_B t etaHat alpha eta := by
  have hQ_Beq' : Q_B = t + alpha / etaHat + 1 := by
    rw [hQ_Beq, ceil_div_eq_div_add_one hetaHat hndiv, add_assoc]
  have hdiv : 1 ≤ alpha / etaHat := Nat.div_pos (le_of_lt hlt) hetaHat
  have hQ_B2 : 2 ≤ Q_B := by omega
  have hQ_AP : Q_A ≤ P := le_trans hQ_Ale (by omega)
  have hQ_Apos : 1 ≤ Q_A := by omega
  have hPpos : 0 < P := by omega
  have heta_ne : (etaHat : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hetaHat.ne'
  have hPne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hPpos.ne'
  have hAD : ∀ r : Fin (P - Q_A + 1),
      strategyAD etaHat etaHat eta ⟨r.1, by omega⟩ = etaHat := by
    intro r
    have hle := le_etaHat_of_ucCount_eq_zero hKU ⟨r.1, by omega⟩
    have hd : delta etaHat eta ⟨r.1, by omega⟩ = eta ⟨r.1, by omega⟩ := by
      rw [delta_apply, min_eq_right hle]
    rw [strategyAD_apply, ite_eq_right_iff.mpr (fun h ↦ absurd (hd ▸ h) (hpos _).ne'),
      phiA_apply, hd, max_eq_left hle]
  have hA_slot : strategyADoFSlot alpha etaHat etaHat t Q_A eta hQ_Apos hQ_AP =
      (totalUsers eta : ℝ) * (Q_A : ℝ) / (P : ℝ) := by
    rw [thm_dof_strategyA_slot_of_ucCount_eq_zero alpha etaHat etaHat t Q_A
        hanti hQ_Apos hQ_AP hKU,
      sum_strategyAD_choose_const hQ_Apos hQ_AP hAD,
      show ((totalUsers eta : ℝ) * ((P - 1).choose (Q_A - 1) : ℝ) * (etaHat : ℝ)) /
          ((etaHat : ℝ) * (P.choose Q_A : ℝ)) =
        (totalUsers eta : ℝ) * (((P - 1).choose (Q_A - 1) : ℝ) / (P.choose Q_A : ℝ)) from by
        field_simp [heta_ne],
      choose_pred_div_choose hQ_Apos hQ_AP]
    ring
  have hA_rate : strategyADoFRate alpha etaHat etaHat t Q_A eta hQ_Apos hQ_AP =
      (totalUsers eta : ℝ) * (Q_A : ℝ) / (P : ℝ) := by
    rw [strategyADoFRate_eq_slot_of_eq alpha etaHat etaHat t Q_A eta htQ_A hQ_AP (Or.inl hKU),
      hA_slot]
  have hch_ne : (((P - 1).choose (Q_B - 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hnu_ne : ((nu2 Q_B t : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (nu2_pos Q_B t).ne'
  have hB_slot : strategyBDoFSlot Q_B t etaHat alpha eta =
      (totalUsers eta : ℝ) * ((etaHat * t + alpha : ℕ) : ℝ) / ((P : ℝ) * (etaHat : ℝ)) := by
    rw [(thm_dof_strategyB_slot Q_B t etaHat alpha eta hQ_B2 hQ_BP hetaHat hQ_Beq' hanti).2.1 hKU,
      strategyBNM_eq_of_forall_pos (t := t) hQ_B2 hQ_BP hetaHat (alpha := alpha) eta hpos]
    push_cast
    field_simp [hPne, heta_ne, hch_ne, hnu_ne]
  have hB_rate : strategyBDoFRate Q_B t etaHat alpha eta =
      (totalUsers eta : ℝ) * ((etaHat * t + alpha : ℕ) : ℝ) / ((P : ℝ) * (etaHat : ℝ)) := by
    rw [strategyBDoFRate_eq_slot_of_eq Q_B t etaHat alpha eta (Or.inl hKU), hB_slot]
  have hK_pos : 0 < totalUsers eta := lt_of_lt_of_le (hpos ⟨0, hPpos⟩) <| by
    rw [totalUsers_def]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hPpos⟩ : Fin P))
  have hmod_pos : 0 < alpha % etaHat :=
    Nat.pos_of_ne_zero (fun h ↦ hndiv (Nat.dvd_of_mod_eq_zero h))
  have hlt_nat : Q_A * etaHat < etaHat * t + alpha := by
    have h1 : Q_A * etaHat ≤ (t + alpha / etaHat) * etaHat :=
      Nat.mul_le_mul_right etaHat hQ_Ale
    have hdiv_eq := Nat.div_add_mod alpha etaHat
    nlinarith
  have hlt_real : (totalUsers eta : ℝ) * (Q_A : ℝ) / (P : ℝ) <
      (totalUsers eta : ℝ) * ((etaHat * t + alpha : ℕ) : ℝ) / ((P : ℝ) * (etaHat : ℝ)) := by
    rw [show (totalUsers eta : ℝ) * (Q_A : ℝ) / (P : ℝ) =
        ((totalUsers eta : ℝ) * ((Q_A * etaHat : ℕ) : ℝ)) / ((P : ℝ) * (etaHat : ℝ)) by
      push_cast; field_simp [hPne, heta_ne]]
    exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hlt_nat) (Nat.cast_pos.mpr hK_pos))
      (mul_pos (Nat.cast_pos.mpr hPpos) (Nat.cast_pos.mpr hetaHat))
  exact ⟨by rw [hA_slot, hB_slot]; exact hlt_real, by rw [hA_rate, hB_rate]; exact hlt_real⟩

end UniformOptimality

section Section4Comparison

/-- Section 4 non-uniform DoF loss for Strategy A (`0 < η̂ < α`, `η̂ ∣ α`, `Q = t + α / η̂ ≤ P`,
`K_U = 0`, and `η_r > 0` for all `r < P - Q + 1`): the achievable DoF equals
`Kγ + α * (η_avg / η̂)` (under both normalizations), giving DoF loss `α * (1 - η_avg / η̂)`. -/
theorem strategyA_dof_loss_nonuniform {P alpha etaHat t Q : ℕ} {eta : Fin P → ℕ}
    (hetaHat : 0 < etaHat) (hlt : etaHat < alpha) (hdvd : etaHat ∣ alpha)
    (ht : 1 ≤ t) (hQeq : Q = t + alpha / etaHat) (hQP : Q ≤ P)
    (hanti : Antitone eta) (hKU : ucCount etaHat eta = 0)
    (hpos : ∀ r : Fin (P - Q + 1),
      0 < eta ⟨r.1, by have hQ1 : 1 ≤ Q := hQeq ▸ Nat.le_add_right_of_le ht; omega⟩) :
    strategyADoFSlot alpha etaHat etaHat t Q eta
        (hQeq ▸ Nat.le_add_right_of_le ht) hQP =
      (totalUsers eta : ℝ) * cacheRatio t P +
        (alpha : ℝ) * (((totalUsers eta : ℝ) / (P : ℝ)) / (etaHat : ℝ)) ∧
    strategyADoFRate alpha etaHat etaHat t Q eta
        (hQeq ▸ Nat.le_add_right_of_le ht) hQP =
      (totalUsers eta : ℝ) * cacheRatio t P +
        (alpha : ℝ) * (((totalUsers eta : ℝ) / (P : ℝ)) / (etaHat : ℝ)) ∧
    (totalUsers eta : ℝ) * cacheRatio t P + (alpha : ℝ) -
        strategyADoFSlot alpha etaHat etaHat t Q eta
          (hQeq ▸ Nat.le_add_right_of_le ht) hQP =
      (alpha : ℝ) * (1 - ((totalUsers eta : ℝ) / (P : ℝ)) / (etaHat : ℝ)) := by
  have hdiv : 1 ≤ alpha / etaHat := Nat.div_pos (le_of_lt hlt) hetaHat
  have htQ : t + 1 ≤ Q := hQeq ▸ Nat.add_le_add_left hdiv t
  have hQ : 1 ≤ Q := le_trans (Nat.le_add_left 1 t) htQ
  have heta_ne : (etaHat : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hetaHat.ne'
  have hPne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hAD : ∀ r : Fin (P - Q + 1), strategyAD etaHat etaHat eta ⟨r.1, by omega⟩ = etaHat := by
    intro r; have hle := le_etaHat_of_ucCount_eq_zero hKU ⟨r.1, by omega⟩
    have hd : delta etaHat eta ⟨r.1, by omega⟩ = eta ⟨r.1, by omega⟩ := by
      rw [delta_apply, min_eq_right hle]
    rw [strategyAD_apply, ite_eq_right_iff.mpr (fun h ↦ absurd (hd ▸ h) (hpos r).ne'),
      phiA_apply, hd, max_eq_left hle]
  have hslot : strategyADoFSlot alpha etaHat etaHat t Q eta
        (hQeq ▸ Nat.le_add_right_of_le ht) hQP =
      (totalUsers eta : ℝ) * cacheRatio t P +
        (alpha : ℝ) * (((totalUsers eta : ℝ) / (P : ℝ)) / (etaHat : ℝ)) := by
    rw [thm_dof_strategyA_slot_of_ucCount_eq_zero alpha etaHat etaHat t Q hanti hQ hQP hKU,
      sum_strategyAD_choose_const hQ hQP hAD, cacheRatio_def,
      show ((totalUsers eta : ℝ) * ((P - 1).choose (Q - 1) : ℝ) * (etaHat : ℝ)) /
          ((etaHat : ℝ) * (P.choose Q : ℝ)) =
        (totalUsers eta : ℝ) * (((P - 1).choose (Q - 1) : ℝ) / (P.choose Q : ℝ)) from by
        field_simp [heta_ne], choose_pred_div_choose hQ hQP, hQeq, Nat.cast_add,
      ← show ((alpha / etaHat : ℕ) : ℝ) * (etaHat : ℝ) = (alpha : ℝ) from by
        exact_mod_cast Nat.div_mul_cancel hdvd]
    field_simp [hPne, heta_ne]
  exact ⟨hslot, by
    rw [strategyADoFRate_eq_slot_of_eq alpha etaHat etaHat t Q eta htQ hQP (Or.inl hKU), hslot],
    by rw [hslot]; ring⟩

/-- Section 4 no-SIC (`Q = t + 1`) comparison for uniform profiles `η ≡ η̂`: each served user
receives `(Q - 1).choose t = 1` desired subpacket per slot, the DoF is `(K / P) * (t + 1) ≤ K`,
dominating `min(K, α)` when `α ≤ (K / P) * (t + 1)` and satisfying `DoF ≤ min(K, α)` when
`(K / P) * (t + 1) < α` (with strict `< min(K, α)` for `t + 1 < P`, equality at `t + 1 = P`). -/
theorem strategyA_no_sic_uniform_comparison {P alpha etaHat t : ℕ} {eta : Fin P → ℕ}
    (heta : ∀ p : Fin P, eta p = etaHat)
    (hetaHat : 0 < etaHat) (_ht : 1 ≤ t) (htP : t < P) :
    let Q := t + 1; let beta := etaHat
    (Q - 1).choose t = 1 ∧
    strategyADoFSlot alpha beta etaHat t Q eta (by omega) (by omega) =
      ((totalUsers eta : ℝ) / (P : ℝ)) * ((t : ℝ) + 1) ∧
    strategyADoFRate alpha beta etaHat t Q eta (by omega) (by omega) =
      ((totalUsers eta : ℝ) / (P : ℝ)) * ((t : ℝ) + 1) ∧
    strategyADoFSlot alpha beta etaHat t Q eta (by omega) (by omega) ≤
      (totalUsers eta : ℝ) ∧
    ((alpha : ℝ) ≤ ((totalUsers eta : ℝ) / (P : ℝ)) * ((t : ℝ) + 1) →
      (alpha : ℝ) ≤ (totalUsers eta : ℝ) ∧
      min (totalUsers eta : ℝ) (alpha : ℝ) ≤
        strategyADoFSlot alpha beta etaHat t Q eta (by omega) (by omega)) ∧
    (((totalUsers eta : ℝ) / (P : ℝ)) * ((t : ℝ) + 1) < (alpha : ℝ) →
      strategyADoFSlot alpha beta etaHat t Q eta (by omega) (by omega) ≤
        min (totalUsers eta : ℝ) (alpha : ℝ) ∧
      (t + 1 < P →
        strategyADoFSlot alpha beta etaHat t Q eta (by omega) (by omega) <
          min (totalUsers eta : ℝ) (alpha : ℝ))) := by
  intro Q beta
  have hKU := ucCount_eq_zero_of_forall_eq heta
  have heta_ne : (etaHat : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hetaHat.ne'
  have hPpos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
  have hslot : strategyADoFSlot alpha beta etaHat t Q eta (by omega) (by omega) =
      ((totalUsers eta : ℝ) / (P : ℝ)) * ((t : ℝ) + 1) := by
    rw [thm_dof_strategyA_slot_of_ucCount_eq_zero alpha beta etaHat t Q
        (antitone_of_forall_eq heta) (by omega) (by omega) hKU,
      sum_strategyAD_choose_const (by omega) (by omega)
        (fun r ↦ strategyAD_of_forall_eq heta hetaHat le_rfl ⟨r.1, by omega⟩),
      show ((totalUsers eta : ℝ) * ((P - 1).choose (Q - 1) : ℝ) * (beta : ℝ)) /
          ((etaHat : ℝ) * (P.choose Q : ℝ)) =
        (totalUsers eta : ℝ) * (((P - 1).choose (Q - 1) : ℝ) / (P.choose Q : ℝ)) from by
        dsimp only [beta]; field_simp [heta_ne],
      choose_pred_div_choose (P := P) (Q := Q) (by omega) (by omega)]
    dsimp only [Q]; push_cast; ring
  have hle_K : strategyADoFSlot alpha beta etaHat t Q eta (by omega) (by omega) ≤
      (totalUsers eta : ℝ) := by
    rw [hslot]
    calc ((totalUsers eta : ℝ) / (P : ℝ)) * ((t : ℝ) + 1)
        ≤ ((totalUsers eta : ℝ) / (P : ℝ)) * (P : ℝ) := mul_le_mul_of_nonneg_left
          (by exact_mod_cast (by omega : t + 1 ≤ P)) (div_nonneg (Nat.cast_nonneg _) hPpos.le)
      _ = (totalUsers eta : ℝ) := div_mul_cancel₀ _ hPpos.ne'
  refine ⟨by simp [Q], hslot,
    by rw [strategyADoFRate_eq_slot_of_eq alpha beta etaHat t Q eta (by omega) (by omega)
      (Or.inl hKU), hslot], hle_K, fun ha ↦ ?_, fun ha ↦ ?_⟩
  · have haK : (alpha : ℝ) ≤ (totalUsers eta : ℝ) := le_trans ha (hslot ▸ hle_K)
    exact ⟨haK, by rw [min_eq_right haK, hslot]; exact ha⟩
  · refine ⟨le_min hle_K (hslot ▸ le_of_lt ha), fun htP1 ↦ ?_⟩
    have hKpos : (0 : ℝ) < (totalUsers eta : ℝ) := by
      rw [totalUsers_of_forall_eq heta]; push_cast; exact mul_pos hPpos (Nat.cast_pos.mpr hetaHat)
    have hlt_K : ((totalUsers eta : ℝ) / (P : ℝ)) * ((t : ℝ) + 1) < (totalUsers eta : ℝ) := by
      calc ((totalUsers eta : ℝ) / (P : ℝ)) * ((t : ℝ) + 1)
          < ((totalUsers eta : ℝ) / (P : ℝ)) * (P : ℝ) :=
            mul_lt_mul_of_pos_left (by exact_mod_cast htP1) (div_pos hKpos hPpos)
        _ = (totalUsers eta : ℝ) := div_mul_cancel₀ _ hPpos.ne'
    rw [hslot]; exact lt_min hlt_K ha

end Section4Comparison

section RemarkMaxEtaHat

private theorem strategyADoFSlot_ucZero_div {P alpha beta etaHat t : ℕ} {eta : Fin P → ℕ}
    (hAnt : Antitone eta) (hQ : 1 ≤ t + 1) (hQP : t + 1 ≤ P) (hKU : ucCount etaHat eta = 0)
    (hbeta : (beta : ℝ) ≠ 0) :
    strategyADoFSlot alpha beta etaHat t (t + 1) eta hQ hQP =
      ((totalUsers eta : ℝ) * ((P - 1).choose t : ℝ)) /
        ((∑ r : Fin (P - (t + 1) + 1),
          (strategyAD beta etaHat eta ⟨r.1, by omega⟩ : ℝ) *
            ((P - r.1 - 1).choose t : ℝ)) / (beta : ℝ)) := by
  rw [thm_dof_strategyA_slot_of_ucCount_eq_zero alpha beta etaHat t (t + 1) hAnt hQ hQP hKU,
    Nat.add_sub_cancel]; field_simp [hbeta]

private theorem sum_strategyAD_div_le {P beta etaHat t : ℕ} (hP : 1 ≤ P) (htP : t < P)
    {eta : Fin P → ℕ} (hAnt : Antitone eta) (hbeta1 : 1 ≤ beta) (hetaHat : 1 ≤ etaHat)
    (hhead : 1 ≤ eta ⟨0, hP⟩) :
    (∑ r : Fin (P - (t + 1) + 1),
      (strategyAD (eta ⟨0, hP⟩) (eta ⟨0, hP⟩) eta ⟨r.1, by omega⟩ : ℝ) *
        ((P - r.1 - 1).choose t : ℝ)) / ((eta ⟨0, hP⟩ : ℕ) : ℝ) ≤
      (∑ r : Fin (P - (t + 1) + 1),
        (strategyAD beta etaHat eta ⟨r.1, by omega⟩ : ℝ) *
          ((P - r.1 - 1).choose t : ℝ)) / (beta : ℝ) := by
  rw [Finset.sum_div, Finset.sum_div]; refine Finset.sum_le_sum fun r _ ↦ ?_
  rw [mul_div_right_comm, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right
    (strategyAD_div_ge_div_head hP hAnt hbeta1 hetaHat hhead ⟨r.1, by omega⟩) (Nat.cast_nonneg _)

private theorem rem_dof_max_etaHat_of_head_le {P alpha beta etaHat t : ℕ} {eta : Fin P → ℕ}
    (hP : 1 ≤ P) (htP : t < P) (hAnt : Antitone eta)
    (hhead : 1 ≤ eta ⟨0, hP⟩) (hetaHat : 1 ≤ etaHat) (hle : eta ⟨0, hP⟩ ≤ etaHat)
    (hbeta1 : 1 ≤ beta) :
    strategyADoFSlot alpha beta etaHat t (t + 1) eta (by omega) (by omega) ≤
      strategyADoFSlot alpha (eta ⟨0, hP⟩) (eta ⟨0, hP⟩) t (t + 1) eta (by omega) (by omega) ∧
    strategyADoFRate alpha beta etaHat t (t + 1) eta (by omega) (by omega) ≤
      strategyADoFRate alpha (eta ⟨0, hP⟩) (eta ⟨0, hP⟩) t (t + 1) eta (by omega) (by omega) := by
  have hQ : 1 ≤ t + 1 := by omega
  have hQP : t + 1 ≤ P := by omega
  set etaMax := eta ⟨0, hP⟩
  have hslot : strategyADoFSlot alpha beta etaHat t (t + 1) eta hQ hQP ≤
      strategyADoFSlot alpha etaMax etaMax t (t + 1) eta hQ hQP := by
    rw [strategyADoFSlot_ucZero_div hAnt hQ hQP (ucCount_eq_zero_of_head_le hP hAnt hle)
        (Nat.cast_ne_zero.mpr (by omega)),
      strategyADoFSlot_ucZero_div hAnt hQ hQP (ucCount_eq_zero_of_head_le hP hAnt le_rfl)
        (Nat.cast_ne_zero.mpr (by omega))]
    exact div_le_div_of_nonneg_left (by positivity)
      (div_pos (sum_strategyAD_head_pos hP htP hhead) (Nat.cast_pos.mpr hhead))
      (sum_strategyAD_div_le hP htP hAnt hbeta1 hetaHat hhead)
  exact ⟨hslot, by
    rw [strategyADoFRate_eq_slot_of_eq alpha beta etaHat t (t + 1) eta (by omega) hQP
        (Or.inr rfl),
      strategyADoFRate_eq_slot_of_eq alpha etaMax etaMax t (t + 1) eta (by omega) hQP
        (Or.inr rfl)]
    exact hslot⟩

/-- Remark `\ref{rem: DoF max alphaleta}` (`Q = t + 1`, `η₀ ≤ α`): choosing `η̂ < η₀` strictly
reduces the Strategy A DoF compared to `η̂ = β = η₀` under both normalizations. -/
theorem rem_dof_max_etaHat_le_alpha {P alpha beta etaHat t : ℕ} {eta : Fin P → ℕ}
    (hP : 1 ≤ P) (htP : t < P) (hAnt : Antitone eta)
    (halpha : eta ⟨0, hP⟩ ≤ alpha) (hetaHat : 1 ≤ etaHat)
    (hlt : etaHat < eta ⟨0, hP⟩) (hbeta1 : 1 ≤ beta) :
    strategyADoFSlot alpha beta etaHat t (t + 1) eta (by omega) (by omega) <
      strategyADoFSlot alpha (eta ⟨0, hP⟩) (eta ⟨0, hP⟩) t (t + 1) eta (by omega) (by omega) ∧
    strategyADoFRate alpha beta etaHat t (t + 1) eta (by omega) (by omega) <
      strategyADoFRate alpha (eta ⟨0, hP⟩) (eta ⟨0, hP⟩) t (t + 1) eta (by omega) (by omega) := by
  have hQ : 1 ≤ t + 1 := by omega
  have hQP : t + 1 ≤ P := by omega
  set etaMax := eta ⟨0, hP⟩
  have hetaMax_pos : 0 < etaMax := lt_trans hetaHat hlt
  have hbeta_posR : (0 : ℝ) < (beta : ℝ) := Nat.cast_pos.mpr hbeta1
  have hKU_pos : 0 < ucCount etaHat eta := by
    rw [ucCount_def]
    exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨⟨0, hP⟩, Finset.mem_univ _,
      by rw [delta_apply, min_eq_left (le_of_lt hlt)]; exact Nat.sub_pos_of_lt hlt⟩
  have hunc := card_uncachedMiniFiles_real hP (by omega : t ≤ P) ⟨0, hP⟩
  rw [card_uncachedMiniFiles] at hunc
  have hbp : strategyABetaPrime P t (t + 1) beta = beta := by
    rw [strategyABetaPrime_apply, show t + 1 - t - 1 = 0 by omega, Nat.choose_zero_right, mul_one]
  set TU : ℝ := (⌈((ucCount etaHat eta : ℝ) * (1 - cacheRatio t P) * (P.choose t : ℝ) *
      (strategyABetaPrime P t (t + 1) beta : ℝ)) /
    min (ucCount etaHat eta : ℝ) (alpha : ℝ)⌉₊ : ℝ)
  set S_lhs : ℝ := ∑ r : Fin (P - (t + 1) + 1),
    (strategyAD beta etaHat eta ⟨r.1, by omega⟩ : ℝ) * ((P - r.1 - 1).choose t : ℝ)
  have hLHS_num :
      (ccCount etaHat eta : ℝ) * ((P - 1).choose (t + 1 - 1) : ℝ) * (beta : ℝ) +
          (ucCount etaHat eta : ℝ) * (1 - cacheRatio t P) * (P.choose t : ℝ) *
            (strategyABetaPrime P t (t + 1) beta : ℝ) =
        ((totalUsers eta : ℝ) * ((P - 1).choose t : ℝ)) * (beta : ℝ) := by
    rw [hbp, Nat.add_sub_cancel, mul_assoc (ucCount etaHat eta : ℝ) (1 - cacheRatio t P), ← hunc,
      ← add_mul, ← add_mul, show (ccCount etaHat eta : ℝ) + (ucCount etaHat eta : ℝ) =
        (totalUsers eta : ℝ) from by exact_mod_cast ccCount_add_ucCount etaHat eta]
  have hTU_pos : 0 < TU := by
    refine Nat.cast_pos.mpr <| Nat.ceil_pos.mpr ?_
    rw [hbp, mul_assoc (ucCount etaHat eta : ℝ) (1 - cacheRatio t P), ← hunc]
    exact div_pos (mul_pos (mul_pos (Nat.cast_pos.mpr hKU_pos)
        (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))) hbeta_posR)
      (lt_min (Nat.cast_pos.mpr hKU_pos) (Nat.cast_pos.mpr (lt_of_lt_of_le hetaMax_pos halpha)))
  have hK_pos : 0 < totalUsers eta := lt_of_lt_of_le hetaMax_pos <| by
    rw [totalUsers_def]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hP⟩ : Fin P))
  have hslot : strategyADoFSlot alpha beta etaHat t (t + 1) eta hQ hQP <
      strategyADoFSlot alpha etaMax etaMax t (t + 1) eta hQ hQP := by
    rw [thm_dof_strategyA_slot_of_ucCount_ne_zero alpha beta etaHat t (t + 1)
        hAnt (by omega) hQP hKU_pos.ne', hLHS_num, Nat.add_sub_cancel,
      show (((totalUsers eta : ℝ) * ((P - 1).choose t : ℝ)) * (beta : ℝ)) / (S_lhs + TU) =
        ((totalUsers eta : ℝ) * ((P - 1).choose t : ℝ)) / (S_lhs / (beta : ℝ) + TU / (beta : ℝ))
        from by field_simp [hbeta_posR.ne'],
      strategyADoFSlot_ucZero_div (alpha := alpha) hAnt hQ hQP
        (ucCount_eq_zero_of_head_le hP hAnt le_rfl) (Nat.cast_ne_zero.mpr hetaMax_pos.ne')]
    exact div_lt_div_of_pos_left
      (mul_pos (Nat.cast_pos.mpr hK_pos) (Nat.cast_pos.mpr (Nat.choose_pos (by omega))))
      (div_pos (sum_strategyAD_head_pos hP htP hetaMax_pos) (Nat.cast_pos.mpr hetaMax_pos))
      (lt_of_le_of_lt (sum_strategyAD_div_le hP htP hAnt hbeta1 hetaHat hetaMax_pos)
        (lt_add_of_pos_right _ (div_pos hTU_pos hbeta_posR)))
  exact ⟨hslot, by
    rw [strategyADoFRate_eq_slot_of_eq alpha beta etaHat t (t + 1) eta (by omega) hQP
        (Or.inr rfl),
      strategyADoFRate_eq_slot_of_eq alpha etaMax etaMax t (t + 1) eta (by omega) hQP
        (Or.inr rfl)]
    exact hslot⟩

/-- Global optimality of `η̂ = η₀` in Remark `\ref{rem: DoF max alphaleta}` across all
`η̂ ≥ 1` and `1 ≤ β` whenever `1 ≤ η₀ ≤ α` and `Q = t + 1`. -/
theorem rem_dof_max_etaHat_global_opt {P alpha beta etaHat t : ℕ} {eta : Fin P → ℕ}
    (hP : 1 ≤ P) (htP : t < P) (hAnt : Antitone eta)
    (hhead : 1 ≤ eta ⟨0, hP⟩) (halpha : eta ⟨0, hP⟩ ≤ alpha) (hetaHat : 1 ≤ etaHat)
    (hbeta1 : 1 ≤ beta) :
    strategyADoFSlot alpha beta etaHat t (t + 1) eta (by omega) (by omega) ≤
      strategyADoFSlot alpha (eta ⟨0, hP⟩) (eta ⟨0, hP⟩) t (t + 1) eta (by omega) (by omega) ∧
    strategyADoFRate alpha beta etaHat t (t + 1) eta (by omega) (by omega) ≤
      strategyADoFRate alpha (eta ⟨0, hP⟩) (eta ⟨0, hP⟩) t (t + 1) eta (by omega) (by omega) := by
  rcases lt_or_ge etaHat (eta ⟨0, hP⟩) with hlt | hge
  · have hp := rem_dof_max_etaHat_le_alpha hP htP hAnt halpha hetaHat hlt hbeta1
    exact ⟨le_of_lt hp.1, le_of_lt hp.2⟩
  · exact rem_dof_max_etaHat_of_head_le hP htP hAnt hhead hetaHat hge hbeta1

/-- Non-strict form of `rem_dof_max_etaHat_le_alpha` allowing `η̂ = η₀` (with `1 ≤ β`). -/
theorem rem_dof_max_etaHat_le_alpha_of_le {P alpha beta etaHat t : ℕ} {eta : Fin P → ℕ}
    (hP : 1 ≤ P) (htP : t < P) (hAnt : Antitone eta)
    (halpha : eta ⟨0, hP⟩ ≤ alpha) (hetaHat : 1 ≤ etaHat)
    (hle : etaHat ≤ eta ⟨0, hP⟩) (hbeta1 : 1 ≤ beta) :
    strategyADoFSlot alpha beta etaHat t (t + 1) eta (by omega) (by omega) ≤
      strategyADoFSlot alpha (eta ⟨0, hP⟩) (eta ⟨0, hP⟩) t (t + 1) eta (by omega) (by omega) ∧
    strategyADoFRate alpha beta etaHat t (t + 1) eta (by omega) (by omega) ≤
      strategyADoFRate alpha (eta ⟨0, hP⟩) (eta ⟨0, hP⟩) t (t + 1) eta (by omega) (by omega) :=
  rem_dof_max_etaHat_global_opt hP htP hAnt (le_trans hetaHat hle) halpha hetaHat hbeta1

end RemarkMaxEtaHat

section ErrataAndNonVacuity

/-- Counterexample showing for Strategy A with `K_U > 0` and `Q > t + 1`, slot-count sum
`J_M + J_U` and `strategyADoFSlot` differ strictly from `m * J_M + J_U` and `strategyADoFRate`. -/
theorem errata_strategyA_slot_ne_rate_of_uc_pos :
    let P := 4; let t := 1; let Q := 3; let alpha := 2; let beta := 1; let etaHat := 1
    let eta : Fin P → ℕ := ![2, 1, 1, 1]
    Antitone eta ∧ 1 ≤ beta ∧ beta ≤ min alpha etaHat ∧ (Q - t) * beta ≤ alpha ∧
      0 < ucCount etaHat eta ∧ t + 1 < Q ∧
      strategyAJM beta etaHat Q eta (by decide) (by decide) +
        strategyAJU P t Q beta etaHat eta = 18 ∧
      (Q - 1).choose (Q - t - 1) *
          strategyAJM beta etaHat Q eta (by decide) (by decide) +
        strategyAJU P t Q beta etaHat eta = 30 ∧
      strategyAJM beta etaHat Q eta (by decide) (by decide) +
          strategyAJU P t Q beta etaHat eta ≠
        (Q - 1).choose (Q - t - 1) *
            strategyAJM beta etaHat Q eta (by decide) (by decide) +
          strategyAJU P t Q beta etaHat eta ∧
      strategyADoFSlot alpha beta etaHat t Q eta (by decide) (by decide) = (9 : ℝ) / 5 ∧
      strategyADoFRate alpha beta etaHat t Q eta (by decide) (by decide) = (15 : ℝ) / 7 ∧
      strategyADoFSlot alpha beta etaHat t Q eta (by decide) (by decide) ≠
        strategyADoFRate alpha beta etaHat t Q eta (by decide) (by decide) := by
  intro P t Q alpha beta etaHat eta
  have hAnt : Antitone eta := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [eta]
  have hcc : ccCount etaHat eta = 4 := by
    rw [ccCount_def, Fin.sum_univ_four]; simp [eta, etaHat, delta_apply]
  have huc : ucCount etaHat eta = 1 := by
    rw [ucCount_def, Fin.sum_univ_four]; simp [eta, etaHat, delta_apply]
  have hJM : strategyAJM beta etaHat Q eta (by decide) (by decide) = 12 := by
    rw [strategyAJM_eq beta etaHat Q hAnt (by decide) (by decide), hcc]; decide
  have hJU : strategyAJU P t Q beta etaHat eta = 6 := by
    rw [strategyAJU_eq, huc, strategyABetaPrime_apply]; decide
  have hTM : strategyATM beta etaHat Q eta (by decide) (by decide) = 4 := by
    rw [strategyATM_eq]; change (∑ r : Fin 2, _) = 4; rw [Fin.sum_univ_two]
    simp [strategyAD_apply, delta_apply, phiA_apply, eta, etaHat, beta, P, Q]
  have hTU : strategyATU P alpha beta etaHat t Q eta = 6 := by
    rw [strategyATU_def, ite_eq_right_iff.mpr (fun h ↦ by omega), huc, strategyABetaPrime_apply,
      show min ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
      Nat.ceil_div_eq_add_sub_one_div]; decide
  have hm : (Q - 1).choose (Q - t - 1) = 2 := by decide
  refine ⟨hAnt, by decide, by decide, by decide, by omega, by decide, by rw [hJM, hJU],
    by rw [hm, hJM, hJU], by rw [hm, hJM, hJU]; decide,
    by rw [strategyADoFSlot_def, hJM, hJU, hTM, hTU]; norm_num,
    by rw [strategyADoFRate_def, hJM, hJU, hTM, hTU, hm]; norm_num,
    by rw [strategyADoFSlot_def, strategyADoFRate_def, hJM, hJU, hTM, hTU, hm]; norm_num⟩

/-- Counterexample showing for Strategy B with `K_U > 0` (and `nu1 Q t > 1`), slot-count sum
`J_M + J_U` and `strategyBDoFSlot` differ from `nu1 * J_M + J_U` and `strategyBDoFRate`. -/
theorem errata_strategyB_slot_ne_rate_of_uc_pos :
    let P := 5; let t := 1; let Q := 4; let alpha := 5; let etaHat := 2
    let eta : Fin P → ℕ := ![3, 2, 2, 2, 2]
    0 < etaHat ∧ etaHat < alpha ∧ ¬ etaHat ∣ alpha ∧
      Q = t + alpha / etaHat + 1 ∧ t + 2 ≤ Q ∧ Q ≤ P ∧
      Antitone eta ∧ 0 < ucCount etaHat eta ∧
      (strategyBJM Q t etaHat alpha eta : ℝ) + strategyBJU Q t etaHat alpha eta = 1008 ∧
      (nu1 Q t : ℝ) * (strategyBJM Q t etaHat alpha eta : ℝ) +
        strategyBJU Q t etaHat alpha eta = 1848 ∧
      (strategyBJM Q t etaHat alpha eta : ℝ) + strategyBJU Q t etaHat alpha eta ≠
        (nu1 Q t : ℝ) * (strategyBJM Q t etaHat alpha eta : ℝ) +
          strategyBJU Q t etaHat alpha eta ∧
      strategyBDoFSlot Q t etaHat alpha eta = (7 : ℝ) / 2 ∧
      strategyBDoFRate Q t etaHat alpha eta = (77 : ℝ) / 17 ∧
      strategyBDoFSlot Q t etaHat alpha eta ≠ strategyBDoFRate Q t etaHat alpha eta := by
  intro P t Q alpha etaHat eta
  have hAnt : Antitone eta := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [eta]
  have hcc : ccCount etaHat eta = 10 := by
    rw [ccCount_def, Fin.sum_univ_five]; simp [eta, etaHat, delta_apply]
  have huc : ucCount etaHat eta = 1 := by
    rw [ucCount_def, Fin.sum_univ_five]; simp [eta, etaHat, delta_apply]
  have hJM : strategyBJM Q t etaHat alpha eta = 840 := by
    rw [strategyBJM_def, hcc, nu2_apply]; decide
  have hJU : strategyBJU Q t etaHat alpha eta = 168 := by
    rw [strategyBJU_eq_natCast (by decide) (by decide), huc, strategyBAlphaPrime_def, nu1_apply]
    norm_num
  have hNM : strategyBNM Q t etaHat alpha eta = 120 := by
    rw [strategyBNM_eq_of_forall_pos (by decide) (by decide) (by decide) eta
      (fun p ↦ by fin_cases p <;> simp [eta]), nu2_apply]; decide
  have hNU : strategyBNU Q t etaHat alpha eta = 168 := by
    rw [strategyBNU_def, hJU, huc, show min ((1 : ℕ) : ℝ) ((5 : ℕ) : ℝ) = 1 by norm_num, div_one]
    exact_mod_cast Nat.ceil_natCast (R := ℝ) 168
  have hnu1 : nu1 Q t = 2 := by rw [nu1_apply]; decide
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, hAnt, by omega,
    by rw [hJM, hJU]; norm_num, by rw [hJM, hJU, hnu1]; norm_num,
    by rw [hJM, hJU, hnu1]; norm_num,
    by rw [strategyBDoFSlot_def, hJM, hJU, hNM, hNU]; norm_num,
    by rw [strategyBDoFRate_def, hJM, hJU, hNM, hNU, hnu1]; norm_num,
    by rw [strategyBDoFSlot_def, strategyBDoFRate_def, hJM, hJU, hNM, hNU, hnu1]; norm_num⟩

/-- Counterexample showing Remark `\ref{rem: optimal}` requires `Q ≤ P`: when
`P = 3, t = 1, η̂ = 2, α = 5, η = ![2, 2, 2]`, `P < Q` and `Kγ + α = 7 > 6 = K`. -/
theorem errata_rem_optimal_requires_Q_le_P :
    let P := 3; let t := 1; let etaHat := 2; let alpha := 5
    let eta : Fin P → ℕ := ![2, 2, 2]
    0 < etaHat ∧ etaHat < alpha ∧ ¬ etaHat ∣ alpha ∧ 1 ≤ t ∧ t < P ∧
      (∀ p : Fin P, eta p = etaHat) ∧ ucCount etaHat eta = 0 ∧
      P < t + alpha / etaHat + 1 ∧
      (totalUsers eta : ℝ) = 6 ∧
      (totalUsers eta : ℝ) * cacheRatio t P + (alpha : ℝ) = 7 ∧
      (totalUsers eta : ℝ) < (totalUsers eta : ℝ) * cacheRatio t P + (alpha : ℝ) := by
  intro P t etaHat alpha eta
  have heta : ∀ p : Fin P, eta p = etaHat := fun p ↦ by fin_cases p <;> rfl
  have hKR : (totalUsers eta : ℝ) = 6 := by
    exact_mod_cast (by rw [totalUsers_of_forall_eq heta]; decide : totalUsers eta = 6)
  have hRHS : (totalUsers eta : ℝ) * cacheRatio t P + (alpha : ℝ) = 7 := by
    rw [hKR, cacheRatio_def]; norm_num [t, P, alpha]
  refine ⟨by decide, by decide, by decide, by decide, by decide, heta,
    ucCount_eq_zero_of_forall_eq heta, by decide, hKR, hRHS, by linarith⟩

/-- Counterexample showing the Section 4 DoF-loss formula fails when trailing profiles
`r ≤ P - Q` are empty (`η r = 0`), even when `Antitone eta`, `K_U = 0`, `η̂ ∣ α`, and
`η_avg ∣ α`. -/
theorem errata_dof_loss_requires_pos_profiles :
    let P := 4; let t := 1; let etaHat := 2; let alpha := 2; let Q := 2
    let eta : Fin P → ℕ := ![2, 2, 0, 0]
    Antitone eta ∧ ucCount etaHat eta = 0 ∧ etaHat ∣ alpha ∧
      (totalUsers eta / P) ∣ alpha ∧ Q = t + alpha / etaHat ∧ t + 1 ≤ Q ∧ Q ≤ P ∧
      strategyADoFSlot alpha etaHat etaHat t Q eta (by decide) (by decide) = (12 : ℝ) / 5 ∧
      (totalUsers eta : ℝ) * cacheRatio t P +
        (alpha : ℝ) * (((totalUsers eta : ℝ) / (P : ℝ)) / (etaHat : ℝ)) = 2 ∧
      strategyADoFSlot alpha etaHat etaHat t Q eta (by decide) (by decide) ≠
        (totalUsers eta : ℝ) * cacheRatio t P +
          (alpha : ℝ) * (((totalUsers eta : ℝ) / (P : ℝ)) / (etaHat : ℝ)) := by
  intro P t etaHat alpha Q eta
  have hAnt : Antitone eta := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [eta]
  have huc : ucCount etaHat eta = 0 := by
    rw [ucCount_def, Fin.sum_univ_four]; simp [eta, etaHat, delta_apply]
  have hK : totalUsers eta = 4 := by rw [totalUsers_def, Fin.sum_univ_four]; simp [eta]
  have hslot : strategyADoFSlot alpha etaHat etaHat t Q eta (by decide) (by decide) =
      (12 : ℝ) / 5 := by
    rw [thm_dof_strategyA_slot_of_ucCount_eq_zero alpha etaHat etaHat t Q hAnt (by decide)
      (by decide) huc, hK]; change _ / (∑ r : Fin 3, _) = 12 / 5; rw [Fin.sum_univ_three]
    simp [strategyAD_apply, delta_apply, phiA_apply, eta, etaHat]; norm_num
  have hrhs : (totalUsers eta : ℝ) * cacheRatio t P +
      (alpha : ℝ) * (((totalUsers eta : ℝ) / (P : ℝ)) / (etaHat : ℝ)) = 2 := by
    rw [hK, cacheRatio_def]; norm_num [t, P, alpha, etaHat]
  refine ⟨hAnt, huc, by decide, by rw [hK]; decide, by decide, by decide, by decide,
    hslot, hrhs, by rw [hslot, hrhs]; norm_num⟩

/-- Strict `η̂ < α` variant of `errata_dof_loss_requires_pos_profiles`, satisfying every
hypothesis of `strategyA_dof_loss_nonuniform` except `hpos`. -/
theorem errata_dof_loss_requires_pos_profiles_strict :
    let P := 6; let t := 1; let etaHat := 2; let alpha := 4; let Q := 3
    let eta : Fin P → ℕ := ![2, 2, 2, 0, 0, 0]
    0 < etaHat ∧ etaHat < alpha ∧ etaHat ∣ alpha ∧ (totalUsers eta / P) ∣ alpha ∧
      Antitone eta ∧ ucCount etaHat eta = 0 ∧ Q = t + alpha / etaHat ∧ t + 1 ≤ Q ∧ Q ≤ P ∧
      strategyADoFSlot alpha etaHat etaHat t Q eta (by decide) (by decide) = (60 : ℝ) / 19 ∧
      (totalUsers eta : ℝ) * cacheRatio t P +
        (alpha : ℝ) * (((totalUsers eta : ℝ) / (P : ℝ)) / (etaHat : ℝ)) = 3 ∧
      strategyADoFSlot alpha etaHat etaHat t Q eta (by decide) (by decide) ≠
        (totalUsers eta : ℝ) * cacheRatio t P +
          (alpha : ℝ) * (((totalUsers eta : ℝ) / (P : ℝ)) / (etaHat : ℝ)) := by
  intro P t etaHat alpha Q eta
  have hAnt : Antitone eta := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [eta]
  have huc : ucCount etaHat eta = 0 := by
    rw [ucCount_def, Fin.sum_univ_six]; simp [eta, etaHat, delta_apply]
  have hK : totalUsers eta = 6 := by rw [totalUsers_def, Fin.sum_univ_six]; simp [eta]
  have hslot : strategyADoFSlot alpha etaHat etaHat t Q eta (by decide) (by decide) =
      (60 : ℝ) / 19 := by
    rw [thm_dof_strategyA_slot_of_ucCount_eq_zero alpha etaHat etaHat t Q hAnt (by decide)
      (by decide) huc, hK]; change _ / (∑ r : Fin 4, _) = 60 / 19; rw [Fin.sum_univ_four]
    suffices h : ((6 : ℝ) * (Nat.choose 5 2 : ℝ) * 2) /
        ((2 : ℝ) * (Nat.choose 5 2 : ℝ) + (2 : ℝ) * (Nat.choose 4 2 : ℝ) +
          (2 : ℝ) * (Nat.choose 3 2 : ℝ) + 0) = 60 / 19 by
      simpa [strategyAD_apply, delta_apply, phiA_apply, eta, etaHat, P, Q] using h
    rw [show Nat.choose 5 2 = 10 by decide, show Nat.choose 4 2 = 6 by decide,
      show Nat.choose 3 2 = 3 by decide]; norm_num
  have hrhs : (totalUsers eta : ℝ) * cacheRatio t P +
      (alpha : ℝ) * (((totalUsers eta : ℝ) / (P : ℝ)) / (etaHat : ℝ)) = 3 := by
    rw [hK, cacheRatio_def]; norm_num [t, P, alpha, etaHat]
  refine ⟨by decide, by decide, by decide, by rw [hK]; decide, hAnt, huc, by decide, by decide,
    by decide, hslot, hrhs, by rw [hslot, hrhs]; norm_num⟩

/-- Counterexample refuting Section 3.B Footnote 2 (`main.tex:275`) when some profiles are empty:
for `P = 3, t = 1, η̂ = 3, α = 4, Q_A = 2, Q_B = 3, η = ![3, 0, 0]`, every standing and local
hypothesis holds (`gcd(t, P) = 1`, `P ≤ K`, `K_U = 0`, `Antitone η`, `Q_B ≤ P`), yet Strategy B
achieves strictly smaller DoF (`7 / 3`) than Strategy A (`3`) under both normalizations. -/
theorem errata_footnote2_strategyB_lt_strategyA_of_empty_profile :
    let P := 3; let t := 1; let etaHat := 3; let alpha := 4; let Q_A := 2; let Q_B := 3
    let eta : Fin P → ℕ := ![3, 0, 0]
    0 < etaHat ∧ etaHat < alpha ∧ ¬ etaHat ∣ alpha ∧ 1 ≤ t ∧ t < P ∧ Nat.Coprime t P ∧
      P ≤ totalUsers eta ∧ Antitone eta ∧ eta ⟨0, by decide⟩ = etaHat ∧
      ucCount etaHat eta = 0 ∧ t + 1 ≤ Q_A ∧ Q_A ≤ t + alpha / etaHat ∧
      Q_B = t + ⌈(alpha : ℝ) / (etaHat : ℝ)⌉₊ ∧ Q_B ≤ P ∧
      strategyADoFSlot alpha etaHat etaHat t Q_A eta (by decide) (by decide) = 3 ∧
      strategyADoFRate alpha etaHat etaHat t Q_A eta (by decide) (by decide) = 3 ∧
      strategyBDoFSlot Q_B t etaHat alpha eta = (7 : ℝ) / 3 ∧
      strategyBDoFRate Q_B t etaHat alpha eta = (7 : ℝ) / 3 ∧
      strategyBDoFSlot Q_B t etaHat alpha eta <
        strategyADoFSlot alpha etaHat etaHat t Q_A eta (by decide) (by decide) ∧
      strategyBDoFRate Q_B t etaHat alpha eta <
        strategyADoFRate alpha etaHat etaHat t Q_A eta (by decide) (by decide) := by
  intro P t etaHat alpha Q_A Q_B eta
  have hK : P ≤ totalUsers eta := by
    have htot : totalUsers eta = 3 := by rw [totalUsers_def, Fin.sum_univ_three]; simp [eta]
    rw [htot]
  have hAnt : Antitone eta := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [eta]
  have hcc : ccCount etaHat eta = 3 := by
    rw [ccCount_def, Fin.sum_univ_three]; simp [eta, etaHat, delta_apply]
  have huc : ucCount etaHat eta = 0 := by
    rw [ucCount_def, Fin.sum_univ_three]; simp [eta, etaHat, delta_apply]
  have hQB : Q_B = t + ⌈(alpha : ℝ) / (etaHat : ℝ)⌉₊ := by
    rw [ceil_div_eq_div_add_one (by decide : 0 < etaHat) (by decide : ¬ etaHat ∣ alpha)]
    decide
  have hJM_A : strategyAJM etaHat etaHat Q_A eta (by decide) (by decide) = 18 := by
    rw [strategyAJM_eq etaHat etaHat Q_A hAnt (by decide) (by decide), hcc]; decide
  have hJU_A : strategyAJU P t Q_A etaHat etaHat eta = 0 :=
    strategyAJU_eq_zero_of_ucCount_eq_zero huc
  have hTM_A : strategyATM etaHat etaHat Q_A eta (by decide) (by decide) = 6 := by
    rw [strategyATM_eq]; change (∑ r : Fin 2, _) = 6; rw [Fin.sum_univ_two]
    simp [strategyAD_apply, delta_apply, phiA_apply, eta, etaHat, P, Q_A]
  have hTU_A : strategyATU P alpha etaHat etaHat t Q_A eta = 0 :=
    strategyATU_eq_zero_of_ucCount_eq_zero huc
  have hA_slot : strategyADoFSlot alpha etaHat etaHat t Q_A eta (by decide) (by decide) = 3 := by
    rw [strategyADoFSlot_def, hJM_A, hJU_A, hTM_A, hTU_A]; norm_num
  have hA_rate : strategyADoFRate alpha etaHat etaHat t Q_A eta (by decide) (by decide) = 3 := by
    rw [strategyADoFRate_eq_slot_of_eq alpha etaHat etaHat t Q_A eta
      (by decide) (by decide) (Or.inl huc), hA_slot]
  have hJM_B : strategyBJM Q_B t etaHat alpha eta = 42 := by
    rw [strategyBJM_def, hcc, nu2_apply]; decide
  have hJU_B : strategyBJU Q_B t etaHat alpha eta = 0 := by
    rw [strategyBJU_def, huc]; simp
  have hNU_B : strategyBNU Q_B t etaHat alpha eta = 0 :=
    strategyBNU_eq_zero_of_ucCount_eq_zero huc
  have hact0 : ∀ (c : Fin (P - Q_B + 1)) (m : Fin etaHat),
      strategyBActive etaHat (theta alpha etaHat) eta 0 (Fin.castLE (by decide) c) m = 1 := by
    intro c m
    refine strategyBActive_eq_one_of_mem_realUsers _ (u := ccUser etaHat eta 0
      ⟨m.1, by rw [delta_apply, min_eq_left (by simp [eta, etaHat])]; exact m.2⟩) ?_
    rw [mem_strategyBERealUsers_iff]
    refine ⟨⟨0, by rw [theta_apply]; decide⟩,
      (strategyBY_eq_some_iff etaHat eta 0 _ _).mpr ⟨ccUser_fst _ _ _ _, ?_, ?_⟩⟩
    · simp [ccUser_snd_val, Nat.mod_eq_of_lt m.2]
    · rw [delta_apply, min_eq_left (by simp [eta, etaHat])]; exact Nat.mod_lt _ m.pos
  have hact12 : ∀ (r : Fin P), r ≠ 0 → ∀ (c : Fin (P - Q_B + 1)) (m : Fin etaHat),
      strategyBActive etaHat (theta alpha etaHat) eta r (Fin.castLE (by decide) c) m = 1 := by
    intro r hr c m
    rw [strategyBActive_eq_one_iff]; right
    have hskip : skipProfile r (Fin.castLE (by decide) c) = 0 := by
      rw [skipProfile_def]
      fin_cases r <;> fin_cases c <;> first | exact absurd rfl hr | decide
    rw [hskip, delta_apply]; simp [eta, etaHat]
  have hNM_B : strategyBNM Q_B t etaHat alpha eta = 18 := by
    rw [strategyBNM_def, dite_eq_left ⟨(by decide : 2 ≤ Q_B), (by decide : Q_B ≤ P)⟩]
    have hsum_r : ∀ r : Fin P,
        (∑ c : Fin (P - Q_B + 1), ∑ m : Fin etaHat, ∑ _s : Fin (nu2 Q_B t),
          (P - c.1 - 2).choose (Q_B - 2) *
            strategyBActive etaHat (theta alpha etaHat) eta r
              (Fin.castLE (by decide) c) m) = 6 := by
      intro r
      change (∑ c : Fin 1, _) = 6
      rw [Fin.sum_univ_one]
      simp only [Fin.val_zero, Nat.sub_zero, show (P - 2).choose (Q_B - 2) = 1 by decide, one_mul]
      by_cases hr : r = 0
      · subst hr
        simp only [hact0, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
        rw [nu2_apply]; decide
      · simp only [hact12 r hr, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
        rw [nu2_apply]; decide
    rw [Fin.sum_univ_three, hsum_r 0, hsum_r 1, hsum_r 2]
  have hB_slot : strategyBDoFSlot Q_B t etaHat alpha eta = (7 : ℝ) / 3 := by
    rw [strategyBDoFSlot_def, hJM_B, hJU_B, hNM_B, hNU_B]; norm_num
  have hB_rate : strategyBDoFRate Q_B t etaHat alpha eta = (7 : ℝ) / 3 := by
    rw [strategyBDoFRate_eq_slot_of_eq Q_B t etaHat alpha eta (Or.inl huc), hB_slot]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, hK, hAnt,
    by simp [eta, etaHat], huc, by decide, by decide, hQB, by decide, hA_slot, hA_rate,
    hB_slot, hB_rate, by rw [hB_slot, hA_slot]; norm_num, by rw [hB_rate, hA_rate]; norm_num⟩

/-- Counterexample refuting Section 3.B Footnote 2 (`main.tex:275`) when `Q_B > P`: for uniform
`P = 3, t = 1, η̂ = 2, α = 5, Q_A = 3, η = ![2, 2, 2]`, Strategy A is feasible and achieves DoF
`6`, whereas Strategy B requires `Q_B = t + ⌈α / η̂⌉₊ = 4 > P`, exceeding available profiles. -/
theorem errata_footnote2_strategyB_infeasible_of_Q_gt_P :
    let P := 3; let t := 1; let etaHat := 2; let alpha := 5; let Q_A := 3
    let eta : Fin P → ℕ := ![2, 2, 2]
    0 < etaHat ∧ etaHat < alpha ∧ ¬ etaHat ∣ alpha ∧ 1 ≤ t ∧ t < P ∧
      (∀ p : Fin P, eta p = etaHat) ∧ ucCount etaHat eta = 0 ∧
      t + 1 ≤ Q_A ∧ Q_A ≤ t + alpha / etaHat ∧ Q_A ≤ P ∧
      strategyADoFSlot alpha etaHat etaHat t Q_A eta (by decide) (by decide) = 6 ∧
      strategyADoFRate alpha etaHat etaHat t Q_A eta (by decide) (by decide) = 6 ∧
      P < t + ⌈(alpha : ℝ) / (etaHat : ℝ)⌉₊ := by
  intro P t etaHat alpha Q_A eta
  have heta : ∀ p : Fin P, eta p = etaHat := fun p ↦ by fin_cases p <;> rfl
  have huc : ucCount etaHat eta = 0 := ucCount_eq_zero_of_forall_eq heta
  have hAnt : Antitone eta := antitone_of_forall_eq heta
  have hcc : ccCount etaHat eta = 6 := by
    rw [ccCount_def, Fin.sum_univ_three]; simp [eta, etaHat, delta_apply]
  have hJM : strategyAJM etaHat etaHat Q_A eta (by decide) (by decide) = 12 := by
    rw [strategyAJM_eq etaHat etaHat Q_A hAnt (by decide) (by decide), hcc]; decide
  have hJU : strategyAJU P t Q_A etaHat etaHat eta = 0 :=
    strategyAJU_eq_zero_of_ucCount_eq_zero huc
  have hTM : strategyATM etaHat etaHat Q_A eta (by decide) (by decide) = 2 := by
    rw [strategyATM_eq]; change (∑ r : Fin 1, _) = 2; rw [Fin.sum_univ_one]
    simp [strategyAD_apply, delta_apply, phiA_apply, eta, etaHat, P, Q_A]
  have hTU : strategyATU P alpha etaHat etaHat t Q_A eta = 0 :=
    strategyATU_eq_zero_of_ucCount_eq_zero huc
  have hslot : strategyADoFSlot alpha etaHat etaHat t Q_A eta (by decide) (by decide) = 6 := by
    rw [strategyADoFSlot_def, hJM, hJU, hTM, hTU]; norm_num
  have hrate : strategyADoFRate alpha etaHat etaHat t Q_A eta (by decide) (by decide) = 6 := by
    rw [strategyADoFRate_eq_slot_of_eq alpha etaHat etaHat t Q_A eta
      (by decide) (by decide) (Or.inl huc), hslot]
  have hceil : P < t + ⌈(alpha : ℝ) / (etaHat : ℝ)⌉₊ := by
    rw [ceil_div_eq_div_add_one (by decide : 0 < etaHat) (by decide : ¬ etaHat ∣ alpha)]
    decide
  refine ⟨by decide, by decide, by decide, by decide, by decide, heta, huc, by decide, by decide,
    by decide, hslot, hrate, hceil⟩

/-- Counterexample showing Section 3.B Footnote 2 (`main.tex:275`) requires `K_U = 0` for
unnormalized `strategyADoFSlot < strategyBDoFSlot`, even when all `η p > 0`, `gcd(t, P) = 1`,
`P ≤ K`, and `Q_B ≤ P`: for `P = 5, t = 2, η̂ = 2, α = 5, Q_A = 3, Q_B = 5`,
`η = ![3, 2, 2, 2, 2]` (`K_U = 1`), `strategyBDoFSlot = 117 / 37 < 33 / 8 = strategyADoFSlot`,
whereas under subpacket-rate normalization
`strategyADoFRate = 33 / 8 < 99 / 19 = strategyBDoFRate`. -/
theorem errata_footnote2_slot_lt_of_uc_pos :
    let P := 5; let t := 2; let etaHat := 2; let alpha := 5; let Q_A := 3; let Q_B := 5
    let eta : Fin P → ℕ := ![3, 2, 2, 2, 2]
    0 < etaHat ∧ etaHat < alpha ∧ ¬ etaHat ∣ alpha ∧ 1 ≤ t ∧ t < P ∧ Nat.Coprime t P ∧
      P ≤ totalUsers eta ∧ Antitone eta ∧ etaHat ≤ eta ⟨0, by decide⟩ ∧
      (∀ p : Fin P, 0 < eta p) ∧ 0 < ucCount etaHat eta ∧ t + 1 ≤ Q_A ∧
      Q_A ≤ t + alpha / etaHat ∧ Q_B = t + ⌈(alpha : ℝ) / (etaHat : ℝ)⌉₊ ∧ Q_B ≤ P ∧
      strategyADoFSlot alpha etaHat etaHat t Q_A eta (by decide) (by decide) = (33 : ℝ) / 8 ∧
      strategyBDoFSlot Q_B t etaHat alpha eta = (117 : ℝ) / 37 ∧
      strategyBDoFSlot Q_B t etaHat alpha eta <
        strategyADoFSlot alpha etaHat etaHat t Q_A eta (by decide) (by decide) ∧
      strategyADoFRate alpha etaHat etaHat t Q_A eta (by decide) (by decide) = (33 : ℝ) / 8 ∧
      strategyBDoFRate Q_B t etaHat alpha eta = (99 : ℝ) / 19 ∧
      strategyADoFRate alpha etaHat etaHat t Q_A eta (by decide) (by decide) <
        strategyBDoFRate Q_B t etaHat alpha eta := by
  intro P t etaHat alpha Q_A Q_B eta
  have hK : P ≤ totalUsers eta := by
    have htot : totalUsers eta = 11 := by rw [totalUsers_def, Fin.sum_univ_five]; simp [eta]
    rw [htot]; decide
  have hAnt : Antitone eta := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [eta]
  have hpos : ∀ p : Fin P, 0 < eta p := fun p ↦ by fin_cases p <;> simp [eta]
  have hcc : ccCount etaHat eta = 10 := by
    rw [ccCount_def, Fin.sum_univ_five]; simp [eta, etaHat, delta_apply]
  have huc : ucCount etaHat eta = 1 := by
    rw [ucCount_def, Fin.sum_univ_five]; simp [eta, etaHat, delta_apply]
  have hQB : Q_B = t + ⌈(alpha : ℝ) / (etaHat : ℝ)⌉₊ := by
    rw [ceil_div_eq_div_add_one (by decide : 0 < etaHat) (by decide : ¬ etaHat ∣ alpha)]
    decide
  have hJM_A : strategyAJM etaHat etaHat Q_A eta (by decide) (by decide) = 120 := by
    rw [strategyAJM_eq etaHat etaHat Q_A hAnt (by decide) (by decide), hcc]; decide
  have hJU_A : strategyAJU P t Q_A etaHat etaHat eta = 12 := by
    rw [strategyAJU_eq, huc, strategyABetaPrime_apply]; decide
  have hTM_A : strategyATM etaHat etaHat Q_A eta (by decide) (by decide) = 20 := by
    rw [strategyATM_eq]; change (∑ r : Fin 3, _) = 20; rw [Fin.sum_univ_three]
    suffices h : 2 * Nat.choose 4 2 + 2 * Nat.choose 3 2 + 2 * Nat.choose 2 2 = 20 by
      simpa [strategyAD_apply, delta_apply, phiA_apply, eta, etaHat, P, Q_A] using h
    decide
  have hTU_A : strategyATU P alpha etaHat etaHat t Q_A eta = 12 := by
    rw [strategyATU_def, ite_eq_right_iff.mpr (fun h ↦ by omega), huc, strategyABetaPrime_apply,
      show min ((1 : ℕ) : ℝ) ((5 : ℕ) : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
      Nat.ceil_div_eq_add_sub_one_div]; decide
  have hm_A : (Q_A - 1).choose (Q_A - t - 1) = 1 := by decide
  have hA_slot : strategyADoFSlot alpha etaHat etaHat t Q_A eta (by decide) (by decide) =
      (33 : ℝ) / 8 := by
    rw [strategyADoFSlot_def, hJM_A, hJU_A, hTM_A, hTU_A]; norm_num
  have hA_rate : strategyADoFRate alpha etaHat etaHat t Q_A eta (by decide) (by decide) =
      (33 : ℝ) / 8 := by
    rw [strategyADoFRate_def, hJM_A, hJU_A, hTM_A, hTU_A, hm_A]; norm_num
  have hJM_B : strategyBJM Q_B t etaHat alpha eta = 540 := by
    rw [strategyBJM_def, hcc, nu2_apply]; decide
  have hJU_B : strategyBJU Q_B t etaHat alpha eta = 162 := by
    rw [strategyBJU_eq_natCast (by decide) (by decide), huc, strategyBAlphaPrime_def, nu1_apply]
    norm_num
    rw [show Nat.choose 4 2 = 6 by decide]; norm_num
  have hNM_B : strategyBNM Q_B t etaHat alpha eta = 60 := by
    rw [strategyBNM_eq_of_forall_pos (by decide) (by decide) (by decide) eta hpos, nu2_apply]
    decide
  have hNU_B : strategyBNU Q_B t etaHat alpha eta = 162 := by
    rw [strategyBNU_def, hJU_B, huc, show min ((1 : ℕ) : ℝ) ((5 : ℕ) : ℝ) = 1 by norm_num, div_one]
    exact_mod_cast Nat.ceil_natCast (R := ℝ) 162
  have hnu1_B : nu1 Q_B t = 3 := by rw [nu1_apply]; decide
  have hB_slot : strategyBDoFSlot Q_B t etaHat alpha eta = (117 : ℝ) / 37 := by
    rw [strategyBDoFSlot_def, hJM_B, hJU_B, hNM_B, hNU_B]; norm_num
  have hB_rate : strategyBDoFRate Q_B t etaHat alpha eta = (99 : ℝ) / 19 := by
    rw [strategyBDoFRate_def, hJM_B, hJU_B, hNM_B, hNU_B, hnu1_B]; norm_num
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, hK, hAnt,
    by simp [eta, etaHat], hpos, by omega, by decide, by decide, hQB, by decide, hA_slot, hB_slot,
    by rw [hB_slot, hA_slot]; norm_num, hA_rate, hB_rate, by rw [hA_rate, hB_rate]; norm_num⟩

/-- Joint non-vacuity witness inhabiting all standing Strategy B and Strategy A parameter,
channel linear-independence (`LinearIndepOn` in `EuclideanSpace ℂ (Fin 5)` for every active
user set of size `≤ 5`), zero-forcing decoding, and both DoF theorems simultaneously. -/
theorem standing_hypotheses_nonvacuous :
    let P := 5; let t := 1; let etaHat := 2; let alpha := 5; let Q := 4; let L := 5
    let eta : Fin P → ℕ := ![3, 2, 2, 2, 2]
    ∃ h : User eta → EuclideanSpace ℂ (Fin L),
      0 < etaHat ∧ etaHat < alpha ∧ ¬ etaHat ∣ alpha ∧
      Q = t + alpha / etaHat + 1 ∧ t + 2 ≤ Q ∧ Q ≤ P ∧ alpha ≤ L ∧
      Antitone eta ∧ 0 < ucCount etaHat eta ∧
      (∀ (r : Fin P) (m : Fin etaHat) (B : Finset (Fin P)) (n : Fin (nu2 Q t)),
        (strategyBActiveUsers Q t etaHat (theta alpha etaHat) eta r m B n).card ≤ L ∧
        LinearIndepOn ℂ h
          (strategyBActiveUsers Q t etaHat (theta alpha etaHat) eta r m B n :
            Set (User eta))) ∧
      (∀ (r : Fin P) (c : Fin (P - Q + 1)) (m : Fin etaHat) (s : Fin (nu2 Q t))
        (I : Finset (Fin (P - 1))) (W : Finset (Fin P) → User eta → ℂ) (u : User eta),
        I ∈ strategyBI P Q (Fin.castLE (by decide) c) →
        (u ∈ strategyBERealUsers etaHat (theta alpha etaHat) eta r m ∨
          (u ∈ ccUserSet etaHat eta ∧ u.1 ∈ strategyBB r (Fin.castLE (by decide) c) I)) →
        inner ℂ (h u)
            (strategyBSignal Q t etaHat (theta alpha etaHat) eta r m s
              (strategyBB r (Fin.castLE (by decide) c) I) h W) -
          ∑ n ∈ Finset.univ.filter
              (fun n ↦ strategyBTheta Q t (strategyBB r (Fin.castLE (by decide) c) I) n ∈
                cacheSet t u.1),
            ∑ k ∈ strategyBSentUsers Q t etaHat (theta alpha etaHat) (nu1 Q t) eta r m s
              (strategyBB r (Fin.castLE (by decide) c) I) n,
              W (strategyBTheta Q t (strategyBB r (Fin.castLE (by decide) c) I) n) k *
                inner ℂ (h u)
                  (zfPrecoder h (strategyBActiveUsers Q t etaHat (theta alpha etaHat) eta r m
                    (strategyBB r (Fin.castLE (by decide) c) I) n) k) =
          ∑ n ∈ Finset.univ.filter
              (fun n ↦ u ∈ strategyBSentUsers Q t etaHat (theta alpha etaHat) (nu1 Q t) eta r m s
                (strategyBB r (Fin.castLE (by decide) c) I) n),
            W (strategyBTheta Q t (strategyBB r (Fin.castLE (by decide) c) I) n) u) ∧
      strategyBDoFSlot Q t etaHat alpha eta = (7 : ℝ) / 2 ∧
      strategyBDoFRate Q t etaHat alpha eta = (77 : ℝ) / 17 ∧
      strategyADoFSlot alpha etaHat etaHat t (t + alpha / etaHat) eta (by decide) (by decide) =
        (36 : ℝ) / 11 ∧
      strategyADoFRate alpha etaHat etaHat t (t + alpha / etaHat) eta (by decide) (by decide) =
        (33 : ℝ) / 8 := by
  intro P t etaHat alpha Q L eta
  let b := EuclideanSpace.basisFun (Fin L) ℂ
  let x : User eta → ℂ := fun u ↦ ((Fintype.equivFin (User eta) u : ℕ) : ℂ)
  let h : User eta → EuclideanSpace ℂ (Fin L) := fun u ↦ ∑ j : Fin L, (x u ^ j.1) • b j
  have hB := errata_strategyB_slot_ne_rate_of_uc_pos
  have hAnt : Antitone eta := hB.2.2.2.2.2.2.1
  have hcc : ccCount etaHat eta = 10 := by
    rw [ccCount_def, Fin.sum_univ_five]; simp [eta, etaHat, delta_apply]
  have huc : ucCount etaHat eta = 1 := by
    rw [ucCount_def, Fin.sum_univ_five]; simp [eta, etaHat, delta_apply]
  have hJM :
      strategyAJM etaHat etaHat (t + alpha / etaHat) eta (by decide) (by decide) = 120 := by
    rw [strategyAJM_eq etaHat etaHat (t + alpha / etaHat) hAnt (by decide) (by decide), hcc]
    decide
  have hJU : strategyAJU P t (t + alpha / etaHat) etaHat etaHat eta = 24 := by
    rw [strategyAJU_eq, huc, strategyABetaPrime_apply]; decide
  have hTM : strategyATM etaHat etaHat (t + alpha / etaHat) eta (by decide) (by decide) = 20 := by
    have h3 : strategyATM etaHat etaHat 3 eta (by decide) (by decide) = 20 := by
      rw [strategyATM_eq]; change (∑ r : Fin 3, _) = 20; rw [Fin.sum_univ_three]
      suffices h : 2 * Nat.choose 4 2 + 2 * Nat.choose 3 2 + 2 * Nat.choose 2 2 = 20 by
        simpa [strategyAD_apply, delta_apply, phiA_apply, eta, etaHat, P] using h
      decide
    convert h3; decide
  have hTU : strategyATU P alpha etaHat etaHat t (t + alpha / etaHat) eta = 24 := by
    rw [strategyATU_def, ite_eq_right_iff.mpr (fun h ↦ by omega), huc, strategyABetaPrime_apply,
      show min ((1 : ℕ) : ℝ) ((5 : ℕ) : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
      Nat.ceil_div_eq_add_sub_one_div]; decide
  refine ⟨h, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    hAnt, by omega, fun r m B n ↦ ⟨card_strategyBActiveUsers_le (by decide) eta r m B n,
      linearIndepOn_vandermonde _ (card_strategyBActiveUsers_le (by decide) eta r m B n)⟩,
    ?_, hB.2.2.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [strategyADoFSlot_def, hJM, hJU, hTM, hTU]; norm_num,
    by rw [strategyADoFRate_def, hJM, hJU, hTM, hTU,
      show (t + alpha / etaHat - 1).choose (t + alpha / etaHat - t - 1) = 2 by decide]; norm_num⟩
  intro r c m s I W u hI hu
  exact (strategyB_received_signal_eq (by decide : t + 2 ≤ Q) eta r m s
    (card_strategyBB (by decide : 2 ≤ Q) hI) (strategyBB_not_mem_self r _ I) h W
    (fun n ↦ linearIndepOn_vandermonde _ (card_strategyBActiveUsers_le (by decide) eta r m _ n))
    hu).1

end ErrataAndNonVacuity

end

end Papers.arxiv_2304_11623
