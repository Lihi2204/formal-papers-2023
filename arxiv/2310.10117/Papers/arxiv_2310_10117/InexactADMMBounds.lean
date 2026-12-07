module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuan He, Le Peng, Ju Sun, "Federated
   Learning with Convex Global and Local Constraints", arXiv:2310.10117 (v3),
   https://arxiv.org/abs/2310.10117. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10117.InexactADMM

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Inexact ADMM Subproblem Solver: Lyapunov Descent and Iterate Boundedness

Potential function, one-step Lyapunov descent (`uit-wt-upbd`), compact enclosure of all ADMM
iterates (`lem:uit-wt-bd`, `def:Q_Fh`), and an explicit dimension-5 counterexample showing why the
ambient-dimension factor `d` is needed in `(n + 1) * d` (`arXiv:2310.10117v3`, Section 4 and
Appendix B.2) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `admmPotential`, `admmPotential_def`, `admmPotential_nonneg`: ADMM quadratic potential $S_t$
  (`def:St`).
- `FiniteSumComposite.admmClientSub_opt_relation`: client optimality/multiplier identity `(opt-Fi)`.
- `FiniteSumComposite.admmLyapunov_step_le`: one-step Lyapunov descent inequality (`uit-wt-upbd`).
- `innerBoundRadiusSq`, `innerCompactSet`, `isCompact_innerCompactSet`, `convex_innerCompactSet`,
  `wTildeStar_mem_innerCompactSet`, `wTilde0_mem_innerCompactSet`,
  `FiniteSumComposite.admm_iterates_bound`: compact convex enclosure $\mathcal{Q}$ of all ADMM
  iterates (`lem:uit-wt-bd`, `def:Q_Fh`), repaired with ambient dimension `d`.
- `FiniteSumComposite.exists_admmOrbit_not_bounded_without_dim`: explicit `d = 5, n = 1`
  counterexample refuting the literal dimension-free radius in `def:Q_Fh`.

## Source correspondence

- `main.tex:433-438, 850-919`: `admmClientSub_opt_relation`, `admmLyapunov_step_le`,
  `innerBoundRadiusSq`, `innerCompactSet`, `admm_iterates_bound`.
- `main.tex:961-964`: `admmPotential`.

## Formalization Notes

See `README.md#formalization-notes`: missing ambient-dimension factor `d` in the `(n + 1)`
$\ell_\infty \to \ell_2$ inner-subproblem error conversion (`main.tex:890`, `def:Q_Fh`),
repaired in `admmLyapunov_step_le` and `innerBoundRadiusSq` and witnessed by
`exists_admmOrbit_not_bounded_without_dim`.
-/

public section

namespace Papers.arxiv_2310_10117

open Filter PaperLib.Optimization.FirstOrder Set Topology
open scoped ENNReal NNReal InnerProductSpace

section Helpers

private lemma convexOn_of_strongConvexOn_univ {d : ℕ} {m : ℝ} {u : PrimalSpace d → ℝ}
    (hm : 0 ≤ m) (hu : StrongConvexOn Set.univ m u) : ConvexOn ℝ Set.univ u := by
  have hq : ConvexOn ℝ Set.univ (fun z : PrimalSpace d ↦ (m / 2) * ‖z‖ ^ 2) := by
    simpa only [zero_add, sub_zero] using
      (PaperLib.Optimization.isWeaklyConvexOn_of_convexOn (convexOn_const 0 convex_univ) :
        PaperLib.Optimization.IsWeaklyConvexOn 0 (fun _ : PrimalSpace d ↦ (0 : ℝ))
          Set.univ).convexOn_add_mul_norm_sub_sq (μ := m / 2) (by linarith) 0
  exact ((strongConvexOn_iff_convex.mp hu).add hq).congr
    fun _ _ ↦ by simp only [Pi.add_apply]; ring

private lemma isClosed_subdifferential_primal {d : ℕ} (f : PrimalSpace d → EReal)
    (w : PrimalSpace d) : IsClosed (TauCeti.subdifferential (innerₗ (PrimalSpace d)) f w) :=
  TauCeti.isClosed_subdifferential (B := innerₗ (PrimalSpace d)) (fun x ↦ by
    rw [show ⇑(innerₗ (PrimalSpace d) x) = ⇑(innerSL ℝ x) by ext y; simp]
    exact (innerSL ℝ x).continuous) f w

private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ s ∈ Finset.range m, r ^ s ≤ 1 / (1 - r) := by
  have hid : (1 - r) * ∑ s ∈ Finset.range m, r ^ s = 1 - r ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have hrm : 0 ≤ r ^ m := pow_nonneg hr0 m
  exact (le_div_iff₀' (sub_pos.mpr hr1)).mpr (by linarith)

private lemma inner_le_half_mul_add {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {σ : ℝ} (hσ : 0 < σ) (a b : H) :
    ⟪a, b⟫_ℝ ≤ (σ / 2) * ‖a‖ ^ 2 + (1 / (2 * σ)) * ‖b‖ ^ 2 := by
  have hsq : 0 ≤ ‖σ • a - b‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hσ.le, real_inner_smul_left] at hsq
  have h2 := mul_le_mul_of_nonneg_left (show 2 * σ * ⟪a, b⟫_ℝ ≤ σ ^ 2 * ‖a‖ ^ 2 + ‖b‖ ^ 2
    by nlinarith) (show (0 : ℝ) ≤ 1 / (2 * σ) by positivity)
  have hσ_ne : σ ≠ 0 := hσ.ne'
  calc ⟪a, b⟫_ℝ = (1 / (2 * σ)) * (2 * σ * ⟪a, b⟫_ℝ) := by field_simp [hσ_ne]
    _ ≤ (1 / (2 * σ)) * (σ ^ 2 * ‖a‖ ^ 2 + ‖b‖ ^ 2) := h2
    _ = (σ / 2) * ‖a‖ ^ 2 + (1 / (2 * σ)) * ‖b‖ ^ 2 := by field_simp [hσ_ne]

private lemma inner_four_point_id {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b c d : H) :
    ⟪a - b, c - d⟫_ℝ = (1 / 2 : ℝ) * (‖a - d‖ ^ 2 - ‖a - c‖ ^ 2 + ‖b - c‖ ^ 2 - ‖b - d‖ ^ 2) := by
  simp only [norm_sub_sq_real, inner_sub_left, inner_sub_right]
  rw [real_inner_comm c b, real_inner_comm d b, real_inner_comm c a, real_inner_comm d a]; ring

private lemma inner_three_point_id {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z : H) :
    ⟪x - y, y - z⟫_ℝ = (1 / 2 : ℝ) * (‖z - x‖ ^ 2 - ‖z - y‖ ^ 2 - ‖x - y‖ ^ 2) := by
  simp only [norm_sub_sq_real, inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq]
  rw [real_inner_comm z x, real_inner_comm z y, real_inner_comm y x]; ring

end Helpers

/-! ### Potential Function, Lyapunov Descent, and Boundedness of Iterates (`lem:uit-wt-bd`) -/

section LyapunovAndBoundedness

/-- ADMM quadratic potential function $S_t$ (`def:St`). -/
noncomputable def admmPotential {d n : ℕ} (ρ : Fin n → ℝ) (wTildeStar : PrimalSpace d)
    (lamStar u lam : Fin n → PrimalSpace d) : ℝ :=
  ∑ i : Fin n, ((ρ i / 2) * ‖wTildeStar - u i‖ ^ 2 + (1 / (2 * ρ i)) * ‖lamStar i - lam i‖ ^ 2)

/-- Definitional unfolding of `admmPotential`. -/
theorem admmPotential_def {d n : ℕ} (ρ : Fin n → ℝ) (wTildeStar : PrimalSpace d)
    (lamStar u lam : Fin n → PrimalSpace d) :
    admmPotential ρ wTildeStar lamStar u lam =
      ∑ i : Fin n,
        ((ρ i / 2) * ‖wTildeStar - u i‖ ^ 2 + (1 / (2 * ρ i)) * ‖lamStar i - lam i‖ ^ 2) := (rfl)

/-- Nonnegativity of `admmPotential` when `0 ≤ ρ i` for all `i`. -/
theorem admmPotential_nonneg {d n : ℕ} {ρ : Fin n → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (wTildeStar : PrimalSpace d) (lamStar u lam : Fin n → PrimalSpace d) :
    0 ≤ admmPotential ρ wTildeStar lamStar u lam := by
  rw [admmPotential_def]
  exact Finset.sum_nonneg fun i _ ↦ add_nonneg
    (mul_nonneg (div_nonneg (hρ i) zero_le_two) (sq_nonneg _))
    (mul_nonneg (div_nonneg zero_le_one (mul_nonneg zero_le_two (hρ i))) (sq_nonneg _))

/-- Client optimality and error relation `(opt-Fi)` along an inexact ADMM orbit. -/
theorem FiniteSumComposite.admmClientSub_opt_relation {d n : ℕ} (F : FiniteSumComposite d n)
    {σ q : ℝ} (hF : F.IsRegular σ) (ρ : Fin n → ℝ) {wTilde0 : PrimalSpace d}
    {w : ℕ → PrimalSpace d} {u lam : ℕ → Fin n → PrimalSpace d}
    (horb : F.IsInexactADMMOrbit wTilde0 q ρ w u lam) (t : ℕ) (i : Fin n) :
    let e := gradient (F.admmClientSub ρ (w (t + 1)) (lam t) i) (u (t + 1) i)
    e = gradient (F.P i.succ) (u (t + 1) i) + lam (t + 1) i ∧
      linfNorm e ≤ q ^ t ∧ ‖e‖ ^ 2 ≤ (d : ℝ) * (q ^ t) ^ 2 := by
  obtain ⟨_, _, _, hstep⟩ := (F.isInexactADMMOrbit_iff wTilde0 q ρ w u lam).mp horb
  obtain ⟨_, hcli, hlam⟩ := hstep t
  have he_eq : gradient (F.admmClientSub ρ (w (t + 1)) (lam t) i) (u (t + 1) i) =
      gradient (F.P i.succ) (u (t + 1) i) + lam (t + 1) i := by
    rw [F.gradient_admmClientSub hF ρ (w (t + 1)) (lam t) i (u (t + 1) i), hlam i]; abel
  have hlinf : linfNorm (gradient (F.admmClientSub ρ (w (t + 1)) (lam t) i) (u (t + 1) i)) ≤
      q ^ t := by simpa only [FiniteSumComposite.innerStepTol_def] using hcli i
  exact ⟨he_eq, hlinf, (norm_sq_le_mul_linfNorm_sq _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (linfNorm_nonneg _) hlinf 2) (Nat.cast_nonneg d))⟩

/-- One-step ADMM Lyapunov inequality (`uit-wt-upbd`), with the ambient dimension factor `d` in
the `(n + 1) * d` inner-error term. -/
theorem FiniteSumComposite.admmLyapunov_step_le {d n : ℕ} (F : FiniteSumComposite d n)
    {σ q : ℝ} {ρ : Fin n → ℝ} {wTilde0 wTildeStar : PrimalSpace d}
    {w : ℕ → PrimalSpace d} {u lam : ℕ → Fin n → PrimalSpace d}
    (hF : F.IsRegular σ) (hρ : ∀ i, 0 < ρ i) (hq : 0 ≤ q)
    (hwStar : IsMinOn F.totalObj Set.univ wTildeStar)
    (horb : F.IsInexactADMMOrbit wTilde0 q ρ w u lam) (t : ℕ) :
    (σ / 2) * (‖w (t + 1) - wTildeStar‖ ^ 2 + ∑ i : Fin n, ‖u (t + 1) i - wTildeStar‖ ^ 2) +
      ∑ i : Fin n, (ρ i / 2) * ‖w (t + 1) - u t i‖ ^ 2 +
      admmPotential ρ wTildeStar (fun i ↦ -gradient (F.P i.succ) wTildeStar)
        (u (t + 1)) (lam (t + 1)) ≤
      admmPotential ρ wTildeStar (fun i ↦ -gradient (F.P i.succ) wTildeStar) (u t) (lam t) +
        (((n + 1 : ℝ) * d) / (2 * σ)) * (q ^ t) ^ 2 := by
  let lamStar : Fin n → PrimalSpace d := fun i ↦ -gradient (F.P i.succ) wTildeStar
  obtain ⟨hσ, hP, hh_prop, _, hh_conv⟩ := (F.isRegular_iff σ).mp hF
  obtain ⟨_, _, _, hstep⟩ := (F.isInexactADMMOrbit_iff wTilde0 q ρ w u lam).mp horb
  obtain ⟨hserv, _, hlam_upd⟩ := hstep t
  rw [linfEDist_le_iff_exists_of_isClosed (isClosed_subdifferential_primal _ _)
    (by rw [FiniteSumComposite.innerStepTol_def]; positivity)] at hserv
  obtain ⟨e0, he0_mem, he0_linf⟩ := hserv
  rw [zero_sub, linfNorm_neg, FiniteSumComposite.innerStepTol_def] at he0_linf
  have he0_norm : ‖e0‖ ^ 2 ≤ (d : ℝ) * (q ^ t) ^ 2 := (norm_sq_le_mul_linfNorm_sq e0).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (linfNorm_nonneg e0) he0_linf 2)
      (Nat.cast_nonneg d))
  obtain ⟨h_next, hh_next_mem, he0_eq⟩ :=
    F.server_subgradient_eq hF hρ (u t) (lam t) (w (t + 1)) e0 he0_mem
  have he0_eq' : e0 = gradient (F.P 0) (w (t + 1)) + h_next +
      ∑ i : Fin n, (ρ i • (u (t + 1) i - u t i) - lam (t + 1) i) := by
    rw [he0_eq]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hlam_upd i]; simp only [smul_sub]; abel
  obtain ⟨hStar, hhStar_mem, hopt_star⟩ := F.exists_subgradient_h_of_isMinOn_totalObj hF hwStar
  have hP0_conv := convexOn_of_strongConvexOn_univ hσ.le (hP 0).2.2
  have hsc_0 : σ * ‖w (t + 1) - wTildeStar‖ ^ 2 ≤
      ⟪(gradient (F.P 0) (w (t + 1)) + h_next) - (gradient (F.P 0) wTildeStar + hStar),
        w (t + 1) - wTildeStar⟫_ℝ := by
    have h1 : gradient (F.P 0) (w (t + 1)) + h_next ∈ TauCeti.subdifferential
        (innerₗ (PrimalSpace d)) (fun z ↦ (F.P 0 z : EReal) + F.h z) (w (t + 1)) := by
      rw [mem_subdifferential_add_coe_iff hP0_conv (fun z ↦ F.hasGradientAt_P hF 0 z)
        hh_prop.ne_bot hh_prop.exists_ne_top hh_conv]; simpa using hh_next_mem
    have h2 : gradient (F.P 0) wTildeStar + hStar ∈ TauCeti.subdifferential
        (innerₗ (PrimalSpace d)) (fun z ↦ (F.P 0 z : EReal) + F.h z) wTildeStar := by
      rw [mem_subdifferential_add_coe_iff hP0_conv (fun z ↦ F.hasGradientAt_P hF 0 z)
        hh_prop.ne_bot hh_prop.exists_ne_top hh_conv]; simpa using hhStar_mem
    exact strongConvexOn_inner_sub_add_mem_subdifferential hσ.le (hP 0).2.2
      (fun z ↦ F.hasGradientAt_P hF 0 z) hh_prop.ne_bot hh_prop.exists_ne_top hh_conv h1 h2
  have hdiff_0 : (gradient (F.P 0) (w (t + 1)) + h_next) - (gradient (F.P 0) wTildeStar + hStar) =
      (∑ i : Fin n, (lam (t + 1) i - lamStar i - ρ i • (u (t + 1) i - u t i))) + e0 := by
    have hgrad0 : gradient (F.P 0) (w (t + 1)) + h_next =
        e0 + ∑ i : Fin n, (lam (t + 1) i - ρ i • (u (t + 1) i - u t i)) := by
      calc gradient (F.P 0) (w (t + 1)) + h_next
          = (gradient (F.P 0) (w (t + 1)) + h_next +
              ∑ i : Fin n, (ρ i • (u (t + 1) i - u t i) - lam (t + 1) i)) +
              ∑ i : Fin n, (lam (t + 1) i - ρ i • (u (t + 1) i - u t i)) := by
            rw [add_assoc, ← Finset.sum_add_distrib]; simp
        _ = e0 + ∑ i : Fin n, (lam (t + 1) i - ρ i • (u (t + 1) i - u t i)) := by rw [← he0_eq']
    have hstar0 : gradient (F.P 0) wTildeStar + hStar = ∑ i : Fin n, lamStar i := by
      dsimp [lamStar]; rw [← sub_eq_zero, hopt_star]
    rw [hgrad0, hstar0, add_sub_assoc, ← Finset.sum_sub_distrib, add_comm e0]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by abel
  have hw_bound : (σ / 2) * ‖w (t + 1) - wTildeStar‖ ^ 2 ≤
      ∑ i : Fin n, ⟪w (t + 1) - wTildeStar,
        lam (t + 1) i - lamStar i - ρ i • (u (t + 1) i - u t i)⟫_ℝ +
        (1 / (2 * σ)) * ‖e0‖ ^ 2 := by
    rw [hdiff_0, real_inner_comm (w (t + 1) - wTildeStar), inner_add_right, inner_sum] at hsc_0
    linarith [inner_le_half_mul_add hσ (w (t + 1) - wTildeStar) e0]
  have hu_bound : ∀ i : Fin n, (σ / 2) * ‖u (t + 1) i - wTildeStar‖ ^ 2 ≤
      ⟪u (t + 1) i - wTildeStar, -lam (t + 1) i + lamStar i⟫_ℝ +
        (1 / (2 * σ)) * ‖gradient (F.admmClientSub ρ (w (t + 1)) (lam t) i) (u (t + 1) i)‖ ^ 2 :=
    fun i ↦ by
      obtain ⟨he_eq, _, _⟩ := F.admmClientSub_opt_relation hF ρ horb t i
      have hsc_i := (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
        (fun z _ ↦ F.hasGradientAt_P hF i.succ z)).mp (hP i.succ).2.2
        wTildeStar (mem_univ _) (u (t + 1) i) (mem_univ _)
      have hgrad_diff : gradient (F.P i.succ) (u (t + 1) i) - gradient (F.P i.succ) wTildeStar =
          (-lam (t + 1) i + lamStar i) +
            gradient (F.admmClientSub ρ (w (t + 1)) (lam t) i) (u (t + 1) i) := by
        dsimp [lamStar]; rw [he_eq]; abel
      rw [hgrad_diff, real_inner_comm (u (t + 1) i - wTildeStar), inner_add_right] at hsc_i
      linarith [inner_le_half_mul_add hσ (u (t + 1) i - wTildeStar)
        (gradient (F.admmClientSub ρ (w (t + 1)) (lam t) i) (u (t + 1) i))]
  have herr_sum : (1 / (2 * σ)) * ‖e0‖ ^ 2 + ∑ i : Fin n,
      (1 / (2 * σ)) * ‖gradient (F.admmClientSub ρ (w (t + 1)) (lam t) i) (u (t + 1) i)‖ ^ 2 ≤
      (((n + 1 : ℝ) * d) / (2 * σ)) * (q ^ t) ^ 2 := by
    have hcli_sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (F.admmClientSub_opt_relation hF ρ horb t i).2.2
        (show (0 : ℝ) ≤ 1 / (2 * σ) by positivity)
    have he0_mul := mul_le_mul_of_nonneg_left he0_norm (show (0 : ℝ) ≤ 1 / (2 * σ) by positivity)
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hcli_sum
    linarith [show (1 / (2 * σ)) * ((d : ℝ) * (q ^ t) ^ 2) +
      (n : ℝ) * ((1 / (2 * σ)) * ((d : ℝ) * (q ^ t) ^ 2)) =
      (((n + 1 : ℝ) * d) / (2 * σ)) * (q ^ t) ^ 2 by ring]
  have hinner_sum : (∑ i : Fin n, ⟪w (t + 1) - wTildeStar,
        lam (t + 1) i - lamStar i - ρ i • (u (t + 1) i - u t i)⟫_ℝ) +
      ∑ i : Fin n, ⟪u (t + 1) i - wTildeStar, -lam (t + 1) i + lamStar i⟫_ℝ =
      ∑ i : Fin n, ((1 / ρ i) * ⟪lam t i - lam (t + 1) i, lam (t + 1) i - lamStar i⟫_ℝ +
        ρ i * ⟪w (t + 1) - wTildeStar, u t i - u (t + 1) i⟫_ℝ) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlam_diff : w (t + 1) - u (t + 1) i = (1 / ρ i) • (lam t i - lam (t + 1) i) := by
      rw [hlam_upd i, sub_add_cancel_left, ← smul_neg, neg_sub, smul_smul, one_div,
        inv_mul_cancel₀ (hρ i).ne', one_smul]
    calc ⟪w (t + 1) - wTildeStar, lam (t + 1) i - lamStar i - ρ i • (u (t + 1) i - u t i)⟫_ℝ +
          ⟪u (t + 1) i - wTildeStar, -lam (t + 1) i + lamStar i⟫_ℝ
        = ⟪w (t + 1) - wTildeStar, lam (t + 1) i - lamStar i⟫_ℝ -
            ⟪w (t + 1) - wTildeStar, ρ i • (u (t + 1) i - u t i)⟫_ℝ -
            ⟪u (t + 1) i - wTildeStar, lam (t + 1) i - lamStar i⟫_ℝ := by
          rw [inner_sub_right, show -lam (t + 1) i + lamStar i = -(lam (t + 1) i - lamStar i) by
            abel, inner_neg_right]; ring
      _ = ⟪w (t + 1) - u (t + 1) i, lam (t + 1) i - lamStar i⟫_ℝ +
            ρ i * ⟪w (t + 1) - wTildeStar, u t i - u (t + 1) i⟫_ℝ := by
          rw [sub_right_comm, ← inner_sub_left, sub_sub_sub_cancel_right, real_inner_smul_right,
            show u t i - u (t + 1) i = -(u (t + 1) i - u t i) by abel, inner_neg_right]; ring
      _ = (1 / ρ i) * ⟪lam t i - lam (t + 1) i, lam (t + 1) i - lamStar i⟫_ℝ +
            ρ i * ⟪w (t + 1) - wTildeStar, u t i - u (t + 1) i⟫_ℝ := by
          rw [hlam_diff, real_inner_smul_left]
  have htele : ∑ i : Fin n, ((1 / ρ i) * ⟪lam t i - lam (t + 1) i, lam (t + 1) i - lamStar i⟫_ℝ +
        ρ i * ⟪w (t + 1) - wTildeStar, u t i - u (t + 1) i⟫_ℝ) +
      ∑ i : Fin n, (ρ i / 2) * ‖w (t + 1) - u t i‖ ^ 2 =
      admmPotential ρ wTildeStar lamStar (u t) (lam t) -
        admmPotential ρ wTildeStar lamStar (u (t + 1)) (lam (t + 1)) := by
    rw [← Finset.sum_add_distrib, admmPotential_def, admmPotential_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_three_point_id, inner_four_point_id]
    have hlam_norm : (ρ i / 2) * ‖w (t + 1) - u (t + 1) i‖ ^ 2 =
        (1 / (2 * ρ i)) * ‖lam t i - lam (t + 1) i‖ ^ 2 := by
      have hlam_eq : lam t i - lam (t + 1) i = ρ i • (w (t + 1) - u (t + 1) i) := by
        rw [hlam_upd i, sub_add_cancel_left, ← smul_neg, neg_sub]
      rw [hlam_eq, norm_smul, Real.norm_of_nonneg (hρ i).le, mul_pow]; field_simp [(hρ i).ne']
    have hρ_ne : ρ i ≠ 0 := (hρ i).ne'
    calc (1 / ρ i) * ((1 / 2) * (‖lamStar i - lam t i‖ ^ 2 - ‖lamStar i - lam (t + 1) i‖ ^ 2 -
            ‖lam t i - lam (t + 1) i‖ ^ 2)) +
          ρ i * ((1 / 2) * (‖w (t + 1) - u (t + 1) i‖ ^ 2 - ‖w (t + 1) - u t i‖ ^ 2 +
            ‖wTildeStar - u t i‖ ^ 2 - ‖wTildeStar - u (t + 1) i‖ ^ 2)) +
          (ρ i / 2) * ‖w (t + 1) - u t i‖ ^ 2
        = (1 / (2 * ρ i)) * (‖lamStar i - lam t i‖ ^ 2 - ‖lamStar i - lam (t + 1) i‖ ^ 2) -
            (1 / (2 * ρ i)) * ‖lam t i - lam (t + 1) i‖ ^ 2 +
            (ρ i / 2) * ‖w (t + 1) - u (t + 1) i‖ ^ 2 +
            (ρ i / 2) * (‖wTildeStar - u t i‖ ^ 2 - ‖wTildeStar - u (t + 1) i‖ ^ 2) := by
          field_simp [hρ_ne]; ring
      _ = ((ρ i / 2) * ‖wTildeStar - u t i‖ ^ 2 + (1 / (2 * ρ i)) * ‖lamStar i - lam t i‖ ^ 2) -
            ((ρ i / 2) * ‖wTildeStar - u (t + 1) i‖ ^ 2 +
              (1 / (2 * ρ i)) * ‖lamStar i - lam (t + 1) i‖ ^ 2) := by rw [hlam_norm]; ring
  have hu_sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hu_bound i
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hu_sum; linarith

/-- Dimension-repaired squared radius of the compact enclosure $\mathcal{Q}$ for ADMM iterates
(`def:Q_Fh`), carrying the ambient dimension factor `d` in `(n + 1) * d`. -/
noncomputable def innerBoundRadiusSq {d n : ℕ} (F : FiniteSumComposite d n) (σ q : ℝ)
    (ρ : Fin n → ℝ) (wTilde0 wTildeStar : PrimalSpace d) : ℝ :=
  ((n + 1 : ℝ) * d) / (σ ^ 2 * (1 - q ^ 2)) +
    (1 / σ) * ∑ i : Fin n, (ρ i * ‖wTildeStar - wTilde0‖ ^ 2 +
      (ρ i)⁻¹ * ‖gradient (F.P i.succ) wTildeStar - gradient (F.P i.succ) wTilde0‖ ^ 2)

/-- Definitional unfolding of `innerBoundRadiusSq`. -/
theorem innerBoundRadiusSq_def {d n : ℕ} (F : FiniteSumComposite d n) (σ q : ℝ)
    (ρ : Fin n → ℝ) (wTilde0 wTildeStar : PrimalSpace d) :
    innerBoundRadiusSq F σ q ρ wTilde0 wTildeStar =
      ((n + 1 : ℝ) * d) / (σ ^ 2 * (1 - q ^ 2)) +
        (1 / σ) * ∑ i : Fin n, (ρ i * ‖wTildeStar - wTilde0‖ ^ 2 +
          (ρ i)⁻¹ * ‖gradient (F.P i.succ) wTildeStar - gradient (F.P i.succ) wTilde0‖ ^ 2) :=
  (rfl)

/-- Nonnegativity of `innerBoundRadiusSq`. -/
theorem innerBoundRadiusSq_nonneg {d n : ℕ} (F : FiniteSumComposite d n) {σ q : ℝ}
    {ρ : Fin n → ℝ} (hσ : 0 ≤ σ) (hq : q ^ 2 ≤ 1) (hρ : ∀ i, 0 ≤ ρ i)
    (wTilde0 wTildeStar : PrimalSpace d) :
    0 ≤ innerBoundRadiusSq F σ q ρ wTilde0 wTildeStar := by
  rw [innerBoundRadiusSq_def]
  exact add_nonneg (div_nonneg (by positivity) (mul_nonneg (sq_nonneg σ) (by linarith)))
    (mul_nonneg (div_nonneg zero_le_one hσ) (Finset.sum_nonneg fun i _ ↦
      add_nonneg (mul_nonneg (hρ i) (sq_nonneg _))
        (mul_nonneg (inv_nonneg.mpr (hρ i)) (sq_nonneg _))))

/-- Compact convex ball $\mathcal{Q}$ enclosing all ADMM iterates (`def:Q_Fh`). -/
noncomputable def innerCompactSet {d n : ℕ} (F : FiniteSumComposite d n) (σ q : ℝ)
    (ρ : Fin n → ℝ) (wTilde0 wTildeStar : PrimalSpace d) : Set (PrimalSpace d) :=
  Metric.closedBall wTildeStar (Real.sqrt (innerBoundRadiusSq F σ q ρ wTilde0 wTildeStar))

/-- Definitional unfolding of `innerCompactSet`. -/
theorem innerCompactSet_def {d n : ℕ} (F : FiniteSumComposite d n) (σ q : ℝ)
    (ρ : Fin n → ℝ) (wTilde0 wTildeStar : PrimalSpace d) :
    innerCompactSet F σ q ρ wTilde0 wTildeStar =
      Metric.closedBall wTildeStar (Real.sqrt (innerBoundRadiusSq F σ q ρ wTilde0 wTildeStar)) :=
  (rfl)

/-- Compactness of `innerCompactSet`. -/
theorem isCompact_innerCompactSet {d n : ℕ} (F : FiniteSumComposite d n) (σ q : ℝ)
    (ρ : Fin n → ℝ) (wTilde0 wTildeStar : PrimalSpace d) :
    IsCompact (innerCompactSet F σ q ρ wTilde0 wTildeStar) := by
  rw [innerCompactSet_def]; exact isCompact_closedBall _ _

/-- Convexity of `innerCompactSet`. -/
theorem convex_innerCompactSet {d n : ℕ} (F : FiniteSumComposite d n) (σ q : ℝ)
    (ρ : Fin n → ℝ) (wTilde0 wTildeStar : PrimalSpace d) :
    Convex ℝ (innerCompactSet F σ q ρ wTilde0 wTildeStar) := by
  rw [innerCompactSet_def]; exact convex_closedBall _ _

/-- The exact minimizer `wTildeStar` always belongs to `innerCompactSet`. -/
theorem wTildeStar_mem_innerCompactSet {d n : ℕ} (F : FiniteSumComposite d n) (σ q : ℝ)
    (ρ : Fin n → ℝ) (wTilde0 wTildeStar : PrimalSpace d) :
    wTildeStar ∈ innerCompactSet F σ q ρ wTilde0 wTildeStar := by
  rw [innerCompactSet_def, Metric.mem_closedBall, dist_self]; exact Real.sqrt_nonneg _

/-- When `0 < n`, the initial point `wTilde0` also belongs to `innerCompactSet`, proved via
AM-GM and strong convexity of `F.P 1`. -/
theorem wTilde0_mem_innerCompactSet {d n : ℕ} (F : FiniteSumComposite d n) {σ q : ℝ}
    {ρ : Fin n → ℝ} (hn : 0 < n) (hF : F.IsRegular σ) (hq : q ^ 2 ≤ 1)
    (hρ : ∀ i, 0 < ρ i) (wTilde0 wTildeStar : PrimalSpace d) :
    wTilde0 ∈ innerCompactSet F σ q ρ wTilde0 wTildeStar := by
  obtain ⟨hσ, hP, _, _, _⟩ := (F.isRegular_iff σ).mp hF
  let i0 : Fin n := ⟨0, hn⟩
  have hsc : σ * ‖wTildeStar - wTilde0‖ ^ 2 ≤
      ‖gradient (F.P i0.succ) wTildeStar - gradient (F.P i0.succ) wTilde0‖ *
        ‖wTildeStar - wTilde0‖ :=
    ((strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
      (fun z _ ↦ F.hasGradientAt_P hF i0.succ z)).mp (hP i0.succ).2.2
      wTilde0 (mem_univ _) wTildeStar (mem_univ _)).trans (real_inner_le_norm _ _)
  have hgrad_sq : σ ^ 2 * ‖wTildeStar - wTilde0‖ ^ 2 ≤
      ‖gradient (F.P i0.succ) wTildeStar - gradient (F.P i0.succ) wTilde0‖ ^ 2 := by
    by_cases hw : ‖wTildeStar - wTilde0‖ = 0
    · simp [hw]
    · have hw_pos : 0 < ‖wTildeStar - wTilde0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw)
      have hlin : σ * ‖wTildeStar - wTilde0‖ ≤
          ‖gradient (F.P i0.succ) wTildeStar - gradient (F.P i0.succ) wTilde0‖ :=
        le_of_mul_le_mul_right (by linarith [hsc, show σ * ‖wTildeStar - wTilde0‖ ^ 2 =
          (σ * ‖wTildeStar - wTilde0‖) * ‖wTildeStar - wTilde0‖ by ring]) hw_pos
      calc σ ^ 2 * ‖wTildeStar - wTilde0‖ ^ 2 = (σ * ‖wTildeStar - wTilde0‖) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hσ.le hw_pos.le) hlin 2
  have hamgm : 2 * σ * ‖wTildeStar - wTilde0‖ ^ 2 ≤
      ρ i0 * ‖wTildeStar - wTilde0‖ ^ 2 +
        (ρ i0)⁻¹ * ‖gradient (F.P i0.succ) wTildeStar - gradient (F.P i0.succ) wTilde0‖ ^ 2 := by
    have hsq2 : 0 ≤ (Real.sqrt (ρ i0) - Real.sqrt (ρ i0)⁻¹ * σ) ^ 2 := sq_nonneg _
    rw [sub_sq, Real.sq_sqrt (hρ i0).le, mul_pow,
      Real.sq_sqrt (inv_nonneg.mpr (hρ i0).le)] at hsq2
    have hsqrt_prod : Real.sqrt (ρ i0) * (Real.sqrt (ρ i0)⁻¹ * σ) = σ := by
      rw [← mul_assoc, ← Real.sqrt_mul (hρ i0).le, mul_inv_cancel₀ (hρ i0).ne',
        Real.sqrt_one, one_mul]
    have hmul : 2 * σ ≤ ρ i0 + (ρ i0)⁻¹ * σ ^ 2 := by linarith
    have hprod := mul_le_mul_of_nonneg_right hmul (sq_nonneg ‖wTildeStar - wTilde0‖)
    nlinarith [mul_le_mul_of_nonneg_left hgrad_sq (inv_nonneg.mpr (hρ i0).le)]
  have hsingle := mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun i _ ↦
    add_nonneg (mul_nonneg (hρ i).le (sq_nonneg ‖wTildeStar - wTilde0‖))
      (mul_nonneg (inv_nonneg.mpr (hρ i).le)
        (sq_nonneg ‖gradient (F.P i.succ) wTildeStar - gradient (F.P i.succ) wTilde0‖)))
    (Finset.mem_univ i0)) (show (0 : ℝ) ≤ 1 / σ by positivity)
  have hfirst_nn : 0 ≤ ((n + 1 : ℝ) * d) / (σ ^ 2 * (1 - q ^ 2)) :=
    div_nonneg (by positivity) (mul_nonneg (sq_nonneg σ) (by linarith))
  have hdiv := mul_le_mul_of_nonneg_left hamgm (show (0 : ℝ) ≤ 1 / σ by positivity)
  rw [show (1 / σ) * (2 * σ * ‖wTildeStar - wTilde0‖ ^ 2) = 2 * ‖wTildeStar - wTilde0‖ ^ 2 by
    field_simp [hσ.ne']] at hdiv
  rw [innerCompactSet_def, Metric.mem_closedBall, dist_eq_norm]
  exact Real.le_sqrt_of_sq_le (by
    rw [norm_sub_rev, innerBoundRadiusSq_def]; linarith [sq_nonneg ‖wTildeStar - wTilde0‖])

/-- Boundedness of all iterates generated by Algorithm 2 inside the compact ball `innerCompactSet`
(`lem:uit-wt-bd`). -/
theorem FiniteSumComposite.admm_iterates_bound {d n : ℕ} (F : FiniteSumComposite d n)
    {σ q : ℝ} {ρ : Fin n → ℝ} {wTilde0 wTildeStar : PrimalSpace d}
    {w : ℕ → PrimalSpace d} {u lam : ℕ → Fin n → PrimalSpace d}
    (hF : F.IsRegular σ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hρ : ∀ i, 0 < ρ i)
    (hwStar : IsMinOn F.totalObj Set.univ wTildeStar)
    (horb : F.IsInexactADMMOrbit wTilde0 q ρ w u lam) (t : ℕ) :
    ‖w (t + 1) - wTildeStar‖ ^ 2 ≤ innerBoundRadiusSq F σ q ρ wTilde0 wTildeStar ∧
      (∀ i : Fin n,
        ‖u (t + 1) i - wTildeStar‖ ^ 2 ≤ innerBoundRadiusSq F σ q ρ wTilde0 wTildeStar) ∧
      w (t + 1) ∈ innerCompactSet F σ q ρ wTilde0 wTildeStar ∧
      (∀ i : Fin n, u (t + 1) i ∈ innerCompactSet F σ q ρ wTilde0 wTildeStar) := by
  obtain ⟨hσ, _, _, _, _⟩ := (F.isRegular_iff σ).mp hF
  obtain ⟨_, hu0, hlam0, _⟩ := (F.isInexactADMMOrbit_iff wTilde0 q ρ w u lam).mp horb
  let lamStar : Fin n → PrimalSpace d := fun i ↦ -gradient (F.P i.succ) wTildeStar
  let S : ℕ → ℝ := fun s ↦ admmPotential ρ wTildeStar lamStar (u s) (lam s)
  let A : ℕ → ℝ := fun s ↦
    (σ / 2) * (‖w (s + 1) - wTildeStar‖ ^ 2 + ∑ i : Fin n, ‖u (s + 1) i - wTildeStar‖ ^ 2) +
      ∑ i : Fin n, (ρ i / 2) * ‖w (s + 1) - u s i‖ ^ 2
  have hA_nn : ∀ s : ℕ, 0 ≤ A s := fun s ↦ add_nonneg
    (mul_nonneg (by positivity) (add_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (by linarith [hρ i]) (sq_nonneg _))
  have hstep : ∀ s : ℕ, A s + S (s + 1) ≤ S s + (((n + 1 : ℝ) * d) / (2 * σ)) * (q ^ 2) ^ s :=
    fun s ↦ by
      have hly := F.admmLyapunov_step_le hF hρ hq0 hwStar horb s
      rwa [show (q ^ s) ^ 2 = (q ^ 2) ^ s by ring] at hly
  have hsum_ineq : ∀ m : ℕ, (∑ s ∈ Finset.range m, A s) + S m ≤
      S 0 + (((n + 1 : ℝ) * d) / (2 * σ)) * ∑ s ∈ Finset.range m, (q ^ 2) ^ s := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]; linarith [hstep m]
  have hAt_le : A t ≤ S 0 + (((n + 1 : ℝ) * d) / (2 * σ)) / (1 - q ^ 2) := by
    have hm := hsum_ineq (t + 1)
    have hgeom := geom_sum_le_inv_one_sub (sq_nonneg q) (by nlinarith [hq0, hq1]) (t + 1)
    have hterm_le := Finset.single_le_sum (fun s _ ↦ hA_nn s)
      (Finset.mem_range.mpr (Nat.lt_succ_self t))
    have hgeom_mul := mul_le_mul_of_nonneg_left hgeom
      (show (0 : ℝ) ≤ (n + 1 : ℝ) * d / (2 * σ) by positivity)
    have hS_nn := admmPotential_nonneg (fun i ↦ (hρ i).le) wTildeStar lamStar
      (u (t + 1)) (lam (t + 1))
    rw [mul_one_div] at hgeom_mul; linarith
  have hsum_norm_le :
      ‖w (t + 1) - wTildeStar‖ ^ 2 + ∑ i : Fin n, ‖u (t + 1) i - wTildeStar‖ ^ 2 ≤
        innerBoundRadiusSq F σ q ρ wTilde0 wTildeStar := by
    have hdrop : (σ / 2) * (‖w (t + 1) - wTildeStar‖ ^ 2 +
        ∑ i : Fin n, ‖u (t + 1) i - wTildeStar‖ ^ 2) ≤ A t := by
      dsimp [A]; linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
        mul_nonneg (show (0 : ℝ) ≤ ρ i / 2 by linarith [hρ i]) (sq_nonneg ‖w (t + 1) - u t i‖)]
    have hS0 : (2 / σ) * S 0 = (1 / σ) * ∑ i : Fin n, (ρ i * ‖wTildeStar - wTilde0‖ ^ 2 +
        (ρ i)⁻¹ * ‖gradient (F.P i.succ) wTildeStar - gradient (F.P i.succ) wTilde0‖ ^ 2) := by
      dsimp [S]; rw [admmPotential_def, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hu0 i, hlam0 i]; dsimp [lamStar]
      rw [sub_neg_eq_add, neg_add_eq_sub, norm_sub_rev (gradient (F.P i.succ) wTilde0)]
      have hρ_ne : ρ i ≠ 0 := (hρ i).ne'; have hσ_ne : σ ≠ 0 := hσ.ne'
      field_simp [hρ_ne, hσ_ne]
    have herr : (2 / σ) * ((((n + 1 : ℝ) * d) / (2 * σ)) / (1 - q ^ 2)) =
        ((n + 1 : ℝ) * d) / (σ ^ 2 * (1 - q ^ 2)) := by field_simp [hσ.ne']
    have hmul := mul_le_mul_of_nonneg_left (hdrop.trans hAt_le)
      (show (0 : ℝ) ≤ 2 / σ by positivity)
    rwa [← mul_assoc, show (2 / σ) * (σ / 2) = 1 by field_simp [hσ.ne'], one_mul, mul_add, hS0,
      herr, add_comm ((1 / σ) * _), ← innerBoundRadiusSq_def] at hmul
  have hw_sq : ‖w (t + 1) - wTildeStar‖ ^ 2 ≤ innerBoundRadiusSq F σ q ρ wTilde0 wTildeStar :=
    by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      sq_nonneg ‖u (t + 1) i - wTildeStar‖]
  have hu_sq : ∀ i : Fin n,
      ‖u (t + 1) i - wTildeStar‖ ^ 2 ≤ innerBoundRadiusSq F σ q ρ wTilde0 wTildeStar := fun i ↦ by
    have hsingle := Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖u (t + 1) j - wTildeStar‖)
      (Finset.mem_univ i)
    linarith [sq_nonneg ‖w (t + 1) - wTildeStar‖]
  refine ⟨hw_sq, hu_sq, ?_, fun i ↦ ?_⟩
  · rw [innerCompactSet_def, Metric.mem_closedBall, dist_eq_norm]
    exact Real.le_sqrt_of_sq_le hw_sq
  · rw [innerCompactSet_def, Metric.mem_closedBall, dist_eq_norm]
    exact Real.le_sqrt_of_sq_le (hu_sq i)

private noncomputable def ceOrbitStep (v₁ : PrimalSpace 5) :
    ℕ → PrimalSpace 5 × (Fin 1 → PrimalSpace 5) × (Fin 1 → PrimalSpace 5)
  | 0 => (0, fun _ ↦ 0, fun _ ↦ 0)
  | 1 => ((1 / 2 : ℝ) • v₁, fun _ ↦ (3 / 4 : ℝ) • v₁, fun _ ↦ (1 / 4 : ℝ) • v₁)
  | t + 2 =>
    let prev := ceOrbitStep v₁ (t + 1)
    let wNext := (1 / 2 : ℝ) • (prev.2.1 0 + prev.2.2 0)
    let uNext := (1 / 2 : ℝ) • (wNext - prev.2.2 0)
    (wNext, fun _ ↦ uNext, fun _ ↦ prev.2.2 0 + (uNext - wNext))

/-- Explicit `d = 5, n = 1` regular counterexample (`P_0(w) = P_1(w) = ‖w‖^2 / 2`, `h = 0`,
`σ = 1`, `ρ = 1`, `q = 1 / 2`, `w̃^0 = 0`) refuting the literal dimension-free radius in
`(def:Q_Fh)`: `‖u 1 0 - w̃^*‖^2 = 45 / 16 > 8 / 3`. -/
theorem FiniteSumComposite.exists_admmOrbit_not_bounded_without_dim :
    ∃ (F : FiniteSumComposite 5 1) (wTilde0 wTildeStar : PrimalSpace 5)
      (ρ : Fin 1 → ℝ) (w : ℕ → PrimalSpace 5) (u lam : ℕ → Fin 1 → PrimalSpace 5),
      F.IsRegular 1 ∧ (∀ i, 0 < ρ i) ∧ IsMinOn F.totalObj Set.univ wTildeStar ∧
      F.IsInexactADMMOrbit wTilde0 (1 / 2) ρ w u lam ∧
      ((1 + 1 : ℝ) / (1 ^ 2 * (1 - (1 / 2 : ℝ) ^ 2)) + (1 / 1 : ℝ) * ∑ i : Fin 1,
        (ρ i * ‖wTildeStar - wTilde0‖ ^ 2 +
          (ρ i)⁻¹ * ‖gradient (F.P i.succ) wTildeStar -
            gradient (F.P i.succ) wTilde0‖ ^ 2)) <
        ‖u 1 0 - wTildeStar‖ ^ 2 := by
  let F : FiniteSumComposite 5 1 := { P := fun _ w ↦ ‖w‖ ^ 2 / 2, h := fun _ ↦ 0 }
  let v₁ : PrimalSpace 5 := WithLp.toLp 2 (fun _ : Fin 5 ↦ (1 : ℝ))
  let ρ : Fin 1 → ℝ := fun _ ↦ 1
  let w : ℕ → PrimalSpace 5 := fun t ↦ (ceOrbitStep v₁ t).1
  let u : ℕ → Fin 1 → PrimalSpace 5 := fun t ↦ (ceOrbitStep v₁ t).2.1
  let lam : ℕ → Fin 1 → PrimalSpace 5 := fun t ↦ (ceOrbitStep v₁ t).2.2
  have hgrad_half : ∀ x : PrimalSpace 5,
      HasGradientAt (fun z : PrimalSpace 5 ↦ ‖z‖ ^ 2 / 2) x x := fun x ↦
    hasGradientAt_iff_hasFDerivAt_innerSL.mpr
      (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (E := PrimalSpace 5) x)
  have hh_epi : Convex ℝ {p : PrimalSpace 5 × ℝ | F.h p.1 ≤ (p.2 : EReal)} := by
    intro p hp q hq a b ha hb _; rw [Set.mem_ofPred] at hp hq ⊢
    change (0 : EReal) ≤ ((a * p.2 + b * q.2 : ℝ) : EReal)
    change (0 : EReal) ≤ (p.2 : EReal) at hp; change (0 : EReal) ≤ (q.2 : EReal) at hq
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hp hq ⊢; nlinarith
  have hF_reg : F.IsRegular 1 := by
    rw [F.isRegular_iff]
    refine ⟨one_pos, fun i ↦ ⟨?_, ?_, ?_⟩,
      ⟨fun _ ↦ by simp [F], ⟨0, by simp [F]⟩⟩, continuous_const.lowerSemicontinuous, hh_epi⟩
    · rw [show F.P i = fun z : PrimalSpace 5 ↦ (1 / 2 : ℝ) * ⟪z, z⟫_ℝ from
        funext fun z ↦ by dsimp [F]; rw [real_inner_self_eq_norm_sq]; ring]
      exact (contDiff_id.inner ℝ contDiff_id).const_smul (1 / 2 : ℝ)
    · rw [show gradient (F.P i) = id from funext fun x ↦ (hgrad_half x).gradient]
      exact LipschitzWith.id.locallyLipschitz
    · rw [show F.P i = fun z : PrimalSpace 5 ↦ (1 / 2 : ℝ) * ‖z - 0‖ ^ 2 from
        funext fun z ↦ by dsimp [F]; rw [sub_zero]; ring]
      exact strongConvexOn_half_mul_norm_sub_sq 0
  have hwStar : IsMinOn F.totalObj Set.univ (0 : PrimalSpace 5) := fun z _ ↦ by
    change F.totalObj 0 ≤ F.totalObj z
    rw [F.totalObj_def, F.totalObj_def, F.totalSmooth_def, F.totalSmooth_def,
      Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [F, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, add_zero, Finset.sum_const_zero]
    exact EReal.coe_nonneg.mpr (by positivity)
  have hv₁_linf : linfNorm v₁ = 1 := by
    rw [linfNorm_def]; change ‖fun _ : Fin 5 ↦ (1 : ℝ)‖ = 1; rw [pi_norm_const]; norm_num
  have hv₁_sq : ‖v₁‖ ^ 2 = 5 := by rw [EuclideanSpace.norm_sq_eq]; simp [v₁]
  have horb : F.IsInexactADMMOrbit 0 (1 / 2) ρ w u lam := by
    rw [F.isInexactADMMOrbit_iff]
    refine ⟨rfl, fun _ ↦ rfl, fun i ↦ by
      have h0 : gradient (F.P i.succ) 0 = 0 := (hgrad_half 0).gradient
      simp [lam, ceOrbitStep, h0], fun t ↦ ?_⟩
    have hserv_grad : ∀ (uTilde : Fin 1 → PrimalSpace 5) (z : PrimalSpace 5),
        ((2 : ℝ) • z - uTilde 0) ∈ TauCeti.subdifferential (innerₗ (PrimalSpace 5))
          (F.admmServerSub ρ uTilde) z := fun uTilde z ↦ by
      rw [F.admmServerSub_eq_smooth_add ρ uTilde, mem_subdifferential_add_coe_iff
          (F.convexOn_admmServerSmooth hF_reg (fun _ ↦ zero_le_one) _)
          (fun y ↦ F.hasGradientAt_admmServerSmooth hF_reg ρ uTilde y)
          (fun _ ↦ by simp [F]) ⟨0, by simp [F]⟩ hh_epi,
        ← (F.hasGradientAt_admmServerSmooth hF_reg ρ uTilde z).gradient]
      have hgrad_serv : gradient (F.admmServerSmooth ρ uTilde) z = (2 : ℝ) • z - uTilde 0 := by
        rw [(F.hasGradientAt_admmServerSmooth hF_reg ρ uTilde z).gradient,
          (hgrad_half z).gradient]
        simp [ρ, two_smul]; abel
      rw [hgrad_serv, show F.h = fun _ ↦ ((0 : ℝ) : EReal) from rfl,
        TauCeti.mem_subdifferential_coe_iff]
      intro x'; simp [sub_self]
    have hcli_grad : ∀ (wNext : PrimalSpace 5) (lamPrev : Fin 1 → PrimalSpace 5)
        (z : PrimalSpace 5),
        gradient (F.admmClientSub ρ wNext lamPrev 0) z = (2 : ℝ) • z + lamPrev 0 - wNext :=
      fun wNext lamPrev z ↦ by
        rw [F.gradient_admmClientSub hF_reg ρ wNext lamPrev 0 z, (hgrad_half z).gradient]
        simp [ρ, two_smul]; abel
    cases t with
    | zero =>
      have huT0 : admmUTilde ρ (u 0) (lam 0) 0 = 0 := by
        simp [admmUTilde_def, u, lam, ceOrbitStep]
      have hw1 : w 1 = (1 / 2 : ℝ) • v₁ := rfl
      refine ⟨linfEDist_le_of_mem (hserv_grad _ (w 1)) ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · rw [huT0, hw1, sub_zero, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul,
          zero_sub, linfNorm_neg, hv₁_linf, FiniteSumComposite.innerStepTol_def, pow_zero]
      · rw [Fin.eq_zero i, hcli_grad (w 1) (lam 0) (u 1 0), FiniteSumComposite.innerStepTol_def,
          pow_zero]
        have hlam0' : lam 0 0 = 0 := rfl; have hw1' : w 1 = (1 / 2 : ℝ) • v₁ := rfl
        have hu1' : u 1 0 = (3 / 4 : ℝ) • v₁ := rfl
        rw [hlam0', hw1', hu1', add_zero, smul_smul, show (2 : ℝ) * (3 / 4) = 3 / 2 by norm_num,
          ← sub_smul, show (3 / 2 - 1 / 2 : ℝ) = 1 by norm_num, one_smul, hv₁_linf]
      · rw [Fin.eq_zero i]; dsimp [lam, u, w, ceOrbitStep, ρ]
        rw [zero_add, one_smul, ← sub_smul]; norm_num
    | succ t' =>
      have hw_eq : w (t' + 2) = (1 / 2 : ℝ) • admmUTilde ρ (u (t' + 1)) (lam (t' + 1)) 0 := by
        simp [w, u, lam, ceOrbitStep, admmUTilde_def, ρ]
      refine ⟨?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · have hmem := hserv_grad (admmUTilde ρ (u (t' + 1)) (lam (t' + 1))) (w (t' + 2))
        have h0 : (2 : ℝ) • w (t' + 2) - admmUTilde ρ (u (t' + 1)) (lam (t' + 1)) 0 = 0 := by
          rw [hw_eq, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, sub_self]
        rw [h0] at hmem; refine linfEDist_le_of_mem hmem ?_
        rw [sub_self, linfNorm_zero, FiniteSumComposite.innerStepTol_def]; positivity
      · rw [Fin.eq_zero i, hcli_grad]
        have hu_eq : u (t' + 2) 0 = (1 / 2 : ℝ) • (w (t' + 2) - lam (t' + 1) 0) := rfl
        rw [hu_eq, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul,
          show (w (t' + 2) - lam (t' + 1) 0) + lam (t' + 1) 0 - w (t' + 2) = 0 by abel,
          linfNorm_zero, FiniteSumComposite.innerStepTol_def]; positivity
      · rw [Fin.eq_zero i]; dsimp [lam, u, w, ceOrbitStep, ρ]; rw [one_smul]
  refine ⟨F, 0, 0, ρ, w, u, lam, hF_reg, fun _ ↦ one_pos, hwStar, horb, ?_⟩
  have hgrad0 : ∀ i : Fin 1, gradient (F.P i.succ) 0 = 0 := fun i ↦ (hgrad_half 0).gradient
  simp only [sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, hgrad0, add_zero, Finset.sum_const_zero]
  have hu1_sq : ‖u 1 0‖ ^ 2 = 45 / 16 := by
    have hu1 : u 1 0 = (3 / 4 : ℝ) • v₁ := rfl
    rw [hu1, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow, hv₁_sq]; norm_num
  rw [hu1_sq]; norm_num

end LyapunovAndBoundedness

end Papers.arxiv_2310_10117
