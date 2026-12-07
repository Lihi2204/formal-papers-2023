module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Ali Jadbabaie, Suvrit Sra,
   "How to escape sharp minima with random perturbations", arXiv:2305.15659 (v3),
   https://arxiv.org/abs/2305.15659v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2305_15659.AuxiliaryGeometry
public import Papers.arxiv_2305_15659.Defs
public import Papers.arxiv_2305_15659.RandomlySmoothedStep
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Calculus.Gradient

/-!
# Warm-Up and Post-Warmup Invariants for Randomly Smoothed Perturbation

This module establishes the deterministic Phase 1 (unperturbed Polyak--Łojasiewicz gradient
descent with `η' = 1 / β`) and Phase 2 (post-warmup sublevel invariance and excess-decay chain)
bounds for `rsIterate` starting from any initial point `x₀ ∈ Metric.thickening ζ₀ XStar`.

## Main declarations

- `Papers.arxiv_2305_15659.rs_post_warmup_excess_chain`: invariant neighborhood containment,
  sublevel bound `M_cap = max B_bas ((1 / (2 α)) * eps0 ^ 2)`, excess monotonicity above `B_bas`,
  and large-gradient descent/absorption alternative for `rsIterate`.
- `Papers.arxiv_2305_15659.rs_warmup_and_post_bounds`: full deterministic Phase 1 + Phase 2
  invariance and `K + 2` upper bound on post-warmup large-gradient steps (`T0 ≤ k`) needed by
  `rs_escape_sharp_minima`.

## Source correspondence

- Initial PL gradient-descent warm-up and trajectory containment:
  `main_ICML.tex` (Appendix B, lines 928--931, `arXiv:2305.15659v3`).

## Formalization Notes

None.
-/

open Filter MeasureTheory Metric Set Topology
open scoped Gradient RealInnerProductSpace

noncomputable section

public section

namespace Papers.arxiv_2305_15659

section WarmupAndExcess

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma rs_alpha_le_beta_of_gap_pos
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    {x0 : E} (hx0 : x0 ∈ Metric.thickening ζ XStar)
    (hΔ0_pos : 0 < f x0 - f (Φ x0)) :
    α ≤ sb.beta := by
  obtain ⟨_, _, hdist_grad, hgrad_dist, hsqrt_grad, _⟩ := local_pl_and_lipschitz_bounds hnb sb hx0
  have hgrad_pos : 0 < ‖gradient f x0‖ := by
    have hsqrt_pos : 0 < Real.sqrt (f x0 - f (Φ x0)) := Real.sqrt_pos.mpr hΔ0_pos
    by_contra hg0
    have hgn : ‖gradient f x0‖ = 0 := le_antisymm (not_lt.mp hg0) (norm_nonneg _)
    rw [hgn, mul_zero] at hsqrt_grad
    linarith
  have hchain : ‖gradient f x0‖ ≤ (sb.beta / α) * ‖gradient f x0‖ := by
    have hmul := mul_le_mul_of_nonneg_left hdist_grad sb.beta_pos.le
    calc
      ‖gradient f x0‖ ≤ sb.beta * ‖x0 - Φ x0‖ := hgrad_dist
      _ ≤ sb.beta * ((1 / α) * ‖gradient f x0‖) := hmul
      _ = (sb.beta / α) * ‖gradient f x0‖ := by ring
  have h1 : 1 ≤ sb.beta / α := le_of_mul_le_mul_right (by simpa using hchain) hgrad_pos
  exact (one_le_div hnb.alpha_pos).mp h1

/-- Post-warmup trajectory invariant and excess-decay chain for `rsIterate` with `η' = 1 / β`:
once `iter` reaches `‖∇f(iter t₁)‖ ≤ eps0` inside `Metric.thickening (ζ - ρ) XStar`, every
subsequent iterate remains in `Metric.thickening (ζ - ρ) XStar`, the excess above
`B_bas = (2 β³ / α) η ρ²` is non-increasing, and any post-warmup `else`-step either enters
`B_bas` permanently or decreases the excess by at least `eps0² / (2 β)`. -/
theorem rs_post_warmup_excess_chain
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    {η ρ eps0 : ℝ}
    (hη_pos : 0 < η) (hη_beta : η ≤ 1 / sb.beta) (hη_alpha : η ≤ 2 / α)
    (hρ_pos : 0 < ρ)
    (heps0_eq : eps0 = (2 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt η * ρ)
    (hrad :
      (2 / α) * (1 + sb.beta * η) * Real.sqrt (sb.beta * η) * (sb.beta * ρ) +
        η * (sb.beta * ρ) + ρ < ζ)
    (heps0_ρ3 : (1 / α) * eps0 ≤ (1 / 3) * ρ)
    (h4ρ_lt : 4 * ρ < ζ)
    {T t₁ : ℕ} (ht₁_le : t₁ ≤ T)
    (gs : Fin T → Metric.sphere (0 : E) 1)
    {x0 : E}
    (hpre_mem : ∀ t (ht : t ≤ t₁),
      rsIterate f η (1 / sb.beta) ρ eps0 x0 gs t (ht.trans ht₁_le) ∈
        Metric.thickening (ζ - ρ) XStar)
    (ht₁_grad :
      ‖gradient f (rsIterate f η (1 / sb.beta) ρ eps0 x0 gs t₁ ht₁_le)‖ ≤ eps0) :
    let B_bas := (2 * sb.beta ^ 3 / α) * η * ρ ^ 2
    let S_gap := eps0 ^ 2 / (2 * sb.beta)
    let M_cap := max B_bas ((1 / (2 * α)) * eps0 ^ 2)
    let iter := rsIterate f η (1 / sb.beta) ρ eps0 x0 gs
    (∀ t (ht : t ≤ T), iter t ht ∈ Metric.thickening (ζ - ρ) XStar) ∧
    (∀ t (ht : t ≤ T), t₁ ≤ t → f (iter t ht) - f (Φ (iter t ht)) ≤ M_cap) ∧
    (∀ t (ht : t + 1 ≤ T), t₁ ≤ t →
      max 0 (f (iter (t + 1) ht) - f (Φ (iter (t + 1) ht)) - B_bas) ≤
        max 0 (f (iter t (Nat.le_of_succ_le ht)) -
          f (Φ (iter t (Nat.le_of_succ_le ht))) - B_bas)) ∧
    (∀ t (ht : t + 1 ≤ T), t₁ ≤ t →
      eps0 < ‖gradient f (iter t (Nat.le_of_succ_le ht))‖ →
      (f (iter (t + 1) ht) - f (Φ (iter (t + 1) ht)) ≤ B_bas ∧
        ∀ s (hs : s ≤ T), t + 1 ≤ s →
          f (iter s hs) - f (Φ (iter s hs)) ≤ B_bas ∧
          ‖gradient f (iter s hs)‖ ≤ eps0) ∨
      S_gap ≤
        max 0 (f (iter t (Nat.le_of_succ_le ht)) -
          f (Φ (iter t (Nat.le_of_succ_le ht))) - B_bas) -
        max 0 (f (iter (t + 1) ht) - f (Φ (iter (t + 1) ht)) - B_bas)) ∧
    (∀ gs_T : Metric.sphere (0 : E) 1,
      rsStep f η (1 / sb.beta) ρ eps0 (iter T le_rfl) gs_T ∈
        Metric.thickening (ζ - ρ) XStar) := by
  intro B_bas S_gap M_cap iter
  have hα_pos : 0 < α := hnb.alpha_pos
  have hβ_pos : 0 < sb.beta := sb.beta_pos
  have heps0_pos : 0 < eps0 := by
    rw [heps0_eq]
    have : 0 < sb.beta ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hβ_pos _
    positivity
  have hB_bas_pos : 0 < B_bas := by dsimp [B_bas]; positivity
  have hS_gap_pos : 0 < S_gap := by dsimp [S_gap]; positivity
  have hU_sub : Metric.thickening (ζ - ρ) XStar ⊆ Metric.thickening ζ XStar := fun z hz ↦ by
    obtain ⟨w, hw, hzw⟩ := Metric.mem_thickening_iff.mp hz
    exact Metric.mem_thickening_iff.mpr ⟨w, hw, by linarith⟩
  have hmem_Uinv_of_M_cap : ∀ {z : E}, z ∈ Metric.thickening ζ XStar →
      f z - f (Φ z) ≤ M_cap →
      z ∈ Metric.thickening (ζ - ρ) XStar ∧ ‖z - Φ z‖ ≤ (1 / 3) * ρ := by
    intro z hz hM
    rcases le_or_gt B_bas ((1 / (2 * α)) * eps0 ^ 2) with hB_le | hgap_lt
    · have hgap : f z - f (Φ z) ≤ (1 / (2 * α)) * eps0 ^ 2 :=
        hM.trans (max_le hB_le le_rfl)
      obtain ⟨h1, _, _, _, _, _⟩ := local_pl_and_lipschitz_bounds hnb sb hz
      have hsqrt_gap : Real.sqrt (f z - f (Φ z)) ≤ (1 / Real.sqrt (2 * α)) * eps0 := by
        calc
          Real.sqrt (f z - f (Φ z)) ≤ Real.sqrt ((1 / (2 * α)) * eps0 ^ 2) :=
            Real.sqrt_le_sqrt hgap
          _ = (1 / Real.sqrt (2 * α)) * eps0 := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one,
              Real.sqrt_sq heps0_pos.le]
      have h2α_sq : Real.sqrt (2 / α) * (1 / Real.sqrt (2 * α)) = 1 / α := by
        have h1 : Real.sqrt (2 / α) = Real.sqrt 2 / Real.sqrt α := Real.sqrt_div zero_le_two α
        have h2 : Real.sqrt (2 * α) = Real.sqrt 2 * Real.sqrt α := Real.sqrt_mul zero_le_two α
        have hsqα : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα_pos.le
        rw [h1, h2]
        field_simp [(Real.sqrt_pos.mpr hα_pos).ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
        linarith [hsqα]
      have hdist : ‖z - Φ z‖ ≤ (1 / α) * eps0 := by
        calc
          ‖z - Φ z‖ ≤ Real.sqrt (2 / α) * Real.sqrt (f z - f (Φ z)) := h1
          _ ≤ Real.sqrt (2 / α) * ((1 / Real.sqrt (2 * α)) * eps0) :=
              mul_le_mul_of_nonneg_left hsqrt_gap (Real.sqrt_nonneg _)
          _ = (Real.sqrt (2 / α) * (1 / Real.sqrt (2 * α))) * eps0 := by ring
          _ = (1 / α) * eps0 := by rw [h2α_sq]
      have hmem : z ∈ Metric.thickening (ζ - ρ) XStar := by
        refine Metric.mem_thickening_iff.mpr ⟨Φ z, hnb.Phi_mem_xStar z hz, ?_⟩
        rw [dist_eq_norm]
        linarith [heps0_ρ3]
      exact ⟨hmem, hdist.trans heps0_ρ3⟩
    · have hz_bas : f z - f (Φ z) ≤ B_bas := hM.trans (max_le le_rfl hgap_lt.le)
      obtain ⟨_, hdist_z⟩ :=
        norm_gradient_and_dist_le_of_sublevel hnb sb hη_pos hρ_pos.le heps0_eq hz hz_bas
      have hmem : z ∈ Metric.thickening (ζ - ρ) XStar := by
        refine Metric.mem_thickening_iff.mpr ⟨Φ z, hnb.Phi_mem_xStar z hz, ?_⟩
        rw [dist_eq_norm]
        linarith [hdist_z.trans heps0_ρ3, h4ρ_lt, hρ_pos]
      exact ⟨hmem, hdist_z.trans heps0_ρ3⟩
  have hstep_inv : ∀ {z : E} (g : Metric.sphere (0 : E) 1),
      z ∈ Metric.thickening (ζ - ρ) XStar →
      f z - f (Φ z) ≤ M_cap →
      let zPlus := rsStep f η (1 / sb.beta) ρ eps0 z g
      zPlus ∈ Metric.thickening (ζ - ρ) XStar ∧
      f zPlus - f (Φ zPlus) ≤ M_cap ∧
      max 0 (f zPlus - f (Φ zPlus) - B_bas) ≤ max 0 (f z - f (Φ z) - B_bas) ∧
      (f z - f (Φ z) ≤ B_bas → f zPlus - f (Φ zPlus) ≤ B_bas ∧ ‖gradient f zPlus‖ ≤ eps0) ∧
      (eps0 < ‖gradient f z‖ →
        f zPlus - f (Φ zPlus) ≤ f z - f (Φ z) - S_gap ∧
        B_bas < f z - f (Φ z)) := by
    intro z g hz_sub hM zPlus
    have hz : z ∈ Metric.thickening ζ XStar := hU_sub hz_sub
    obtain ⟨_, hdist_ρ3⟩ := hmem_Uinv_of_M_cap hz hM
    have hz_lt : ‖z - Φ z‖ < ζ := by linarith
    have hβ_pos' : 0 < 1 / sb.beta := one_div_pos.mpr hβ_pos
    have hif_branch : ‖gradient f z‖ ≤ eps0 →
        zPlus ∈ Metric.thickening (ζ - ρ) XStar ∧
        f zPlus - f (Φ zPlus) ≤ max B_bas (f z - f (Φ z)) ∧
        (f z - f (Φ z) ≤ B_bas →
          f zPlus - f (Φ zPlus) ≤ B_bas ∧ ‖gradient f zPlus‖ ≤ eps0) := by
      intro hgrad_le
      have hxρ_mem : z + ρ • (g : E) ∈ Metric.thickening ζ XStar := by
        obtain ⟨w, hw, hzw⟩ := Metric.mem_thickening_iff.mp hz_sub
        refine Metric.mem_thickening_iff.mpr ⟨w, hw, ?_⟩
        have hn : ‖ρ • (g : E)‖ = ρ := by
          rw [norm_smul, norm_eq_of_mem_sphere g, mul_one, Real.norm_of_nonneg hρ_pos.le]
        calc
          dist (z + ρ • (g : E)) w ≤ dist (z + ρ • (g : E)) z + dist z w := dist_triangle _ _ _
          _ = ρ + dist z w := by rw [dist_eq_norm, add_sub_cancel_left, hn]
          _ < ζ := by linarith
      have hv_norm : ‖rsPerturbDir f ρ z g‖ ≤ sb.beta * ρ :=
        norm_rsPerturbDir_le sb hρ_pos.le hz g hxρ_mem
      have hzPlus_eq : zPlus = z - η • (gradient f z + rsPerturbDir f ρ z g) := by
        dsimp [zPlus]; rw [rsStep_of_le hgrad_le, rsPerturbDir_def]
      have hβη : sb.beta * η ≤ 1 := (le_div_iff₀' hβ_pos).mp hη_beta
      have hzPlus_lt : ‖zPlus - Φ z‖ < ζ := by
        have hsplit : zPlus - Φ z =
            (z - Φ z) - η • gradient f z - η • rsPerturbDir f ρ z g := by
          rw [hzPlus_eq, smul_add]; abel
        have hn1 := norm_sub_le (z - Φ z - η • gradient f z) (η • rsPerturbDir f ρ z g)
        have hn2 := norm_sub_le (z - Φ z) (η • gradient f z)
        rw [norm_smul, Real.norm_of_nonneg hη_pos.le] at hn1 hn2
        have hg_le := (local_pl_and_lipschitz_bounds hnb sb hz).2.2.2.1
        have h2 : η * ‖gradient f z‖ ≤ η * (sb.beta * ‖z - Φ z‖) :=
          mul_le_mul_of_nonneg_left hg_le hη_pos.le
        have h3 : η * ‖rsPerturbDir f ρ z g‖ ≤ η * (sb.beta * ρ) :=
          mul_le_mul_of_nonneg_left hv_norm hη_pos.le
        have hη_br : η * (sb.beta * ρ) ≤ ρ := by
          linarith [mul_le_mul_of_nonneg_right hβη hρ_pos.le]
        have hηβ_z : η * (sb.beta * ‖z - Φ z‖) ≤ ‖z - Φ z‖ := by
          have := mul_le_mul_of_nonneg_right hβη (norm_nonneg (z - Φ z))
          linarith
        rw [hsplit]; linarith
      have hseg : segment ℝ z zPlus ⊆ Metric.thickening ζ XStar :=
        segment_subset_thickening_of_ball_Phi hnb hz hz_lt hzPlus_lt
      have hzPlus_mem : zPlus ∈ Metric.thickening ζ XStar := hseg (right_mem_segment ℝ _ _)
      have hseg' : segment ℝ z (z - η • (gradient f z + rsPerturbDir f ρ z g)) ⊆
          Metric.thickening ζ XStar := by rwa [← hzPlus_eq]
      have hdesc := perturbed_descent_step hnb sb hη_pos hη_beta
        (inner_rsPerturbDir_gradient_eq_zero f ρ z g) hseg'
      rw [← hzPlus_eq] at hdesc
      have hPhi_eq : f (Φ zPlus) = f (Φ z) := f_Phi_eq_of_segment_mem hnb hseg
      have hv_sq : ‖rsPerturbDir f ρ z g‖ ^ 2 ≤ (sb.beta * ρ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hv_norm 2
      have hdesc' : f zPlus - f (Φ zPlus) ≤
          f z - f (Φ z) - (1 / 2) * η * ‖gradient f z‖ ^ 2 +
            (sb.beta * η ^ 2 / 2) * (sb.beta * ρ) ^ 2 := by
        rw [hPhi_eq]
        linarith [mul_le_mul_of_nonneg_left hv_sq (by positivity : 0 ≤ sb.beta * η ^ 2 / 2)]
      have hnext_le : f zPlus - f (Φ zPlus) ≤ max B_bas (f z - f (Φ z)) := by
        by_cases hcase : ‖gradient f z‖ ^ 2 ≤ 2 * sb.beta * η * (sb.beta * ρ) ^ 2
        · have hpl_z : f z - f (Φ z) ≤ (sb.beta / α) * η * (sb.beta * ρ) ^ 2 := by
            calc
              f z - f (Φ z) ≤ (1 / (2 * α)) * ‖gradient f z‖ ^ 2 := hnb.local_pl z hz
              _ ≤ (1 / (2 * α)) * (2 * sb.beta * η * (sb.beta * ρ) ^ 2) :=
                  mul_le_mul_of_nonneg_left hcase (by positivity)
              _ = (sb.beta / α) * η * (sb.beta * ρ) ^ 2 := by field_simp [hα_pos.ne']
          have hη_mul : η * α ≤ 2 := (le_div_iff₀ hα_pos).mp hη_alpha
          have hextra : (sb.beta * η ^ 2 / 2) * (sb.beta * ρ) ^ 2 ≤
              (sb.beta / α) * η * (sb.beta * ρ) ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            rw [div_le_iff₀ two_pos]
            have hrew : (sb.beta / α) * η * 2 = (sb.beta * η * 2) / α := by ring
            rw [hrew, le_div_iff₀ hα_pos]
            nlinarith [mul_pos hβ_pos hη_pos]
          have hnn_grad : 0 ≤ (1 / 2) * η * ‖gradient f z‖ ^ 2 := by positivity
          have htwo : 2 * (sb.beta / α * η * (sb.beta * ρ) ^ 2) = B_bas := by
            dsimp [B_bas]; ring
          exact (by linarith : f zPlus - f (Φ zPlus) ≤ B_bas).trans (le_max_left _ _)
        · push Not at hcase
          have hdrop :
              (sb.beta * η ^ 2 / 2) * (sb.beta * ρ) ^ 2 - (1 / 2) * η * ‖gradient f z‖ ^ 2 ≤
                0 := by
            nlinarith [hη_pos, hcase]
          exact (by linarith : f zPlus - f (Φ zPlus) ≤ f z - f (Φ z)).trans (le_max_right _ _)
      have hnext_M : f zPlus - f (Φ zPlus) ≤ M_cap :=
        hnext_le.trans (max_le (le_max_left _ _) hM)
      refine ⟨(hmem_Uinv_of_M_cap hzPlus_mem hnext_M).1, hnext_le, fun hbas ↦ ?_⟩
      have h1 := rsStep_stay_near_of_basin (η' := 1 / sb.beta) hnb sb hη_pos hη_beta hη_alpha
        hρ_pos.le heps0_eq hrad hz hbas g
      exact ⟨h1.2.1, h1.2.2.1⟩
    by_cases hgrad_le : ‖gradient f z‖ ≤ eps0
    · obtain ⟨hzP_sub, hnext_le, hbas_imp⟩ := hif_branch hgrad_le
      have hnext_M : f zPlus - f (Φ zPlus) ≤ M_cap :=
        hnext_le.trans (max_le (le_max_left _ _) hM)
      have hmax_le : max 0 (f zPlus - f (Φ zPlus) - B_bas) ≤ max 0 (f z - f (Φ z) - B_bas) :=
        max_le (le_max_left _ _) (by
          rcases le_max_iff.mp hnext_le with h1 | h2
          · exact (sub_nonpos.mpr h1).trans (le_max_left _ _)
          · exact (sub_le_sub_right h2 B_bas).trans (le_max_right _ _))
      exact ⟨hzP_sub, hnext_M, hmax_le, hbas_imp, fun hgt ↦ absurd hgrad_le (not_le_of_gt hgt)⟩
    · have hgt : eps0 < ‖gradient f z‖ := not_le.mp hgrad_le
      have hzPlus_eq : zPlus = z - (1 / sb.beta) • gradient f z := by
        dsimp [zPlus]; exact rsStep_of_gt hgt g
      have hzPlus_lt : ‖zPlus - Φ z‖ < ζ := by
        have hsplit : zPlus - Φ z = (z - Φ z) - (1 / sb.beta) • gradient f z := by
          rw [hzPlus_eq]; abel
        have hgrad_le_z := (local_pl_and_lipschitz_bounds hnb sb hz).2.2.2.1
        have hnorm_step : ‖(1 / sb.beta) • gradient f z‖ ≤ ‖z - Φ z‖ := by
          rw [norm_smul, Real.norm_of_nonneg hβ_pos'.le, one_div_mul_eq_div, div_le_iff₀ hβ_pos]
          linarith
        rw [hsplit]
        linarith [norm_sub_le (z - Φ z) ((1 / sb.beta) • gradient f z)]
      have hseg : segment ℝ z zPlus ⊆ Metric.thickening ζ XStar :=
        segment_subset_thickening_of_ball_Phi hnb hz hz_lt hzPlus_lt
      have hzPlus_mem : zPlus ∈ Metric.thickening ζ XStar := hseg (right_mem_segment ℝ _ _)
      have hseg0 : segment ℝ z (z - (1 / sb.beta) • (gradient f z + 0)) ⊆
          Metric.thickening ζ XStar := by
        simpa only [add_zero, ← hzPlus_eq] using hseg
      have hdesc := perturbed_descent_step hnb sb hβ_pos' le_rfl (inner_zero_left _) hseg0
      simp only [add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, ← hzPlus_eq] at hdesc
      have hPhi_eq : f (Φ zPlus) = f (Φ z) := f_Phi_eq_of_segment_mem hnb hseg
      have hdrop_S : f zPlus - f (Φ zPlus) ≤ f z - f (Φ z) - S_gap := by
        rw [hPhi_eq]
        have hgsq : eps0 ^ 2 ≤ ‖gradient f z‖ ^ 2 :=
          pow_le_pow_left₀ heps0_pos.le hgt.le 2
        have hcoeff : (1 / 2) * (1 / sb.beta) * eps0 ^ 2 = S_gap := by
          dsimp [S_gap]; ring
        have hm := mul_le_mul_of_nonneg_left hgsq (by positivity : 0 ≤ (1 / 2) * (1 / sb.beta))
        linarith
      have hzP_M : f zPlus - f (Φ zPlus) ≤ M_cap := by linarith
      have hmax_le : max 0 (f zPlus - f (Φ zPlus) - B_bas) ≤ max 0 (f z - f (Φ z) - B_bas) :=
        max_le_max_left 0 (by linarith)
      have hz_gt_B : B_bas < f z - f (Φ z) := by
        by_contra hle_B
        push Not at hle_B
        obtain ⟨hg_le, _⟩ := norm_gradient_and_dist_le_of_sublevel hnb sb hη_pos hρ_pos.le
          heps0_eq hz hle_B
        exact absurd hg_le (not_le_of_gt hgt)
      refine ⟨(hmem_Uinv_of_M_cap hzPlus_mem hzP_M).1, hzP_M, hmax_le,
        fun hbas ↦ absurd hbas (not_le_of_gt hz_gt_B), fun _ ↦ ⟨hdrop_S, hz_gt_B⟩⟩
  have ht₁_mem : iter t₁ ht₁_le ∈ Metric.thickening (ζ - ρ) XStar := hpre_mem t₁ le_rfl
  have ht₁_M : f (iter t₁ ht₁_le) - f (Φ (iter t₁ ht₁_le)) ≤ M_cap := by
    have hpl := hnb.local_pl (iter t₁ ht₁_le) (hU_sub ht₁_mem)
    have hgsq : ‖gradient f (iter t₁ ht₁_le)‖ ^ 2 ≤ eps0 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ht₁_grad 2
    exact (hpl.trans (mul_le_mul_of_nonneg_left hgsq (by positivity))).trans (le_max_right _ _)
  have hmain_ind : ∀ k : ℕ, ∀ (hk : t₁ + k ≤ T),
      iter (t₁ + k) hk ∈ Metric.thickening (ζ - ρ) XStar ∧
      f (iter (t₁ + k) hk) - f (Φ (iter (t₁ + k) hk)) ≤ M_cap := by
    intro k
    induction k with
    | zero =>
        intro hk
        simpa only [Nat.add_zero] using ⟨ht₁_mem, ht₁_M⟩
    | succ k ih =>
        intro hk
        have hk_le : t₁ + k ≤ T := Nat.le_of_succ_le hk
        obtain ⟨hmk, hMk⟩ := ih hk_le
        have hst := hstep_inv (gs ⟨t₁ + k, Nat.lt_of_succ_le hk⟩) hmk hMk
        have hstep_eq : iter (t₁ + (k + 1)) hk =
            rsStep f η (1 / sb.beta) ρ eps0 (iter (t₁ + k) hk_le)
              (gs ⟨t₁ + k, Nat.lt_of_succ_le hk⟩) := by
          simpa only [← Nat.add_assoc] using
            rsIterate_succ f η (1 / sb.beta) ρ eps0 x0 gs (t₁ + k) (by omega)
        rw [hstep_eq]
        exact ⟨hst.1, hst.2.1⟩
  have hall_mem : ∀ t (ht : t ≤ T), iter t ht ∈ Metric.thickening (ζ - ρ) XStar := by
    intro t ht
    rcases le_or_gt t t₁ with hle | hgt
    · exact hpre_mem t hle
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hgt.le
      exact (hmain_ind k ht).1
  have hpost_M : ∀ t (ht : t ≤ T), t₁ ≤ t → f (iter t ht) - f (Φ (iter t ht)) ≤ M_cap := by
    intro t ht hge
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
    exact (hmain_ind k ht).2
  have hbas_persist : ∀ t (ht : t ≤ T), f (iter t ht) - f (Φ (iter t ht)) ≤ B_bas →
      ∀ s (hs : s ≤ T), t ≤ s →
        f (iter s hs) - f (Φ (iter s hs)) ≤ B_bas ∧ ‖gradient f (iter s hs)‖ ≤ eps0 := by
    intro t ht hbas s hs hts
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hts
    induction k with
    | zero =>
        simp only [Nat.add_zero]
        exact ⟨hbas, (norm_gradient_and_dist_le_of_sublevel hnb sb hη_pos hρ_pos.le heps0_eq
          (hU_sub (hall_mem t ht)) hbas).1⟩
    | succ k ih =>
        have hk_le : t + k ≤ T := Nat.le_of_succ_le hs
        obtain ⟨hb_k, _⟩ := ih hk_le (Nat.le_add_right t k)
        have hM_k : f (iter (t + k) hk_le) - f (Φ (iter (t + k) hk_le)) ≤ M_cap :=
          hb_k.trans (le_max_left _ _)
        have hst := hstep_inv (gs ⟨t + k, Nat.lt_of_succ_le hs⟩) (hall_mem (t + k) hk_le) hM_k
        have hstep_eq : iter (t + (k + 1)) hs =
            rsStep f η (1 / sb.beta) ρ eps0 (iter (t + k) hk_le)
              (gs ⟨t + k, Nat.lt_of_succ_le hs⟩) := by
          simpa only [← Nat.add_assoc] using
            rsIterate_succ f η (1 / sb.beta) ρ eps0 x0 gs (t + k) (by omega)
        rw [hstep_eq]
        exact hst.2.2.2.1 hb_k
  refine ⟨hall_mem, hpost_M, ?_, ?_, ?_⟩
  · intro t ht hge
    have hprev := Nat.le_of_succ_le ht
    have hst := hstep_inv (gs ⟨t, Nat.lt_of_succ_le ht⟩) (hall_mem t hprev) (hpost_M t hprev hge)
    have heq : iter (t + 1) ht =
        rsStep f η (1 / sb.beta) ρ eps0 (iter t hprev) (gs ⟨t, Nat.lt_of_succ_le ht⟩) :=
      rsIterate_succ f η (1 / sb.beta) ρ eps0 x0 gs t ht
    rw [heq]
    exact hst.2.2.1
  · intro t ht hge hgt
    have hprev := Nat.le_of_succ_le ht
    have hst := hstep_inv (gs ⟨t, Nat.lt_of_succ_le ht⟩) (hall_mem t hprev) (hpost_M t hprev hge)
    obtain ⟨hdrop_S, hz_gt_B⟩ := hst.2.2.2.2 hgt
    have heq : iter (t + 1) ht =
        rsStep f η (1 / sb.beta) ρ eps0 (iter t hprev) (gs ⟨t, Nat.lt_of_succ_le ht⟩) :=
      rsIterate_succ f η (1 / sb.beta) ρ eps0 x0 gs t ht
    rw [heq]
    by_cases hbas_next :
        f (rsStep f η (1 / sb.beta) ρ eps0 (iter t hprev) (gs ⟨t, Nat.lt_of_succ_le ht⟩)) -
          f (Φ (rsStep f η (1 / sb.beta) ρ eps0 (iter t hprev) (gs ⟨t, Nat.lt_of_succ_le ht⟩))) ≤
          B_bas
    · left
      refine ⟨hbas_next, fun s hs hts ↦ hbas_persist (t + 1) ht (by rwa [heq]) s hs hts⟩
    · right
      have hpos_next :
          0 < f (rsStep f η (1 / sb.beta) ρ eps0 (iter t hprev) (gs ⟨t, Nat.lt_of_succ_le ht⟩)) -
            f (Φ (rsStep f η (1 / sb.beta) ρ eps0 (iter t hprev) (gs ⟨t, Nat.lt_of_succ_le ht⟩))) -
            B_bas := sub_pos.mpr (not_le.mp hbas_next)
      have hpos_cur : 0 < f (iter t hprev) - f (Φ (iter t hprev)) - B_bas := sub_pos.mpr hz_gt_B
      rw [max_eq_right hpos_cur.le, max_eq_right hpos_next.le]
      linarith
  · intro gs_T
    have hM_T : f (iter T le_rfl) - f (Φ (iter T le_rfl)) ≤ M_cap :=
      hpost_M T le_rfl ht₁_le
    exact (hstep_inv gs_T (hall_mem T le_rfl) hM_T).1

/-- Combinatorial upper bound `K + 2` on the number of post-warmup indices `k ≥ T0` at which
an observable `Q` holds when `Q` is either terminal or drops a bounded nonnegative potential `E`
by at least `S_gap`. -/
theorem rs_post_warmup_else_count_bound
    {T : ℕ} (t₁ T0 K : ℕ) (ht₁ : t₁ ≤ T0)
    {M0 S_gap : ℝ} (hS_pos : 0 < S_gap)
    (E : (t : ℕ) → t ≤ T → ℝ)
    (hE_nn : ∀ t ht, 0 ≤ E t ht)
    (hE_top : ∀ t ht, t₁ ≤ t → E t ht ≤ M0)
    (hE_anti : ∀ t (ht : t + 1 ≤ T), t₁ ≤ t → E (t + 1) ht ≤ E t (Nat.le_of_succ_le ht))
    (hK_bound : M0 ≤ (K : ℝ) * S_gap)
    (Q : (t : ℕ) → t ≤ T → Prop)
    (hQ_drop : ∀ t (ht : t + 1 ≤ T), t₁ ≤ t → Q t (Nat.le_of_succ_le ht) →
      (∀ s (hs : s ≤ T), t + 1 ≤ s → ¬ Q s hs) ∨
      S_gap ≤ E t (Nat.le_of_succ_le ht) - E (t + 1) ht) :
    ∃ S : Finset (Fin T), S.card ≤ K + 2 ∧
      ∀ k : Fin T, T0 ≤ k.val → Q (k.val + 1) (Nat.succ_le_of_lt k.isLt) → k ∈ S := by
  classical
  let R : Finset (Fin T) := Finset.univ.filter fun k : Fin T ↦
    T0 ≤ k.val ∧ k.val + 1 < T ∧ Q (k.val + 1) (Nat.succ_le_of_lt k.isLt)
  have hR_card : R.card ≤ K + 1 := by
    by_cases hR_empty : R = ∅
    · simp [hR_empty]
    · obtain ⟨k_max, hk_max_mem, hk_max_ge⟩ :=
        Finset.exists_max_image R (fun k : Fin T ↦ k.val)
          (Finset.nonempty_iff_ne_empty.mpr hR_empty)
      let R' : Finset (Fin T) := R.erase k_max
      have hR_card_eq : R.card = R'.card + 1 := (Finset.card_erase_add_one hk_max_mem).symm
      have hR'_card_le : R'.card ≤ K := by
        have hk_in_R : ∀ k ∈ R',
            T0 ≤ k.val ∧ k.val + 1 < T ∧ Q (k.val + 1) (Nat.succ_le_of_lt k.isLt) ∧
              k.val < k_max.val := fun k hk ↦ by
          rw [Finset.mem_erase] at hk
          have hkR := Finset.mem_filter.mp hk.2
          exact ⟨hkR.2.1, hkR.2.2.1, hkR.2.2.2,
            lt_of_le_of_ne (hk_max_ge k hk.2) fun hv ↦ hk.1 (Fin.ext hv)⟩
        have hdrop_R' : ∀ k (hk : k ∈ R'),
            S_gap ≤ E (k.val + 1) (Nat.succ_le_of_lt k.isLt) -
              E (k.val + 2) (hk_in_R k hk).2.1 := fun k hk ↦ by
          obtain ⟨hkT0, hk1_lt, hkQ, hk_lt⟩ := hk_in_R k hk
          have hk_maxR := Finset.mem_filter.mp hk_max_mem
          rcases hQ_drop (k.val + 1) hk1_lt (by omega) hkQ with hno | hdrop
          · exact False.elim
              (hno (k_max.val + 1) (Nat.succ_le_of_lt k_max.isLt) (by omega) hk_maxR.2.2.2)
          · exact hdrop
        let d (t : ℕ) : ℝ :=
          if ht : t + 1 ≤ T then
            if hge : t₁ ≤ t then E t (Nat.le_of_succ_le ht) - E (t + 1) ht else 0
          else 0
        have hd_nn : ∀ t, 0 ≤ d t := fun t ↦ by
          dsimp only [d]; split_ifs with ht hge
          · exact sub_nonneg.mpr (hE_anti t ht hge)
          · exact le_rfl
          · exact le_rfl
        have hd_R' : ∀ k ∈ R', S_gap ≤ d (k.val + 1) := fun k hk ↦ by
          have hk_ge : t₁ ≤ k.val + 1 := by have := (hk_in_R k hk).1; omega
          have hk_lt : k.val + 1 + 1 ≤ T := (hk_in_R k hk).2.1
          dsimp only [d]
          split_ifs
          exact hdrop_R' k hk
        let vals : Finset ℕ := R'.image (fun k : Fin T ↦ k.val + 1)
        have hinj : ∀ a ∈ R', ∀ b ∈ R', a.val + 1 = b.val + 1 → a = b := fun _ _ _ _ h ↦
          Fin.ext (by omega)
        have hvals_card : vals.card = R'.card := Finset.card_image_of_injOn hinj
        have hvals_sub : vals ⊆ Finset.Ico t₁ T := by
          intro n hn
          rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
          exact Finset.mem_Ico.mpr ⟨by have := (hk_in_R k hk).1; omega, (hk_in_R k hk).2.1⟩
        have ht₁_le_T : t₁ ≤ T := by
          have h1 := (Finset.mem_filter.mp hk_max_mem).2.1
          have h2 := k_max.isLt
          omega
        have hsum_vals : (R'.card : ℝ) * S_gap ≤ ∑ n ∈ vals, d n := by
          calc
            (R'.card : ℝ) * S_gap
                = ∑ _k ∈ R', S_gap := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ k ∈ R', d (k.val + 1) := Finset.sum_le_sum fun k hk ↦ hd_R' k hk
            _ = ∑ n ∈ vals, d n := (Finset.sum_image hinj).symm
        have hsum_Ico : ∑ n ∈ vals, d n ≤ ∑ n ∈ Finset.Ico t₁ T, d n :=
          Finset.sum_le_sum_of_subset_of_nonneg hvals_sub fun n _ _ ↦ hd_nn n
        have hIco_eq : ∑ n ∈ Finset.Ico t₁ T, d n = E t₁ ht₁_le_T - E T le_rfl := by
          let g (n : ℕ) : ℝ := if h : n ≤ T then E n h else 0
          have hg_eq : g t₁ - g T = E t₁ ht₁_le_T - E T le_rfl := by
            dsimp only [g]; split_ifs <;> first | rfl | omega
          have hstep_eq : ∀ n ∈ Finset.Ico t₁ T, d n = g n - g (n + 1) := fun n hn ↦ by
            rw [Finset.mem_Ico] at hn
            dsimp only [d, g]
            split_ifs <;> first | rfl | omega
          have htel : ∀ m : ℕ, ∑ n ∈ Finset.Ico t₁ (t₁ + m), (g n - g (n + 1)) =
              g t₁ - g (t₁ + m) := fun m ↦ by
            induction m with
            | zero => simp
            | succ m ih =>
              rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right t₁ m), ih]
              ring
          obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le ht₁_le_T
          rw [Finset.sum_congr rfl hstep_eq, ← hg_eq]
          conv_lhs => rw [hm]
          rw [htel m, ← hm]
        have hsum_le_M0 : ∑ n ∈ Finset.Ico t₁ T, d n ≤ M0 := by
          rw [hIco_eq]
          linarith [hE_top t₁ ht₁_le_T le_rfl, hE_nn T le_rfl]
        have hmul_le : (R'.card : ℝ) * S_gap ≤ (K : ℝ) * S_gap :=
          hsum_vals.trans (hsum_Ico.trans (hsum_le_M0.trans hK_bound))
        exact Nat.cast_le.mp (le_of_mul_le_mul_right hmul_le hS_pos)
      omega
  rcases Nat.eq_zero_or_pos T with rfl | hT_pos
  · refine ⟨∅, by simp, fun k ↦ Fin.elim0 k⟩
  · let kLast : Fin T := ⟨T - 1, Nat.sub_lt hT_pos Nat.one_pos⟩
    refine ⟨insert kLast R, ?_, fun k hk0 hkQ ↦ ?_⟩
    · exact (Finset.card_insert_le kLast R).trans (by omega)
    · by_cases hlt : k.val + 1 < T
      · exact Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk0, hlt, hkQ⟩)
      · have heq : k = kLast := Fin.ext (by dsimp [kLast]; have := k.isLt; omega)
        subst heq
        exact Finset.mem_insert_self kLast R

/-- Combined Phase 1 (unperturbed PL gradient descent) and Phase 2 (post-warmup invariant and
`else`-step cardinality bound `K + 2`) for `rsIterate` with `η' = 1 / β`. -/
theorem rs_warmup_and_post_bounds
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    {η ρ eps0 ζ₀ : ℝ}
    (hη_pos : 0 < η) (hη_beta : η ≤ 1 / sb.beta) (hη_alpha : η ≤ 2 / α)
    (hρ_pos : 0 < ρ)
    (heps0_eq : eps0 = (2 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt η * ρ)
    (hrad :
      (2 / α) * (1 + sb.beta * η) * Real.sqrt (sb.beta * η) * (sb.beta * ρ) +
        η * (sb.beta * ρ) + ρ < ζ)
    (heps0_ρ3 : (1 / α) * eps0 ≤ (1 / 3) * ρ)
    (h4ρ_lt : 4 * ρ < ζ)
    (hζ₀_pos : 0 < ζ₀)
    (hζ₀_rad :
      (1 + Real.sqrt (sb.beta / α) +
        (2 * sb.beta ^ 2 / α) * (1 / sb.beta) * Real.sqrt (sb.beta / α)) * ζ₀ < ζ / 2)
    (hζ_sub : ζ / 2 ≤ ζ - ρ)
    {x0 : E} (hx0 : x0 ∈ Metric.thickening ζ₀ XStar)
    {T0 T : ℕ}
    (hT0_bd : (2 / (α * (1 / sb.beta))) *
      Real.log (Real.sqrt (2 * sb.beta ^ 2 / α) * Real.sqrt (f x0 - f (Φ x0)) / eps0) + 1 ≤
      (T0 : ℝ))
    (hT0_pos_bd : 1 ≤ (T0 : ℝ))
    (hT0_le_T : T0 ≤ T)
    (K : ℕ)
    (hK_bd : (1 / (2 * α)) * eps0 ^ 2 ≤ (K : ℝ) * (eps0 ^ 2 / (2 * sb.beta)))
    (gs : Fin T → Metric.sphere (0 : E) 1) :
    (∀ t (ht : t ≤ T),
      rsIterate f η (1 / sb.beta) ρ eps0 x0 gs t ht ∈ Metric.thickening (ζ - ρ) XStar) ∧
    (∀ gs_T : Metric.sphere (0 : E) 1,
      rsStep f η (1 / sb.beta) ρ eps0
        (rsIterate f η (1 / sb.beta) ρ eps0 x0 gs T le_rfl) gs_T ∈
        Metric.thickening (ζ - ρ) XStar) ∧
    (∃ S : Finset (Fin T), S.card ≤ K + 2 ∧
      ∀ k : Fin T, T0 ≤ k.val →
        eps0 < ‖gradient f (rsIterate f η (1 / sb.beta) ρ eps0 x0 gs (k.val + 1)
          (Nat.succ_le_of_lt k.isLt))‖ →
        k ∈ S) := by
  have hα_pos : 0 < α := hnb.alpha_pos
  have hβ_pos : 0 < sb.beta := sb.beta_pos
  have heps0_pos : 0 < eps0 := by
    rw [heps0_eq]
    have : 0 < sb.beta ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hβ_pos _
    positivity
  have hζ₀_lt_half : ζ₀ < ζ / 2 := by
    have h1 : 1 ≤ 1 + Real.sqrt (sb.beta / α) +
        (2 * sb.beta ^ 2 / α) * (1 / sb.beta) * Real.sqrt (sb.beta / α) := by
      have : 0 ≤ Real.sqrt (sb.beta / α) +
          (2 * sb.beta ^ 2 / α) * (1 / sb.beta) * Real.sqrt (sb.beta / α) := by positivity
      linarith
    linarith [mul_le_mul_of_nonneg_right h1 hζ₀_pos.le]
  obtain ⟨zStar, hzStar, hxz⟩ := Metric.mem_thickening_iff.mp hx0
  have hx0_mem : x0 ∈ Metric.thickening ζ XStar :=
    Metric.mem_thickening_iff.mpr ⟨zStar, hzStar, by linarith⟩
  have hx0_ball : x0 ∈ Metric.ball zStar (ζ / 2) := by
    simpa [Metric.mem_ball] using hxz.trans hζ₀_lt_half
  have hseg_z0 : segment ℝ zStar x0 ⊆ Metric.thickening (ζ / 2) XStar :=
    ((convex_ball zStar (ζ / 2)).segment_subset
      (Metric.mem_ball_self (half_pos hnb.zeta_pos)) hx0_ball).trans
      fun w hw ↦ Metric.mem_thickening_iff.mpr ⟨zStar, hzStar, hw⟩
  have hseg_z0_full : segment ℝ zStar x0 ⊆ Metric.thickening ζ XStar :=
    hseg_z0.trans fun w hw ↦ by
      obtain ⟨u, hu, hwu⟩ := Metric.mem_thickening_iff.mp hw
      exact Metric.mem_thickening_iff.mpr ⟨u, hu, by linarith [hnb.zeta_pos]⟩
  have hf_Phi0 : f (Φ x0) = f zStar := by
    rw [f_Phi_eq_of_segment_mem hnb hseg_z0_full, hnb.Phi_eq_self_of_mem zStar hzStar]
  have hx0_sub_bd : f x0 - f (Φ x0) ≤ (sb.beta / 2) * ζ₀ ^ 2 := by
    have hdesc0 := descent_lemma_of_lipschitz_gradient hnb sb hseg_z0_full
    rw [hnb.gradient_eq_zero_of_mem zStar hzStar, inner_zero_left, add_zero] at hdesc0
    rw [hf_Phi0]
    have hdist_sq : ‖x0 - zStar‖ ^ 2 ≤ ζ₀ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by simpa [dist_eq_norm] using hxz.le) 2
    linarith [mul_le_mul_of_nonneg_left hdist_sq (by positivity : 0 ≤ sb.beta / 2)]
  have hdist0_le : ‖x0 - Φ x0‖ ≤ Real.sqrt (sb.beta / α) * ζ₀ := by
    have hb1 := (local_pl_and_lipschitz_bounds hnb sb hx0_mem).1
    have hb1_sq : ‖x0 - Φ x0‖ ≤
        Real.sqrt (2 / α) * Real.sqrt ((sb.beta / 2) * ζ₀ ^ 2) :=
      hb1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx0_sub_bd) (Real.sqrt_nonneg _))
    have hrew : (2 / α) * ((sb.beta / 2) * ζ₀ ^ 2) = (sb.beta / α) * ζ₀ ^ 2 := by ring
    calc
      ‖x0 - Φ x0‖ ≤ Real.sqrt (2 / α) * Real.sqrt ((sb.beta / 2) * ζ₀ ^ 2) := hb1_sq
      _ = Real.sqrt ((2 / α) * ((sb.beta / 2) * ζ₀ ^ 2)) :=
          (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt ((sb.beta / α) * ζ₀ ^ 2) := by rw [hrew]
      _ = Real.sqrt (sb.beta / α) * ζ₀ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hζ₀_pos.le]
  have hrad_gd :
      ‖x0 - Φ x0‖ +
        (2 * sb.beta / (α * (1 / sb.beta))) * (1 / sb.beta) * Real.sqrt (2 / α) *
          Real.sqrt (f x0 - f (Φ x0)) < ζ / 2 := by
    have hsqrt_gap : Real.sqrt (f x0 - f (Φ x0)) ≤ Real.sqrt (sb.beta / 2) * ζ₀ := by
      calc
        Real.sqrt (f x0 - f (Φ x0)) ≤ Real.sqrt ((sb.beta / 2) * ζ₀ ^ 2) :=
          Real.sqrt_le_sqrt hx0_sub_bd
        _ = Real.sqrt (sb.beta / 2) * ζ₀ := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hζ₀_pos.le]
    have hprod_sqrt : Real.sqrt (2 / α) * Real.sqrt (sb.beta / 2) = Real.sqrt (sb.beta / α) := by
      rw [← Real.sqrt_mul (by positivity), show (2 / α) * (sb.beta / 2) = sb.beta / α by ring]
    have hterm2_le :
        (2 * sb.beta / (α * (1 / sb.beta))) * (1 / sb.beta) * Real.sqrt (2 / α) *
          Real.sqrt (f x0 - f (Φ x0)) ≤
        (2 * sb.beta ^ 2 / α) * (1 / sb.beta) * Real.sqrt (sb.beta / α) * ζ₀ := by
      have hm := mul_le_mul_of_nonneg_left hsqrt_gap
        (by positivity : 0 ≤ (2 * sb.beta / (α * (1 / sb.beta))) * (1 / sb.beta) *
          Real.sqrt (2 / α))
      have heq_l :
          (2 * sb.beta / (α * (1 / sb.beta))) * (1 / sb.beta) * Real.sqrt (2 / α) *
            (Real.sqrt (sb.beta / 2) * ζ₀) =
          (2 * sb.beta ^ 2 / α) * (1 / sb.beta) * Real.sqrt (sb.beta / α) * ζ₀ := by
        calc
          (2 * sb.beta / (α * (1 / sb.beta))) * (1 / sb.beta) * Real.sqrt (2 / α) *
              (Real.sqrt (sb.beta / 2) * ζ₀)
              = (2 * sb.beta / (α * (1 / sb.beta))) * (1 / sb.beta) *
                  (Real.sqrt (2 / α) * Real.sqrt (sb.beta / 2)) * ζ₀ := by ring
          _ = (2 * sb.beta / (α * (1 / sb.beta))) * (1 / sb.beta) *
                Real.sqrt (sb.beta / α) * ζ₀ := by rw [hprod_sqrt]
          _ = (2 * sb.beta ^ 2 / α) * (1 / sb.beta) * Real.sqrt (sb.beta / α) * ζ₀ := by
                field_simp [hβ_pos.ne', hα_pos.ne']
      linarith
    have hlin : Real.sqrt (sb.beta / α) * ζ₀ +
        (2 * sb.beta ^ 2 / α) * (1 / sb.beta) * Real.sqrt (sb.beta / α) * ζ₀ < ζ / 2 := by
      have : 0 ≤ 1 * ζ₀ := by positivity
      linarith [hζ₀_rad]
    linarith
  have hgd_rad_full :
      ‖x0 - Φ x0‖ +
        (2 * sb.beta / (α * (1 / sb.beta))) * (1 / sb.beta) * Real.sqrt (2 / α) *
          Real.sqrt (f x0 - f (Φ x0)) < ζ := by
    linarith [hnb.zeta_pos]
  obtain ⟨hgd_inv, T1, hT1_le, hT1_grad⟩ := gradient_descent_pl_convergence hnb sb hx0_mem
    (one_div_pos.mpr hβ_pos) le_rfl heps0_pos hgd_rad_full
  let gdIter : ℕ → E := fun k ↦ (fun z ↦ z - (1 / sb.beta) • gradient f z)^[k] x0
  have hgd_mem_sub : ∀ k : ℕ, gdIter k ∈ Metric.thickening (ζ - ρ) XStar := by
    intro k
    induction k with
    | zero =>
        exact Metric.mem_thickening_iff.mpr ⟨zStar, hzStar, by
          change dist x0 zStar < ζ - ρ
          linarith [hxz]⟩
    | succ k _ =>
        have hstep_norm_sum : ‖gdIter (k + 1) - Φ x0‖ < ζ / 2 := by
          have hsub_telescope : ∀ m : ℕ,
              ‖gdIter m - Φ x0‖ ≤ ‖x0 - Φ x0‖ +
                ∑ j ∈ Finset.range m, ‖(1 / sb.beta) • gradient f (gdIter j)‖ := by
            intro m
            induction m with
            | zero =>
                simp only [gdIter, Function.iterate_zero, id_eq, Finset.range_zero,
                  Finset.sum_empty, add_zero, le_rfl]
            | succ m ihm =>
                have hs : gdIter (m + 1) - Φ x0 =
                    (gdIter m - Φ x0) - (1 / sb.beta) • gradient f (gdIter m) := by
                  have := Function.iterate_succ_apply' (fun z ↦ z - (1 / sb.beta) • gradient f z)
                    m x0
                  dsimp [gdIter] at this ⊢
                  rw [this]; abel
                rw [Finset.sum_range_succ]
                calc
                  ‖gdIter (m + 1) - Φ x0‖
                      ≤ ‖gdIter m - Φ x0‖ + ‖(1 / sb.beta) • gradient f (gdIter m)‖ := by
                        rw [hs]; exact norm_sub_le _ _
                  _ ≤ (‖x0 - Φ x0‖ + ∑ j ∈ Finset.range m,
                          ‖(1 / sb.beta) • gradient f (gdIter j)‖) +
                        ‖(1 / sb.beta) • gradient f (gdIter m)‖ := add_le_add_left ihm _
                  _ = _ := by ring
          have hΔ0_nn : 0 ≤ f x0 - f (Φ x0) := by
            by_contra hlt
            push Not at hlt
            have hsq0 : Real.sqrt (f x0 - f (Φ x0)) = 0 := Real.sqrt_eq_zero_of_nonpos hlt.le
            have h1 := (local_pl_and_lipschitz_bounds hnb sb hx0_mem).1
            rw [hsq0, mul_zero] at h1
            have hxΦ0 : x0 = Φ x0 := sub_eq_zero.mp (norm_le_zero_iff.mp h1)
            rw [← hxΦ0, sub_self] at hlt; linarith
          rcases eq_or_lt_of_le hΔ0_nn with hΔ0_zero | hΔ0_pos
          · have hiter_const : ∀ m : ℕ, gdIter m = x0 := fun m ↦ by
              induction m with
              | zero => rfl
              | succ m ihm =>
                have hg0 : gradient f x0 = 0 := by
                  have hb6 := (local_pl_and_lipschitz_bounds hnb sb hx0_mem).2.2.2.2.2
                  rw [← hΔ0_zero, Real.sqrt_zero, mul_zero] at hb6
                  exact norm_le_zero_iff.mp hb6
                have hst : gdIter (m + 1) = gdIter m - (1 / sb.beta) • gradient f (gdIter m) := by
                  change (fun z ↦ z - (1 / sb.beta) • gradient f z)^[m + 1] x0 = _
                  exact Function.iterate_succ_apply' (fun z ↦ z - (1 / sb.beta) • gradient f z)
                    m x0
                rw [hst, ihm, hg0, smul_zero, sub_zero]
            rw [hiter_const (k + 1)]
            exact hdist0_le.trans_lt (by
              have : 0 ≤ (2 * sb.beta ^ 2 / α) * (1 / sb.beta) * Real.sqrt (sb.beta / α) * ζ₀ +
                  1 * ζ₀ := by positivity
              linarith [hζ₀_rad])
          · have hα_le_β : α ≤ sb.beta := rs_alpha_le_beta_of_gap_pos hnb sb hx0_mem hΔ0_pos
            have hαη_le_one : α * (1 / sb.beta) ≤ 1 := by
              rw [mul_one_div, div_le_one hβ_pos]; exact hα_le_β
            have hq_nn : 0 ≤ 1 - α * (1 / sb.beta) := sub_nonneg.mpr hαη_le_one
            let r := Real.sqrt (1 - α * (1 / sb.beta))
            have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
            have hr_sq : r ^ 2 = 1 - α * (1 / sb.beta) := Real.sq_sqrt hq_nn
            have hr_lt_one : r < 1 := by
              rw [← Real.sqrt_one]
              exact Real.sqrt_lt_sqrt hq_nn (by
                have : 0 < α * (1 / sb.beta) := by positivity
                linarith)
            have hone_sub_r_pos : 0 < 1 - r := sub_pos.mpr hr_lt_one
            have hinv_one_sub_r : 1 / (1 - r) ≤ 2 / (α * (1 / sb.beta)) := by
              rw [div_le_div_iff₀ hone_sub_r_pos (by positivity)]
              nlinarith [hr_sq, hr_lt_one]
            let Cstep : ℝ := (1 / sb.beta) * Real.sqrt (2 * sb.beta ^ 2 / α) *
              Real.sqrt (f x0 - f (Φ x0))
            have hstep_norm_j : ∀ j : ℕ, ‖(1 / sb.beta) • gradient f (gdIter j)‖ ≤ r ^ j * Cstep :=
              fun j ↦ by
                have hgj_mem := (hgd_inv j).1
                have hgj_gap := (hgd_inv j).2
                have hb6 := (local_pl_and_lipschitz_bounds hnb sb hgj_mem).2.2.2.2.2
                have hsqrt_j : Real.sqrt (f (gdIter j) - f (Φ (gdIter j))) ≤
                    r ^ j * Real.sqrt (f x0 - f (Φ x0)) := by
                  calc
                    Real.sqrt (f (gdIter j) - f (Φ (gdIter j)))
                        ≤ Real.sqrt ((1 - α * (1 / sb.beta)) ^ j * (f x0 - f (Φ x0))) :=
                          Real.sqrt_le_sqrt hgj_gap
                    _ = Real.sqrt ((1 - α * (1 / sb.beta)) ^ j) * Real.sqrt (f x0 - f (Φ x0)) :=
                        Real.sqrt_mul (pow_nonneg hq_nn j) _
                    _ = r ^ j * Real.sqrt (f x0 - f (Φ x0)) := by
                        congr 1
                        rw [← hr_sq, ← pow_mul, mul_comm 2 j, pow_mul,
                          Real.sqrt_sq (pow_nonneg hr_nn j)]
                rw [norm_smul, Real.norm_of_nonneg (one_div_pos.mpr hβ_pos).le]
                calc
                  (1 / sb.beta) * ‖gradient f (gdIter j)‖
                      ≤ (1 / sb.beta) * (Real.sqrt (2 * sb.beta ^ 2 / α) *
                          Real.sqrt (f (gdIter j) - f (Φ (gdIter j)))) :=
                        mul_le_mul_of_nonneg_left hb6 (one_div_pos.mpr hβ_pos).le
                  _ ≤ (1 / sb.beta) * (Real.sqrt (2 * sb.beta ^ 2 / α) *
                        (r ^ j * Real.sqrt (f x0 - f (Φ x0)))) :=
                        mul_le_mul_of_nonneg_left
                          (mul_le_mul_of_nonneg_left hsqrt_j (Real.sqrt_nonneg _))
                          (one_div_pos.mpr hβ_pos).le
                  _ = r ^ j * Cstep := by dsimp [Cstep]; ring
            have hsum_j : ∑ j ∈ Finset.range (k + 1), ‖(1 / sb.beta) • gradient f (gdIter j)‖ ≤
                (∑ j ∈ Finset.range (k + 1), r ^ j) * Cstep := by
              calc
                ∑ j ∈ Finset.range (k + 1), ‖(1 / sb.beta) • gradient f (gdIter j)‖
                    ≤ ∑ j ∈ Finset.range (k + 1), r ^ j * Cstep :=
                      Finset.sum_le_sum fun j _ ↦ hstep_norm_j j
                _ = (∑ j ∈ Finset.range (k + 1), r ^ j) * Cstep :=
                      (Finset.sum_mul _ _ _).symm
            have hgeom : ∑ j ∈ Finset.range (k + 1), r ^ j ≤ 1 / (1 - r) := by
              rw [le_div_iff₀ hone_sub_r_pos]
              have h1 : (∑ j ∈ Finset.range (k + 1), r ^ j) * (r - 1) = r ^ (k + 1) - 1 :=
                geom_sum_mul r (k + 1)
              linarith [pow_nonneg hr_nn (k + 1)]
            have hCstep_eq : (2 / (α * (1 / sb.beta))) * Cstep =
                (2 * sb.beta / (α * (1 / sb.beta))) * (1 / sb.beta) * Real.sqrt (2 / α) *
                  Real.sqrt (f x0 - f (Φ x0)) := by
              dsimp [Cstep]
              have h1 : 2 * sb.beta ^ 2 / α = sb.beta ^ 2 * (2 / α) := by ring
              rw [h1, Real.sqrt_mul (sq_nonneg sb.beta), Real.sqrt_sq hβ_pos.le]
              ring
            have hCstep_nn : 0 ≤ Cstep := by dsimp [Cstep]; positivity
            have hsum_bd : ∑ j ∈ Finset.range (k + 1), ‖(1 / sb.beta) • gradient f (gdIter j)‖ ≤
                (2 / (α * (1 / sb.beta))) * Cstep :=
              hsum_j.trans (mul_le_mul_of_nonneg_right (hgeom.trans hinv_one_sub_r) hCstep_nn)
            have htot : ‖gdIter (k + 1) - Φ x0‖ ≤
                ‖x0 - Φ x0‖ + (2 / (α * (1 / sb.beta))) * Cstep :=
              (hsub_telescope (k + 1)).trans (add_le_add_right hsum_bd _)
            linarith [htot, hCstep_eq, hrad_gd]
        refine Metric.mem_thickening_iff.mpr ⟨Φ x0, hnb.Phi_mem_xStar x0 hx0_mem, ?_⟩
        rw [dist_eq_norm]
        exact hstep_norm_sum.trans_le hζ_sub
  let P_hit (t : ℕ) : Prop := ‖gradient f (gdIter t)‖ ≤ eps0
  classical
  have hex_hit : ∃ t : ℕ, P_hit t := ⟨T1, hT1_grad⟩
  let t₁ : ℕ := Nat.find hex_hit
  have ht₁_grad_gd : ‖gradient f (gdIter t₁)‖ ≤ eps0 := Nat.find_spec hex_hit
  have ht₁_le_T1 : t₁ ≤ T1 := Nat.find_min' hex_hit hT1_grad
  have ht₁_min : ∀ s < t₁, eps0 < ‖gradient f (gdIter s)‖ := fun s hs ↦
    not_le.mp (Nat.find_min hex_hit hs)
  have ht₁_le_T0 : t₁ ≤ T0 := by
    refine ht₁_le_T1.trans ?_
    have hT1_real : (T1 : ℝ) ≤ (T0 : ℝ) := by
      by_cases hlog :
          0 ≤ (2 / (α * (1 / sb.beta))) *
            Real.log (Real.sqrt (2 * sb.beta ^ 2 / α) * Real.sqrt (f x0 - f (Φ x0)) / eps0)
      · rw [max_eq_right hlog] at hT1_le
        exact hT1_le.trans hT0_bd
      · rw [max_eq_left (not_le.mp hlog).le, zero_add] at hT1_le
        exact hT1_le.trans hT0_pos_bd
    exact Nat.cast_le.mp hT1_real
  have ht₁_le_T : t₁ ≤ T := ht₁_le_T0.trans hT0_le_T
  have hprefix_eq : ∀ t (ht : t ≤ t₁),
      rsIterate f η (1 / sb.beta) ρ eps0 x0 gs t (ht.trans ht₁_le_T) = gdIter t := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      have ht_lt : t < t₁ := Nat.lt_of_succ_le ht
      rw [rsIterate_succ, ih ht_lt.le, rsStep_of_gt (ht₁_min t ht_lt)]
      exact (Function.iterate_succ_apply' (fun z ↦ z - (1 / sb.beta) • gradient f z) t x0).symm
  have hpre_mem : ∀ t (ht : t ≤ t₁),
      rsIterate f η (1 / sb.beta) ρ eps0 x0 gs t (ht.trans ht₁_le_T) ∈
        Metric.thickening (ζ - ρ) XStar := fun t ht ↦ by
    rw [hprefix_eq t ht]; exact hgd_mem_sub t
  have ht₁_grad : ‖gradient f (rsIterate f η (1 / sb.beta) ρ eps0 x0 gs t₁ ht₁_le_T)‖ ≤ eps0 := by
    rw [hprefix_eq t₁ le_rfl]; exact ht₁_grad_gd
  obtain ⟨hall_mem, hpost_M, hE_anti, hE_drop, hstep_T⟩ :=
    rs_post_warmup_excess_chain hnb sb hη_pos hη_beta hη_alpha hρ_pos heps0_eq hrad heps0_ρ3
      h4ρ_lt ht₁_le_T gs hpre_mem ht₁_grad
  let B_bas := (2 * sb.beta ^ 3 / α) * η * ρ ^ 2
  let S_gap := eps0 ^ 2 / (2 * sb.beta)
  let M_cap := max B_bas ((1 / (2 * α)) * eps0 ^ 2)
  let iter := rsIterate f η (1 / sb.beta) ρ eps0 x0 gs
  let E_fn (t : ℕ) (ht : t ≤ T) : ℝ := max 0 (f (iter t ht) - f (Φ (iter t ht)) - B_bas)
  have hM_cap_le : max 0 (M_cap - B_bas) ≤ (1 / (2 * α)) * eps0 ^ 2 := by
    have hgap_nn : 0 ≤ (1 / (2 * α)) * eps0 ^ 2 := by positivity
    rcases le_total B_bas ((1 / (2 * α)) * eps0 ^ 2) with hle | hgt
    · have hM_eq : M_cap = (1 / (2 * α)) * eps0 ^ 2 := max_eq_right hle
      rw [hM_eq]
      exact max_le hgap_nn (sub_le_self _ (by dsimp [B_bas]; positivity))
    · have hM_eq : M_cap = B_bas := max_eq_left hgt
      rw [hM_eq, sub_self, max_self]
      exact hgap_nn
  have hK_bound : (1 / (2 * α)) * eps0 ^ 2 ≤ (K : ℝ) * S_gap := by
    simpa only [S_gap] using hK_bd
  refine ⟨hall_mem, hstep_T, ?_⟩
  exact rs_post_warmup_else_count_bound t₁ T0 K ht₁_le_T0 (by dsimp [S_gap]; positivity)
    E_fn (fun _ _ ↦ le_max_left _ _)
    (fun t ht hge ↦ (max_le_max_left 0 (sub_le_sub_right (hpost_M t ht hge) B_bas)).trans
      hM_cap_le)
    hE_anti hK_bound
    (fun t ht ↦ eps0 < ‖gradient f (iter t ht)‖)
    (fun t ht hge ht_gt ↦ by
      rcases hE_drop t ht hge ht_gt with ⟨_, hpersist⟩ | hdrop
      · left
        intro s hs hts hgt_s
        exact absurd (hpersist s hs hts).2 (not_le_of_gt hgt_s)
      · right
        exact hdrop)

end WarmupAndExcess

end Papers.arxiv_2305_15659
