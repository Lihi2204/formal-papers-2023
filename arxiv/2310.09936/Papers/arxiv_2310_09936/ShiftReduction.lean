module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Fernanda Torres, "A
   nonautonomous $C^r-$topological equivalence involving contractions and unbounded
   nonlinearities", arXiv:2310.09936v1, https://arxiv.org/abs/2310.09936. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09936.Defs
public import Papers.arxiv_2310_09936.Section2
public import Papers.arxiv_2310_09936.FlowExtension
public import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Shift Reduction to `f(t, 0) = 0`

This module constructs a bounded continuous solution `yStar0` on `ℝ⁺` with two-sided derivative
at `t = 0` via `ODE.nonautFlowGlobal` and `proposition_2_2`, defines the shifted nonlinearity
`shiftedF`, verifies preservation of **(P2)**, **(P3)** (`μ = 0`), **(P4)**, and **(P5)**, and
lifts `ℝ⁺`-topological, continuous, and `C^r` equivalences back to `(A, f)` for Álvaro
Castañeda and Fernanda Torres, *A nonautonomous $C^r-$topological equivalence involving
contractions and unbounded nonlinearities* (`arXiv:2310.09936v1`).

## Main declarations

* `Papers.arxiv_2310_09936.exists_bounded_sol_from_zero`,
  `Papers.arxiv_2310_09936.shiftedF`: bounded solution from zero and shifted nonlinearity.
* `Papers.arxiv_2310_09936.satisfiesP2_shiftedF`,
  `Papers.arxiv_2310_09936.satisfiesP3_shiftedF_zero`,
  `Papers.arxiv_2310_09936.satisfiesP4_shiftedF`,
  `Papers.arxiv_2310_09936.satisfiesP5_shiftedF`: hypothesis preservation under shifting.
* `Papers.arxiv_2310_09936.isRPlusTopologicallyEquivalent_of_shifted`,
  `Papers.arxiv_2310_09936.isRPlusContinuouslyTopologicallyEquivalent_of_shifted`,
  `Papers.arxiv_2310_09936.isCrContinuouslyTopologicallyEquivalent_of_shifted`: equivalence
  transfer lemmas.
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal

noncomputable section

namespace Papers.arxiv_2310_09936

/-! ### 1. Shift Reduction to `f(t, 0) = 0` -/

/-- Existence of a bounded continuous global curve `yStar0 : ℝ → Vec n` solving
`y' = A(t) y + f(t, y)` on `Ici 0` (two-sided at `t = 0` too). -/
theorem exists_bounded_sol_from_zero {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {K α M γ μ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ) (hP3 : SatisfiesP3 f μ)
    (hsmall : K * γ < α) :
    ∃ yStar0 : ℝ → Vec n,
      (∀ t : ℝ, 0 ≤ t → HasDerivAt yStar0 (A t (yStar0 t) + f t (yStar0 t)) t) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ‖yStar0 t‖ ≤ C) ∧
      Continuous yStar0 := by
  obtain ⟨_, hα, _⟩ := (satisfiesP1_iff Φ K α).mp hP1
  obtain ⟨hf_cont, hγ, hf_lip⟩ := (satisfiesP2_iff f γ).mp hP2
  obtain ⟨hμ, hf0, _⟩ := (satisfiesP3_iff f μ).mp hP3
  have hKpos : 0 < K := zero_lt_one.trans_le (one_le_K_of_satisfiesP1 hΦ hA hP1)
  let F : ℝ → Vec n → Vec n := fun t y ↦ A (max t 0) y + f (max t 0) y
  have hF_cont : Continuous (Function.uncurry F) := by
    have hmax : Continuous (fun p : ℝ × Vec n ↦ max p.1 0) :=
      continuous_fst.max continuous_const
    exact ((hA.continuous_A.comp hmax).clm_apply continuous_snd).add
      (hf_cont.comp (hmax.prodMk continuous_snd))
  have hF_lip : ∀ τ : ℝ, ∀ y₁ y₂ : Vec n, ‖F τ y₁ - F τ y₂‖ ≤ (M + γ) * ‖y₁ - y₂‖ := by
    intro τ y₁ y₂
    have hm : 0 ≤ max τ 0 := le_max_right τ 0
    have hrew : F τ y₁ - F τ y₂ =
        A (max τ 0) (y₁ - y₂) + (f (max τ 0) y₁ - f (max τ 0) y₂) := by
      simp only [F, map_sub]; abel
    rw [hrew]
    calc ‖A (max τ 0) (y₁ - y₂) + (f (max τ 0) y₁ - f (max τ 0) y₂)‖
        ≤ ‖A (max τ 0) (y₁ - y₂)‖ + ‖f (max τ 0) y₁ - f (max τ 0) y₂‖ := norm_add_le _ _
      _ ≤ ‖A (max τ 0)‖ * ‖y₁ - y₂‖ + γ * ‖y₁ - y₂‖ :=
          add_le_add (ContinuousLinearMap.le_opNorm _ _) (hf_lip _ hm y₁ y₂)
      _ ≤ M * ‖y₁ - y₂‖ + γ * ‖y₁ - y₂‖ := by gcongr; exact hA.norm_le hm
      _ = (M + γ) * ‖y₁ - y₂‖ := by ring
  let yStar0 : ℝ → Vec n := ODE.nonautFlowGlobal F 0 0
  have hy_all : ∀ t : ℝ, HasDerivAt yStar0 (F t (yStar0 t)) t :=
    ODE.hasDerivAt_nonautFlowGlobal hF_cont hF_lip 0 0
  have hy_cont : Continuous yStar0 :=
    continuous_iff_continuousAt.mpr fun t ↦ (hy_all t).continuousAt
  have hy_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt yStar0 (A t (yStar0 t) + f t (yStar0 t)) t :=
    fun t ht ↦ by simpa only [F, max_eq_left ht] using hy_all t
  let γ_g : ℝ := max γ (α / (2 * K))
  have hγ_g_pos : 0 < γ_g := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hsmall_g : K * γ_g < α := by
    rcases le_total γ (α / (2 * K)) with hle | hle
    · rw [show γ_g = α / (2 * K) from max_eq_right hle,
        show K * (α / (2 * K)) = α / 2 by field_simp]
      exact half_lt_self hα
    · rwa [show γ_g = γ from max_eq_left hle]
  let g : ℝ → Vec n → Unit → Vec n := fun t x _ ↦ f t x
  have hg_cont : Continuous (fun p : ℝ × Vec n × Unit ↦ g p.1 p.2.1 p.2.2) :=
    hf_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hg_lip : ∀ t : ℝ, 0 ≤ t → ∀ _ : Unit, ∀ x₁ x₂ : Vec n,
      ‖g t x₁ () - g t x₂ ()‖ ≤ γ_g * ‖x₁ - x₂‖ := fun t ht _ x₁ x₂ ↦
    (hf_lip t ht x₁ x₂).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  obtain ⟨X, ⟨hX_int, hX_deriv⟩, _⟩ := proposition_2_2 hΦ hP1 g hg_cont hγ_g_pos hg_lip hμ
    (fun t ht _ ↦ hf0 t ht) hsmall_g ()
  have hX0 : X 0 = 0 := by simpa using hX_int 0
  refine ⟨yStar0, hy_deriv, ⟨‖X‖, norm_nonneg X, fun t ht ↦ ?_⟩, hy_cont⟩
  have heq : yStar0 t = X t.toNNReal := by
    set d : ℝ → Vec n := fun u ↦ yStar0 u - X u.toNNReal
    set d' : ℝ → Vec n := fun u ↦ (A u (yStar0 u) + f u (yStar0 u)) -
      (A u (X u.toNNReal) + f u (X u.toNNReal))
    have hd_cont : ContinuousOn d (Icc 0 t) :=
      (hy_cont.sub (X.continuous.comp continuous_real_toNNReal)).continuousOn
    have hd_deriv : ∀ u ∈ Ico (0 : ℝ) t, HasDerivWithinAt d (d' u) (Ici u) u := fun u hu ↦
      ((hy_deriv u hu.1).hasDerivWithinAt (s := Ici u)).sub
        ((hX_deriv u hu.1).mono (Ici_subset_Ici.mpr hu.1))
    have hd0 : d 0 = 0 := by simp [d, yStar0, ODE.nonautFlowGlobal_init, hX0]
    have hd_bound : ∀ u ∈ Ico (0 : ℝ) t, ‖d' u‖ ≤ (M + γ) * ‖d u‖ := fun u hu ↦ by
      have hrew : d' u = A u (d u) + (f u (yStar0 u) - f u (X u.toNNReal)) := by
        simp only [d', d, map_sub]; abel
      rw [hrew]
      calc ‖A u (d u) + (f u (yStar0 u) - f u (X u.toNNReal))‖
          ≤ ‖A u (d u)‖ + ‖f u (yStar0 u) - f u (X u.toNNReal)‖ := norm_add_le _ _
        _ ≤ ‖A u‖ * ‖d u‖ + γ * ‖d u‖ :=
            add_le_add (ContinuousLinearMap.le_opNorm _ _) (hf_lip u hu.1 _ _)
        _ ≤ M * ‖d u‖ + γ * ‖d u‖ := by gcongr; exact hA.norm_le hu.1
        _ = (M + γ) * ‖d u‖ := by ring
    exact sub_eq_zero.mp (eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      hd_cont hd_deriv hd0 hd_bound t ⟨ht, le_rfl⟩)
  rw [heq]
  exact BoundedContinuousFunction.norm_coe_le_norm X t.toNNReal

/-- Shifted nonlinearity `g(t, z) = f(t, y0(t) + z) - f(t, y0(t))` vanishing at `z = 0`. -/
def shiftedF {n : ℕ} (y0 : ℝ → Vec n) (f : ℝ → Vec n → Vec n) (t : ℝ) (z : Vec n) : Vec n :=
  f t (y0 t + z) - f t (y0 t)

theorem shiftedF_def {n : ℕ} (y0 : ℝ → Vec n) (f : ℝ → Vec n → Vec n) :
    shiftedF y0 f = fun t z ↦ f t (y0 t + z) - f t (y0 t) := by rfl

theorem shiftedF_apply {n : ℕ} (y0 : ℝ → Vec n) (f : ℝ → Vec n → Vec n) (t : ℝ) (z : Vec n) :
    shiftedF y0 f t z = f t (y0 t + z) - f t (y0 t) := by rfl

@[simp]
theorem shiftedF_zero {n : ℕ} (y0 : ℝ → Vec n) (f : ℝ → Vec n → Vec n) (t : ℝ) :
    shiftedF y0 f t 0 = 0 := by
  simp [shiftedF]

/-- Shifting by a continuous curve preserves **(P2)** with the same Lipschitz constant `γ`. -/
theorem satisfiesP2_shiftedF {n : ℕ} {y0 : ℝ → Vec n} {f : ℝ → Vec n → Vec n} {γ : ℝ}
    (hy0 : Continuous y0) (hP2 : SatisfiesP2 f γ) :
    SatisfiesP2 (shiftedF y0 f) γ := by
  obtain ⟨hf_cont, hγ, hf_lip⟩ := (satisfiesP2_iff f γ).mp hP2
  refine (satisfiesP2_iff _ _).mpr ⟨?_, hγ, fun t ht z₁ z₂ ↦ ?_⟩
  · exact (hf_cont.comp (continuous_fst.prodMk ((hy0.comp continuous_fst).add continuous_snd))).sub
      (hf_cont.comp (continuous_fst.prodMk (hy0.comp continuous_fst)))
  · simp only [shiftedF_apply, sub_sub_sub_cancel_right]
    simpa [add_sub_add_left_eq_sub] using hf_lip t ht (y0 t + z₁) (y0 t + z₂)

/-- The shifted nonlinearity satisfies **(P3)** with constant `μ = 0`. -/
theorem satisfiesP3_shiftedF_zero {n : ℕ} (y0 : ℝ → Vec n) {f : ℝ → Vec n → Vec n} {γ : ℝ}
    (hP2 : SatisfiesP2 f γ) :
    SatisfiesP3 (shiftedF y0 f) 0 := by
  obtain ⟨_, _, hf_lip⟩ := (satisfiesP2_iff f γ).mp hP2
  refine (satisfiesP3_iff _ _).mpr ⟨le_rfl, fun t _ ↦ by simp, fun x ↦ ⟨γ * ‖x‖, fun t ht ↦ ?_⟩⟩
  simpa [shiftedF_apply] using hf_lip t ht (y0 t + x) (y0 t)

/-- Shifting preserves **(P4)**. -/
theorem satisfiesP4_shiftedF {n : ℕ} (y0 : ℝ → Vec n) {f : ℝ → Vec n → Vec n}
    (hP4 : SatisfiesP4 f) :
    SatisfiesP4 (shiftedF y0 f) := by
  rw [satisfiesP4_iff] at hP4 ⊢
  intro t ht R
  obtain ⟨M_R, hM_R⟩ := hP4 t ht (R + ‖f t (y0 t)‖)
  refine ⟨M_R + ‖y0 t‖, fun x hx ↦ ?_⟩
  have hx' : M_R ≤ ‖y0 t + x‖ := by
    have := norm_sub_le (y0 t + x) (y0 t)
    simp only [add_sub_cancel_left] at this; linarith
  have h2 : ‖f t (y0 t + x)‖ ≤ ‖shiftedF y0 f t x‖ + ‖f t (y0 t)‖ := by
    have := norm_add_le (f t (y0 t + x) - f t (y0 t)) (f t (y0 t))
    simpa [shiftedF_apply] using this
  linarith [hM_R (y0 t + x) hx']

/-- Shifting by a continuous curve preserves **(P5)** at order `r`. -/
theorem satisfiesP5_shiftedF {n : ℕ} {y0 : ℝ → Vec n} {f : ℝ → Vec n → Vec n} {r : ℕ}
    (hy0 : Continuous y0) (hP5 : SatisfiesP5 f r) :
    SatisfiesP5 (shiftedF y0 f) r := by
  obtain ⟨hr1, hf_cont, hf_cd, hf_iter⟩ := (satisfiesP5_iff f r).mp hP5
  have hcont : Continuous (Function.uncurry (shiftedF y0 f)) :=
    (hf_cont.comp (continuous_fst.prodMk ((hy0.comp continuous_fst).add continuous_snd))).sub
      (hf_cont.comp (continuous_fst.prodMk (hy0.comp continuous_fst)))
  refine (satisfiesP5_iff _ _).mpr ⟨hr1, hcont, fun t ht ↦ ?_, fun k hk ↦ ?_⟩
  · exact ((hf_cd t ht).comp (contDiff_const.add contDiff_id)).sub contDiff_const
  · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have h0 : (fun p : ℝ × Vec n ↦ iteratedFDeriv ℝ 0 (shiftedF y0 f p.1) p.2) =
          fun p ↦ (continuousMultilinearCurryFin0 ℝ (Vec n) (Vec n)).symm
            (shiftedF y0 f p.1 p.2) := by
        ext p v; simp [iteratedFDeriv_zero_apply]
      rw [h0]
      exact ((continuousMultilinearCurryFin0 ℝ (Vec n) (Vec n)).symm.continuous.comp
        hcont).continuousOn
    · have hshift : EqOn (fun p : ℝ × Vec n ↦ iteratedFDeriv ℝ k (shiftedF y0 f p.1) p.2)
          (fun p : ℝ × Vec n ↦ iteratedFDeriv ℝ k (f p.1) (y0 p.1 + p.2))
          (Ici (0 : ℝ) ×ˢ univ) := fun p hp ↦ by
        have hcd_shift : ContDiff ℝ k (fun z : Vec n ↦ f p.1 (y0 p.1 + z)) :=
          ((hf_cd p.1 hp.1).of_le (by exact_mod_cast hk)).comp (contDiff_const.add contDiff_id)
        have hsub := iteratedFDeriv_sub_apply (x := p.2) hcd_shift.contDiffAt
          ((contDiff_const (c := f p.1 (y0 p.1))).contDiffAt (x := p.2))
        have hc0 : iteratedFDeriv ℝ k (fun _ : Vec n ↦ f p.1 (y0 p.1)) p.2 = 0 := by
          rw [iteratedFDeriv_const_of_ne hk_pos.ne']; rfl
        change iteratedFDeriv ℝ k ((fun z ↦ f p.1 (y0 p.1 + z)) - fun _ ↦ f p.1 (y0 p.1)) p.2 = _
        rw [hsub, hc0, sub_zero, iteratedFDeriv_comp_add_left k (y0 p.1) p.2]
      have hmap : ContinuousOn (fun p : ℝ × Vec n ↦ (p.1, y0 p.1 + p.2)) (Ici (0 : ℝ) ×ˢ univ) :=
        (continuous_fst.prodMk ((hy0.comp continuous_fst).add continuous_snd)).continuousOn
      exact ((hf_iter k hk).comp hmap fun p hp ↦ ⟨hp.1, mem_univ _⟩).congr hshift

/-- Transferring an `ℝ⁺`-topological equivalence from `(A, shiftedF y0 f)` back to `(A, f)`. -/
theorem isRPlusTopologicallyEquivalent_of_shifted {n : ℕ} {A : ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {y0 : ℝ → Vec n} {H₀ G₀ : ℝ → Vec n → Vec n}
    (hy0_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt y0 (A t (y0 t) + f t (y0 t)) t)
    (hy0_bound : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖y0 t‖ ≤ C)
    (hEq : IsRPlusTopologicallyEquivalent A (shiftedF y0 f) H₀ G₀) :
    IsRPlusTopologicallyEquivalent A f
      (fun t ξ ↦ H₀ t ξ + y0 t) (fun t η ↦ G₀ t (η - y0 t)) := by
  obtain ⟨C, hy0C⟩ := hy0_bound
  have hC : 0 ≤ C := (norm_nonneg _).trans (hy0C 0 le_rfl)
  refine
    { maps_lin_to_nonlin := (mapsSolutions_iff _ _ _ _).mpr fun x hx t ht ↦ by
        have hlin := ((mapsSolutions_iff _ _ _ _).mp hEq.maps_lin_to_nonlin) x hx t ht
        refine (hlin.add (hy0_deriv t ht)).congr_deriv ?_
        simp only [shiftedF_apply, map_add]; abel
      maps_nonlin_to_lin := (mapsSolutions_iff _ _ _ _).mpr fun y hy t ht ↦ by
        let z : ℝ → Vec n := fun s ↦ y s - y0 s
        have hz : ∀ s : ℝ, 0 ≤ s → HasDerivAt z (A s (z s) + shiftedF y0 f s (z s)) s :=
          fun s hs ↦ ((hy s hs).sub (hy0_deriv s hs)).congr_deriv (by
            simp only [z, shiftedF_apply, map_sub, add_sub_cancel]; abel)
        simpa [z] using ((mapsSolutions_iff _ _ _ _).mp hEq.maps_nonlin_to_lin) z hz t ht
      uniform_cont_H := (isUniformInTimeContinuous_iff _).mpr fun x₀ ε hε ↦ by
        obtain ⟨δ, hδ, hspec⟩ :=
          ((isUniformInTimeContinuous_iff _).mp hEq.uniform_cont_H) x₀ ε hε
        exact ⟨δ, hδ,
          fun x hx t ht ↦ by simpa only [add_sub_add_right_eq_sub] using hspec x hx t ht⟩
      uniform_cont_G := (isUniformInTimeContinuous_iff _).mpr fun η₀ ε hε ↦ ?_
      coercive_H := (isUniformInTimeCoercive_iff _).mpr fun R ↦ ?_
      coercive_G := (isUniformInTimeCoercive_iff _).mpr fun R ↦ ?_
      spatial_homeo := (isSpatialHomeomorphismPair_iff _ _).mpr fun τ hτ ↦ ?_ }
  · have hex : ∀ u : Vec n, ∃ δu > 0, ∀ x : Vec n, ‖x - (η₀ - u)‖ < δu → ∀ t : ℝ, 0 ≤ t →
        ‖G₀ t x - G₀ t (η₀ - u)‖ < ε / 2 :=
      fun u ↦ ((isUniformInTimeContinuous_iff _).mp hEq.uniform_cont_G)
        (η₀ - u) (ε / 2) (half_pos hε)
    choose δu hδu_pos hδu_spec using hex
    obtain ⟨s, hs⟩ := (isCompact_closedBall (0 : Vec n) C).elim_finite_subcover
      (fun u ↦ Metric.ball u (δu u / 2)) (fun _ ↦ Metric.isOpen_ball)
      (fun u _ ↦ Set.mem_iUnion.mpr ⟨u, Metric.mem_ball_self (half_pos (hδu_pos u))⟩)
    have hs_ne : s.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simpa [hempty] using hs (Metric.mem_closedBall_self hC)
    let δ : ℝ := s.inf' hs_ne (fun u ↦ δu u / 2)
    refine ⟨δ, (Finset.lt_inf'_iff hs_ne).mpr fun u _ ↦ half_pos (hδu_pos u), fun η hη t ht ↦ ?_⟩
    have hy_mem : y0 t ∈ Metric.closedBall (0 : Vec n) C := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hy0C t ht
    obtain ⟨u, hu_mem, hu_ball⟩ := Set.mem_iUnion₂.mp (hs hy_mem)
    have hdu : ‖y0 t - u‖ < δu u / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hu_ball
    have hδ_le : δ ≤ δu u / 2 := Finset.inf'_le _ hu_mem
    have h1 : ‖(η₀ - y0 t) - (η₀ - u)‖ < δu u := by
      have heq : (η₀ - y0 t) - (η₀ - u) = -(y0 t - u) := by abel
      rw [heq, norm_neg]; linarith [hδu_pos u]
    have h2 : ‖(η - y0 t) - (η₀ - u)‖ < δu u := by
      have heq : (η - y0 t) - (η₀ - u) = (η - η₀) - (y0 t - u) := by abel
      rw [heq]
      calc ‖(η - η₀) - (y0 t - u)‖ ≤ ‖η - η₀‖ + ‖y0 t - u‖ := norm_sub_le _ _
        _ < δ + δu u / 2 := add_lt_add hη hdu
        _ ≤ δu u := by linarith
    calc ‖G₀ t (η - y0 t) - G₀ t (η₀ - y0 t)‖
        ≤ ‖G₀ t (η - y0 t) - G₀ t (η₀ - u)‖ + ‖G₀ t (η₀ - u) - G₀ t (η₀ - y0 t)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖G₀ t (η - y0 t) - G₀ t (η₀ - u)‖ + ‖G₀ t (η₀ - y0 t) - G₀ t (η₀ - u)‖ := by
          rw [norm_sub_rev (G₀ t (η₀ - u))]
      _ < ε / 2 + ε / 2 := add_lt_add (hδu_spec u _ h2 t ht) (hδu_spec u _ h1 t ht)
      _ = ε := add_halves ε
  · obtain ⟨M_R, hM_R⟩ := ((isUniformInTimeCoercive_iff _).mp hEq.coercive_H) (R + C)
    refine ⟨M_R, fun x hx t ht ↦ ?_⟩
    have h2 : ‖H₀ t x‖ ≤ ‖H₀ t x + y0 t‖ + ‖y0 t‖ := by
      simpa using norm_sub_le (H₀ t x + y0 t) (y0 t)
    linarith [hM_R x hx t ht, hy0C t ht]
  · obtain ⟨M_R, hM_R⟩ := ((isUniformInTimeCoercive_iff _).mp hEq.coercive_G) R
    refine ⟨M_R + C, fun η hη t ht ↦ ?_⟩
    have htr : ‖η‖ ≤ ‖η - y0 t‖ + ‖y0 t‖ := by
      simpa using norm_add_le (η - y0 t) (y0 t)
    exact hM_R (η - y0 t) (by linarith [hy0C t ht]) t ht
  · obtain ⟨hH0, hG0, hGH0, hHG0⟩ :=
      ((isSpatialHomeomorphismPair_iff _ _).mp hEq.spatial_homeo) τ hτ
    exact ⟨hH0.add continuous_const, hG0.comp (continuous_id.sub continuous_const),
      fun u ↦ by simp [hGH0 u], fun v ↦ by simp [hHG0 (v - y0 τ)]⟩

/-- Transferring an `ℝ⁺`-continuous topological equivalence from `(A, shiftedF y0 f)` back to
`(A, f)`. -/
theorem isRPlusContinuouslyTopologicallyEquivalent_of_shifted {n : ℕ} {A : ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {y0 : ℝ → Vec n} {H₀ G₀ : ℝ → Vec n → Vec n}
    (hy0_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt y0 (A t (y0 t) + f t (y0 t)) t)
    (hy0_bound : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖y0 t‖ ≤ C)
    (hEq : IsRPlusContinuouslyTopologicallyEquivalent A (shiftedF y0 f) H₀ G₀) :
    IsRPlusContinuouslyTopologicallyEquivalent A f
      (fun t ξ ↦ H₀ t ξ + y0 t) (fun t η ↦ G₀ t (η - y0 t)) := by
  have hy0_cont : ContinuousOn y0 (Ici (0 : ℝ)) := fun t ht ↦
    (hy0_deriv t ht).continuousAt.continuousWithinAt
  have hy0_prod : ContinuousOn (fun p : ℝ × Vec n ↦ y0 p.1) (Ici (0 : ℝ) ×ˢ univ) :=
    hy0_cont.comp continuous_fst.continuousOn fun p hp ↦ hp.1
  refine
    { toTopEq := isRPlusTopologicallyEquivalent_of_shifted hy0_deriv hy0_bound hEq.toTopEq
      continuousOn_H := hEq.continuousOn_H.add hy0_prod
      continuousOn_G := hEq.continuousOn_G.comp
        (continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.sub hy0_prod))
        fun p hp ↦ ⟨hp.1, mem_univ _⟩ }

/-- Transferring a `C^r`-continuous topological equivalence from `(A, shiftedF y0 f)` back to
`(A, f)`. -/
theorem isCrContinuouslyTopologicallyEquivalent_of_shifted {n : ℕ} {A : ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {y0 : ℝ → Vec n} {H₀ G₀ : ℝ → Vec n → Vec n} {r : ℕ}
    (hy0_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt y0 (A t (y0 t) + f t (y0 t)) t)
    (hy0_bound : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖y0 t‖ ≤ C)
    (hEq : IsCrContinuouslyTopologicallyEquivalent A (shiftedF y0 f) H₀ G₀ r) :
    IsCrContinuouslyTopologicallyEquivalent A f
      (fun t ξ ↦ H₀ t ξ + y0 t) (fun t η ↦ G₀ t (η - y0 t)) r := by
  have hcont_eq := isRPlusContinuouslyTopologicallyEquivalent_of_shifted hy0_deriv hy0_bound
    hEq.toContTopEq
  have hy0_cont : ContinuousOn y0 (Ici (0 : ℝ)) := fun t ht ↦
    (hy0_deriv t ht).continuousAt.continuousWithinAt
  have hy0_prod : ContinuousOn (fun p : ℝ × Vec n ↦ y0 p.1) (Ici (0 : ℝ) ×ˢ univ) :=
    hy0_cont.comp continuous_fst.continuousOn fun p hp ↦ hp.1
  refine
    { one_le_r := hEq.one_le_r
      toContTopEq := hcont_eq
      contDiff_H := fun t ht ↦ (hEq.contDiff_H t ht).add contDiff_const
      contDiff_G := fun t ht ↦ (hEq.contDiff_G t ht).comp (contDiff_id.sub contDiff_const)
      continuousOn_iteratedFDeriv_H := fun k hk ↦ ?_
      continuousOn_iteratedFDeriv_G := fun k hk ↦ ?_ }
  · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have h0 : (fun p : ℝ × Vec n ↦ iteratedFDeriv ℝ 0 (fun ξ ↦ H₀ p.1 ξ + y0 p.1) p.2) =
          fun p ↦ (continuousMultilinearCurryFin0 ℝ (Vec n) (Vec n)).symm
            (H₀ p.1 p.2 + y0 p.1) := by ext p v; simp [iteratedFDeriv_zero_apply]
      rw [h0]
      exact (continuousMultilinearCurryFin0 ℝ (Vec n) (Vec n)).symm.continuous.comp_continuousOn
        hcont_eq.continuousOn_H
    · have heq : EqOn (fun p : ℝ × Vec n ↦ iteratedFDeriv ℝ k (fun ξ ↦ H₀ p.1 ξ + y0 p.1) p.2)
          (fun p : ℝ × Vec n ↦ iteratedFDeriv ℝ k (H₀ p.1) p.2) (Ici (0 : ℝ) ×ˢ univ) :=
        fun p hp ↦ by
          have hadd := iteratedFDeriv_add_apply (x := p.2)
            ((hEq.contDiff_H p.1 hp.1).of_le (by exact_mod_cast hk)).contDiffAt
            ((contDiff_const (c := y0 p.1)).contDiffAt (x := p.2))
          have hc0 : iteratedFDeriv ℝ k (fun _ : Vec n ↦ y0 p.1) p.2 = 0 := by
            rw [iteratedFDeriv_const_of_ne hk_pos.ne']; rfl
          change iteratedFDeriv ℝ k (H₀ p.1 + fun _ ↦ y0 p.1) p.2 = _
          rw [hadd, hc0, add_zero]
      exact (hEq.continuousOn_iteratedFDeriv_H k hk).congr heq
  · have hshift : (fun p : ℝ × Vec n ↦ iteratedFDeriv ℝ k (fun η ↦ G₀ p.1 (η - y0 p.1)) p.2) =
        fun p : ℝ × Vec n ↦ iteratedFDeriv ℝ k (G₀ p.1) (p.2 - y0 p.1) := by
      funext p
      rw [iteratedFDeriv_comp_sub k (y0 p.1) p.2]
    rw [hshift]
    exact (hEq.continuousOn_iteratedFDeriv_G k hk).comp
      (continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.sub hy0_prod))
      fun p hp ↦ ⟨hp.1, mem_univ _⟩

end Papers.arxiv_2310_09936

end
