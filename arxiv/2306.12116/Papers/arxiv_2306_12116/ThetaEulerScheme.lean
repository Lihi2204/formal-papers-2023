module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqiang Lan, Qi Liu, "Mean square
   exponential stability of numerical methods for stochastic differential delay equations",
   arXiv:2306.12116v1, https://arxiv.org/abs/2306.12116. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_12116/README.md.
-/


public import Papers.arxiv_2306_12116.Defs
public import Papers.arxiv_2306_12116.ExactSolution

import PaperLib.Analysis.Variational.BrowderMinty
import TauCeti.Probability.BrownianMotion.Filtered

/-!
# Well-Definedness and Auxiliary Process for the θ-EM Method (`arXiv:2306.12116v1`)

Formalizes the well-posedness and unique solvability of the implicit `θ`-Euler–Maruyama
(`θ`-EM) scheme from Section 2 (`main.tex:115-136`), together
with the auxiliary forward process `thetaEulerAux` (`main.tex:237`), `Remark R1`
(`main.tex:220-226`), and the margin extraction lemma
`exists_changshu3_margin`.

## Formalization notes

* `main.tex:135` and `main.tex:213-218` omit either a uniform delay lower
  bound `τ(t) ≥ τ₀ ≥ Δ` or `DiagonalOneSidedLipschitz f` for unique solvability when
  `τ((k + 1)Δ) < Δ` (so `delayGridIdx τf Δ (k + 1) = k + 1`). Both hypotheses are isolated
  explicitly in `existsUnique_isThetaEulerScheme_of_delayLowerBound` and
  `existsUnique_isThetaEulerScheme_of_diagonalOneSided`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2306_12116

/-! ### 1. Well-Definedness and Unique Solvability of the θ-EM Method -/

section WellDefinedness

theorem continuous_of_assumption21 {d m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    (h21 : Assumption21 f g) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ f p.1 p.2) ∧
      ∀ l : Fin m,
        Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ g p.1 p.2 l) := by
  have hca (p₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
      ContinuousAt (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ f p.1 p.2) p₀ ∧
      ∀ l : Fin m, ContinuousAt
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ g p.1 p.2 l) p₀ := by
    let R : ℝ := max ‖p₀.1‖ ‖p₀.2‖ + 1
    obtain ⟨L, hL, hLip⟩ := assumption21_iff.mp h21 R (by positivity)
    have hnbhd {ε : ℝ} (hε : 0 < ε) {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
        (hp : dist p p₀ < min 1 (ε / (3 * L))) :
        ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ R ∧ L * (‖p.1 - p₀.1‖ + ‖p.2 - p₀.2‖) < ε := by
      have hp1 : dist p p₀ < 1 := hp.trans_le (min_le_left _ _)
      have hp2 : dist p p₀ < ε / (3 * L) := hp.trans_le (min_le_right _ _)
      rw [Prod.dist_eq, max_lt_iff] at hp1 hp2; simp_rw [dist_eq_norm] at hp1 hp2
      have h1 : ‖p.1‖ ≤ ‖p₀.1‖ + 1 :=
        (norm_le_norm_add_norm_sub' p.1 p₀.1).trans (by linarith [hp1.1])
      have h2 : ‖p.2‖ ≤ ‖p₀.2‖ + 1 :=
        (norm_le_norm_add_norm_sub' p.2 p₀.2).trans (by linarith [hp1.2])
      refine ⟨h1.trans (by linarith [le_max_left ‖p₀.1‖ ‖p₀.2‖]),
        h2.trans (by linarith [le_max_right ‖p₀.1‖ ‖p₀.2‖]), ?_⟩
      calc L * (‖p.1 - p₀.1‖ + ‖p.2 - p₀.2‖) < L * (ε / (3 * L) + ε / (3 * L)) :=
            mul_lt_mul_of_pos_left (add_lt_add hp2.1 hp2.2) hL
        _ = 2 / 3 * ε := by field_simp [hL.ne']; ring
        _ < ε := by linarith
    refine ⟨Metric.continuousAt_iff.mpr fun ε hε ↦
        ⟨min 1 (ε / (3 * L)), lt_min zero_lt_one (by positivity), fun {p} hp ↦ ?_⟩,
        fun l ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
        ⟨min 1 (ε / (3 * L)), lt_min zero_lt_one (by positivity), fun {p} hp ↦ ?_⟩⟩
    · obtain ⟨hx, hy, hlt⟩ := hnbhd hε hp
      exact (hLip p.1 p.2 p₀.1 p₀.2 hx hy ((le_max_left _ _).trans (by linarith))
        ((le_max_right _ _).trans (by linarith))).1.trans_lt hlt
    · obtain ⟨hx, hy, hlt⟩ := hnbhd hε hp
      have hsum_bd := (hLip p.1 p.2 p₀.1 p₀.2 hx hy
        ((le_max_left _ _).trans (by linarith)) ((le_max_right _ _).trans (by linarith))).2
      have hsq := sq_le_sq.mp ((Finset.single_le_sum (f :=
        fun j ↦ ‖g p.1 p.2 j - g p₀.1 p₀.2 j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ l)).trans hsum_bd)
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at hsq
      exact hsq.trans_lt hlt
  exact ⟨continuous_iff_continuousAt.mpr fun p ↦ (hca p).1,
    fun l ↦ continuous_iff_continuousAt.mpr fun p ↦ (hca p).2 l⟩

private lemma hilbert_oneSided_bijective_of_continuous {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : E → E} (hT_cont : Continuous T) {c : ℝ} (hc : 0 < c)
    (hmono : ∀ x x', c * ‖x - x'‖ ^ 2 ≤ ⟪T x - T x', x - x'⟫_ℝ) :
    Function.Bijective T ∧ ∀ x x', c * ‖x - x'‖ ≤ ‖T x - T x'‖ := by
  have hcoerc : Tendsto (fun u : E ↦ ⟪T u, u⟫_ℝ / ‖u‖) (Bornology.cobounded E) atTop := by
    rw [Filter.tendsto_atTop]; intro M
    let R : ℝ := max 1 ((M + ‖T 0‖) / c + 1)
    refine Filter.mem_of_superset (Bornology.isBounded_def.mp
      (Metric.isBounded_closedBall (x := (0 : E)) (r := R))) fun u hu ↦ ?_
    have huR : R < ‖u‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hu_pos : 0 < ‖u‖ := (zero_lt_one.trans_le (le_max_left _ _)).trans huR
    have hm0 := hmono u 0; rw [sub_zero] at hm0
    have hcs := neg_abs_le ⟪T 0, u⟫_ℝ
    have habs : |⟪T 0, u⟫_ℝ| ≤ ‖T 0‖ * ‖u‖ := abs_real_inner_le_norm (T 0) u
    have hlow : c * ‖u‖ ^ 2 - ‖T 0‖ * ‖u‖ ≤ ⟪T u, u⟫_ℝ := by
      linarith [inner_sub_left (𝕜 := ℝ) (T u) (T 0) u]
    have hc_u : M + ‖T 0‖ ≤ c * ‖u‖ :=
      ((div_lt_iff₀ hc).mp (lt_trans (lt_add_one ((M + ‖T 0‖) / c))
        ((le_max_right 1 ((M + ‖T 0‖) / c + 1)).trans_lt huR))).le.trans_eq (mul_comm _ _)
    change M ≤ ⟪T u, u⟫_ℝ / ‖u‖; rw [le_div_iff₀ hu_pos]; nlinarith
  refine ⟨NonlinearAnalysis.browder_minty_hilbert_bijective
    (fun u v w ↦ (hT_cont.comp (continuous_const.add
      (continuous_id.smul continuous_const))).inner continuous_const)
    (fun _ _ hne ↦ (mul_pos hc (sq_pos_of_pos (norm_sub_pos_iff.mpr hne))).trans_le (hmono _ _))
    hcoerc, fun x x' ↦ ?_⟩
  rcases eq_or_ne x x' with rfl | hne
  · simp
  · have hmul : c * ‖x - x'‖ * ‖x - x'‖ ≤ ‖T x - T x'‖ * ‖x - x'‖ :=
      (by ring : c * ‖x - x'‖ * ‖x - x'‖ = c * ‖x - x'‖ ^ 2).symm ▸ (hmono x x').trans
        ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
    exact le_of_mul_le_mul_right hmul (norm_sub_pos_iff.mpr hne)

/-- **Unique Solvability of the Implicit `θ`-EM Step (`main.tex:125-135`):**
Under joint continuity of `f` and one-sided Lipschitz continuity `AssumptionDanbian` with constant
`L > 0` satisfying `L * θ * Δ < 1` (`0 ≤ θ`, `0 < Δ`), the step map `x ↦ x - (θ * Δ) • f x y`
is bijective for every `y`, with jointly continuous inverse `S : E × E → E`. -/
theorem thetaEuler_step_bijective {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ f p.1 p.2))
    {L θ Δ : ℝ} (_hL : 0 < L)
    (hdb : ∀ x y x', ⟪x - x', f x y - f x' y⟫_ℝ ≤ L * ‖x - x'‖ ^ 2)
    (hθ : 0 ≤ θ) (hΔ : 0 < Δ) (hLθΔ : L * θ * Δ < 1) :
    (∀ y : EuclideanSpace ℝ (Fin d), Function.Bijective (fun x ↦ x - (θ * Δ) • f x y)) ∧
      ∃ S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ S p.1 p.2) ∧
        ∀ y z x, S y z = x ↔ x - (θ * Δ) • f x y = z := by
  let c : ℝ := 1 - L * θ * Δ
  have hc : 0 < c := sub_pos.mpr hLθΔ
  have hθΔ : 0 ≤ θ * Δ := mul_nonneg hθ hΔ.le
  let T (y x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := x - (θ * Δ) • f x y
  have hstep (y : EuclideanSpace ℝ (Fin d)) :
      Function.Bijective (T y) ∧ ∀ x x', c * ‖x - x'‖ ≤ ‖T y x - T y x'‖ := by
    refine hilbert_oneSided_bijective_of_continuous (T := T y) (by fun_prop) hc fun x x' ↦ ?_
    have hsub : T y x - T y x' = (x - x') - (θ * Δ) • (f x y - f x' y) := by
      simp only [T, smul_sub]; abel
    rw [hsub, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_smul_left]
    have hm : θ * Δ * ⟪f x y - f x' y, x - x'⟫_ℝ ≤ θ * Δ * (L * ‖x - x'‖ ^ 2) := by
      rw [real_inner_comm]; exact mul_le_mul_of_nonneg_left (hdb x y x') hθΔ
    linarith [show c * ‖x - x'‖ ^ 2 = ‖x - x'‖ ^ 2 - θ * Δ * (L * ‖x - x'‖ ^ 2) by
      dsimp [c]; ring]
  let S (y z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
    Function.surjInv (hstep y).1.2 z
  have hS_eq (y z : EuclideanSpace ℝ (Fin d)) : T y (S y z) = z :=
    Function.surjInv_eq (hstep y).1.2 z
  have hS_iff (y z x : EuclideanSpace ℝ (Fin d)) : S y z = x ↔ T y x = z :=
    ⟨fun h ↦ h ▸ hS_eq y z, fun h ↦ (hstep y).1.1 ((hS_eq y z).trans h.symm)⟩
  refine ⟨fun y ↦ (hstep y).1, S, continuous_iff_continuousAt.mpr fun ⟨y, z⟩ ↦ ?_, hS_iff⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  let η : ℝ := c * ε / (2 * (θ * Δ + 1))
  have hη : 0 < η := by positivity
  have hfy : ContinuousAt (fun y' ↦ f (S y z) y') y :=
    (hf.comp (continuous_const.prodMk continuous_id)).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hfy η hη
  refine ⟨min δ (c * ε / 2), lt_min hδ_pos (by positivity), fun {p} hp ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hp
  have hy_lt : dist p.1 y < δ := hp.1.trans_le (min_le_left _ _)
  have hz_lt : ‖p.2 - z‖ < c * ε / 2 := by
    simpa [dist_eq_norm] using hp.2.trans_le (min_le_right _ _)
  have hf_lt : ‖f (S y z) p.1 - f (S y z) y‖ < η := by
    simpa [dist_eq_norm] using hδ hy_lt
  have hLip := (hstep p.1).2 (S p.1 p.2) (S y z)
  have hT_diff : T p.1 (S p.1 p.2) - T p.1 (S y z) =
      (p.2 - z) + (θ * Δ) • (f (S y z) p.1 - f (S y z) y) := by
    rw [hS_eq p.1 p.2]
    calc p.2 - T p.1 (S y z) = (p.2 - z) + (T y (S y z) - T p.1 (S y z)) := by
          rw [hS_eq y z]; abel
      _ = (p.2 - z) + (θ * Δ) • (f (S y z) p.1 - f (S y z) y) := by
          simp only [T, smul_sub]; abel
  have hT_norm : ‖T p.1 (S p.1 p.2) - T p.1 (S y z)‖ < c * ε := by
    rw [hT_diff]
    have htri := norm_add_le (p.2 - z) ((θ * Δ) • (f (S y z) p.1 - f (S y z) y))
    rw [norm_smul, Real.norm_of_nonneg hθΔ] at htri
    have h2 : θ * Δ * ‖f (S y z) p.1 - f (S y z) y‖ < c * ε / 2 := by
      calc θ * Δ * ‖f (S y z) p.1 - f (S y z) y‖
          ≤ (θ * Δ + 1) * ‖f (S y z) p.1 - f (S y z) y‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (θ * Δ + 1) * η := mul_lt_mul_of_pos_left hf_lt (by positivity)
        _ = c * ε / 2 := by dsimp [η]; field_simp [show θ * Δ + 1 ≠ 0 by positivity]
    linarith
  change ‖S p.1 p.2 - S y z‖ < ε
  exact lt_of_mul_lt_mul_left (hLip.trans_lt hT_norm) hc.le

/-- **Diagonal Step Bijectivity:** Under `DiagonalOneSidedLipschitz` (`L_diag * θ * Δ < 1`),
the diagonal implicit map `x ↦ x - (θ * Δ) • f x x` (arising when `τ((k+1)Δ) < Δ`) is
bijective with continuous inverse. -/
theorem thetaEuler_diag_step_bijective {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ f p.1 p.2))
    {L_diag θ Δ : ℝ} (_hL : 0 < L_diag)
    (hdiag : ∀ x x', ⟪x - x', f x x - f x' x'⟫_ℝ ≤ L_diag * ‖x - x'‖ ^ 2)
    (hθ : 0 ≤ θ) (hΔ : 0 < Δ) (hLθΔ : L_diag * θ * Δ < 1) :
    Function.Bijective (fun x ↦ x - (θ * Δ) • f x x) ∧
      ∃ S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        Continuous S ∧ ∀ z x, S z = x ↔ x - (θ * Δ) • f x x = z := by
  let c : ℝ := 1 - L_diag * θ * Δ
  have hc : 0 < c := sub_pos.mpr hLθΔ
  have hθΔ : 0 ≤ θ * Δ := mul_nonneg hθ hΔ.le
  let T (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := x - (θ * Δ) • f x x
  have hstep : Function.Bijective T ∧ ∀ x x', c * ‖x - x'‖ ≤ ‖T x - T x'‖ := by
    refine hilbert_oneSided_bijective_of_continuous (T := T) (by fun_prop) hc fun x x' ↦ ?_
    have hsub : T x - T x' = (x - x') - (θ * Δ) • (f x x - f x' x') := by
      simp only [T, smul_sub]; abel
    rw [hsub, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_smul_left]
    have hm : θ * Δ * ⟪f x x - f x' x', x - x'⟫_ℝ ≤ θ * Δ * (L_diag * ‖x - x'‖ ^ 2) := by
      rw [real_inner_comm]; exact mul_le_mul_of_nonneg_left (hdiag x x') hθΔ
    linarith [show c * ‖x - x'‖ ^ 2 = ‖x - x'‖ ^ 2 - θ * Δ * (L_diag * ‖x - x'‖ ^ 2) by
      dsimp [c]; ring]
  let S (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := Function.surjInv hstep.1.2 z
  have hS_eq (z : EuclideanSpace ℝ (Fin d)) : T (S z) = z := Function.surjInv_eq hstep.1.2 z
  refine ⟨hstep.1, S, Metric.continuous_iff.mpr fun z ε hε ↦
      ⟨c * ε, mul_pos hc hε, fun z' hz' ↦ ?_⟩,
    fun z x ↦ ⟨fun h ↦ h ▸ hS_eq z, fun h ↦ hstep.1.1 ((hS_eq z).trans h.symm)⟩⟩
  have hLip := hstep.2 (S z') (S z)
  rw [hS_eq z', hS_eq z] at hLip
  rw [dist_eq_norm] at hz' ⊢
  exact lt_of_mul_lt_mul_left (hLip.trans_lt hz') hc.le

private def thetaEulerNat {d m : ℕ} {Ω : Type*}
    (B : Fin m → ℝ≥0 → Ω → ℝ) (τ : ℝ≥0) (τf : ℝ≥0 → ℝ)
    (ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d))
    (S_step : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S_diag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ Δ : ℝ) : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0 => fun ω ↦ ξ ω (clampDelayTime τ 0)
  | k + 1 => fun ω ↦
      let j := delayGridIdx τf Δ (k : ℤ)
      let j' := delayGridIdx τf Δ ((k : ℤ) + 1)
      let xk := thetaEulerNat B τ τf ξ f g S_step S_diag θ Δ k ω
      let xj :=
        if j ≤ 0 then ξ ω (clampDelayTime τ ((j : ℝ) * Δ))
        else if _hjk : j.toNat < k + 1 then
          thetaEulerNat B τ τf ξ f g S_step S_diag θ Δ j.toNat ω
        else xk
      let rhs := xk + (Δ * (1 - θ)) • f xk xj +
        ∑ l : Fin m, (B l (gridTime Δ (k + 1)) ω - B l (gridTime Δ k) ω) • g xk xj l
      if j' ≤ 0 then S_step (ξ ω (clampDelayTime τ ((j' : ℝ) * Δ))) rhs
      else if _hj'k : j'.toNat < k + 1 then
        S_step (thetaEulerNat B τ τf ξ f g S_step S_diag θ Δ j'.toNat ω) rhs
      else S_diag rhs
termination_by k => k
decreasing_by
  · exact Nat.lt_succ_self _
  · exact _hjk
  · exact _hj'k

private def thetaEulerFun {d m : ℕ} {Ω : Type*}
    (B : Fin m → ℝ≥0 → Ω → ℝ) (τ : ℝ≥0) (τf : ℝ≥0 → ℝ)
    (ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d))
    (S_step : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S_diag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ Δ : ℝ) (k : ℤ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  if k ≤ 0 then ξ ω (clampDelayTime τ ((k : ℝ) * Δ))
  else thetaEulerNat B τ τf ξ f g S_step S_diag θ Δ k.toNat ω

private lemma thetaEulerFun_nonpos {d m : ℕ} {Ω : Type*}
    (B : Fin m → ℝ≥0 → Ω → ℝ) (τ : ℝ≥0) (τf : ℝ≥0 → ℝ)
    (ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d))
    (S_step : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S_diag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ Δ : ℝ) {k : ℤ} (hk : k ≤ 0) (ω : Ω) :
    thetaEulerFun B τ τf ξ f g S_step S_diag θ Δ k ω =
      ξ ω (clampDelayTime τ ((k : ℝ) * Δ)) := by
  change (if k ≤ 0 then _ else _) = _
  exact ite_eq_left hk

private lemma thetaEulerFun_of_nat {d m : ℕ} {Ω : Type*}
    (B : Fin m → ℝ≥0 → Ω → ℝ) (τ : ℝ≥0) (τf : ℝ≥0 → ℝ)
    (ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d))
    (S_step : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S_diag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ Δ : ℝ) (k : ℕ) (ω : Ω) :
    thetaEulerFun B τ τf ξ f g S_step S_diag θ Δ (k : ℤ) ω =
      thetaEulerNat B τ τf ξ f g S_step S_diag θ Δ k ω := by
  cases k with
  | zero =>
    change (if ((0 : ℕ) : ℤ) ≤ 0 then _ else _) = _
    rw [ite_eq_left (by omega : ((0 : ℕ) : ℤ) ≤ 0)]
    simp [thetaEulerNat]
  | succ k' =>
    have hk : ¬ (((k' + 1 : ℕ) : ℤ) ≤ 0) := by omega
    change (if ((k' + 1 : ℕ) : ℤ) ≤ 0 then _ else _) = _
    rw [ite_eq_right hk]; rfl

private lemma thetaEulerFun_succ {d m : ℕ} {Ω : Type*}
    (B : Fin m → ℝ≥0 → Ω → ℝ) {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf : ∀ t, 0 ≤ τf t)
    (ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d))
    (S_step : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S_diag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (k : ℕ) (ω : Ω) :
    let X := thetaEulerFun B τ τf ξ f g S_step S_diag θ Δ
    let j := delayGridIdx τf Δ (k : ℤ)
    let j' := delayGridIdx τf Δ ((k : ℤ) + 1)
    let rhs := X (k : ℤ) ω + (Δ * (1 - θ)) • f (X (k : ℤ) ω) (X j ω) +
      ∑ l : Fin m, (B l (gridTime Δ (k + 1)) ω - B l (gridTime Δ k) ω) • g (X (k : ℤ) ω) (X j ω) l
    X ((k : ℤ) + 1) ω = if j' ≤ (k : ℤ) then S_step (X j' ω) rhs else S_diag rhs := by
  have hpos : ¬ ((k : ℤ) + 1 ≤ 0) := by omega
  have hnat_succ : ((k : ℤ) + 1).toNat = k + 1 := by omega
  have hj_le : delayGridIdx τf Δ (k : ℤ) ≤ (k : ℤ) := by
    rw [delayGridIdx_apply, Int.toNat_natCast]
    have hfl : (0 : ℤ) ≤ Int.floor (τf (gridTime Δ k) / Δ) :=
      Int.floor_nonneg.mpr (div_nonneg (hτf _) hΔ.le)
    omega
  have hj'_le : delayGridIdx τf Δ ((k : ℤ) + 1) ≤ (k : ℤ) + 1 := by
    rw [delayGridIdx_apply]
    have hfl : (0 : ℤ) ≤ Int.floor (τf (gridTime Δ ((k : ℤ) + 1).toNat) / Δ) :=
      Int.floor_nonneg.mpr (div_nonneg (hτf _) hΔ.le)
    omega
  have hxk := (thetaEulerFun_of_nat B τ τf ξ f g S_step S_diag θ Δ k ω).symm
  have hxj_branch :
      (if delayGridIdx τf Δ (k : ℤ) ≤ 0 then
        ξ ω (clampDelayTime τ ((delayGridIdx τf Δ (k : ℤ) : ℝ) * Δ))
      else if _h : (delayGridIdx τf Δ (k : ℤ)).toNat < k + 1 then
        thetaEulerNat B τ τf ξ f g S_step S_diag θ Δ (delayGridIdx τf Δ (k : ℤ)).toNat ω
      else thetaEulerNat B τ τf ξ f g S_step S_diag θ Δ k ω) =
      thetaEulerFun B τ τf ξ f g S_step S_diag θ Δ (delayGridIdx τf Δ (k : ℤ)) ω := by
    by_cases h1 : delayGridIdx τf Δ (k : ℤ) ≤ 0
    · rw [ite_eq_left h1, thetaEulerFun_nonpos B τ τf ξ f g S_step S_diag θ Δ h1 ω]
    · have h2 : (delayGridIdx τf Δ (k : ℤ)).toNat < k + 1 := by omega
      have h_eq : ((delayGridIdx τf Δ (k : ℤ)).toNat : ℤ) = delayGridIdx τf Δ (k : ℤ) := by omega
      rw [ite_eq_right h1, dite_eq_left h2,
        ← thetaEulerFun_of_nat B τ τf ξ f g S_step S_diag θ Δ _ ω, h_eq]
  change (if (k : ℤ) + 1 ≤ 0 then _ else
      thetaEulerNat B τ τf ξ f g S_step S_diag θ Δ ((k : ℤ) + 1).toNat ω) = _
  rw [ite_eq_right hpos, hnat_succ, thetaEulerNat]
  dsimp only
  simp_rw [hxj_branch, hxk]
  by_cases h1 : delayGridIdx τf Δ ((k : ℤ) + 1) ≤ 0
  · have hk1 : delayGridIdx τf Δ ((k : ℤ) + 1) ≤ (k : ℤ) := h1.trans (Int.natCast_nonneg k)
    rw [ite_eq_left h1, ite_eq_left hk1, thetaEulerFun_nonpos B τ τf ξ f g S_step S_diag θ Δ h1 ω]
  · by_cases h2 : (delayGridIdx τf Δ ((k : ℤ) + 1)).toNat < k + 1
    · have hk1 : delayGridIdx τf Δ ((k : ℤ) + 1) ≤ (k : ℤ) := by omega
      have h_eq : ((delayGridIdx τf Δ ((k : ℤ) + 1)).toNat : ℤ) =
          delayGridIdx τf Δ ((k : ℤ) + 1) := by omega
      rw [ite_eq_right h1, dite_eq_left h2, ite_eq_left hk1,
        ← thetaEulerFun_of_nat B τ τf ξ f g S_step S_diag θ Δ _ ω, h_eq]
    · have hk1 : ¬ delayGridIdx τf Δ ((k : ℤ) + 1) ≤ (k : ℤ) := by omega
      rw [ite_eq_right h1, dite_eq_right h2, ite_eq_right hk1]

private lemma isThetaEulerScheme_of_step_eq {d m : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin m → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf : BoundedDelay τ τf)
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    (hξ : BoundedInitialHistory ℱ τ ξ)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    (hf_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ f p.1 p.2))
    (hg_cont : ∀ l : Fin m,
      Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ g p.1 p.2 l))
    {θ Δ : ℝ} (hΔ : 0 < Δ) {mBar : ℕ} (hτ_eq : (τ : ℝ) = (mBar : ℝ) * Δ)
    {S_step : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hS_step_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      S_step p.1 p.2))
    (hS_step_eq : ∀ y z x, S_step y z = x ↔ x - (θ * Δ) • f x y = z)
    {S_diag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hS_diag_cont : Continuous S_diag)
    (hdiag_case : ∀ k : ℕ, delayGridIdx τf Δ ((k : ℤ) + 1) ≤ (k : ℤ) ∨
      (Function.Injective (fun x ↦ x - (θ * Δ) • f x x) ∧
        ∀ z x, S_diag z = x ↔ x - (θ * Δ) • f x x = z))
    (X : ℤ → Ω → EuclideanSpace ℝ (Fin d))
    (hX_nonpos : ∀ k : ℤ, k ≤ 0 → ∀ ω, X k ω = ξ ω (clampDelayTime τ ((k : ℝ) * Δ)))
    (hX_succ : ∀ (k : ℕ) (ω : Ω),
      let j := delayGridIdx τf Δ (k : ℤ)
      let j' := delayGridIdx τf Δ ((k : ℤ) + 1)
      let rhs := X (k : ℤ) ω + (Δ * (1 - θ)) • f (X (k : ℤ) ω) (X j ω) +
        ∑ l : Fin m, (B l (gridTime Δ (k + 1)) ω - B l (gridTime Δ k) ω) •
          g (X (k : ℤ) ω) (X j ω) l
      X ((k : ℤ) + 1) ω = if j' ≤ (k : ℤ) then S_step (X j' ω) rhs else S_diag rhs) :
    IsThetaEulerScheme ℱ B τ τf ξ f g θ Δ mBar X := by
  have hnonpos_sm (k : ℤ) :
      StronglyMeasurable[ℱ 0] (fun ω ↦ ξ ω (clampDelayTime τ ((k : ℝ) * Δ))) :=
    (continuous_eval_const (clampDelayTime τ ((k : ℝ) * Δ))).comp_stronglyMeasurable
      (boundedInitialHistory_iff.mp hξ).1
  have hsm_all : ∀ k : ℕ, StronglyMeasurable[ℱ (gridTime Δ k)] (X (k : ℤ)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero =>
        have heq : X ((0 : ℕ) : ℤ) = fun ω ↦ ξ ω (clampDelayTime τ ((0 : ℤ) * Δ)) :=
          funext fun ω ↦ hX_nonpos 0 le_rfl ω
        rw [heq, show gridTime Δ 0 = 0 by ext; simp]
        exact hnonpos_sm 0
      | succ k =>
        have hst : gridTime Δ k ≤ gridTime Δ (k + 1) := gridTime_le_succ hΔ.le k
        have hsm_at_le : ∀ r : ℤ, r ≤ (k : ℤ) → StronglyMeasurable[ℱ (gridTime Δ k)] (X r) := by
          intro r hr
          by_cases hr0 : r ≤ 0
          · have heq : X r = fun ω ↦ ξ ω (clampDelayTime τ ((r : ℝ) * Δ)) :=
              funext fun ω ↦ hX_nonpos r hr0 ω
            rw [heq]
            exact (hnonpos_sm r).mono (ℱ.mono zero_le)
          · have hr_nat : r.toNat < k + 1 := by omega
            have hr_eq : (r.toNat : ℤ) = r := by omega
            have hle_t : gridTime Δ r.toNat ≤ gridTime Δ k := by
              rw [← NNReal.coe_le_coe, coe_gridTime hΔ.le, coe_gridTime hΔ.le]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : r.toNat ≤ k)) hΔ.le
            rw [← hr_eq]
            exact (ih r.toNat hr_nat).mono (ℱ.mono hle_t)
        let j := delayGridIdx τf Δ (k : ℤ)
        let j' := delayGridIdx τf Δ ((k : ℤ) + 1)
        have hj_le : j ≤ (k : ℤ) := (delayGridIdx_bounds hτf hΔ hτ_eq k).2
        have hxk_sm : StronglyMeasurable[ℱ (gridTime Δ k)] (X (k : ℤ)) := hsm_at_le k le_rfl
        have hxj_sm : StronglyMeasurable[ℱ (gridTime Δ k)] (X j) := hsm_at_le j hj_le
        let rhs (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
          X (k : ℤ) ω + (Δ * (1 - θ)) • f (X (k : ℤ) ω) (X j ω) +
            ∑ l : Fin m, (B l (gridTime Δ (k + 1)) ω - B l (gridTime Δ k) ω) •
              g (X (k : ℤ) ω) (X j ω) l
        have hrhs_sm : StronglyMeasurable[ℱ (gridTime Δ (k + 1))] rhs := by
          have hf_sm : StronglyMeasurable[ℱ (gridTime Δ k)]
              (fun ω ↦ f (X (k : ℤ) ω) (X j ω)) :=
            hf_cont.stronglyMeasurable.comp_measurable (hxk_sm.prodMk hxj_sm).measurable
          have hg_sm (l : Fin m) : StronglyMeasurable[ℱ (gridTime Δ k)]
              (fun ω ↦ g (X (k : ℤ) ω) (X j ω) l) :=
            (hg_cont l).stronglyMeasurable.comp_measurable (hxk_sm.prodMk hxj_sm).measurable
          have hΔB_sm (l : Fin m) : StronglyMeasurable[ℱ (gridTime Δ (k + 1))]
              (fun ω ↦ B l (gridTime Δ (k + 1)) ω - B l (gridTime Δ k) ω) :=
            ((hB.coord_isFilteredPreBrownianReal l).adapted
              (gridTime Δ (k + 1))).stronglyMeasurable.sub
              (((hB.coord_isFilteredPreBrownianReal l).adapted (gridTime Δ k)).mono
                (ℱ.mono hst) le_rfl).stronglyMeasurable
          dsimp only [rhs]
          refine ((hxk_sm.mono (ℱ.mono hst)).add
            ((hf_sm.mono (ℱ.mono hst)).const_smul (Δ * (1 - θ)))).add ?_
          exact Finset.stronglyMeasurable_fun_sum Finset.univ fun l _ ↦
            (hΔB_sm l).smul ((hg_sm l).mono (ℱ.mono hst))
        by_cases hj'k : j' ≤ (k : ℤ)
        · have heq : X ((k + 1 : ℕ) : ℤ) = fun ω ↦ S_step (X j' ω) (rhs ω) := funext fun ω ↦ by
            rw [Nat.cast_add, Nat.cast_one]
            exact (hX_succ k ω).trans (ite_eq_left hj'k)
          rw [heq]
          exact hS_step_cont.stronglyMeasurable.comp_measurable
            (((hsm_at_le j' hj'k).mono (ℱ.mono hst)).prodMk hrhs_sm).measurable
        · have heq : X ((k + 1 : ℕ) : ℤ) = fun ω ↦ S_diag (rhs ω) := funext fun ω ↦ by
            rw [Nat.cast_add, Nat.cast_one]
            exact (hX_succ k ω).trans (ite_eq_right hj'k)
          rw [heq]
          exact hS_diag_cont.stronglyMeasurable.comp_measurable hrhs_sm.measurable
  refine isThetaEulerScheme_iff.mpr ⟨hsm_all, fun k _ hk0 ω ↦ hX_nonpos k hk0 ω, fun k ω ↦ ?_⟩
  let j := delayGridIdx τf Δ (k : ℤ)
  let j' := delayGridIdx τf Δ ((k : ℤ) + 1)
  let rhs := X (k : ℤ) ω + (Δ * (1 - θ)) • f (X (k : ℤ) ω) (X j ω) +
    ∑ l : Fin m, (B l (gridTime Δ (k + 1)) ω - B l (gridTime Δ k) ω) • g (X (k : ℤ) ω) (X j ω) l
  have hsucc := hX_succ k ω
  have hstep_eq : X ((k : ℤ) + 1) ω - (θ * Δ) • f (X ((k : ℤ) + 1) ω) (X j' ω) = rhs := by
    by_cases hj'k : j' ≤ (k : ℤ)
    · have hval : X ((k : ℤ) + 1) ω = S_step (X j' ω) rhs := hsucc.trans (ite_eq_left hj'k)
      exact (hS_step_eq (X j' ω) rhs _).mp hval.symm
    · have hj'_le : j' ≤ (k : ℤ) + 1 := by
        simpa only [Nat.cast_add, Nat.cast_one] using
          (delayGridIdx_bounds hτf hΔ hτ_eq (k + 1)).2
      have hj'_eq : j' = (k : ℤ) + 1 := by omega
      have hval : X ((k : ℤ) + 1) ω = S_diag rhs := hsucc.trans (ite_eq_right hj'k)
      rw [hj'_eq]
      rcases hdiag_case k with hbad | ⟨_, hS_diag_eq⟩
      · exact absurd hbad hj'k
      · exact (hS_diag_eq rhs _).mp hval.symm
  have hsmul_eq :
      Δ • ((1 - θ) • f (X (k : ℤ) ω) (X j ω) + θ • f (X ((k : ℤ) + 1) ω) (X j' ω)) =
        (Δ * (1 - θ)) • f (X (k : ℤ) ω) (X j ω) +
          (θ * Δ) • f (X ((k : ℤ) + 1) ω) (X j' ω) := by
    rw [smul_add, smul_smul, smul_smul, mul_comm θ Δ]
  calc X ((k : ℤ) + 1) ω
      = rhs + (θ * Δ) • f (X ((k : ℤ) + 1) ω) (X j' ω) := (sub_eq_iff_eq_add.mp hstep_eq)
    _ = X (k : ℤ) ω +
          Δ • ((1 - θ) • f (X (k : ℤ) ω) (X j ω) +
            θ • f (X ((k : ℤ) + 1) ω) (X j' ω)) +
          ∑ l : Fin m, (B l (gridTime Δ (k + 1)) ω - B l (gridTime Δ k) ω) •
            g (X (k : ℤ) ω) (X j ω) l := by
        dsimp [rhs]; rw [hsmul_eq]; abel

private lemma existsUnique_isThetaEulerScheme_aux {d m : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin m → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf : BoundedDelay τ τf)
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    (hξ : BoundedInitialHistory ℱ τ ξ)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    (hf_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ f p.1 p.2))
    (hg_cont : ∀ l : Fin m,
      Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ g p.1 p.2 l))
    {θ Δ : ℝ} (hΔ : 0 < Δ) {mBar : ℕ} (hτ_eq : (τ : ℝ) = (mBar : ℝ) * Δ)
    (hinj_step : ∀ y, Function.Injective (fun x ↦ x - (θ * Δ) • f x y))
    {S_step : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hS_step_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      S_step p.1 p.2))
    (hS_step_eq : ∀ y z x, S_step y z = x ↔ x - (θ * Δ) • f x y = z)
    {S_diag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hS_diag_cont : Continuous S_diag)
    (hdiag_case : ∀ k : ℕ, delayGridIdx τf Δ ((k : ℤ) + 1) ≤ (k : ℤ) ∨
      (Function.Injective (fun x ↦ x - (θ * Δ) • f x x) ∧
        ∀ z x, S_diag z = x ↔ x - (θ * Δ) • f x x = z)) :
    (∃ X, IsThetaEulerScheme ℱ B τ τf ξ f g θ Δ mBar X) ∧
      ∀ X Y, IsThetaEulerScheme ℱ B τ τf ξ f g θ Δ mBar X →
        IsThetaEulerScheme ℱ B τ τf ξ f g θ Δ mBar Y →
        ∀ k : ℤ, -(mBar : ℤ) ≤ k → ∀ ω, X k ω = Y k ω := by
  have hτ_nn : ∀ t, 0 ≤ τf t := fun t ↦ ((boundedDelay_iff.mp hτf).2 t).1
  refine ⟨⟨thetaEulerFun B τ τf ξ f g S_step S_diag θ Δ,
      isThetaEulerScheme_of_step_eq hB hτf hξ hf_cont hg_cont hΔ hτ_eq hS_step_cont hS_step_eq
        hS_diag_cont hdiag_case _
        (fun k hk ω ↦ thetaEulerFun_nonpos B τ τf ξ f g S_step S_diag θ Δ hk ω)
        (fun k ω ↦ thetaEulerFun_succ B hτ_nn ξ f g S_step S_diag θ hΔ k ω)⟩,
    fun X₁ X₂ hX₁ hX₂ ↦ ?_⟩
  have hX₁' := isThetaEulerScheme_iff.mp hX₁
  have hX₂' := isThetaEulerScheme_iff.mp hX₂
  have hnat : ∀ n : ℕ, ∀ ω, X₁ (n : ℤ) ω = X₂ (n : ℤ) ω := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro ω
      cases n with
      | zero => exact (hX₁'.2.1 0 (by omega) le_rfl ω).trans (hX₂'.2.1 0 (by omega) le_rfl ω).symm
      | succ k =>
        have hagree : ∀ r : ℤ, -(mBar : ℤ) ≤ r → r ≤ (k : ℤ) → X₁ r ω = X₂ r ω := by
          intro r hrm hrk
          by_cases hr0 : r ≤ 0
          · exact (hX₁'.2.1 r hrm hr0 ω).trans (hX₂'.2.1 r hrm hr0 ω).symm
          · have hr_nat : r.toNat < k + 1 := by omega
            have hr_eq : (r.toNat : ℤ) = r := by omega
            rw [← hr_eq]
            exact ih r.toNat hr_nat ω
        let j := delayGridIdx τf Δ (k : ℤ)
        let j' := delayGridIdx τf Δ ((k : ℤ) + 1)
        obtain ⟨hj_lo, hj_hi⟩ := delayGridIdx_bounds hτf hΔ hτ_eq k
        have hj'_bounds : -(mBar : ℤ) ≤ j' ∧ j' ≤ (k : ℤ) + 1 := by
          simpa only [Nat.cast_add, Nat.cast_one] using delayGridIdx_bounds hτf hΔ hτ_eq (k + 1)
        have hxk : X₁ (k : ℤ) ω = X₂ (k : ℤ) ω := hagree k (by omega) le_rfl
        have hxj : X₁ j ω = X₂ j ω := hagree j hj_lo hj_hi
        have heq_step {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
            (hZ : IsThetaEulerScheme ℱ B τ τf ξ f g θ Δ mBar Z) :
            Z ((k : ℤ) + 1) ω - (θ * Δ) • f (Z ((k : ℤ) + 1) ω) (Z j' ω) =
              Z (k : ℤ) ω + (Δ * (1 - θ)) • f (Z (k : ℤ) ω) (Z j ω) +
                ∑ l : Fin m, (B l (gridTime Δ (k + 1)) ω - B l (gridTime Δ k) ω) •
                  g (Z (k : ℤ) ω) (Z j ω) l := by
          have hz := (isThetaEulerScheme_iff.mp hZ).2.2 k ω
          rw [smul_add, smul_smul, smul_smul, mul_comm Δ θ] at hz
          dsimp only [j, j']
          nth_rw 1 [hz]; abel
        have hrhs_eq :
            X₁ ((k : ℤ) + 1) ω - (θ * Δ) • f (X₁ ((k : ℤ) + 1) ω) (X₁ j' ω) =
              X₂ ((k : ℤ) + 1) ω - (θ * Δ) • f (X₂ ((k : ℤ) + 1) ω) (X₂ j' ω) := by
          rw [heq_step hX₁, heq_step hX₂, hxk, hxj]
        by_cases hj'k : j' ≤ (k : ℤ)
        · have hxj' : X₁ j' ω = X₂ j' ω := hagree j' hj'_bounds.1 hj'k
          rw [hxj'] at hrhs_eq
          exact hinj_step (X₂ j' ω) hrhs_eq
        · have hj'_eq : j' = (k : ℤ) + 1 := by omega
          rw [hj'_eq] at hrhs_eq
          rcases hdiag_case k with hbad | ⟨hinj_diag, _⟩
          · exact absurd hbad hj'k
          · exact hinj_diag hrhs_eq
  intro k hk ω
  by_cases hk0 : k ≤ 0
  · exact (hX₁'.2.1 k hk hk0 ω).trans (hX₂'.2.1 k hk hk0 ω).symm
  · have hk_eq : (k.toNat : ℤ) = k := by omega
    rw [← hk_eq]; exact hnat k.toNat ω

/-- **Existence and Uniqueness of `θ`-EM under Uniform Delay Lower Bound (`main.tex:125-135`):**
When `τ₀ ≤ τf t` for all `t` and `0 < Δ ≤ τ₀`, the delayed evaluation at step `k + 1` always falls
on indices `≤ k`, so `Assumption21` and `AssumptionDanbian` (`L * θ * Δ < 1`) guarantee existence
and uniqueness (for all `k ≥ -mBar`) of the `θ`-EM scheme. -/
theorem existsUnique_isThetaEulerScheme_of_delayLowerBound {d m : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin m → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf : BoundedDelay τ τf)
    {τ₀ : ℝ} (hτ_low : ∀ t : ℝ≥0, τ₀ ≤ τf t)
    {Δ : ℝ} (hΔ : 0 < Δ) (hΔτ : Δ ≤ τ₀) {mBar : ℕ} (hτ_eq : (τ : ℝ) = (mBar : ℝ) * Δ)
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    (hξ : BoundedInitialHistory ℱ τ ξ)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    (h21 : Assumption21 f g) {L θ : ℝ} (hL : 0 < L)
    (hdb : ∀ x y x', ⟪x - x', f x y - f x' y⟫_ℝ ≤ L * ‖x - x'‖ ^ 2)
    (hθ : 0 ≤ θ) (hLθΔ : L * θ * Δ < 1) :
    (∃ X, IsThetaEulerScheme ℱ B τ τf ξ f g θ Δ mBar X) ∧
      ∀ X Y, IsThetaEulerScheme ℱ B τ τf ξ f g θ Δ mBar X →
        IsThetaEulerScheme ℱ B τ τf ξ f g θ Δ mBar Y →
        ∀ k : ℤ, -(mBar : ℤ) ≤ k → ∀ ω, X k ω = Y k ω := by
  obtain ⟨hf_cont, hg_cont⟩ := continuous_of_assumption21 h21
  obtain ⟨hbij, S_step, hS_step_cont, hS_step_eq⟩ :=
    thetaEuler_step_bijective hf_cont hL hdb hθ hΔ hLθΔ
  refine existsUnique_isThetaEulerScheme_aux hB hτf hξ hf_cont hg_cont hΔ hτ_eq
    (fun y ↦ (hbij y).1) hS_step_cont hS_step_eq (S_diag := id) continuous_id fun k ↦ Or.inl ?_
  rw [delayGridIdx_apply]
  have h1 : 1 ≤ τf (gridTime Δ ((k : ℤ) + 1).toNat) / Δ :=
    (one_le_div hΔ).mpr (hΔτ.trans (hτ_low _))
  have hfl : (1 : ℤ) ≤ Int.floor (τf (gridTime Δ ((k : ℤ) + 1).toNat) / Δ) :=
    Int.le_floor.mpr (by exact_mod_cast h1)
  omega

/-- **Existence and Uniqueness of `θ`-EM without Uniform Delay Lower Bound:** Under both
`AssumptionDanbian` (`L * θ * Δ < 1`) and `DiagonalOneSidedLipschitz` (`L_diag * θ * Δ < 1`), the
`θ`-EM scheme exists and is unique on `k ≥ -mBar` for every stepsize `Δ > 0`. -/
theorem existsUnique_isThetaEulerScheme_of_diagonalOneSided {d m : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin m → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf : BoundedDelay τ τf)
    {Δ : ℝ} (hΔ : 0 < Δ) {mBar : ℕ} (hτ_eq : (τ : ℝ) = (mBar : ℝ) * Δ)
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    (hξ : BoundedInitialHistory ℱ τ ξ)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    (h21 : Assumption21 f g) {L L_diag θ : ℝ} (hL : 0 < L)
    (hdb : ∀ x y x', ⟪x - x', f x y - f x' y⟫_ℝ ≤ L * ‖x - x'‖ ^ 2)
    (hL_diag : 0 < L_diag)
    (hdiag : ∀ x x', ⟪x - x', f x x - f x' x'⟫_ℝ ≤ L_diag * ‖x - x'‖ ^ 2)
    (hθ : 0 ≤ θ) (hLθΔ : L * θ * Δ < 1) (hL_diagθΔ : L_diag * θ * Δ < 1) :
    (∃ X, IsThetaEulerScheme ℱ B τ τf ξ f g θ Δ mBar X) ∧
      ∀ X Y, IsThetaEulerScheme ℱ B τ τf ξ f g θ Δ mBar X →
        IsThetaEulerScheme ℱ B τ τf ξ f g θ Δ mBar Y →
        ∀ k : ℤ, -(mBar : ℤ) ≤ k → ∀ ω, X k ω = Y k ω := by
  obtain ⟨hf_cont, hg_cont⟩ := continuous_of_assumption21 h21
  obtain ⟨hbij_step, S_step, hS_step_cont, hS_step_eq⟩ :=
    thetaEuler_step_bijective hf_cont hL hdb hθ hΔ hLθΔ
  obtain ⟨hbij_diag, S_diag, hS_diag_cont, hS_diag_eq⟩ :=
    thetaEuler_diag_step_bijective hf_cont hL_diag hdiag hθ hΔ hL_diagθΔ
  exact existsUnique_isThetaEulerScheme_aux hB hτf hξ hf_cont hg_cont hΔ hτ_eq
    (fun y ↦ (hbij_step y).1) hS_step_cont hS_step_eq hS_diag_cont
    fun _ ↦ Or.inr ⟨hbij_diag.1, hS_diag_eq⟩

end WellDefinedness

/-! ### 2. Auxiliary Implicit Process and Remark R1 -/

section AuxAndRemarkR1

/-- Auxiliary process `F_k := X_k - (θ * Δ) • f(X_k, X_{k - ⌊τ(kΔ)/Δ⌋})` (`main.tex:237`)
converting the implicit `θ`-EM update into a forward martingale increment. -/
def thetaEulerAux {d : ℕ} {Ω : Type*} (τf : ℝ≥0 → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ Δ : ℝ) (X : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  X (k : ℤ) ω - (θ * Δ) • f (X (k : ℤ) ω) (X (delayGridIdx τf Δ (k : ℤ)) ω)

/-- Definitional unfolding of `thetaEulerAux`. -/
theorem thetaEulerAux_def {d : ℕ} {Ω : Type*} (τf : ℝ≥0 → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ Δ : ℝ) (X : ℤ → Ω → EuclideanSpace ℝ (Fin d)) :
    thetaEulerAux τf f θ Δ X = fun (k : ℕ) (ω : Ω) ↦
      X (k : ℤ) ω - (θ * Δ) • f (X (k : ℤ) ω) (X (delayGridIdx τf Δ (k : ℤ)) ω) := by rfl

/-- Pointwise evaluation of `thetaEulerAux`. -/
@[simp]
theorem thetaEulerAux_apply {d : ℕ} {Ω : Type*} (τf : ℝ≥0 → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ Δ : ℝ) (X : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) :
    thetaEulerAux τf f θ Δ X k ω =
      X (k : ℤ) ω - (θ * Δ) • f (X (k : ℤ) ω) (X (delayGridIdx τf Δ (k : ℤ)) ω) := by rfl

/-- **Remark R1 (`main.tex:220-226`):** Under
`ComponentwiseKhasminskiiMatrix`, the strengthened criterion `ConditionChangshu3 a b ε p` forces
`a i i < 0` for all `i` and implies `ConditionChangshu a b p`. -/
theorem conditionChangshu3_implies_conditionChangshu {d m : ℕ} [NeZero d]
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    {a b : Fin d → Fin d → ℝ} (h22 : ComponentwiseKhasminskiiMatrix f g a b)
    {ε : ℝ} {p : Fin d → ℝ} (hcs3 : ConditionChangshu3 a b ε p) :
    ConditionChangshu a b p ∧ ∀ i : Fin d, a i i < 0 := by
  obtain ⟨ha_nn, hb_nn, _⟩ := componentwiseKhasminskiiMatrix_iff.mp h22
  obtain ⟨ha_ne, hε_pos, hε_lt, hp_pos, hsum_neg⟩ := conditionChangshu3_iff.mp hcs3
  let m_a : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦ |a i i|
  let M_a : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ |a i i|
  have hm_pos : 0 < m_a :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ abs_pos.mpr (ha_ne i)
  have hm_le_M : m_a ≤ M_a := by
    obtain ⟨i₀⟩ := Finset.univ_nonempty (α := Fin d)
    exact (Finset.inf'_le (fun i ↦ |a i i|) (Finset.mem_univ i₀)).trans
      (Finset.le_sup' (fun i ↦ |a i i|) (Finset.mem_univ i₀))
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos d)
  have hε_lt_one : ε < 1 := by
    have hden_pos : 0 < (d : ℝ) * M_a := mul_pos (by positivity) (hm_pos.trans_le hm_le_M)
    have hfrac_le : m_a / ((d : ℝ) * M_a) ≤ 1 :=
      (div_le_one hden_pos).mpr (hm_le_M.trans (le_mul_of_one_le_left (hm_pos.trans_le hm_le_M).le
        hd_ge))
    exact hε_lt.trans_le hfrac_le
  have ha_neg : ∀ i : Fin d, a i i < 0 := by
    intro i
    have hs1 : 0 ≤ ∑ j ∈ Finset.univ.erase i, a i j * p j :=
      Finset.sum_nonneg fun j hj ↦
        mul_nonneg (ha_nn i j (Finset.mem_erase.mp hj).1.symm) (hp_pos j).le
    have hs2 : 0 ≤ ∑ j : Fin d, b i j * p j :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hb_nn i j) (hp_pos j).le
    have hneg : ε * a i i * p i < 0 := by linarith [hsum_neg i]
    nlinarith [mul_pos hε_pos (hp_pos i)]
  refine ⟨conditionChangshu_iff.mpr ⟨hp_pos, fun i ↦ ?_⟩, ha_neg⟩
  have hsplit : ∑ j : Fin d, (a i j + b i j) * p j =
      a i i * p i + ∑ j ∈ Finset.univ.erase i, a i j * p j + ∑ j : Fin d, b i j * p j := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ a i j * p j) (Finset.mem_univ i), add_assoc]
  have hdiag : a i i * p i < ε * a i i * p i := by
    have h1 : 0 < (-a i i) * p i := mul_pos (neg_pos.mpr (ha_neg i)) (hp_pos i)
    nlinarith
  linarith [hsplit, hsum_neg i]

theorem exists_changshu3_margin {d : ℕ} [NeZero d] (a b : Fin d → Fin d → ℝ)
    {ε : ℝ} {p : Fin d → ℝ} (hcs3 : ConditionChangshu3 a b ε p) (ha_neg : ∀ i, a i i < 0)
    (τ : ℝ≥0) :
    let m_a : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦ |a i i|
    let M_a : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ |a i i|
    let ε' : ℝ := (ε * (M_a / m_a) + 1 / (d : ℝ)) / 2
    let α : ℝ := (2 * ((ε / ε') * M_a) + m_a) / 3
    let C : ℝ := ((ε / ε') * M_a + 2 * m_a) / 3
    0 < m_a ∧ m_a ≤ M_a ∧ (∀ i, a i i ≤ -m_a ∧ -M_a ≤ a i i) ∧
      0 < ε' ∧ (d : ℝ) * ε' < 1 ∧ (ε / ε') * M_a < α ∧ α < C ∧ C < m_a ∧
      ∃ β εtilde : ℝ, 0 < β ∧ β < α ∧ 0 < εtilde ∧
        (∀ i : Fin d, (-ε' * β - ε * a i i) < ε' * (α - β)) ∧
        ∀ i : Fin d, ε * a i i * p i + ∑ j ∈ Finset.univ.erase i, (a i j + εtilde) * p j +
          ∑ j : Fin d, Real.exp (β * (τ : ℝ)) * (b i j + εtilde) * p j ≤ -ε' * β * p i := by
  obtain ⟨ha_ne, hε_pos, hε_lt, hp_pos, hsum_neg⟩ := conditionChangshu3_iff.mp hcs3
  let m_a : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦ |a i i|
  let M_a : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ |a i i|
  have hm_pos : 0 < m_a :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ abs_pos.mpr (ha_ne i)
  have hm_le_M : m_a ≤ M_a := by
    obtain ⟨i₀⟩ := Finset.univ_nonempty (α := Fin d)
    exact (Finset.inf'_le (fun i ↦ |a i i|) (Finset.mem_univ i₀)).trans
      (Finset.le_sup' (fun i ↦ |a i i|) (Finset.mem_univ i₀))
  have hM_pos : 0 < M_a := hm_pos.trans_le hm_le_M
  have ha_bounds (i : Fin d) : a i i ≤ -m_a ∧ -M_a ≤ a i i := by
    have habs : |a i i| = -a i i := abs_of_neg (ha_neg i)
    have h1 := Finset.inf'_le (fun j ↦ |a j j|) (Finset.mem_univ i)
    have h2 := Finset.le_sup' (fun j ↦ |a j j|) (Finset.mem_univ i)
    rw [habs] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast NeZero.pos d
  have hε_ratio : ε * (M_a / m_a) < 1 / (d : ℝ) := by
    have h1 := mul_lt_mul_of_pos_right hε_lt (div_pos hM_pos hm_pos)
    have h2 : m_a / ((d : ℝ) * M_a) * (M_a / m_a) = 1 / (d : ℝ) := by
      field_simp [hm_pos.ne', hM_pos.ne', hd_pos.ne']
    rwa [h2] at h1
  let ε' : ℝ := (ε * (M_a / m_a) + 1 / (d : ℝ)) / 2
  have hε'_pos : 0 < ε' := by dsimp [ε']; positivity
  have hε'_lt : (d : ℝ) * ε' < 1 := by
    have h1 : ε' < 1 / (d : ℝ) := by dsimp [ε']; linarith
    rwa [lt_div_iff₀' hd_pos] at h1
  have hε_gap : (ε / ε') * M_a < m_a := by
    have h1 : ε * (M_a / m_a) < ε' := by dsimp [ε']; linarith
    have h2 : ε * M_a < ε' * m_a := by
      rwa [mul_div_assoc', div_lt_iff₀ hm_pos] at h1
    rw [div_mul_eq_mul_div, div_lt_iff₀ hε'_pos]
    linarith
  let α : ℝ := (2 * ((ε / ε') * M_a) + m_a) / 3
  let C : ℝ := ((ε / ε') * M_a + 2 * m_a) / 3
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_lo : (ε / ε') * M_a < α := by dsimp [α]; linarith
  have hαC : α < C := by dsimp [α, C]; linarith
  have hCm : C < m_a := by dsimp [C]; linarith
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦
    -(ε * a i i * p i + ∑ j ∈ Finset.univ.erase i, a i j * p j + ∑ j : Fin d, b i j * p j)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ by
    linarith [hsum_neg i]
  have hδ_le (i : Fin d) :
      ε * a i i * p i + ∑ j ∈ Finset.univ.erase i, a i j * p j + ∑ j : Fin d, b i j * p j ≤
        -δ := by
    linarith [Finset.inf'_le (fun r ↦ -(ε * a r r * p r +
      ∑ j ∈ Finset.univ.erase r, a r j * p j + ∑ j : Fin d, b r j * p j)) (Finset.mem_univ i)]
  let P_max : ℝ := Finset.univ.sup' Finset.univ_nonempty p
  let B_sum : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j : Fin d, b i j * p j)
  let S_p : ℝ := ∑ j : Fin d, p j
  have hS_p_pos : 0 < S_p := Finset.sum_pos (fun j _ ↦ hp_pos j) Finset.univ_nonempty
  let φ (t : ℝ) : ℝ := (Real.exp (t * (τ : ℝ)) - 1) * B_sum + t * (ε' * P_max)
  have hφ_cont : Continuous φ := by dsimp [φ]; fun_prop
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp
    ((hφ_cont.continuousAt (x := 0)).preimage_mem_nhds
      (Iio_mem_nhds (show φ 0 < δ / 2 by simpa [φ] using half_pos hδ_pos)))
  let β : ℝ := min (α / 2) (r / 2)
  have hβ_pos : 0 < β := lt_min (half_pos hα_pos) (half_pos hr_pos)
  have hβ_lt_α : β < α := (min_le_left _ _).trans_lt (half_lt_self hα_pos)
  have hφβ : φ β < δ / 2 := hr_ball (show β ∈ Metric.ball 0 r by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hβ_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hr_pos))
  let εtilde : ℝ := δ / (2 * (1 + Real.exp (β * (τ : ℝ))) * S_p)
  refine ⟨hm_pos, hm_le_M, ha_bounds, hε'_pos, hε'_lt, hα_lo, hαC, hCm,
    β, εtilde, hβ_pos, hβ_lt_α, by positivity, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hM_lt : ε * M_a < ε' * α := by
      have h1 := mul_lt_mul_of_pos_left hα_lo hε'_pos
      rw [← mul_assoc, mul_div_cancel₀ _ hε'_pos.ne'] at h1
      exact h1
    have ha_le : -a i i ≤ M_a := by linarith [(ha_bounds i).2]
    have h2 : ε * (-a i i) ≤ ε * M_a := mul_le_mul_of_nonneg_left ha_le hε_pos.le
    have hsub : ε' * (α - β) = ε' * α - ε' * β := by ring
    change (-ε' * β - ε * a i i) < ε' * (α - β)
    linarith
  · have hεt_eq : εtilde * (1 + Real.exp (β * (τ : ℝ))) * S_p = δ / 2 := by
      dsimp [εtilde]
      have hne : (1 + Real.exp (β * (τ : ℝ))) * S_p ≠ 0 := by positivity
      field_simp [hne]
    have hS_er (r : Fin d) : ∑ j ∈ Finset.univ.erase r, p j ≤ S_p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset r Finset.univ)
        fun j _ _ ↦ (hp_pos j).le
    have hexp_nn : 0 ≤ Real.exp (β * (τ : ℝ)) - 1 := by
      linarith [Real.one_le_exp (mul_nonneg hβ_pos.le τ.coe_nonneg)]
    have h1 :
        ∑ j ∈ Finset.univ.erase i, (a i j + εtilde) * p j =
          (∑ j ∈ Finset.univ.erase i, a i j * p j) + εtilde * ∑ j ∈ Finset.univ.erase i, p j := by
      simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 :
        ∑ j : Fin d, Real.exp (β * (τ : ℝ)) * (b i j + εtilde) * p j =
          Real.exp (β * (τ : ℝ)) * (∑ j : Fin d, b i j * p j) +
            Real.exp (β * (τ : ℝ)) * εtilde * S_p := by
      dsimp [S_p]; simp_rw [mul_add, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    have h3 :
        ε * a i i * p i + ∑ j ∈ Finset.univ.erase i, (a i j + εtilde) * p j +
            ∑ j : Fin d, Real.exp (β * (τ : ℝ)) * (b i j + εtilde) * p j ≤
          (ε * a i i * p i + ∑ j ∈ Finset.univ.erase i, a i j * p j +
            ∑ j : Fin d, b i j * p j) +
            (Real.exp (β * (τ : ℝ)) - 1) * (∑ j : Fin d, b i j * p j) +
            εtilde * (1 + Real.exp (β * (τ : ℝ))) * S_p := by
      rw [h1, h2]
      have hs := mul_le_mul_of_nonneg_left (hS_er i) (show 0 ≤ εtilde by positivity)
      linarith
    calc ε * a i i * p i + ∑ j ∈ Finset.univ.erase i, (a i j + εtilde) * p j +
          ∑ j : Fin d, Real.exp (β * (τ : ℝ)) * (b i j + εtilde) * p j
        ≤ -δ + (Real.exp (β * (τ : ℝ)) - 1) * B_sum + δ / 2 := by
          refine h3.trans ?_
          rw [hεt_eq]
          gcongr
          · exact hδ_le i
          · exact Finset.le_sup' (fun r ↦ ∑ j : Fin d, b r j * p j) (Finset.mem_univ i)
      _ = -δ + (φ β - β * (ε' * P_max)) + δ / 2 := by dsimp [φ]; ring
      _ ≤ -ε' * β * P_max := by linarith
      _ ≤ -ε' * β * p i := by
          have := mul_le_mul_of_nonneg_left (Finset.le_sup' p (Finset.mem_univ i))
            (mul_nonneg hε'_pos.le hβ_pos.le)
          linarith

/-- **Remark R1 (`main.tex:220-226`):** Under `Assumption21`,
`ComponentwiseKhasminskiiMatrix`, and `ConditionChangshu3`, the exact SDDE solution exists
uniquely and is mean-square exponentially stable. -/
theorem remark_r1 {d m : ℕ} [NeZero d] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ l, ∀ᵐ ω ∂P, Continuous (fun t ↦ B l t ω))
    {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf : BoundedDelay τ τf)
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    (hξ : BoundedInitialHistory ℱ τ ξ)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    (h21 : Assumption21 f g)
    {a b : Fin d → Fin d → ℝ} (h22 : ComponentwiseKhasminskiiMatrix f g a b)
    {ε : ℝ} {p : Fin d → ℝ} (hcs3 : ConditionChangshu3 a b ε p) :
    (∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
      IsStronglyPredictable ℱ X ∧ IsMultiBrownianDelaySDESolution hB τf ξ f g X) ∧
    (∀ X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
      IsMultiBrownianDelaySDESolution hB τf ξ f g X →
      IsMultiBrownianDelaySDESolution hB τf ξ f g Y →
      X ≡ᵐ[P] Y) ∧
    (∃ β : ℝ, 0 < β ∧
      ∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
        IsMultiBrownianDelaySDESolution hB τf ξ f g X → IsContinuousMSES P β X) :=
  theorem1 hB hcB hτf hξ h21 h22 (conditionChangshu3_implies_conditionChangshu h22 hcs3).1

end AuxAndRemarkR1

end Papers.arxiv_2306_12116

end
end
