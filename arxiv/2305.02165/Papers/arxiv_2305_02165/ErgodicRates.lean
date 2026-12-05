module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haihao Lu, Jinwen Yang, "On a Unified and
   Simplified Proof for the Ergodic Convergence Rates of PPM, PDHG and ADMM", arXiv:2305.02165,
   https://arxiv.org/abs/2305.02165v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
public import Papers.arxiv_2305_02165.SplittingEquiv

/-!
# Unified $\mathcal{O}(1/k)$ Ergodic Convergence Rates for PPM, PDHG, and ADMM (`arXiv:2305.02165`)

Formalizes Section 2 (`average_rate.tex`):
- Theorem 1: `unified_ergodic_rate_constrained`, `unified_ergodic_rate`,
  `unified_ergodic_rate_ereal`.
- Corollary 1 (`average_rate.tex:287-292`): `ppm_ergodic_rate`.
- Corollary 2 (`average_rate.tex:294-302`): `pdhg_ergodic_rate_ereal`,
  `pdhg_ergodic_rate_fenchelConjugate`, `pdhg_ergodic_rate_inGamma0`, `pdhg_ergodic_rate_real`,
  `pdhg_ergodic_rate_euclidean`.
- Corollary 3 (`\label{cor:admm}`, `average_rate.tex:304-315`):
  `admm_ergodic_rate_ereal`, `admm_ergodic_rate_real`, `admm_ergodic_rate_euclidean`,
  `admm_primal_bound_ereal`, `admm_primal_bound_real`, `admm_primal_bound_euclidean`.
- Remark 1 (`average_rate.tex:318-321`): `admm_primal_feasibility_residual_bound_ereal`,
  `admm_primal_feasibility_residual_bound`, `admm_primal_objective_gap_bound_ereal`,
  `admm_primal_objective_gap_bound`.
-/

public section

open Filter Set Topology PaperLib
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2305_02165

/-! ### Telescoping and Cesàro Helpers -/

section Telescoping

private lemma sum_le_half_psdNormSq_of_step {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {P : H →L[ℝ] H} (hP : Optimization.IsSelfAdjointPSD P)
    {z : ℕ → H} {w : H} {d : ℕ → ℝ} (k : ℕ)
    (hstep : ∀ i : ℕ, d i ≤
      (1 / 2 : ℝ) * Optimization.psdNormSq P (z i - w) -
        (1 / 2 : ℝ) * Optimization.psdNormSq P (z (i + 1) - w)) :
    ∑ i ∈ Finset.range k, d i ≤ (1 / 2 : ℝ) * Optimization.psdNormSq P (w - z 0) := by
  calc ∑ i ∈ Finset.range k, d i
      ≤ ∑ i ∈ Finset.range k,
          ((1 / 2 : ℝ) * Optimization.psdNormSq P (z i - w) -
            (1 / 2 : ℝ) * Optimization.psdNormSq P (z (i + 1) - w)) :=
        Finset.sum_le_sum fun i _ ↦ hstep i
    _ ≤ (1 / 2 : ℝ) * Optimization.psdNormSq P (z 0 - w) := by
        rw [Finset.sum_range_sub' (fun i ↦ (1 / 2 : ℝ) * Optimization.psdNormSq P (z i - w)) k]
        have h0 : 0 ≤ (1 / 2 : ℝ) * Optimization.psdNormSq P (z k - w) :=
          mul_nonneg (by positivity) (hP.psdNormSq_nonneg _)
        linarith
    _ = (1 / 2 : ℝ) * Optimization.psdNormSq P (w - z 0) := by
        rw [Optimization.psdNormSq_sub_comm]

private lemma isLinearMap_cesaroAvg {E : Type*} [AddCommGroup E] [Module ℝ E]
    {φ : E → ℝ} (hφ : IsLinearMap ℝ φ) (u : ℕ → E) (k : ℕ) :
    φ (Optimization.cesaroAvg u k) =
      (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, φ (u (i + 1)) := by
  have hl := Optimization.linearMap_cesaroAvg
    { toFun := φ, map_add' := hφ.map_add, map_smul' := hφ.map_smul } u k
  simpa only [LinearMap.coe_mk, AddHom.coe_mk, Optimization.cesaroAvg_eq_sum_range,
    smul_eq_mul] using hl

private lemma clm_cesaroAvg {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (L : E →L[ℝ] F) (u : ℕ → E) (k : ℕ) :
    L (Optimization.cesaroAvg u k) =
      (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, L (u (i + 1)) := by
  have hl := Optimization.linearMap_cesaroAvg L.toLinearMap u k
  simpa only [ContinuousLinearMap.coe_coe, Optimization.cesaroAvg_eq_sum_range] using hl

end Telescoping

/-! ### Theorem 1: Unified $\mathcal{O}(1/k)$ Ergodic Rate -/

section TheoremMain

variable {X Λ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ]

/-- **Theorem 1 (`\label{thm:main}`, constrained form)**: For `L` convex in `x` on `X₀` and
concave in `λ` on `Λ₀` and `P ⪰ 0`, any generic proximal sequence satisfies
`L x̄_k λ - L x λ̄_k ≤ psdNormSq P (w - z 0) / (2 * k)` for `k ≥ 1` and `w = (x, λ) ∈ X₀ × Λ₀`. -/
theorem unified_ergodic_rate_constrained {X₀ : Set X} {Λ₀ : Set Λ}
    {L : X → Λ → ℝ}
    (hL_conv : ∀ lam ∈ Λ₀, ConvexOn ℝ X₀ (fun x ↦ L x lam))
    (hL_conc : ∀ x ∈ X₀, ConcaveOn ℝ Λ₀ (fun lam ↦ L x lam))
    {P : WithLp 2 (X × Λ) →L[ℝ] WithLp 2 (X × Λ)}
    (hP : Optimization.IsSelfAdjointPSD P)
    {z : ℕ → WithLp 2 (X × Λ)}
    (hz : IsGenericProxIter P (Optimization.constrainedSaddleSubdiff X₀ Λ₀ L) z)
    {k : ℕ} (hk : 1 ≤ k) {w : WithLp 2 (X × Λ)}
    (hx : w.ofLp.1 ∈ X₀) (hlam : w.ofLp.2 ∈ Λ₀) :
    L (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.1) k) w.ofLp.2 -
        L w.ofLp.1 (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.2) k) ≤
      Optimization.psdNormSq P (w - z 0) / (2 * (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  have hmem_iter : ∀ i : ℕ, (z (i + 1)).ofLp.1 ∈ X₀ ∧ (z (i + 1)).ofLp.2 ∈ Λ₀ :=
    fun i ↦ Optimization.mem_of_mem_constrainedSaddleSubdiff (hz i)
  have hsum := sum_le_half_psdNormSq_of_step hP k fun i ↦
    (Optimization.gap_le_inner_of_mem_constrainedSaddleSubdiff (hz i) hx hlam).trans
      (hP.inner_sub_le_half_psdNormSq (z i) (z (i + 1)) w)
  have hj_x := Optimization.convexOn_cesaroAvg_le (z := fun i ↦ (z i).ofLp.1)
    (hL_conv w.ofLp.2 hlam) hk (fun i _ ↦ (hmem_iter i).1)
  have hj_lam := Optimization.concaveOn_le_cesaroAvg (z := fun i ↦ (z i).ofLp.2)
    (hL_conc w.ofLp.1 hx) hk (fun i _ ↦ (hmem_iter i).2)
  have havg :
      L (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.1) k) w.ofLp.2 -
          L w.ofLp.1 (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.2) k) ≤
        (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k,
          (L (z (i + 1)).ofLp.1 w.ofLp.2 - L w.ofLp.1 (z (i + 1)).ofLp.2) := by
    rw [Finset.sum_sub_distrib, mul_sub]; linarith
  calc L (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.1) k) w.ofLp.2 -
        L w.ofLp.1 (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.2) k)
      ≤ (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k,
          (L (z (i + 1)).ofLp.1 w.ofLp.2 - L w.ofLp.1 (z (i + 1)).ofLp.2) := havg
    _ ≤ (k : ℝ)⁻¹ * ((1 / 2 : ℝ) * Optimization.psdNormSq P (w - z 0)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hk_pos.le)
    _ = Optimization.psdNormSq P (w - z 0) / (2 * (k : ℝ)) := by ring

/-- **Theorem 1 (`\label{thm:main}`, unconstrained form)**: Unconstrained specialization of
`unified_ergodic_rate_constrained` to `X₀ = Set.univ` and `Λ₀ = Set.univ`. -/
theorem unified_ergodic_rate {L : X → Λ → ℝ}
    (hL_conv : ∀ lam : Λ, ConvexOn ℝ Set.univ (fun x ↦ L x lam))
    (hL_conc : ∀ x : X, ConcaveOn ℝ Set.univ (fun lam ↦ L x lam))
    {P : WithLp 2 (X × Λ) →L[ℝ] WithLp 2 (X × Λ)}
    (hP : Optimization.IsSelfAdjointPSD P)
    {z : ℕ → WithLp 2 (X × Λ)}
    (hz : IsGenericProxIter P (Optimization.saddleSubdiff L) z)
    {k : ℕ} (hk : 1 ≤ k) (w : WithLp 2 (X × Λ)) :
    L (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.1) k) w.ofLp.2 -
        L w.ofLp.1 (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.2) k) ≤
      Optimization.psdNormSq P (w - z 0) / (2 * (k : ℝ)) := by
  have hz' : IsGenericProxIter P (Optimization.constrainedSaddleSubdiff Set.univ Set.univ L) z := by
    rwa [Optimization.constrainedSaddleSubdiff_univ_eq_saddleSubdiff]
  exact unified_ergodic_rate_constrained
    (fun lam _ ↦ hL_conv lam) (fun x _ ↦ hL_conc x) hP hz' hk
    (Set.mem_univ _) (Set.mem_univ _)

/-- **Theorem 1 (`\label{thm:main}`, extended-real structured form)**: For proper convex
potentials `f : X → EReal`, `h : Λ → EReal`, bilinear-affine `Φ : X → Λ → ℝ`, and `P ⪰ 0`,
generic proximal iterates satisfy the ergodic primal--dual gap bound on `dom f × dom h`. -/
theorem unified_ergodic_rate_ereal {f : X → EReal} {Φ : X → Λ → ℝ} {h : Λ → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hf_conv : Convex ℝ {q : X × ℝ | f q.1 ≤ q.2})
    (hh_bot : ∀ lam, h lam ≠ ⊥) (hh_conv : Convex ℝ {q : Λ × ℝ | h q.1 ≤ q.2})
    (hΦ_lin1 : ∀ lam, IsLinearMap ℝ (fun x ↦ Φ x lam))
    (hΦ_lin2 : ∀ x, IsLinearMap ℝ (fun lam ↦ Φ x lam))
    {P : WithLp 2 (X × Λ) →L[ℝ] WithLp 2 (X × Λ)}
    (hP : Optimization.IsSelfAdjointPSD P)
    {z : ℕ → WithLp 2 (X × Λ)}
    (hz : IsGenericProxIter P (Optimization.erealSaddleSubdiff f Φ h) z)
    {k : ℕ} (hk : 1 ≤ k) {w : WithLp 2 (X × Λ)}
    (hx : f w.ofLp.1 ≠ ⊤) (hlam : h w.ofLp.2 ≠ ⊤) :
    let xBar := Optimization.cesaroAvg (fun i ↦ (z i).ofLp.1) k
    let lamBar := Optimization.cesaroAvg (fun i ↦ (z i).ofLp.2) k
    f xBar ≠ ⊤ ∧ h lamBar ≠ ⊤ ∧
      ((f xBar).toReal + Φ xBar w.ofLp.2 - (h w.ofLp.2).toReal) -
        ((f w.ofLp.1).toReal + Φ w.ofLp.1 lamBar - (h lamBar).toReal) ≤
      Optimization.psdNormSq P (w - z 0) / (2 * (k : ℝ)) := by
  intro xBar lamBar
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  have hf_iter : ∀ i < k, f (z (i + 1)).ofLp.1 ≠ ⊤ := fun i _ ↦
    (Optimization.mem_erealSaddleSubdiff_iff.1 (hz i)).2.2.2.1
  have hh_iter : ∀ i < k, h (z (i + 1)).ofLp.2 ≠ ⊤ := fun i _ ↦
    (Optimization.mem_erealSaddleSubdiff_iff.1 (hz i)).2.1
  obtain ⟨hxBar_top, hxBar_jensen⟩ :=
    Optimization.ereal_cesaroAvg_le_of_convex_epigraph (z := fun i ↦ (z i).ofLp.1)
      hf_bot hf_conv hk hf_iter
  obtain ⟨hlamBar_top, hlamBar_jensen⟩ :=
    Optimization.ereal_cesaroAvg_le_of_convex_epigraph (z := fun i ↦ (z i).ofLp.2)
      hh_bot hh_conv hk hh_iter
  have hsum := sum_le_half_psdNormSq_of_step hP k fun i ↦
    (Optimization.toReal_erealSaddleLag_sub_le_inner (hz i) hx hlam).trans
      (hP.inner_sub_le_half_psdNormSq (z i) (z (i + 1)) w)
  have hΦ1_avg := isLinearMap_cesaroAvg (hΦ_lin1 w.ofLp.2) (fun i ↦ (z i).ofLp.1) k
  have hΦ2_avg := isLinearMap_cesaroAvg (hΦ_lin2 w.ofLp.1) (fun i ↦ (z i).ofLp.2) k
  have hconst : ∀ c : ℝ, c = (k : ℝ)⁻¹ * ∑ _i ∈ Finset.range k, c := fun c ↦ by simp [hk_pos.ne']
  have havg :
      ((f xBar).toReal + Φ xBar w.ofLp.2 - (h w.ofLp.2).toReal) -
        ((f w.ofLp.1).toReal + Φ w.ofLp.1 lamBar - (h lamBar).toReal) ≤
      (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k,
        (((f (z (i + 1)).ofLp.1).toReal + Φ (z (i + 1)).ofLp.1 w.ofLp.2 -
            (h w.ofLp.2).toReal) -
          ((f w.ofLp.1).toReal + Φ w.ofLp.1 (z (i + 1)).ofLp.2 -
            (h (z (i + 1)).ofLp.2).toReal)) := by
    conv_lhs =>
      rw [show Φ xBar w.ofLp.2 = (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, Φ (z (i + 1)).ofLp.1 w.ofLp.2
            from hΦ1_avg,
        show Φ w.ofLp.1 lamBar = (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, Φ w.ofLp.1 (z (i + 1)).ofLp.2
            from hΦ2_avg,
        hconst (h w.ofLp.2).toReal, hconst (f w.ofLp.1).toReal]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_add, mul_sub]
    linarith [hxBar_jensen, hlamBar_jensen]
  refine ⟨hxBar_top, hlamBar_top, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hk_pos.le)
  linarith [show (k : ℝ)⁻¹ * ((1 / 2 : ℝ) * Optimization.psdNormSq P (w - z 0)) =
    Optimization.psdNormSq P (w - z 0) / (2 * (k : ℝ)) by ring]

end TheoremMain

/-! ### Corollaries 1 & 2: PPM and PDHG Ergodic Rates -/

section CorollariesPpmPdhg

variable {X Λ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ]

/-- **Corollary 1 (`average_rate.tex:287-292`, PPM ergodic rate)**: For convex--concave `L` and
`η > 0`, PPM iterates satisfy `L x̄_k λ - L x λ̄_k ≤ ‖w - z 0‖^2 / (2 * η * k)` for `k ≥ 1`. -/
theorem ppm_ergodic_rate {L : X → Λ → ℝ}
    (hL_conv : ∀ lam : Λ, ConvexOn ℝ Set.univ (fun x ↦ L x lam))
    (hL_conc : ∀ x : X, ConcaveOn ℝ Set.univ (fun lam ↦ L x lam))
    {η : ℝ} (hη : 0 < η) {z : ℕ → WithLp 2 (X × Λ)}
    (hz : IsPpmIter L η z) {k : ℕ} (hk : 1 ≤ k) (w : WithLp 2 (X × Λ)) :
    L (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.1) k) w.ofLp.2 -
        L w.ofLp.1 (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.2) k) ≤
      ‖w - z 0‖ ^ 2 / (2 * η * (k : ℝ)) := by
  have hP : Optimization.IsSelfAdjointPSD
      ((1 / η) • ContinuousLinearMap.id ℝ (WithLp 2 (X × Λ))) :=
    Optimization.isSelfAdjointPSD_id.smul (by positivity)
  have hrate := unified_ergodic_rate hL_conv hL_conc hP
    (ppm_isGenericProxIter hL_conv hL_conc hη hz) hk w
  rw [Optimization.psdNormSq_def, smul_apply, ContinuousLinearMap.id_apply,
    real_inner_smul_right, real_inner_self_eq_norm_sq] at hrate
  linarith [show (1 / η) * ‖w - z 0‖ ^ 2 / (2 * (k : ℝ)) =
    ‖w - z 0‖ ^ 2 / (2 * η * (k : ℝ)) by ring]

/-- **Corollary 2 (`average_rate.tex:294-302`, PDHG ergodic rate, extended-real form)**:
For proper convex `f : X → EReal`, `gConj : Λ → EReal` and `0 < η` with `η * ‖A‖ ≤ 1`,
the PDHG iterates satisfy `L_PDHG x̄_k λ - L_PDHG x λ̄_k ≤ psdNormSq M_{1/η} (w - z 0) / (2 * k)`
for every `k ≥ 1` and `w = (x, λ) ∈ dom f × dom g*`. -/
theorem pdhg_ergodic_rate_ereal {f : X → EReal} {gConj : Λ → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {q : X × ℝ | f q.1 ≤ q.2})
    (hg_prop : VariationalAnalysis.IsProperPotential gConj)
    (hg_conv : Convex ℝ {q : Λ × ℝ | gConj q.1 ≤ q.2})
    {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X}
    (h_adj : ∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ)
    {η : ℝ} (hη : 0 < η) (hstep : η * ‖A‖ ≤ 1)
    {z : ℕ → WithLp 2 (X × Λ)} (hz : IsPdhgIter f gConj A A_adj η z)
    {k : ℕ} (hk : 1 ≤ k) {w : WithLp 2 (X × Λ)}
    (hx : f w.ofLp.1 ≠ ⊤) (hlam : gConj w.ofLp.2 ≠ ⊤) :
    let xBar := Optimization.cesaroAvg (fun i ↦ (z i).ofLp.1) k
    let lamBar := Optimization.cesaroAvg (fun i ↦ (z i).ofLp.2) k
    f xBar ≠ ⊤ ∧ gConj lamBar ≠ ⊤ ∧
      ((f xBar).toReal - ⟪w.ofLp.2, A xBar⟫_ℝ - (gConj w.ofLp.2).toReal) -
        ((f w.ofLp.1).toReal - ⟪lamBar, A w.ofLp.1⟫_ℝ - (gConj lamBar).toReal) ≤
      Optimization.psdNormSq (Optimization.symmBlockOp (1 / η) A A_adj) (w - z 0) /
        (2 * (k : ℝ)) :=
  unified_ergodic_rate_ereal hf_prop.ne_bot hf_conv hg_prop.ne_bot hg_conv
    (fun lam ↦ ⟨fun x₁ x₂ ↦ by simp [map_add, inner_add_right]; ring,
      fun c x ↦ by simp [map_smul, inner_smul_right]⟩)
    (fun x ↦ ⟨fun l₁ l₂ ↦ by simp [inner_add_left]; ring,
      fun c l ↦ by simp [inner_smul_left]⟩)
    (Optimization.isSelfAdjointPSD_symmBlockOp_inv h_adj hη hstep)
    (pdhg_isGenericProxIter hf_prop hf_conv hg_prop hg_conv h_adj hη hz) hk hx hlam

/-- **Corollary 2 (`average_rate.tex:294-302`, PDHG ergodic rate with explicit Fenchel conjugate
`g*`)**: Instantiates `pdhg_ergodic_rate_ereal` at `gConj = TauCeti.fenchelConjugate (innerₗ Λ) g`
for proper `g : Λ → EReal` whose conjugate has nonempty effective domain. -/
theorem pdhg_ergodic_rate_fenchelConjugate {f : X → EReal} {g : Λ → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {q : X × ℝ | f q.1 ≤ q.2})
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hgConj_top : ∃ lam₀, TauCeti.fenchelConjugate (innerₗ Λ) g lam₀ ≠ ⊤)
    {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X}
    (h_adj : ∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ)
    {η : ℝ} (hη : 0 < η) (hstep : η * ‖A‖ ≤ 1)
    {z : ℕ → WithLp 2 (X × Λ)}
    (hz : IsPdhgIter f (TauCeti.fenchelConjugate (innerₗ Λ) g) A A_adj η z)
    {k : ℕ} (hk : 1 ≤ k) {w : WithLp 2 (X × Λ)}
    (hx : f w.ofLp.1 ≠ ⊤) (hlam : TauCeti.fenchelConjugate (innerₗ Λ) g w.ofLp.2 ≠ ⊤) :
    let gConj := TauCeti.fenchelConjugate (innerₗ Λ) g
    let xBar := Optimization.cesaroAvg (fun i ↦ (z i).ofLp.1) k
    let lamBar := Optimization.cesaroAvg (fun i ↦ (z i).ofLp.2) k
    f xBar ≠ ⊤ ∧ gConj lamBar ≠ ⊤ ∧
      ((f xBar).toReal - ⟪w.ofLp.2, A xBar⟫_ℝ - (gConj w.ofLp.2).toReal) -
        ((f w.ofLp.1).toReal - ⟪lamBar, A w.ofLp.1⟫_ℝ - (gConj lamBar).toReal) ≤
      Optimization.psdNormSq (Optimization.symmBlockOp (1 / η) A A_adj) (w - z 0) /
        (2 * (k : ℝ)) := by
  obtain ⟨y₀, hy₀⟩ := hg_prop.exists_ne_top
  exact pdhg_ergodic_rate_ereal hf_prop hf_conv
    (VariationalAnalysis.isProperPotential_iff.2
      ⟨TauCeti.fenchelConjugate_ne_bot (innerₗ Λ) hy₀, hgConj_top⟩)
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ Λ) g) h_adj hη hstep hz hk hx hlam

/-- **Corollary 2 (`average_rate.tex:294-302`, PDHG ergodic rate in `Γ₀`)**: On complete Hilbert
spaces `X` and `Λ`, for `f ∈ Γ₀(X)` and `g ∈ Γ₀(Λ)`, PDHG with `A : X →L[ℝ] Λ` and
`A.adjoint` satisfies the `O(1/k)` ergodic rate. -/
theorem pdhg_ergodic_rate_inGamma0 [CompleteSpace X] [CompleteSpace Λ]
    {f : X → EReal} {g : Λ → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (A : X →L[ℝ] Λ) {η : ℝ} (hη : 0 < η) (hstep : η * ‖A‖ ≤ 1)
    {z : ℕ → WithLp 2 (X × Λ)}
    (hz : IsPdhgIter f (TauCeti.fenchelConjugate (innerₗ Λ) g) A A.adjoint η z)
    {k : ℕ} (hk : 1 ≤ k) {w : WithLp 2 (X × Λ)}
    (hx : f w.ofLp.1 ≠ ⊤) (hlam : TauCeti.fenchelConjugate (innerₗ Λ) g w.ofLp.2 ≠ ⊤) :
    let gConj := TauCeti.fenchelConjugate (innerₗ Λ) g
    let xBar := Optimization.cesaroAvg (fun i ↦ (z i).ofLp.1) k
    let lamBar := Optimization.cesaroAvg (fun i ↦ (z i).ofLp.2) k
    f xBar ≠ ⊤ ∧ gConj lamBar ≠ ⊤ ∧
      ((f xBar).toReal - ⟪w.ofLp.2, A xBar⟫_ℝ - (gConj w.ofLp.2).toReal) -
        ((f w.ofLp.1).toReal - ⟪lamBar, A w.ofLp.1⟫_ℝ - (gConj lamBar).toReal) ≤
      Optimization.psdNormSq (Optimization.symmBlockOp (1 / η) A A.adjoint) (w - z 0) /
        (2 * (k : ℝ)) := by
  have hgConj := VariationalAnalysis.InGamma0.fenchelConjugate hg
  exact pdhg_ergodic_rate_ereal hf.isProperPotential hf.convex_epigraph
    hgConj.isProperPotential hgConj.convex_epigraph
    (fun x lam ↦ (real_inner_comm _ _).trans
      ((ContinuousLinearMap.adjoint_inner_left A x lam).symm.trans (real_inner_comm _ _)))
    hη hstep hz hk hx hlam

/-- **Corollary 2 (`average_rate.tex:294-302`, PDHG ergodic rate, real-valued form)**. -/
theorem pdhg_ergodic_rate_real {f : X → ℝ} {gConj : Λ → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ gConj)
    {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X}
    (h_adj : ∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ)
    {η : ℝ} (hη : 0 < η) (hstep : η * ‖A‖ ≤ 1)
    {z : ℕ → WithLp 2 (X × Λ)} (hz : IsPdhgIterReal f gConj A A_adj η z)
    {k : ℕ} (hk : 1 ≤ k) (w : WithLp 2 (X × Λ)) :
    pdhgLagReal f A gConj (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.1) k) w.ofLp.2 -
        pdhgLagReal f A gConj w.ofLp.1 (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.2) k) ≤
      Optimization.psdNormSq (Optimization.symmBlockOp (1 / η) A A_adj) (w - z 0) /
        (2 * (k : ℝ)) := by
  have hL_conv : ∀ lam : Λ, ConvexOn ℝ Set.univ (fun x ↦ pdhgLagReal f A gConj x lam) := by
    intro lam
    have hlin : ConvexOn ℝ Set.univ (fun x ↦ -⟪lam, A x⟫_ℝ) :=
      (-((innerSL ℝ lam).toLinearMap.comp A.toLinearMap)).convexOn convex_univ
    convert (hf_conv.add hlin).add (convexOn_const (-gConj lam) convex_univ) using 1
    ext x; simp [pdhgLagReal_def, sub_eq_add_neg, add_assoc]
  have hL_conc : ∀ x : X, ConcaveOn ℝ Set.univ (fun lam ↦ pdhgLagReal f A gConj x lam) := by
    intro x
    have hlin : ConcaveOn ℝ Set.univ (fun lam ↦ -⟪lam, A x⟫_ℝ) := by
      convert (((innerSL ℝ (A x)).toLinearMap).convexOn convex_univ).neg using 1
      ext lam; simp [real_inner_comm]
    convert ((concaveOn_const (f x) convex_univ).add hlin).add hg_conv.neg using 1
    ext lam; simp [pdhgLagReal_def, sub_eq_add_neg, add_assoc]
  exact unified_ergodic_rate hL_conv hL_conc
    (Optimization.isSelfAdjointPSD_symmBlockOp_inv h_adj hη hstep)
    (pdhgReal_isGenericProxIter hf_conv hg_conv h_adj hη hz) hk w

/-- Euclidean matrix specialization of Corollary 2 (`average_rate.tex:294-302`). -/
theorem pdhg_ergodic_rate_euclidean {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {f : EuclideanSpace ℝ n → ℝ} {gConj : EuclideanSpace ℝ m → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ gConj)
    (A : Matrix m n ℝ) {η : ℝ} (hη : 0 < η) (hstep : η * ‖A‖ ≤ 1)
    {z : ℕ → WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ m)}
    (hz : IsPdhgIterReal f gConj A.rectToEuclideanCLM Aᵀ.rectToEuclideanCLM η z)
    {k : ℕ} (hk : 1 ≤ k) (w : WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ m)) :
    pdhgLagReal f A.rectToEuclideanCLM gConj
          (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.1) k) w.ofLp.2 -
        pdhgLagReal f A.rectToEuclideanCLM gConj w.ofLp.1
          (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.2) k) ≤
      Optimization.psdNormSq
        (Optimization.symmBlockOp (1 / η) A.rectToEuclideanCLM Aᵀ.rectToEuclideanCLM)
        (w - z 0) / (2 * (k : ℝ)) := by
  rw [← Matrix.norm_rectToEuclideanCLM] at hstep
  exact pdhg_ergodic_rate_real hf_conv hg_conv
    (Matrix.inner_rectToEuclideanCLM_eq_transpose A) hη hstep hz hk w

end CorollariesPpmPdhg

/-! ### Corollary 3 and Remark 1: ADMM Ergodic Rate and Primal Bound -/

section CorollaryAdmm

variable {X Y Λ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ]

private lemma gap_le_inner_of_mem_admmSaddleSubdiff {f : X → EReal} {g : Y → EReal}
    {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X}
    (hA_adj : ∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ)
    {B : Y →L[ℝ] Λ} {B_adj : Λ →L[ℝ] Y}
    (hB_adj : ∀ y lam, ⟪B y, lam⟫_ℝ = ⟪y, B_adj lam⟫_ℝ)
    {b : Λ} {z_next v w : WithLp 2 (Y × WithLp 2 (X × Λ))}
    (hv : v ∈ admmSaddleSubdiff f g A A_adj B B_adj b z_next)
    (hy : g w.ofLp.1 ≠ ⊤) (hx : f w.ofLp.2.ofLp.1 ≠ ⊤) :
    ((f z_next.ofLp.2.ofLp.1).toReal + (g z_next.ofLp.1).toReal -
        ⟪w.ofLp.2.ofLp.2, A z_next.ofLp.2.ofLp.1 + B z_next.ofLp.1 - b⟫_ℝ) -
      ((f w.ofLp.2.ofLp.1).toReal + (g w.ofLp.1).toReal -
        ⟪z_next.ofLp.2.ofLp.2, A w.ofLp.2.ofLp.1 + B w.ofLp.1 - b⟫_ℝ) ≤
    ⟪v, z_next - w⟫_ℝ := by
  obtain ⟨_, _, _, _, hsub_y, hsub_x, hres_eq⟩ := mem_admmSaddleSubdiff_iff.1 hv
  have hgy := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ Y) hsub_y hy
  have hfx := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ X) hsub_x hx
  rw [innerₗ_apply_apply, inner_add_right,
    real_inner_comm v.ofLp.1 (w.ofLp.1 - z_next.ofLp.1),
    ← neg_sub z_next.ofLp.1 w.ofLp.1, inner_neg_right, ← hB_adj, map_neg,
    inner_neg_left, real_inner_comm z_next.ofLp.2.ofLp.2 (B _), map_sub] at hgy
  rw [innerₗ_apply_apply, inner_add_right,
    real_inner_comm v.ofLp.2.ofLp.1 (w.ofLp.2.ofLp.1 - z_next.ofLp.2.ofLp.1),
    ← neg_sub z_next.ofLp.2.ofLp.1 w.ofLp.2.ofLp.1, inner_neg_right, ← hA_adj,
    map_neg, inner_neg_left, real_inner_comm z_next.ofLp.2.ofLp.2 (A _), map_sub] at hfx
  have hinner_tot : ⟪v, z_next - w⟫_ℝ =
      ⟪v.ofLp.1, z_next.ofLp.1 - w.ofLp.1⟫_ℝ +
      ⟪v.ofLp.2.ofLp.1, z_next.ofLp.2.ofLp.1 - w.ofLp.2.ofLp.1⟫_ℝ +
      ⟪z_next.ofLp.2.ofLp.2 - w.ofLp.2.ofLp.2,
        A z_next.ofLp.2.ofLp.1 + B z_next.ofLp.1 - b⟫_ℝ := by
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, hres_eq]
    rw [real_inner_comm (z_next.ofLp.2.ofLp.2 - w.ofLp.2.ofLp.2)]; ring
  have hlin_id :
      -⟪w.ofLp.2.ofLp.2, A z_next.ofLp.2.ofLp.1 + B z_next.ofLp.1 - b⟫_ℝ +
        ⟪z_next.ofLp.2.ofLp.2, A w.ofLp.2.ofLp.1 + B w.ofLp.1 - b⟫_ℝ +
        ⟪z_next.ofLp.2.ofLp.2, B z_next.ofLp.1 - B w.ofLp.1⟫_ℝ +
        ⟪z_next.ofLp.2.ofLp.2, A z_next.ofLp.2.ofLp.1 - A w.ofLp.2.ofLp.1⟫_ℝ =
      ⟪z_next.ofLp.2.ofLp.2 - w.ofLp.2.ofLp.2,
        A z_next.ofLp.2.ofLp.1 + B z_next.ofLp.1 - b⟫_ℝ := by
    simp only [inner_add_right, inner_sub_right, inner_sub_left]; ring
  rw [hinner_tot]; linarith

private lemma coe_isProperPotential_and_convex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    VariationalAnalysis.IsProperPotential (fun u ↦ (φ u : EReal)) ∧
      Convex ℝ {q : E × ℝ | (φ q.1 : EReal) ≤ q.2} := by
  refine ⟨VariationalAnalysis.isProperPotential_iff.2
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, ?_⟩
  convert hφ.convex_epigraph using 1
  ext ⟨q, r⟩; simp [EReal.coe_le_coe_iff]

private lemma psdNormSq_admm_wStar {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X}
    (hA_adj : ∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ) {η : ℝ} (hη : 0 < η)
    (z₀ : WithLp 2 (Y × WithLp 2 (X × Λ))) (yStar : Y) (xStar : X) (lam : Λ) :
    Optimization.psdNormSq (Optimization.admmBlockOp (Y := Y) η A A_adj)
        (WithLp.toLp 2 (yStar, WithLp.toLp 2 (xStar, lam)) - z₀) =
      ‖Real.sqrt η • A (xStar - z₀.ofLp.2.ofLp.1) -
        (Real.sqrt η)⁻¹ • (lam - z₀.ofLp.2.ofLp.2)‖ ^ 2 := by
  simpa only [WithLp.ofLp_sub, Prod.snd_sub, Prod.fst_sub, WithLp.ofLp_toLp] using
    Optimization.psdNormSq_admmBlockOp_eq (Y := Y) hη hA_adj
      (WithLp.toLp 2 (yStar, WithLp.toLp 2 (xStar, lam)) - z₀)

/-- **Corollary 3 (`\label{cor:admm}`, first inequality, extended-real form)**: For proper
convex potentials `f : X → EReal`, `g : Y → EReal` and `η > 0`, ADMM iterates satisfy
`L_ADMM(ȳ_k, x̄_k, λ) - L_ADMM(y, x, λ̄_k) ≤ psdNormSq P_{ADMM,η} (w - z 0) / (2 * k)`. -/
theorem admm_ergodic_rate_ereal {f : X → EReal} {g : Y → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {q : X × ℝ | f q.1 ≤ q.2})
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2})
    {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X} (hA_adj : ∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ)
    {B : Y →L[ℝ] Λ} {B_adj : Λ →L[ℝ] Y} (hB_adj : ∀ y lam, ⟪B y, lam⟫_ℝ = ⟪y, B_adj lam⟫_ℝ)
    (b : Λ) {η : ℝ} (hη : 0 < η) {z : ℕ → WithLp 2 (Y × WithLp 2 (X × Λ))}
    (hz : IsAdmmIter f g A A_adj B B_adj b η z) {k : ℕ} (hk : 1 ≤ k)
    {w : WithLp 2 (Y × WithLp 2 (X × Λ))} (hy : g w.ofLp.1 ≠ ⊤) (hx : f w.ofLp.2.ofLp.1 ≠ ⊤) :
    let yBar := Optimization.cesaroAvg (fun i ↦ (z i).ofLp.1) k
    let xBar := Optimization.cesaroAvg (fun i ↦ (z i).ofLp.2.ofLp.1) k
    let lamBar := Optimization.cesaroAvg (fun i ↦ (z i).ofLp.2.ofLp.2) k
    g yBar ≠ ⊤ ∧ f xBar ≠ ⊤ ∧
      ((f xBar).toReal + (g yBar).toReal - ⟪w.ofLp.2.ofLp.2, A xBar + B yBar - b⟫_ℝ) -
        ((f w.ofLp.2.ofLp.1).toReal + (g w.ofLp.1).toReal -
          ⟪lamBar, A w.ofLp.2.ofLp.1 + B w.ofLp.1 - b⟫_ℝ) ≤
      Optimization.psdNormSq (Optimization.admmBlockOp (Y := Y) η A A_adj) (w - z 0) /
        (2 * (k : ℝ)) := by
  intro yBar xBar lamBar
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  have hP := Optimization.isSelfAdjointPSD_admmBlockOp (Y := Y) hη hA_adj
  have hgen := admm_isGenericProxIter hf_prop hf_conv hg_prop hg_conv hA_adj hB_adj b hη hz
  obtain ⟨hyBar_top, hyBar_jensen⟩ :=
    Optimization.ereal_cesaroAvg_le_of_convex_epigraph (z := fun i ↦ (z i).ofLp.1)
      hg_prop.ne_bot hg_conv hk (fun i _ ↦ (mem_admmSaddleSubdiff_iff.1 (hgen i)).2.1)
  obtain ⟨hxBar_top, hxBar_jensen⟩ :=
    Optimization.ereal_cesaroAvg_le_of_convex_epigraph (z := fun i ↦ (z i).ofLp.2.ofLp.1)
      hf_prop.ne_bot hf_conv hk (fun i _ ↦ (mem_admmSaddleSubdiff_iff.1 (hgen i)).2.2.2.1)
  have hsum := sum_le_half_psdNormSq_of_step hP k fun i ↦
    (gap_le_inner_of_mem_admmSaddleSubdiff hA_adj hB_adj (hgen i) hy hx).trans
      (hP.inner_sub_le_half_psdNormSq (z i) (z (i + 1)) w)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hres_avg : ⟪w.ofLp.2.ofLp.2, A xBar + B yBar - b⟫_ℝ = (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k,
        ⟪w.ofLp.2.ofLp.2, A (z (i + 1)).ofLp.2.ofLp.1 + B (z (i + 1)).ofLp.1 - b⟫_ℝ := by
    have hb_avg : b = (k : ℝ)⁻¹ • ∑ _i ∈ Finset.range k, b := by
      rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ hk_ne, one_smul]
    conv_lhs =>
      rw [clm_cesaroAvg A (fun i ↦ (z i).ofLp.2.ofLp.1) k,
        clm_cesaroAvg B (fun i ↦ (z i).ofLp.1) k, hb_avg]
    rw [← smul_add, ← smul_sub, real_inner_smul_right, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, inner_sum]
  have hlam_avg : ⟪lamBar, A w.ofLp.2.ofLp.1 + B w.ofLp.1 - b⟫_ℝ =
      (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k,
        ⟪(z (i + 1)).ofLp.2.ofLp.2, A w.ofLp.2.ofLp.1 + B w.ofLp.1 - b⟫_ℝ := by
    simp only [lamBar, Optimization.cesaroAvg_eq_sum_range, real_inner_smul_left, sum_inner]
  have hconst : ∀ c : ℝ, c = (k : ℝ)⁻¹ * ∑ _i ∈ Finset.range k, c := fun c ↦ by simp [hk_ne]
  have havg :
      ((f xBar).toReal + (g yBar).toReal - ⟪w.ofLp.2.ofLp.2, A xBar + B yBar - b⟫_ℝ) -
        ((f w.ofLp.2.ofLp.1).toReal + (g w.ofLp.1).toReal -
          ⟪lamBar, A w.ofLp.2.ofLp.1 + B w.ofLp.1 - b⟫_ℝ) ≤
      (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k,
        (((f (z (i + 1)).ofLp.2.ofLp.1).toReal + (g (z (i + 1)).ofLp.1).toReal -
            ⟪w.ofLp.2.ofLp.2, A (z (i + 1)).ofLp.2.ofLp.1 + B (z (i + 1)).ofLp.1 - b⟫_ℝ) -
          ((f w.ofLp.2.ofLp.1).toReal + (g w.ofLp.1).toReal -
            ⟪(z (i + 1)).ofLp.2.ofLp.2, A w.ofLp.2.ofLp.1 + B w.ofLp.1 - b⟫_ℝ)) := by
    conv_lhs =>
      rw [hres_avg, hlam_avg, hconst (f w.ofLp.2.ofLp.1).toReal, hconst (g w.ofLp.1).toReal]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_add, mul_sub]
    linarith [hxBar_jensen, hyBar_jensen]
  refine ⟨hyBar_top, hxBar_top, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hk_pos.le)
  linarith [show (k : ℝ)⁻¹ * ((1 / 2 : ℝ) *
      Optimization.psdNormSq (Optimization.admmBlockOp (Y := Y) η A A_adj) (w - z 0)) =
    Optimization.psdNormSq (Optimization.admmBlockOp (Y := Y) η A A_adj) (w - z 0) /
      (2 * (k : ℝ)) by ring]

/-- **Corollary 3 (`\label{cor:admm}`, first inequality, real-valued form)**. -/
theorem admm_ergodic_rate_real {f : X → ℝ} {g : Y → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X} (hA_adj : ∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ)
    {B : Y →L[ℝ] Λ} {B_adj : Λ →L[ℝ] Y} (hB_adj : ∀ y lam, ⟪B y, lam⟫_ℝ = ⟪y, B_adj lam⟫_ℝ)
    (b : Λ) {η : ℝ} (hη : 0 < η) {z : ℕ → WithLp 2 (Y × WithLp 2 (X × Λ))}
    (hz : IsAdmmIterReal f g A A_adj B B_adj b η z)
    {k : ℕ} (hk : 1 ≤ k) (w : WithLp 2 (Y × WithLp 2 (X × Λ))) :
    admmLagReal f g A B b
          (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.1) k)
          (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.2.ofLp.1) k) w.ofLp.2.ofLp.2 -
        admmLagReal f g A B b w.ofLp.1 w.ofLp.2.ofLp.1
          (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.2.ofLp.2) k) ≤
      Optimization.psdNormSq (Optimization.admmBlockOp (Y := Y) η A A_adj) (w - z 0) /
        (2 * (k : ℝ)) := by
  obtain ⟨hf_prop, hf_epi⟩ := coe_isProperPotential_and_convex hf_conv
  obtain ⟨hg_prop, hg_epi⟩ := coe_isProperPotential_and_convex hg_conv
  have hrate := admm_ergodic_rate_ereal hf_prop hf_epi hg_prop hg_epi hA_adj hB_adj b hη
    ((isAdmmIterReal_iff_isAdmmIter_coe f g A A_adj B B_adj b η z).1 hz) hk (w := w)
    (EReal.coe_ne_top _) (EReal.coe_ne_top _)
  simpa only [EReal.toReal_coe, admmLagReal_def] using hrate.2.2

/-- Euclidean matrix specialization of Corollary 3 (`\label{cor:admm}`, first inequality) for
`A : Matrix p n ℝ`, `B : Matrix p m ℝ`, and `b : EuclideanSpace ℝ p`. -/
theorem admm_ergodic_rate_euclidean {p n m : Type*} [Fintype p] [Fintype n] [Fintype m]
    [DecidableEq p] [DecidableEq n] [DecidableEq m]
    {f : EuclideanSpace ℝ n → ℝ} {g : EuclideanSpace ℝ m → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    (A : Matrix p n ℝ) (B : Matrix p m ℝ) (b : EuclideanSpace ℝ p) {η : ℝ} (hη : 0 < η)
    {z : ℕ → WithLp 2 (EuclideanSpace ℝ m × WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ p))}
    (hz : IsAdmmIterReal f g A.rectToEuclideanCLM Aᵀ.rectToEuclideanCLM
      B.rectToEuclideanCLM Bᵀ.rectToEuclideanCLM b η z) {k : ℕ} (hk : 1 ≤ k)
    (w : WithLp 2 (EuclideanSpace ℝ m × WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ p))) :
    admmLagReal f g A.rectToEuclideanCLM B.rectToEuclideanCLM b
          (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.1) k)
          (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.2.ofLp.1) k) w.ofLp.2.ofLp.2 -
        admmLagReal f g A.rectToEuclideanCLM B.rectToEuclideanCLM b w.ofLp.1 w.ofLp.2.ofLp.1
          (Optimization.cesaroAvg (fun i ↦ (z i).ofLp.2.ofLp.2) k) ≤
      Optimization.psdNormSq
        (Optimization.admmBlockOp (Y := EuclideanSpace ℝ m) η
          A.rectToEuclideanCLM Aᵀ.rectToEuclideanCLM)
        (w - z 0) / (2 * (k : ℝ)) :=
  admm_ergodic_rate_real hf_conv hg_conv
    (Matrix.inner_rectToEuclideanCLM_eq_transpose A)
    (Matrix.inner_rectToEuclideanCLM_eq_transpose B) b hη hz hk w

/-- **Corollary 3 (`\label{cor:admm}`, equation `\eqref{eq:primal-bound}`, extended-real form)**. -/
theorem admm_primal_bound_ereal {f : X → EReal} {g : Y → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {q : X × ℝ | f q.1 ≤ q.2})
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2})
    {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X} (hA_adj : ∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ)
    {B : Y →L[ℝ] Λ} {B_adj : Λ →L[ℝ] Y} (hB_adj : ∀ y lam, ⟪B y, lam⟫_ℝ = ⟪y, B_adj lam⟫_ℝ)
    (b : Λ) {η : ℝ} (hη : 0 < η) {z : ℕ → WithLp 2 (Y × WithLp 2 (X × Λ))}
    (hz : IsAdmmIter f g A A_adj B B_adj b η z) {k : ℕ} (hk : 1 ≤ k) {xStar : X} {yStar : Y}
    (hxStar : f xStar ≠ ⊤) (hyStar : g yStar ≠ ⊤) (hfeas : A xStar + B yStar = b) (lam : Λ) :
    let yBar := Optimization.cesaroAvg (fun i ↦ (z i).ofLp.1) k
    let xBar := Optimization.cesaroAvg (fun i ↦ (z i).ofLp.2.ofLp.1) k
    let wStar := WithLp.toLp 2 (yStar, WithLp.toLp 2 (xStar, lam))
    g yBar ≠ ⊤ ∧ f xBar ≠ ⊤ ∧
      ((f xBar).toReal + (g yBar).toReal - ⟪lam, A xBar + B yBar - b⟫_ℝ) -
          ((f xStar).toReal + (g yStar).toReal) ≤
        Optimization.psdNormSq (Optimization.admmBlockOp (Y := Y) η A A_adj) (wStar - z 0) /
          (2 * (k : ℝ)) ∧
      Optimization.psdNormSq (Optimization.admmBlockOp (Y := Y) η A A_adj) (wStar - z 0) =
        ‖Real.sqrt η • A (xStar - (z 0).ofLp.2.ofLp.1) -
          (Real.sqrt η)⁻¹ • (lam - (z 0).ofLp.2.ofLp.2)‖ ^ 2 := by
  intro yBar xBar wStar
  have hrate := admm_ergodic_rate_ereal hf_prop hf_conv hg_prop hg_conv
    hA_adj hB_adj b hη hz hk (w := wStar) hyStar hxStar
  have hzero : A xStar + B yStar - b = 0 := sub_eq_zero.2 hfeas
  have hbound := hrate.2.2
  simp only [wStar, hzero, inner_zero_right, sub_zero] at hbound
  exact ⟨hrate.1, hrate.2.1, hbound, psdNormSq_admm_wStar hA_adj hη (z 0) yStar xStar lam⟩

/-- **Corollary 3 (`\label{cor:admm}`, equation `\eqref{eq:primal-bound}`, real-valued form)**. -/
theorem admm_primal_bound_real {f : X → ℝ} {g : Y → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X} (hA_adj : ∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ)
    {B : Y →L[ℝ] Λ} {B_adj : Λ →L[ℝ] Y} (hB_adj : ∀ y lam, ⟪B y, lam⟫_ℝ = ⟪y, B_adj lam⟫_ℝ)
    (b : Λ) {η : ℝ} (hη : 0 < η) {z : ℕ → WithLp 2 (Y × WithLp 2 (X × Λ))}
    (hz : IsAdmmIterReal f g A A_adj B B_adj b η z) {k : ℕ} (hk : 1 ≤ k)
    {xStar : X} {yStar : Y} (hfeas : A xStar + B yStar = b) (lam : Λ) :
    let yBar := Optimization.cesaroAvg (fun i ↦ (z i).ofLp.1) k
    let xBar := Optimization.cesaroAvg (fun i ↦ (z i).ofLp.2.ofLp.1) k
    let wStar := WithLp.toLp 2 (yStar, WithLp.toLp 2 (xStar, lam))
    f xBar + g yBar - ⟪lam, A xBar + B yBar - b⟫_ℝ - (f xStar + g yStar) ≤
      Optimization.psdNormSq (Optimization.admmBlockOp (Y := Y) η A A_adj) (wStar - z 0) /
        (2 * (k : ℝ)) := by
  intro yBar xBar wStar
  have hrate := admm_ergodic_rate_real hf_conv hg_conv hA_adj hB_adj b hη hz hk wStar
  have hzero : A xStar + B yStar - b = 0 := sub_eq_zero.2 hfeas
  simpa only [admmLagReal_def, wStar, WithLp.ofLp_toLp, hzero, inner_zero_right, sub_zero]
    using hrate

/-- Euclidean matrix specialization of Corollary 3 (`\label{cor:admm}`,
equation `\eqref{eq:primal-bound}`). -/
theorem admm_primal_bound_euclidean {p n m : Type*} [Fintype p] [Fintype n] [Fintype m]
    [DecidableEq p] [DecidableEq n] [DecidableEq m]
    {f : EuclideanSpace ℝ n → ℝ} {g : EuclideanSpace ℝ m → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    (A : Matrix p n ℝ) (B : Matrix p m ℝ) (b : EuclideanSpace ℝ p) {η : ℝ} (hη : 0 < η)
    {z : ℕ → WithLp 2 (EuclideanSpace ℝ m × WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ p))}
    (hz : IsAdmmIterReal f g A.rectToEuclideanCLM Aᵀ.rectToEuclideanCLM
      B.rectToEuclideanCLM Bᵀ.rectToEuclideanCLM b η z) {k : ℕ} (hk : 1 ≤ k)
    {xStar : EuclideanSpace ℝ n} {yStar : EuclideanSpace ℝ m}
    (hfeas : A.rectToEuclideanCLM xStar + B.rectToEuclideanCLM yStar = b)
    (lam : EuclideanSpace ℝ p) :
    let yBar := Optimization.cesaroAvg (fun i ↦ (z i).ofLp.1) k
    let xBar := Optimization.cesaroAvg (fun i ↦ (z i).ofLp.2.ofLp.1) k
    f xBar + g yBar - ⟪lam, A.rectToEuclideanCLM xBar + B.rectToEuclideanCLM yBar - b⟫_ℝ -
        (f xStar + g yStar) ≤
      ‖Real.sqrt η • A.rectToEuclideanCLM (xStar - (z 0).ofLp.2.ofLp.1) -
        (Real.sqrt η)⁻¹ • (lam - (z 0).ofLp.2.ofLp.2)‖ ^ 2 / (2 * (k : ℝ)) := by
  intro yBar xBar
  have hrate := admm_primal_bound_real hf_conv hg_conv
    (Matrix.inner_rectToEuclideanCLM_eq_transpose A)
    (Matrix.inner_rectToEuclideanCLM_eq_transpose B) b hη hz hk hfeas lam
  simpa only [psdNormSq_admm_wStar
    (Matrix.inner_rectToEuclideanCLM_eq_transpose A) hη (z 0) yStar xStar lam] using hrate

/-- **Remark 1 (`average_rate.tex:318-321`, primal feasibility residual bound,
extended-real form)**. -/
theorem admm_primal_feasibility_residual_bound_ereal {f : X → EReal} {g : Y → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {q : X × ℝ | f q.1 ≤ q.2})
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2})
    {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X} (hA_adj : ∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ)
    {B : Y →L[ℝ] Λ} {B_adj : Λ →L[ℝ] Y} (hB_adj : ∀ y lam, ⟪B y, lam⟫_ℝ = ⟪y, B_adj lam⟫_ℝ)
    (b : Λ) {η : ℝ} (hη : 0 < η) {z : ℕ → WithLp 2 (Y × WithLp 2 (X × Λ))}
    (hz : IsAdmmIter f g A A_adj B B_adj b η z) {k : ℕ} (hk : 1 ≤ k)
    {xStar : X} {yStar : Y} {lamStar : Λ} (hxStar : f xStar ≠ ⊤) (hyStar : g yStar ≠ ⊤)
    (hfeas : A xStar + B yStar = b) (hsad : ∀ (x : X) (y : Y), f x ≠ ⊤ → g y ≠ ⊤ →
      (f xStar).toReal + (g yStar).toReal ≤
        (f x).toReal + (g y).toReal - ⟪lamStar, A x + B y - b⟫_ℝ) :
    let yBar := Optimization.cesaroAvg (fun i ↦ (z i).ofLp.1) k
    let xBar := Optimization.cesaroAvg (fun i ↦ (z i).ofLp.2.ofLp.1) k
    let c₀ := ‖Real.sqrt η • A (xStar - (z 0).ofLp.2.ofLp.1) -
      (Real.sqrt η)⁻¹ • (lamStar - (z 0).ofLp.2.ofLp.2)‖
    g yBar ≠ ⊤ ∧ f xBar ≠ ⊤ ∧
      ‖A xBar + B yBar - b‖ ≤ (c₀ + (Real.sqrt η)⁻¹) ^ 2 / (2 * (k : ℝ)) := by
  intro yBar xBar c₀
  let r := A xBar + B yBar - b
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  obtain ⟨hyBar_top, hxBar_top, _, _⟩ := admm_primal_bound_ereal hf_prop hf_conv
    hg_prop hg_conv hA_adj hB_adj b hη hz hk hxStar hyStar hfeas lamStar
  refine ⟨hyBar_top, hxBar_top, ?_⟩
  by_cases hr : r = 0
  · change ‖r‖ ≤ _; rw [hr, norm_zero]; positivity
  · have hr_pos : 0 < ‖r‖ := norm_pos_iff.2 hr
    let u : Λ := (‖r‖)⁻¹ • r
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
    obtain ⟨_, _, hprimal, hpsd⟩ := admm_primal_bound_ereal hf_prop hf_conv
      hg_prop hg_conv hA_adj hB_adj b hη hz hk hxStar hyStar hfeas (lamStar - u)
    have hlin_u : ⟪lamStar - u, r⟫_ℝ = ⟪lamStar, r⟫_ℝ - ‖r‖ := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hr_pos.ne', one_mul]
    have hsplit : Real.sqrt η • A (xStar - (z 0).ofLp.2.ofLp.1) -
          (Real.sqrt η)⁻¹ • (lamStar - u - (z 0).ofLp.2.ofLp.2) =
        (Real.sqrt η • A (xStar - (z 0).ofLp.2.ofLp.1) -
          (Real.sqrt η)⁻¹ • (lamStar - (z 0).ofLp.2.ofLp.2)) + (Real.sqrt η)⁻¹ • u := by
      rw [show lamStar - u - (z 0).ofLp.2.ofLp.2 =
        (lamStar - (z 0).ofLp.2.ofLp.2) - u by abel, smul_sub]; abel
    have htri : ‖Real.sqrt η • A (xStar - (z 0).ofLp.2.ofLp.1) -
        (Real.sqrt η)⁻¹ • (lamStar - u - (z 0).ofLp.2.ofLp.2)‖ ≤ c₀ + (Real.sqrt η)⁻¹ := by
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg η)), hu_norm, mul_one]
    have hdiv := div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) htri 2)
      (show (0 : ℝ) ≤ 2 * (k : ℝ) by positivity)
    have hsad_bar := hsad xBar yBar hxBar_top hyBar_top
    change (f xBar).toReal + (g yBar).toReal - ⟪lamStar - u, r⟫_ℝ -
      ((f xStar).toReal + (g yStar).toReal) ≤ _ at hprimal
    change (f xStar).toReal + (g yStar).toReal ≤
      (f xBar).toReal + (g yBar).toReal - ⟪lamStar, r⟫_ℝ at hsad_bar
    rw [hpsd, hlin_u] at hprimal; linarith

/-- **Remark 1 (`average_rate.tex:318-321`, primal feasibility residual bound)**: At a saddle
point `(xStar, yStar, lamStar)`, choosing `lam = lamStar - r / ‖r‖` in `\eqref{eq:primal-bound}`
yields `‖A x̄_k + B ȳ_k - b‖ ≤ (c₀ + (√η)⁻¹)^2 / (2 * k)`. -/
theorem admm_primal_feasibility_residual_bound {f : X → ℝ} {g : Y → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X} (hA_adj : ∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ)
    {B : Y →L[ℝ] Λ} {B_adj : Λ →L[ℝ] Y} (hB_adj : ∀ y lam, ⟪B y, lam⟫_ℝ = ⟪y, B_adj lam⟫_ℝ)
    (b : Λ) {η : ℝ} (hη : 0 < η) {z : ℕ → WithLp 2 (Y × WithLp 2 (X × Λ))}
    (hz : IsAdmmIterReal f g A A_adj B B_adj b η z) {k : ℕ} (hk : 1 ≤ k)
    {xStar : X} {yStar : Y} {lamStar : Λ} (hfeas : A xStar + B yStar = b)
    (hsad : ∀ (x : X) (y : Y), f xStar + g yStar ≤ f x + g y - ⟪lamStar, A x + B y - b⟫_ℝ) :
    let yBar := Optimization.cesaroAvg (fun i ↦ (z i).ofLp.1) k
    let xBar := Optimization.cesaroAvg (fun i ↦ (z i).ofLp.2.ofLp.1) k
    let c₀ := ‖Real.sqrt η • A (xStar - (z 0).ofLp.2.ofLp.1) -
      (Real.sqrt η)⁻¹ • (lamStar - (z 0).ofLp.2.ofLp.2)‖
    ‖A xBar + B yBar - b‖ ≤ (c₀ + (Real.sqrt η)⁻¹) ^ 2 / (2 * (k : ℝ)) := by
  obtain ⟨hf_prop, hf_epi⟩ := coe_isProperPotential_and_convex hf_conv
  obtain ⟨hg_prop, hg_epi⟩ := coe_isProperPotential_and_convex hg_conv
  exact (admm_primal_feasibility_residual_bound_ereal hf_prop hf_epi hg_prop hg_epi
    hA_adj hB_adj b hη ((isAdmmIterReal_iff_isAdmmIter_coe f g A A_adj B B_adj b η z).1 hz)
    hk (EReal.coe_ne_top _) (EReal.coe_ne_top _) hfeas
    (fun x y _ _ ↦ by simpa only [EReal.toReal_coe] using hsad x y)).2.2

/-- **Remark 1 (`average_rate.tex:318-321`, primal objective suboptimality bound,
extended-real form)**. -/
theorem admm_primal_objective_gap_bound_ereal {f : X → EReal} {g : Y → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {q : X × ℝ | f q.1 ≤ q.2})
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2})
    {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X} (hA_adj : ∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ)
    {B : Y →L[ℝ] Λ} {B_adj : Λ →L[ℝ] Y} (hB_adj : ∀ y lam, ⟪B y, lam⟫_ℝ = ⟪y, B_adj lam⟫_ℝ)
    (b : Λ) {η : ℝ} (hη : 0 < η) {z : ℕ → WithLp 2 (Y × WithLp 2 (X × Λ))}
    (hz : IsAdmmIter f g A A_adj B B_adj b η z) {k : ℕ} (hk : 1 ≤ k)
    {xStar : X} {yStar : Y} {lamStar : Λ} (hxStar : f xStar ≠ ⊤) (hyStar : g yStar ≠ ⊤)
    (hfeas : A xStar + B yStar = b) (hsad : ∀ (x : X) (y : Y), f x ≠ ⊤ → g y ≠ ⊤ →
      (f xStar).toReal + (g yStar).toReal ≤
        (f x).toReal + (g y).toReal - ⟪lamStar, A x + B y - b⟫_ℝ) :
    let yBar := Optimization.cesaroAvg (fun i ↦ (z i).ofLp.1) k
    let xBar := Optimization.cesaroAvg (fun i ↦ (z i).ofLp.2.ofLp.1) k
    let c₀ := ‖Real.sqrt η • A (xStar - (z 0).ofLp.2.ofLp.1) -
      (Real.sqrt η)⁻¹ • (lamStar - (z 0).ofLp.2.ofLp.2)‖
    g yBar ≠ ⊤ ∧ f xBar ≠ ⊤ ∧
      |((f xBar).toReal + (g yBar).toReal) - ((f xStar).toReal + (g yStar).toReal)| ≤
        (c₀ ^ 2 + ‖lamStar‖ * (c₀ + (Real.sqrt η)⁻¹) ^ 2) / (2 * (k : ℝ)) ∧
      ((f xBar).toReal + (g yBar).toReal) - ((f xStar).toReal + (g yStar).toReal) ≤
        c₀ ^ 2 / (2 * (k : ℝ)) + ‖lamStar‖ * ((c₀ + (Real.sqrt η)⁻¹) ^ 2 / (2 * (k : ℝ))) := by
  intro yBar xBar c₀
  let r := A xBar + B yBar - b
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  obtain ⟨hyBar_top, hxBar_top, hfeas_res⟩ := admm_primal_feasibility_residual_bound_ereal
    hf_prop hf_conv hg_prop hg_conv hA_adj hB_adj b hη hz hk hxStar hyStar hfeas hsad
  obtain ⟨_, _, hprimal, hpsd⟩ := admm_primal_bound_ereal hf_prop hf_conv hg_prop hg_conv
    hA_adj hB_adj b hη hz hk hxStar hyStar hfeas lamStar
  change (f xBar).toReal + (g yBar).toReal - ⟪lamStar, r⟫_ℝ -
    ((f xStar).toReal + (g yStar).toReal) ≤ _ at hprimal
  rw [hpsd] at hprimal
  have habs_inner : |⟪lamStar, r⟫_ℝ| ≤
      ‖lamStar‖ * ((c₀ + (Real.sqrt η)⁻¹) ^ 2 / (2 * (k : ℝ))) :=
    (abs_real_inner_le_norm lamStar r).trans
      (mul_le_mul_of_nonneg_left hfeas_res (norm_nonneg _))
  obtain ⟨hneg_in, hpos_in⟩ := abs_le.1 habs_inner
  have hsad_bar := hsad xBar yBar hxBar_top hyBar_top
  change (f xStar).toReal + (g yStar).toReal ≤
    (f xBar).toReal + (g yBar).toReal - ⟪lamStar, r⟫_ℝ at hsad_bar
  have hnonneg : 0 ≤ c₀ ^ 2 / (2 * (k : ℝ)) := by positivity
  have h_upper : ((f xBar).toReal + (g yBar).toReal) -
        ((f xStar).toReal + (g yStar).toReal) ≤
      c₀ ^ 2 / (2 * (k : ℝ)) +
        ‖lamStar‖ * ((c₀ + (Real.sqrt η)⁻¹) ^ 2 / (2 * (k : ℝ))) := by linarith
  have h_eq : c₀ ^ 2 / (2 * (k : ℝ)) +
        ‖lamStar‖ * ((c₀ + (Real.sqrt η)⁻¹) ^ 2 / (2 * (k : ℝ))) =
      (c₀ ^ 2 + ‖lamStar‖ * (c₀ + (Real.sqrt η)⁻¹) ^ 2) / (2 * (k : ℝ)) := by ring
  exact ⟨hyBar_top, hxBar_top, abs_le.2 ⟨by linarith, by linarith⟩, h_upper⟩

/-- **Remark 1 (`average_rate.tex:318-321`, primal objective suboptimality bound)**: Combines
`\eqref{eq:primal-bound}` at `lamStar` with Cauchy--Schwarz and the feasibility residual bound
to bound `|(f x̄_k + g ȳ_k) - (f xStar + g yStar)|`. -/
theorem admm_primal_objective_gap_bound {f : X → ℝ} {g : Y → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X} (hA_adj : ∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ)
    {B : Y →L[ℝ] Λ} {B_adj : Λ →L[ℝ] Y} (hB_adj : ∀ y lam, ⟪B y, lam⟫_ℝ = ⟪y, B_adj lam⟫_ℝ)
    (b : Λ) {η : ℝ} (hη : 0 < η) {z : ℕ → WithLp 2 (Y × WithLp 2 (X × Λ))}
    (hz : IsAdmmIterReal f g A A_adj B B_adj b η z) {k : ℕ} (hk : 1 ≤ k)
    {xStar : X} {yStar : Y} {lamStar : Λ} (hfeas : A xStar + B yStar = b)
    (hsad : ∀ (x : X) (y : Y), f xStar + g yStar ≤ f x + g y - ⟪lamStar, A x + B y - b⟫_ℝ) :
    let yBar := Optimization.cesaroAvg (fun i ↦ (z i).ofLp.1) k
    let xBar := Optimization.cesaroAvg (fun i ↦ (z i).ofLp.2.ofLp.1) k
    let c₀ := ‖Real.sqrt η • A (xStar - (z 0).ofLp.2.ofLp.1) -
      (Real.sqrt η)⁻¹ • (lamStar - (z 0).ofLp.2.ofLp.2)‖
    |(f xBar + g yBar) - (f xStar + g yStar)| ≤
      (c₀ ^ 2 + ‖lamStar‖ * (c₀ + (Real.sqrt η)⁻¹) ^ 2) / (2 * (k : ℝ)) ∧
    (f xBar + g yBar) - (f xStar + g yStar) ≤
      c₀ ^ 2 / (2 * (k : ℝ)) + ‖lamStar‖ * ((c₀ + (Real.sqrt η)⁻¹) ^ 2 / (2 * (k : ℝ))) := by
  obtain ⟨hf_prop, hf_epi⟩ := coe_isProperPotential_and_convex hf_conv
  obtain ⟨hg_prop, hg_epi⟩ := coe_isProperPotential_and_convex hg_conv
  simpa only [EReal.toReal_coe] using
    (admm_primal_objective_gap_bound_ereal hf_prop hf_epi hg_prop hg_epi
      hA_adj hB_adj b hη ((isAdmmIterReal_iff_isAdmmIter_coe f g A A_adj B B_adj b η z).1 hz)
      hk (EReal.coe_ne_top _) (EReal.coe_ne_top _) hfeas
      (fun x y _ _ ↦ by simpa only [EReal.toReal_coe] using hsad x y)).2.2

end CorollaryAdmm

end Papers.arxiv_2305_02165
