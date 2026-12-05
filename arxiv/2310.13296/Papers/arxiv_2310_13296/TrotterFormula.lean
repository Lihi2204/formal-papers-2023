module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Physics Claire Kluber, "Trotterization in
   Quantum Theory", arXiv:2310.13296 (v1), https://arxiv.org/abs/2310.13296. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13296.UnitaryGroups
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Algebra.Module.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The Trotter Product Formula

Formalizes Section 2 (`main.tex:175-236`, Claim / Equation `(12)`) following the paper's exact
Uniform Boundedness Principle and telescoping proof (adapted from de Oliveira), with the sharp
repair adding the standard omitted hypothesis `IsSelfAdjoint (S + T)` (see
`Papers/arxiv-2310.13296/README.md#formalization-notes` and
`Papers/arxiv-2310.13296/ErrataCounterexamples.lean`).

## Main declarations

* `Papers.«arxiv-2310.13296».trotterDiffQuotient`: the difference-quotient operator
  $u_h(\xi) = h^{-1}(e^{-ihS} e^{-ihT} - e^{-ih(S+T)})\xi$ (`main.tex:190, 194`).
* `Papers.«arxiv-2310.13296».trotterDiffQuotient_decomp`: 3-term generator decomposition
  (`main.tex:194`).
* `Papers.«arxiv-2310.13296».tendsto_trotterDiffQuotient_zero`: pointwise convergence
  $\lim_{h \to 0} u_h(\xi) = 0$ for $\xi \in D(S + T)$ (`main.tex:196`).
* `Papers.«arxiv-2310.13296».exists_uniform_graph_bound_trotterDiffQuotient`: Uniform Boundedness
  Principle on the closed graph of $S + T$ (`main.tex:198`).
* `Papers.«arxiv-2310.13296».tendsto_sup_trotterDiffQuotient_orbit`: uniform vanishing
  $\lim_{h \to 0} \sup_{\lvert s \rvert \le \lvert t \rvert} \Vert u_h(\xi_s) \Vert = 0$ via
  compactness of the orbit $J_{\xi, t}$ (Eq. `(13)`, `main.tex:200-202`).
* `Papers.«arxiv-2310.13296».pow_sub_pow_eq_sum_left` and `pow_sub_pow_eq_sum_right`:
  telescoping identities for $A^n - B^n$ (`main.tex:206, 211`).
* `Papers.«arxiv-2310.13296».norm_expNegI_sub_trotterPow_le`: telescoping norm bound
  (`main.tex:215-231`).
* `Papers.«arxiv-2310.13296».trotter_product_formula_domain`: Repaired Claim / Equation `(12)`
  on $D(S + T)$ (`main.tex:177-181`).
* `Papers.«arxiv-2310.13296».trotter_product_formula_strong`: Strong operator limit
  $\mathrm{s\text{-}lim}_{n \to \infty} (e^{-i(t/n)S} e^{-i(t/n)T})^n = e^{-it(S+T)}$ on all of
  $\mathcal{H}$ (`main.tex:182-186`).
* `Papers.«arxiv-2310.13296».trotter_product_formula_bounded`: bounded self-adjoint
  specialization (no extra domain hypothesis needed).
-/

public section

namespace Papers.arxiv_2310_13296

open scoped InnerProductSpace Topology
open Filter TauCeti.Semigroups

noncomputable section

section Telescoping

/-- Telescoping identity (`main.tex:206`): in any ring,
`A^n - B^n = ∑_{j=0}^{n-1} A^j (A - B) B^{n-1-j}`. -/
theorem pow_sub_pow_eq_sum_left {R : Type*} [Ring R] (A B : R) (n : ℕ) :
    A ^ n - B ^ n = ∑ j ∈ Finset.range n, A ^ j * (A - B) * B ^ (n - 1 - j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hsplit : A ^ (n + 1) - B ^ (n + 1) =
        (A ^ n - B ^ n) * B + A ^ n * (A - B) := by
      rw [pow_succ, pow_succ]
      noncomm_ring
    rw [hsplit, ih, Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      have hjlt : j < n := Finset.mem_range.mp hj
      have hexp : n - j = (n - 1 - j) + 1 := by omega
      simp only [Nat.add_sub_cancel, hexp, pow_succ, mul_assoc]
    · simp

/-- Reversed telescoping identity (`main.tex:211`): in any ring,
`A^n - B^n = ∑_{j=0}^{n-1} B^j (A - B) A^{n-1-j}`. -/
theorem pow_sub_pow_eq_sum_right {R : Type*} [Ring R] (A B : R) (n : ℕ) :
    A ^ n - B ^ n = ∑ j ∈ Finset.range n, B ^ j * (A - B) * A ^ (n - 1 - j) := by
  have h := pow_sub_pow_eq_sum_left B A n
  have hneg : A ^ n - B ^ n = -(B ^ n - A ^ n) := by abel
  rw [hneg, h, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  noncomm_ring

end Telescoping

section TrotterProof

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The difference-quotient operator `u_h = h⁻¹ • (e^{-ihS} e^{-ihT} - e^{-ih(S+T)})` from
`main.tex:190, 194` (totalized to `0` at `h = 0` via `0⁻¹ = 0`). -/
def trotterDiffQuotient (S T : H →ₗ.[ℂ] H) (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T)
    (hST : IsSelfAdjoint (S + T)) (h : ℝ) : H →L[ℝ] H :=
  h⁻¹ • ((expNegI S hS h).comp (expNegI T hT h) - expNegI (S + T) hST h)

/-- Evaluation formula for `trotterDiffQuotient`. -/
@[simp]
theorem trotterDiffQuotient_apply (S T : H →ₗ.[ℂ] H) (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T)
    (hST : IsSelfAdjoint (S + T)) (h : ℝ) (ξ : H) :
    trotterDiffQuotient S T hS hT hST h ξ =
      h⁻¹ • (expNegI S hS h (expNegI T hT h ξ) - expNegI (S + T) hST h ξ) := by
  rw [trotterDiffQuotient]
  rfl

/-- Three-term decomposition (`main.tex:194`):
`u_h(ξ) = h⁻¹(e^{-ihS} - I)ξ + e^{-ihS} h⁻¹(e^{-ihT} - I)ξ - h⁻¹(e^{-ih(S+T)} - I)ξ`. -/
theorem trotterDiffQuotient_decomp (S T : H →ₗ.[ℂ] H) (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T)
    (hST : IsSelfAdjoint (S + T)) (h : ℝ) (ξ : H) :
    trotterDiffQuotient S T hS hT hST h ξ =
      h⁻¹ • (expNegI S hS h ξ - ξ) +
      expNegI S hS h (h⁻¹ • (expNegI T hT h ξ - ξ)) -
      h⁻¹ • (expNegI (S + T) hST h ξ - ξ) := by
  rw [trotterDiffQuotient_apply, map_smul, map_sub]
  simp only [smul_sub]
  abel

/-- Pointwise convergence (`main.tex:196`): for every `ξ ∈ D(S + T) = D(S) ∩ D(T)`,
`lim_{h → 0, h ≠ 0} u_h(ξ) = 0`. -/
theorem tendsto_trotterDiffQuotient_zero (S T : H →ₗ.[ℂ] H) (hS : IsSelfAdjoint S)
    (hT : IsSelfAdjoint T) (hST : IsSelfAdjoint (S + T)) (ξ : (S + T).domain) :
    Tendsto (fun h : ℝ => trotterDiffQuotient S T hS hT hST h (ξ : H))
      (𝓝[≠] (0 : ℝ)) (𝓝 (0 : H)) := by
  have hS_lim : Tendsto (fun h : ℝ => h⁻¹ • (expNegI S hS h (ξ : H) - (ξ : H)))
      (𝓝[≠] (0 : ℝ)) (𝓝 ((-Complex.I) • S ⟨(ξ : H), ξ.property.1⟩)) :=
    expNegI_tendsto_deriv S hS ⟨(ξ : H), ξ.property.1⟩
  have hT_lim : Tendsto (fun h : ℝ => h⁻¹ • (expNegI T hT h (ξ : H) - (ξ : H)))
      (𝓝[≠] (0 : ℝ)) (𝓝 ((-Complex.I) • T ⟨(ξ : H), ξ.property.2⟩)) :=
    expNegI_tendsto_deriv T hT ⟨(ξ : H), ξ.property.2⟩
  have hT_comp : Tendsto (fun h : ℝ => expNegI S hS h (h⁻¹ • (expNegI T hT h (ξ : H) - (ξ : H))))
      (𝓝[≠] (0 : ℝ)) (𝓝 ((-Complex.I) • T ⟨(ξ : H), ξ.property.2⟩)) := by
    have h0 : Tendsto (fun h : ℝ => h) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have h1 := (expNegI S hS).tendsto_apply h0 hT_lim
    simpa [expNegI_zero] using h1
  have hST_lim : Tendsto (fun h : ℝ => h⁻¹ • (expNegI (S + T) hST h (ξ : H) - (ξ : H)))
      (𝓝[≠] (0 : ℝ)) (𝓝 ((-Complex.I) • (S + T) ξ)) :=
    expNegI_tendsto_deriv (S + T) hST ξ
  have hsum := (hS_lim.add hT_comp).sub hST_lim
  have hzero : (-Complex.I) • S ⟨(ξ : H), ξ.property.1⟩ +
      (-Complex.I) • T ⟨(ξ : H), ξ.property.2⟩ - (-Complex.I) • (S + T) ξ = 0 := by
    have hadd : (S + T) ξ = S ⟨(ξ : H), ξ.property.1⟩ + T ⟨(ξ : H), ξ.property.2⟩ := rfl
    rw [hadd, smul_add]
    abel
  rw [hzero] at hsum
  exact hsum.congr fun h => (trotterDiffQuotient_decomp S T hS hT hST h (ξ : H)).symm

/-- Operator-norm bound on `u_h` for nonzero `h`: `‖u_h(ξ)‖ ≤ 2 |h|⁻¹ ‖ξ‖`. -/
private theorem norm_trotterDiffQuotient_le (S T : H →ₗ.[ℂ] H) (hS : IsSelfAdjoint S)
    (hT : IsSelfAdjoint T) (hST : IsSelfAdjoint (S + T)) (h : ℝ) (ξ : H) :
    ‖trotterDiffQuotient S T hS hT hST h ξ‖ ≤ 2 * |h|⁻¹ * ‖ξ‖ := by
  rw [trotterDiffQuotient_apply, norm_smul, Real.norm_eq_abs, abs_inv]
  have htri : ‖expNegI S hS h (expNegI T hT h ξ) - expNegI (S + T) hST h ξ‖ ≤ 2 * ‖ξ‖ := by
    calc ‖expNegI S hS h (expNegI T hT h ξ) - expNegI (S + T) hST h ξ‖
        ≤ ‖expNegI S hS h (expNegI T hT h ξ)‖ + ‖expNegI (S + T) hST h ξ‖ := norm_sub_le _ _
      _ = ‖ξ‖ + ‖ξ‖ := by simp
      _ = 2 * ‖ξ‖ := by ring
  calc |h|⁻¹ * ‖expNegI S hS h (expNegI T hT h ξ) - expNegI (S + T) hST h ξ‖
      ≤ |h|⁻¹ * (2 * ‖ξ‖) := by gcongr
    _ = 2 * |h|⁻¹ * ‖ξ‖ := by ring

/-- Uniform Boundedness Principle on the closed graph of `S + T` (`main.tex:198`):
there exists `M ≥ 0` such that `‖u_h(ξ)‖ ≤ M * max ‖ξ‖ ‖(S + T) ξ‖` for all `h : ℝ` and all
`ξ ∈ D(S + T)`. -/
theorem exists_uniform_graph_bound_trotterDiffQuotient (S T : H →ₗ.[ℂ] H)
    (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T) (hST : IsSelfAdjoint (S + T)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (h : ℝ) (ξ : (S + T).domain),
      ‖trotterDiffQuotient S T hS hT hST h (ξ : H)‖ ≤ M * max ‖(ξ : H)‖ ‖(S + T) ξ‖ := by
  have hclosed : IsClosed ((S + T).graph : Set (H × H)) := hST.isClosed
  have : CompleteSpace (S + T).graph := hclosed.completeSpace_coe
  let gmap : ℝ → (S + T).graph →L[ℝ] H := fun h =>
    (trotterDiffQuotient S T hS hT hST h).comp
      ((ContinuousLinearMap.fst ℝ H H).comp (((S + T).graph.restrictScalars ℝ).subtypeL))
  have hpt : ∀ x : (S + T).graph, ∃ C : ℝ, ∀ h : ℝ, ‖gmap h x‖ ≤ C := by
    intro x
    obtain ⟨y, hy1, _⟩ := (LinearPMap.mem_graph_iff (S + T)).mp x.property
    have hx_dom : x.1.1 ∈ (S + T).domain := hy1 ▸ y.property
    have htend := tendsto_trotterDiffQuotient_zero S T hS hT hST ⟨x.1.1, hx_dom⟩
    have hev : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ‖trotterDiffQuotient S T hS hT hST h x.1.1‖ < 1 := by
      have hnorm : Tendsto (fun h : ℝ => ‖trotterDiffQuotient S T hS hT hST h x.1.1‖)
          (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa using htend.norm
      exact hnorm.eventually (gt_mem_nhds zero_lt_one)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    refine ⟨max 1 (2 * δ⁻¹ * ‖x.1.1‖), fun h => ?_⟩
    change ‖trotterDiffQuotient S T hS hT hST h x.1.1‖ ≤ _
    by_cases h0 : h = 0
    · subst h0
      simp only [trotterDiffQuotient_apply, inv_zero, zero_smul, norm_zero]
      exact le_max_of_le_left zero_le_one
    · by_cases hlt : |h| < δ
      · have hdist : dist h (0 : ℝ) < δ := by simpa [Real.dist_eq] using hlt
        exact le_max_of_le_left (hball hdist h0).le
      · have hge : δ ≤ |h| := le_of_not_gt hlt
        have hinv : |h|⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ hge
        refine le_max_of_le_right ?_
        calc ‖trotterDiffQuotient S T hS hT hST h x.1.1‖
            ≤ 2 * |h|⁻¹ * ‖x.1.1‖ := norm_trotterDiffQuotient_le S T hS hT hST h x.1.1
          _ ≤ 2 * δ⁻¹ * ‖x.1.1‖ := by gcongr
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  refine ⟨max C 0, le_max_right _ _, fun h ξ => ?_⟩
  let g : (S + T).graph := ⟨((ξ : H), (S + T) ξ), LinearPMap.mem_graph (S + T) ξ⟩
  have hle : ‖gmap h g‖ ≤ ‖gmap h‖ * ‖g‖ := ContinuousLinearMap.le_opNorm (gmap h) g
  have hgnorm : ‖g‖ = max ‖(ξ : H)‖ ‖(S + T) ξ‖ := rfl
  calc ‖trotterDiffQuotient S T hS hT hST h (ξ : H)‖
      = ‖gmap h g‖ := rfl
    _ ≤ ‖gmap h‖ * ‖g‖ := hle
    _ ≤ max C 0 * max ‖(ξ : H)‖ ‖(S + T) ξ‖ := by
      rw [hgnorm]
      exact mul_le_mul_of_nonneg_right ((hC h).trans (le_max_left _ _)) (norm_nonneg g)

/-- Uniform vanishing of `u_h` along the unitary orbit `ξ_s = e^{-is(S+T)} ξ` for `|s| ≤ |t|`
(`main.tex:200-202`), proved via compactness and finite open-ball covering of `J_{ξ, t}` in the
graph norm of `S + T`. -/
theorem eventually_forall_norm_trotterDiffQuotient_orbit_le (S T : H →ₗ.[ℂ] H)
    (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T) (hST : IsSelfAdjoint (S + T))
    (ξ : (S + T).domain) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[≠] (0 : ℝ), ∀ s ∈ Set.Icc (-|t|) |t|,
      ‖trotterDiffQuotient S T hS hT hST h (expNegI (S + T) hST s (ξ : H))‖ ≤ ε := by
  obtain ⟨M, hM0, hM⟩ := exists_uniform_graph_bound_trotterDiffQuotient S T hS hT hST
  let γ : ℝ → (S + T).graph := fun s =>
    ⟨(expNegI (S + T) hST s (ξ : H), expNegI (S + T) hST s ((S + T) ξ)),
      (LinearPMap.mem_graph_iff (S + T)).mpr
        ⟨⟨expNegI (S + T) hST s (ξ : H), expNegI_map_mem_domain (S + T) hST s ξ.property⟩,
          rfl, expNegI_apply_comm (S + T) hST s ξ⟩⟩
  have hγ_cont : Continuous γ := by
    refine Continuous.subtype_mk ?_ _
    exact ((expNegI (S + T) hST).continuous_orbit (ξ : H)).prodMk
      ((expNegI (S + T) hST).continuous_orbit ((S + T) ξ))
  have hK : IsCompact (γ '' Set.Icc (-|t|) |t|) := isCompact_Icc.image hγ_cont
  let r : ℝ := ε / (2 * (M + 1))
  have hr : 0 < r := by positivity
  obtain ⟨F, hFK, hcover⟩ := hK.elim_nhds_subcover (fun g => Metric.ball g r)
    (fun g _ => Metric.ball_mem_nhds g hr)
  have hF_ev : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ∀ g ∈ F,
      ‖trotterDiffQuotient S T hS hT hST h g.1.1‖ < ε / 2 := by
    rw [Filter.eventually_all_finset]
    intro g _
    obtain ⟨y, hy1, _⟩ := (LinearPMap.mem_graph_iff (S + T)).mp g.property
    have hg_dom : g.1.1 ∈ (S + T).domain := hy1 ▸ y.property
    have hnorm : Tendsto (fun h : ℝ => ‖trotterDiffQuotient S T hS hT hST h g.1.1‖)
        (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_trotterDiffQuotient_zero S T hS hT hST ⟨g.1.1, hg_dom⟩).norm
    exact hnorm.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hF_ev] with h hh s hs
  have hmem : γ s ∈ ⋃ g ∈ F, Metric.ball g r := hcover (Set.mem_image_of_mem γ hs)
  rw [Set.mem_iUnion₂] at hmem
  obtain ⟨g, hgF, hball⟩ := hmem
  have hdist : ‖γ s - g‖ < r := by
    simpa [Metric.mem_ball, dist_eq_norm] using hball
  obtain ⟨yd, hyd1, hyd2⟩ := (LinearPMap.mem_graph_iff (S + T)).mp (γ s - g).property
  have hMdiff : ‖trotterDiffQuotient S T hS hT hST h (γ s - g).1.1‖ ≤ M * ‖γ s - g‖ := by
    have h1 := hM h yd
    rw [hyd1, hyd2] at h1
    exact h1
  have hlin : trotterDiffQuotient S T hS hT hST h (γ s).1.1 =
      trotterDiffQuotient S T hS hT hST h (γ s - g).1.1 +
      trotterDiffQuotient S T hS hT hST h g.1.1 := by
    have hadd : (γ s).1.1 = (γ s - g).1.1 + g.1.1 := by simp
    conv_lhs => rw [hadd]
    rw [map_add]
  have hMr : M * r ≤ ε / 2 := by
    dsimp [r]
    have hM1 : 0 < M + 1 := by linarith
    have hle1 : M / (M + 1) ≤ 1 := (div_le_one hM1).mpr (by linarith)
    calc M * (ε / (2 * (M + 1))) = (M / (M + 1)) * (ε / 2) := by
          field_simp [hM1.ne']
      _ ≤ 1 * (ε / 2) := by gcongr
      _ = ε / 2 := one_mul _
  calc ‖trotterDiffQuotient S T hS hT hST h (expNegI (S + T) hST s (ξ : H))‖
      = ‖trotterDiffQuotient S T hS hT hST h (γ s).1.1‖ := rfl
    _ ≤ ‖trotterDiffQuotient S T hS hT hST h (γ s - g).1.1‖ +
        ‖trotterDiffQuotient S T hS hT hST h g.1.1‖ := by
      rw [hlin]
      exact norm_add_le _ _
    _ ≤ M * ‖γ s - g‖ + ε / 2 := by
      gcongr
      exact (hh g hgF).le
    _ ≤ M * r + ε / 2 := by gcongr
    _ ≤ ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

/-- Supremum formulation of Equation `(13)` (`main.tex:199-201`):
`lim_{h → 0, h ≠ 0} sup_{|s| ≤ |t|} ‖u_h(e^{-is(S+T)} ξ)‖ = 0` for `ξ ∈ D(S + T)`. -/
theorem tendsto_sup_trotterDiffQuotient_orbit (S T : H →ₗ.[ℂ] H)
    (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T) (hST : IsSelfAdjoint (S + T))
    (ξ : (S + T).domain) (t : ℝ) :
    Tendsto (fun h : ℝ => sSup ((fun s : ℝ =>
        ‖trotterDiffQuotient S T hS hT hST h (expNegI (S + T) hST s (ξ : H))‖) ''
          Set.Icc (-|t|) |t|))
      (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_forall_norm_trotterDiffQuotient_orbit_le S T hS hT hST ξ t
    (half_pos hε)] with h hh
  have hne : ((fun s : ℝ =>
      ‖trotterDiffQuotient S T hS hT hST h (expNegI (S + T) hST s (ξ : H))‖) ''
        Set.Icc (-|t|) |t|).Nonempty := by
    refine ⟨_, Set.mem_image_of_mem _ ⟨by linarith [abs_nonneg t], abs_nonneg t⟩⟩
  have hle : sSup ((fun s : ℝ =>
      ‖trotterDiffQuotient S T hS hT hST h (expNegI (S + T) hST s (ξ : H))‖) ''
        Set.Icc (-|t|) |t|) ≤ ε / 2 := by
    apply csSup_le hne
    rintro _ ⟨s, hs, rfl⟩
    exact hh s hs
  have hnonneg : 0 ≤ sSup ((fun s : ℝ =>
      ‖trotterDiffQuotient S T hS hT hST h (expNegI (S + T) hST s (ξ : H))‖) ''
        Set.Icc (-|t|) |t|) := by
    apply Real.sSup_nonneg
    rintro _ ⟨s, _, rfl⟩
    exact norm_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

omit [CompleteSpace H] in
private theorem opNorm_pow_le_one {B : H →L[ℝ] H} (hB : ‖B‖ ≤ 1) (k : ℕ) :
    ‖B ^ k‖ ≤ 1 := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := H)
  | succ k ih =>
    rw [pow_succ]
    calc ‖B ^ k * B‖ ≤ ‖B ^ k‖ * ‖B‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul ih hB (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- Telescoping norm bound (`main.tex:215-231`): for `t ≠ 0`, `n ≥ 1`, and `ξ ∈ D(S + T)`,
`‖e^{-it(S+T)} ξ - (e^{-i(t/n)S} e^{-i(t/n)T})^n ξ‖ ≤ |t| · sup_{|s| ≤ |t|} ‖u_{t/n}(ξ_s)‖`. -/
theorem norm_expNegI_sub_trotterPow_le (S T : H →ₗ.[ℂ] H)
    (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T) (hST : IsSelfAdjoint (S + T))
    (ξ : (S + T).domain) {t : ℝ} (ht : t ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    ‖expNegI (S + T) hST t (ξ : H) -
        (((expNegI S hS (t / n)).comp (expNegI T hT (t / n))) ^ n) (ξ : H)‖ ≤
      |t| * sSup ((fun s : ℝ =>
        ‖trotterDiffQuotient S T hS hT hST (t / n) (expNegI (S + T) hST s (ξ : H))‖) ''
          Set.Icc (-|t|) |t|) := by
  let A : H →L[ℝ] H := expNegI (S + T) hST (t / n)
  let B : H →L[ℝ] H := (expNegI S hS (t / n)).comp (expNegI T hT (t / n))
  have hAn : A ^ n = expNegI (S + T) hST t := expNegI_pow_div (S + T) hST t hn
  have hBnorm : ‖B‖ ≤ 1 := by
    calc ‖B‖ ≤ ‖expNegI S hS (t / n)‖ * ‖expNegI T hT (t / n)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul (expNegI_opNorm_le_one S hS _) (expNegI_opNorm_le_one T hT _)
          (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hBpow_norm : ∀ j : ℕ, ‖B ^ j‖ ≤ 1 := fun j => opNorm_pow_le_one hBnorm j
  have hApow : ∀ k : ℕ, A ^ k = expNegI (S + T) hST ((k : ℝ) * (t / n)) := by
    intro k
    induction k with
    | zero => simp [A, ContinuousLinearMap.one_def]
    | succ k ih =>
      rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, expNegI_add]
      rfl
  have htele : (A ^ n - B ^ n) (ξ : H) =
      ∑ j ∈ Finset.range n, (B ^ j * (A - B) * A ^ (n - 1 - j)) (ξ : H) := by
    rw [pow_sub_pow_eq_sum_right A B n, FunLike.coe_sum, Finset.sum_apply]
  have hbdd : BddAbove ((fun s : ℝ =>
      ‖trotterDiffQuotient S T hS hT hST (t / n) (expNegI (S + T) hST s (ξ : H))‖) ''
        Set.Icc (-|t|) |t|) := by
    refine ⟨2 * |t / n|⁻¹ * ‖(ξ : H)‖, ?_⟩
    rintro _ ⟨s, _, rfl⟩
    calc ‖trotterDiffQuotient S T hS hT hST (t / n) (expNegI (S + T) hST s (ξ : H))‖
        ≤ 2 * |t / n|⁻¹ * ‖expNegI (S + T) hST s (ξ : H)‖ :=
          norm_trotterDiffQuotient_le S T hS hT hST _ _
      _ = 2 * |t / n|⁻¹ * ‖(ξ : H)‖ := by rw [expNegI_norm_map]
  have hterm : ∀ j ∈ Finset.range n,
      ‖(B ^ j * (A - B) * A ^ (n - 1 - j)) (ξ : H)‖ ≤
        (|t| / n) * sSup ((fun s : ℝ =>
          ‖trotterDiffQuotient S T hS hT hST (t / n) (expNegI (S + T) hST s (ξ : H))‖) ''
            Set.Icc (-|t|) |t|) := by
    intro j hj
    have hjlt : j < n := Finset.mem_range.mp hj
    let m : ℕ := n - 1 - j
    let s : ℝ := (m : ℝ) * (t / n)
    have hs_mem : s ∈ Set.Icc (-|t|) |t| := by
      have hratio : (m : ℝ) / (n : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
        exact_mod_cast (by omega : m ≤ n)
      have habs : |s| ≤ |t| := by
        dsimp [s]
        rw [abs_mul, abs_div, Nat.abs_cast, Nat.abs_cast]
        calc (m : ℝ) * (|t| / (n : ℝ)) = ((m : ℝ) / (n : ℝ)) * |t| := by ring
          _ ≤ 1 * |t| := by gcongr
          _ = |t| := one_mul _
      exact abs_le.mp habs
    have htn_ne : t / (n : ℝ) ≠ 0 := div_ne_zero ht (Nat.cast_ne_zero.mpr hn)
    have hdiff_eq : (A - B) (expNegI (S + T) hST s (ξ : H)) =
        -(t / (n : ℝ)) • trotterDiffQuotient S T hS hT hST (t / n)
          (expNegI (S + T) hST s (ξ : H)) := by
      rw [trotterDiffQuotient_apply, smul_smul, neg_mul, mul_inv_cancel₀ htn_ne, neg_one_smul,
        neg_sub]
      rfl
    have hB_le : ‖(B ^ j) ((A - B) ((A ^ m) (ξ : H)))‖ ≤
        ‖(A - B) ((A ^ m) (ξ : H))‖ := by
      calc ‖(B ^ j) ((A - B) ((A ^ m) (ξ : H)))‖
          ≤ ‖B ^ j‖ * ‖(A - B) ((A ^ m) (ξ : H))‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖(A - B) ((A ^ m) (ξ : H))‖ := by
          gcongr
          exact hBpow_norm j
        _ = ‖(A - B) ((A ^ m) (ξ : H))‖ := one_mul _
    calc ‖(B ^ j * (A - B) * A ^ (n - 1 - j)) (ξ : H)‖
        = ‖(B ^ j) ((A - B) ((A ^ m) (ξ : H)))‖ := rfl
      _ ≤ ‖(A - B) ((A ^ m) (ξ : H))‖ := hB_le
      _ = ‖(A - B) (expNegI (S + T) hST s (ξ : H))‖ := by rw [hApow m]
      _ = |t / (n : ℝ)| * ‖trotterDiffQuotient S T hS hT hST (t / n)
            (expNegI (S + T) hST s (ξ : H))‖ := by
        rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_neg]
      _ = (|t| / n) * ‖trotterDiffQuotient S T hS hT hST (t / n)
            (expNegI (S + T) hST s (ξ : H))‖ := by
        rw [abs_div, Nat.abs_cast]
      _ ≤ (|t| / n) * sSup ((fun s : ℝ =>
            ‖trotterDiffQuotient S T hS hT hST (t / n) (expNegI (S + T) hST s (ξ : H))‖) ''
              Set.Icc (-|t|) |t|) := by
        gcongr
        exact le_csSup hbdd (Set.mem_image_of_mem _ hs_mem)
  calc ‖expNegI (S + T) hST t (ξ : H) - (B ^ n) (ξ : H)‖
      = ‖(A ^ n - B ^ n) (ξ : H)‖ := by rw [hAn]; rfl
    _ = ‖∑ j ∈ Finset.range n, (B ^ j * (A - B) * A ^ (n - 1 - j)) (ξ : H)‖ := by rw [htele]
    _ ≤ ∑ j ∈ Finset.range n, ‖(B ^ j * (A - B) * A ^ (n - 1 - j)) (ξ : H)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range n, ((|t| / n) * sSup ((fun s : ℝ =>
          ‖trotterDiffQuotient S T hS hT hST (t / n) (expNegI (S + T) hST s (ξ : H))‖) ''
            Set.Icc (-|t|) |t|)) := Finset.sum_le_sum hterm
    _ = (n : ℝ) * ((|t| / n) * sSup ((fun s : ℝ =>
          ‖trotterDiffQuotient S T hS hT hST (t / n) (expNegI (S + T) hST s (ξ : H))‖) ''
            Set.Icc (-|t|) |t|)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = |t| * sSup ((fun s : ℝ =>
          ‖trotterDiffQuotient S T hS hT hST (t / n) (expNegI (S + T) hST s (ξ : H))‖) ''
            Set.Icc (-|t|) |t|) := by
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      field_simp [hn']

/-- **Trotter Product Formula on `D(S + T)`** (Repaired Claim / Equation `(12)`,
`main.tex:177-181`): let `S` and `T` be (potentially unbounded) self-adjoint operators on a
complex Hilbert space `H` such that `S + T` is self-adjoint on `D(S + T) = D(S) ∩ D(T)`. Then for
every `t : ℝ` and every `ξ ∈ D(S + T)`,
`lim_{n → ∞} ‖e^{-it(S+T)} ξ - (e^{-i(t/n)S} e^{-i(t/n)T})^n ξ‖ = 0`. -/
theorem trotter_product_formula_domain (S T : H →ₗ.[ℂ] H)
    (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T) (hST : IsSelfAdjoint (S + T))
    (t : ℝ) (ξ : (S + T).domain) :
    Tendsto (fun n : ℕ => ‖expNegI (S + T) hST t (ξ : H) -
        (((expNegI S hS (t / n)).comp (expNegI T hT (t / n))) ^ n) (ξ : H)‖)
      atTop (𝓝 (0 : ℝ)) := by
  by_cases ht : t = 0
  · subst ht
    have hzero : ∀ n : ℕ, ‖expNegI (S + T) hST 0 (ξ : H) -
        (((expNegI S hS (0 / n)).comp (expNegI T hT (0 / n))) ^ n) (ξ : H)‖ = 0 := by
      intro n
      have hcomp : (expNegI S hS (0 / n)).comp (expNegI T hT (0 / n)) = (1 : H →L[ℝ] H) := by
        rw [zero_div, expNegI_zero, expNegI_zero]
        exact ContinuousLinearMap.comp_id _
      rw [hcomp, one_pow, expNegI_zero]
      change ‖(ξ : H) - (ξ : H)‖ = 0
      simp
    simp only [hzero, tendsto_const_nhds]
  · have hdiv_nhds : Tendsto (fun n : ℕ => t / (n : ℝ)) atTop (𝓝[≠] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop, ?_⟩
      filter_upwards [eventually_ne_atTop 0] with n hn
      exact div_ne_zero ht (Nat.cast_ne_zero.mpr hn)
    have hsup : Tendsto (fun n : ℕ => |t| * sSup ((fun s : ℝ =>
        ‖trotterDiffQuotient S T hS hT hST (t / n) (expNegI (S + T) hST s (ξ : H))‖) ''
          Set.Icc (-|t|) |t|)) atTop (𝓝 (0 : ℝ)) := by
      have h1 := (tendsto_sup_trotterDiffQuotient_orbit S T hS hT hST ξ t).comp hdiv_nhds
      simpa using h1.const_mul |t|
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hsup
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact norm_expNegI_sub_trotterPow_le S T hS hT hST ξ ht hn

/-- **Trotter Product Formula (Strong Operator Limit)** (Repaired Claim, `main.tex:182-186`):
for self-adjoint operators `S, T` on `H` with `S + T` self-adjoint, for every `t : ℝ` and every
`ξ : H`, `(e^{-i(t/n)S} e^{-i(t/n)T})^n ξ → e^{-it(S+T)} ξ` as `n → ∞`. -/
theorem trotter_product_formula_strong (S T : H →ₗ.[ℂ] H)
    (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T) (hST : IsSelfAdjoint (S + T))
    (t : ℝ) (ξ : H) :
    Tendsto (fun n : ℕ =>
        (((expNegI S hS (t / n)).comp (expNegI T hT (t / n))) ^ n) ξ)
      atTop (𝓝 (expNegI (S + T) hST t ξ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hdense : Dense ((S + T).domain : Set H) := hST.dense_domain
  obtain ⟨η, hη_dom, hη_dist⟩ :=
    Metric.mem_closure_iff.mp (hdense ξ) (ε / 3) (by linarith)
  have hdom : Tendsto (fun n : ℕ => ‖expNegI (S + T) hST t η -
      (((expNegI S hS (t / n)).comp (expNegI T hT (t / n))) ^ n) η‖)
      atTop (𝓝 (0 : ℝ)) :=
    trotter_product_formula_domain S T hS hT hST t ⟨η, hη_dom⟩
  have hev : ∀ᶠ n : ℕ in atTop, ‖expNegI (S + T) hST t η -
      (((expNegI S hS (t / (n : ℝ))).comp (expNegI T hT (t / (n : ℝ)))) ^ n) η‖ < ε / 3 :=
    hdom.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hev] with n hn
  let Bn : H →L[ℝ] H := ((expNegI S hS (t / (n : ℝ))).comp (expNegI T hT (t / (n : ℝ)))) ^ n
  have hBn_norm : ‖Bn‖ ≤ 1 := by
    have hB1 : ‖(expNegI S hS (t / (n : ℝ))).comp (expNegI T hT (t / (n : ℝ)))‖ ≤ 1 := by
      calc ‖(expNegI S hS (t / (n : ℝ))).comp (expNegI T hT (t / (n : ℝ)))‖
          ≤ ‖expNegI S hS (t / (n : ℝ))‖ * ‖expNegI T hT (t / (n : ℝ))‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * 1 := mul_le_mul (expNegI_opNorm_le_one S hS _) (expNegI_opNorm_le_one T hT _)
            (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    exact opNorm_pow_le_one hB1 n
  have h1 : ‖Bn ξ - Bn η‖ ≤ ‖ξ - η‖ := by
    rw [← map_sub]
    calc ‖Bn (ξ - η)‖ ≤ ‖Bn‖ * ‖ξ - η‖ := ContinuousLinearMap.le_opNorm Bn _
      _ ≤ 1 * ‖ξ - η‖ := by gcongr
      _ = ‖ξ - η‖ := one_mul _
  have h2 : ‖expNegI (S + T) hST t η - expNegI (S + T) hST t ξ‖ = ‖ξ - η‖ := by
    rw [← map_sub, expNegI_norm_map, norm_sub_rev]
  have h3 : ‖Bn η - expNegI (S + T) hST t η‖ < ε / 3 := by
    rwa [norm_sub_rev]
  have hξη : ‖ξ - η‖ < ε / 3 := by
    simpa [dist_eq_norm] using hη_dist
  rw [dist_eq_norm]
  calc ‖Bn ξ - expNegI (S + T) hST t ξ‖
      = ‖(Bn ξ - Bn η) + (Bn η - expNegI (S + T) hST t η) +
          (expNegI (S + T) hST t η - expNegI (S + T) hST t ξ)‖ := by congr 1; abel
    _ ≤ ‖(Bn ξ - Bn η) + (Bn η - expNegI (S + T) hST t η)‖ +
        ‖expNegI (S + T) hST t η - expNegI (S + T) hST t ξ‖ := norm_add_le _ _
    _ ≤ ‖Bn ξ - Bn η‖ + ‖Bn η - expNegI (S + T) hST t η‖ +
        ‖expNegI (S + T) hST t η - expNegI (S + T) hST t ξ‖ := by
      gcongr
      exact norm_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- Every bounded self-adjoint operator `A : H →L[ℂ] H` defines a self-adjoint partial linear map
`A.toLinearMap.toPMap ⊤` on `H`. -/
theorem isSelfAdjoint_toPMap_top_of_bounded {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (A.toLinearMap.toPMap ⊤) := by
  rw [LinearPMap.isSelfAdjoint_iff_exists_isUnitary_complexGenerator_eq_I_smul]
  refine ⟨StronglyContinuousGroup.ofBoundedExp A,
    StronglyContinuousGroup.isUnitary_ofBoundedExp A hA, ?_⟩
  apply StronglyContinuousGroup.complexGenerator_eq_of_generator_eq_restrictScalars
  rw [StronglyContinuousGroup.ofBoundedExp_generator]
  ext x
  · simp [LinearPMap.smul_domain]
  · simp only [LinearPMap.restrictScalars_apply, LinearPMap.smul_apply]
    rfl

/-- **Bounded Trotter Product Formula** (specialization of `trotter_product_formula_strong` to
bounded self-adjoint operators `S, T : H →L[ℂ] H`, where `S + T` is automatically self-adjoint
on all of `H`): for every `t : ℝ` and `ξ : H`,
`(e^{-i(t/n)S} e^{-i(t/n)T})^n ξ → e^{-it(S+T)} ξ` as `n → ∞`. -/
theorem trotter_product_formula_bounded (S T : H →L[ℂ] H)
    (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T) (t : ℝ) (ξ : H) :
    Tendsto (fun n : ℕ =>
        ((NormedSpace.exp (((-(t / n) : ℝ) : ℂ) • (Complex.I • S)) *
          NormedSpace.exp (((-(t / n) : ℝ) : ℂ) • (Complex.I • T))) ^ n) ξ)
      atTop (𝓝 (NormedSpace.exp (((-t : ℝ) : ℂ) • (Complex.I • (S + T))) ξ)) := by
  have hSp : IsSelfAdjoint (S.toLinearMap.toPMap ⊤) := isSelfAdjoint_toPMap_top_of_bounded hS
  have hTp : IsSelfAdjoint (T.toLinearMap.toPMap ⊤) := isSelfAdjoint_toPMap_top_of_bounded hT
  have hST_eq : S.toLinearMap.toPMap ⊤ + T.toLinearMap.toPMap ⊤ =
      (S + T).toLinearMap.toPMap ⊤ := by
    ext x
    · simp [LinearPMap.add_domain]
    · rfl
  have hSTp : IsSelfAdjoint (S.toLinearMap.toPMap ⊤ + T.toLinearMap.toPMap ⊤) := by
    rw [hST_eq]
    exact isSelfAdjoint_toPMap_top_of_bounded (hS.add hT)
  have hmain := trotter_product_formula_strong
    (S.toLinearMap.toPMap ⊤) (T.toLinearMap.toPMap ⊤) hSp hTp hSTp t ξ
  have hlim_eq : expNegI (S.toLinearMap.toPMap ⊤ + T.toLinearMap.toPMap ⊤) hSTp t ξ =
      NormedSpace.exp (((-t : ℝ) : ℂ) • (Complex.I • (S + T))) ξ := by
    have h1 := expNegI_ofBounded (S + T) (hS.add hT)
      (isSelfAdjoint_toPMap_top_of_bounded (hS.add hT)) t ξ
    have hgrp : expNegI (S.toLinearMap.toPMap ⊤ + T.toLinearMap.toPMap ⊤) hSTp =
        expNegI ((S + T).toLinearMap.toPMap ⊤)
          (isSelfAdjoint_toPMap_top_of_bounded (hS.add hT)) := by
      apply expNegI_eq_unique
      rw [← hST_eq, expNegI_complexGenerator]
    rw [hgrp, h1]
  rw [hlim_eq] at hmain
  refine hmain.congr fun n => ?_
  have hstep : ∀ y : H,
      ((expNegI (S.toLinearMap.toPMap ⊤) hSp (t / n)).comp
        (expNegI (T.toLinearMap.toPMap ⊤) hTp (t / n))) y =
      (NormedSpace.exp (((-(t / n) : ℝ) : ℂ) • (Complex.I • S)) *
        NormedSpace.exp (((-(t / n) : ℝ) : ℂ) • (Complex.I • T))) y := by
    intro y
    change expNegI (S.toLinearMap.toPMap ⊤) hSp (t / n)
      (expNegI (T.toLinearMap.toPMap ⊤) hTp (t / n) y) = _
    rw [expNegI_ofBounded T hT hTp, expNegI_ofBounded S hS hSp]
    rfl
  have hpow : ∀ (k : ℕ) (y : H),
      (((expNegI (S.toLinearMap.toPMap ⊤) hSp (t / n)).comp
        (expNegI (T.toLinearMap.toPMap ⊤) hTp (t / n))) ^ k) y =
      ((NormedSpace.exp (((-(t / n) : ℝ) : ℂ) • (Complex.I • S)) *
        NormedSpace.exp (((-(t / n) : ℝ) : ℂ) • (Complex.I • T))) ^ k) y := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      rw [pow_succ', pow_succ']
      change ((expNegI (S.toLinearMap.toPMap ⊤) hSp (t / n)).comp
        (expNegI (T.toLinearMap.toPMap ⊤) hTp (t / n)))
        ((((expNegI (S.toLinearMap.toPMap ⊤) hSp (t / n)).comp
          (expNegI (T.toLinearMap.toPMap ⊤) hTp (t / n))) ^ k) y) = _
      rw [ih y, hstep]
      rfl
  exact hpow n ξ

end TrotterProof

end

end Papers.arxiv_2310_13296
