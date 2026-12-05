module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Duca, Eugenio Pozzoli,
   "Small-Time Controllability for the Nonlinear Schrödinger Equation on \(\mathbb{R}^N\) via
   Bilinear Electromagnetic Fields", arXiv:2307.15819v2, https://arxiv.org/abs/2307.15819v2, DOI:
   https://doi.org/10.1137/23m1590305. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15819.Persistence
public import Papers.arxiv_2307_15819.SobolevRestriction
public import Papers.arxiv_2307_15819.NonlinearSmallTime
public import Papers.arxiv_2307_15819.Saturation

/-!
# Small-Time Approximate Controllability of Bilinear NLS (`thm:main-result` & `thm:eigenmodes`)

This module completes the proof of Section 6 (`sec:proof`, lines 632–754) and establishes the two
main results of `arXiv:2307.15819`:

* `Papers.«arxiv-2307.15819».isSmallTimeReachable_expMul_of_mem_saturationSubspace`: inductive
  verification of Property `(P_n)` along the saturation subspaces `\mathcal{H}_n`.
* `Papers.«arxiv-2307.15819».smallTime_controllability_realState`: small-time approximate
  reachability of `e^{i\varphi}\psi_0` in `H^s(\mathbb{R}^N, \mathbb{C})` for every real phase
  `\varphi \in H^s(\mathbb{R}^N, \mathbb{R})` (`s > N/2`).
* `Papers.«arxiv-2307.15819».smallTime_controllability`: **Theorem 1** (`thm:main-result`),
  small-time approximate controllability from `\psi_0 \in H^s(\mathbb{R}^N, \mathbb{C})` to
  `e^{i\phi}\psi_0` for `\phi \in H^{2s}(\mathbb{R}^N, \mathbb{R})` in arbitrary time
  `\tau \in [0, T)`.
* `Papers.«arxiv-2307.15819».smallTime_eigenmode_controllability` and
  `Papers.«arxiv-2307.15819».smallTime_eigenmode_controllability_of_isBounded`: **Corollary 2**
  (`thm:eigenmodes`), small-time approximate controllability between localized plane-wave
  eigenmodes `\phi_{\xi,S}` and `\phi_{\nu,S}` in the restricted Sobolev space `H^s(S)`.
* `Papers.«arxiv-2307.15819».smallTime_controllability_nonvacuous`: joint non-vacuity witness
  verifying that all hypotheses of Theorem 1 and Corollary 2 are simultaneously satisfied by
  non-degenerate states and regions.

## Source correspondence

* Section 1.2 (`thm:main-result`, `thm:eigenmodes`, lines 107–129) and Section 6 (`sec:proof`,
  property `(P_n)`, lines 642–754) of `revised_ale_2.tex`.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped SchwartzMap FourierTransform BesselPotentialSpace ENNReal ContDiff Topology

namespace Papers.arxiv_2307_15819

private lemma real_smul_eq_ofReal_smul {N : ℕ} {s : ℝ} (r : ℝ) (ψ : StateSpace N s) :
    r • ψ = (r : ℂ) • ψ :=
  BesselPotentialSpace.ext (DFunLike.ext _ _ fun g ↦ by
    rw [BesselPotentialSpace.toDistr_smul, BesselPotentialSpace.toDistr_smul]
    simp [Complex.real_smul])

private lemma isSmallTimeReachable_potential_hermiteZero {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (κ : ℝ) (p : ℕ) (ψ₀ : StateSpace N s) (α : ℝ) :
    IsSmallTimeReachable N hs κ p ψ₀
      (expMulCLM N hs (α • (Complex.I • hermiteMultiSobolev N s 0)) ψ₀) := by
  rw [isSmallTimeReachable_iff]
  intro ε hε T hT
  obtain ⟨δ₀, hδ₀, hex, hlim⟩ := tendsto_nonlinearSmallTimeLimit_potential N hs κ p ψ₀ (-α)
  let ψ : ℝ → ℝ → StateSpace N s := fun δ ↦
    if h : δ ∈ Ioo (0 : ℝ) δ₀ then (hex δ h).choose else fun _ ↦ ψ₀
  have hψ_sol : ∀ δ ∈ Ioo (0 : ℝ) δ₀,
      IsNlsMildSolution N hs κ p (constControl N ((-α) / δ) 0) ψ₀ δ (ψ δ) := fun δ hδ ↦ by
    dsimp only [ψ]
    rw [dite_eq_left hδ]
    exact (hex δ hδ).choose_spec
  have htarget :
      expMulCLM N hs (-(((-α : ℝ) : ℂ) • (Complex.I • hermiteMultiSobolev N s 0))) ψ₀ =
        expMulCLM N hs (α • (Complex.I • hermiteMultiSobolev N s 0)) ψ₀ := by
    rw [Complex.ofReal_neg, neg_smul, neg_neg, ← real_smul_eq_ofReal_smul]
  have hlim' := hlim ψ hψ_sol
  rw [htarget] at hlim'
  have hioo : ∀ᶠ δ in 𝓝[>] 0, δ ∈ Ioo (0 : ℝ) (min T δ₀) := Ioo_mem_nhdsGT (lt_min hT hδ₀)
  obtain ⟨δ, hδ_ioo, hδ_dist⟩ := (hioo.and (Metric.tendsto_nhds.mp hlim' ε hε)).exists
  have hδ_T : δ ∈ Ioo (0 : ℝ) T := ⟨hδ_ioo.1, hδ_ioo.2.trans_le (min_le_left _ _)⟩
  have hδ_0 : δ ∈ Ioo (0 : ℝ) δ₀ := ⟨hδ_ioo.1, hδ_ioo.2.trans_le (min_le_right _ _)⟩
  refine ⟨δ, hδ_T, constControl N (-α / δ) 0, ψ δ,
    IsPiecewiseConstantOn.const hδ_T.1.le _ _, ?_, ?_⟩
  · simpa only [neg_div] using hψ_sol δ hδ_0
  · rwa [← dist_eq_norm]

private lemma isSmallTimeReachable_freePropagator_single {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (κ : ℝ) (p : ℕ) (w : StateSpace N s) (k : Fin N) (γ : ℝ) :
    IsSmallTimeReachable N hs κ p w (freePropagator N s 0 (Pi.single k γ) w) := by
  rw [isSmallTimeReachable_iff]
  intro ε hε T hT
  obtain ⟨δ₀, hδ₀, hex, hlim⟩ := tendsto_nonlinearSmallTimeLimit_momentum N hs κ p w k γ
  let ψ : ℝ → ℝ → StateSpace N s := fun δ ↦
    if h : δ ∈ Ioo (0 : ℝ) δ₀ then (hex δ h).choose else fun _ ↦ w
  have hψ_sol : ∀ δ ∈ Ioo (0 : ℝ) δ₀,
      IsNlsMildSolution N hs κ p (constControl N 0 (Pi.single k (γ / δ))) w δ (ψ δ) :=
    fun δ hδ ↦ by
      dsimp only [ψ]
      rw [dite_eq_left hδ]
      exact (hex δ hδ).choose_spec
  have hioo : ∀ᶠ δ in 𝓝[>] 0, δ ∈ Ioo (0 : ℝ) (min T δ₀) := Ioo_mem_nhdsGT (lt_min hT hδ₀)
  obtain ⟨δ, hδ_ioo, hδ_dist⟩ :=
    (hioo.and (Metric.tendsto_nhds.mp (hlim ψ hψ_sol) ε hε)).exists
  have hδ_T : δ ∈ Ioo (0 : ℝ) T := ⟨hδ_ioo.1, hδ_ioo.2.trans_le (min_le_left _ _)⟩
  have hδ_0 : δ ∈ Ioo (0 : ℝ) δ₀ := ⟨hδ_ioo.1, hδ_ioo.2.trans_le (min_le_right _ _)⟩
  refine ⟨δ, hδ_T, constControl N 0 (Pi.single k (γ / δ)), ψ δ,
    IsPiecewiseConstantOn.const hδ_T.1.le _ _, hψ_sol δ hδ_0, ?_⟩
  rwa [← dist_eq_norm]

/-- **Property `(P_n)` (Section 6, `revised_ale_2.tex:647-747`).**
For every `n : ℕ`, initial state `\psi_0 \in H^s(\mathbb{R}^N, \mathbb{C})`, and saturation
phase `\phi \in \mathcal{H}_n`, the target `e^\phi \psi_0` is small-time approximately reachable
from `\psi_0` under piecewise constant controls. -/
theorem isSmallTimeReachable_expMul_of_mem_saturationSubspace (N : ℕ) {s : ℝ}
    (hs : (N : ℝ) / 2 < s) (κ : ℝ) (p : ℕ) :
    ∀ (n : ℕ) (ψ₀ : StateSpace N s) {φ : StateSpace N s},
      φ ∈ saturationSubspace N s n →
      IsSmallTimeReachable N hs κ p ψ₀ (expMulCLM N hs φ ψ₀) := by
  intro n
  induction n with
  | zero =>
      intro ψ₀ φ hφ
      obtain ⟨α, rfl⟩ := (mem_saturationSubspace_zero_iff N s φ).mp hφ
      exact isSmallTimeReachable_potential_hermiteZero hs κ p ψ₀ α
  | succ n ih =>
      intro ψ₀ φ hφ
      rw [saturationSubspace_def, Submodule.mem_map] at hφ
      obtain ⟨ΦS, hΦS_mem, hΦS_eq⟩ := hφ
      obtain ⟨φ₀S, φS, hφ₀S, hφS, rfl⟩ :=
        (mem_schwartzSaturationSubspace_succ_iff N n ΦS).mp hΦS_mem
      let φ₀ : StateSpace N s := SchwartzMap.toBesselPotentialSpaceCLM s 2 φ₀S
      let η_s : Fin N → StateSpace N s := fun k ↦ SchwartzMap.toBesselPotentialSpaceCLM s 2 (φS k)
      let term : Fin N → StateSpace N s := fun k ↦
        SchwartzMap.toBesselPotentialSpaceCLM s 2 (Complex.I • schwartzMomentumOp N k (φS k))
      have hφ_eq : φ = φ₀ + ∑ k : Fin N, term k := by
        rw [← hΦS_eq]
        change SchwartzMap.toBesselPotentialSpaceCLM s 2
            (φ₀S + Complex.I • ∑ k : Fin N, schwartzMomentumOp N k (φS k)) =
          φ₀ + ∑ k : Fin N, term k
        rw [map_add, map_smul, map_sum, Finset.smul_sum]
        dsimp only [φ₀, term]
        simp_rw [map_smul]
      have hφ₀_mem : φ₀ ∈ saturationSubspace N s n := by
        rw [saturationSubspace_def]
        exact Submodule.mem_map_of_mem hφ₀S
      have hη_mem : ∀ k : Fin N, η_s k ∈ saturationSubspace N s n := fun k ↦ by
        rw [saturationSubspace_def]
        exact Submodule.mem_map_of_mem (hφS k)
      have hs_le1 : s ≤ 2 * s + 1 := by linarith [nonneg_of_half_dim_lt hs]
      have hs_le2 : s ≤ 2 * s + 1 - 1 := by linarith [nonneg_of_half_dim_lt hs]
      have hstep : ∀ (k : Fin N) (w : StateSpace N s),
          IsSmallTimeReachable N hs κ p w (expMulCLM N hs (term k) w) := by
        intro k w
        let Φ_hi : StateSpace N (2 * s + 1) :=
          SchwartzMap.toBesselPotentialSpaceCLM (2 * s + 1) 2 (φS k)
        have hΦ_union : Φ_hi ∈ saturationUnion N (2 * s + 1) := by
          rw [mem_saturationUnion_iff]
          refine ⟨n, ?_⟩
          rw [saturationSubspace_def]
          exact Submodule.mem_map_of_mem (hφS k)
        have hΦ_real : ProbabilityTheory.IsRealBesselPotential ((-Complex.I) • Φ_hi) := by
          rw [neg_smul]
          exact (isImagBesselPotential_of_mem_saturationUnion N (2 * s + 1) hΦ_union).neg
        let χ : RealStateSpace N (2 * s + 1) :=
          ⟨(-Complex.I) • Φ_hi, ProbabilityTheory.mem_realBesselSubmodule_iff.mpr hΦ_real⟩
        have hχ_inc : Complex.I • BesselPotentialSpace.inclusion hs_le1 χ.1 = η_s k := by
          change Complex.I • BesselPotentialSpace.inclusion hs_le1 ((-Complex.I) • Φ_hi) = η_s k
          rw [map_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
          exact BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM hs_le1 (φS k)
        have hχ_mom : -BesselPotentialSpace.inclusion hs_le2 (momentumOp N (2 * s + 1) k χ.1) =
            term k := by
          change -BesselPotentialSpace.inclusion hs_le2
              (momentumOp N (2 * s + 1) k ((-Complex.I) • Φ_hi)) = term k
          rw [map_smul, ← toBesselPotentialSpaceCLM_schwartzMomentumOp, map_smul,
            BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM, neg_smul, neg_neg]
          exact (map_smul (SchwartzMap.toBesselPotentialSpaceCLM s 2) Complex.I
            (schwartzMomentumOp N k (φS k))).symm
        refine IsSmallTimeReachable.of_closure fun ε hε ↦ ?_
        have hlim := tendsto_conj_momentumPropagator N hs w χ k
        obtain ⟨γ, hγ_dist, _⟩ :=
          ((Metric.tendsto_nhds.mp hlim ε hε).and self_mem_nhdsWithin).exists
        rw [hχ_inc, hχ_mom] at hγ_dist
        let y := expMulCLM N hs ((1 / γ) • η_s k)
          (freePropagator N s 0 (Pi.single k γ) (expMulCLM N hs ((-1 / γ) • η_s k) w))
        refine ⟨y, ?_, ?_⟩
        · rwa [← dist_eq_norm]
        · have h1 := ih w (Submodule.smul_mem _ (-1 / γ) (hη_mem k))
          have h2 := isSmallTimeReachable_freePropagator_single hs κ p
            (expMulCLM N hs ((-1 / γ) • η_s k) w) k γ
          have h3 := ih (freePropagator N s 0 (Pi.single k γ)
            (expMulCLM N hs ((-1 / γ) • η_s k) w)) (Submodule.smul_mem _ (1 / γ) (hη_mem k))
          exact (h1.trans h2).trans h3
      have hsum_reach : ∀ (S : Finset (Fin N)) (w : StateSpace N s),
          IsSmallTimeReachable N hs κ p w (expMulCLM N hs (∑ k ∈ S, term k) w) := by
        intro S
        classical
        induction S using Finset.induction with
        | empty =>
            intro w
            rw [Finset.sum_empty, expMulCLM_zero, ContinuousLinearMap.id_apply]
            exact IsSmallTimeReachable.refl hs κ p w
        | @insert k S hk ihS =>
            intro w
            rw [Finset.sum_insert hk, expMulCLM_add, ContinuousLinearMap.comp_apply]
            exact (ihS w).trans (hstep k (expMulCLM N hs (∑ j ∈ S, term j) w))
      rw [hφ_eq, expMulCLM_add, ContinuousLinearMap.comp_apply]
      exact (hsum_reach Finset.univ ψ₀).trans
        (ih (expMulCLM N hs (∑ k : Fin N, term k) ψ₀) hφ₀_mem)

/-- Small-time approximate controllability for arbitrary real Sobolev phases
`\varphi \in H^s(\mathbb{R}^N, \mathbb{R})` (`s > N/2`), deduced from Property `(P_n)` and
Lemma 5.2 (`dense_saturationUnion`). -/
theorem smallTime_controllability_realState {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) (κ : ℝ)
    (p : ℕ) (ψ₀ : StateSpace N s) (φ : RealStateSpace N s) :
    IsSmallTimeReachable N hs κ p ψ₀ (expMulCLM N hs (imagOfRealState s φ) ψ₀) := by
  refine IsSmallTimeReachable.of_closure fun ε hε ↦ ?_
  have hlim : Tendsto (fun u : StateSpace N s ↦ expMulCLM N hs u ψ₀)
      (𝓝 (imagOfRealState s φ)) (𝓝 (expMulCLM N hs (imagOfRealState s φ) ψ₀)) :=
    tendsto_expMulCLM_apply hs tendsto_id ψ₀
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hlim ε hε)
  have hcl : imagOfRealState s φ ∈ (saturationUnion N s).topologicalClosure :=
    dense_saturationUnion N (nonneg_of_half_dim_lt hs) (isImagBesselPotential_imagOfRealState s φ)
  obtain ⟨u, hu_union, hu_dist⟩ := Metric.mem_closure_iff.mp hcl δ hδ_pos
  obtain ⟨n, hu_sub⟩ := (mem_saturationUnion_iff N s u).mp hu_union
  refine ⟨expMulCLM N hs u ψ₀, ?_,
    isSmallTimeReachable_expMul_of_mem_saturationSubspace N hs κ p n ψ₀ hu_sub⟩
  rw [← dist_eq_norm]
  exact hδ (by rwa [dist_comm])

/-- **Theorem 1 (`thm:main-result`, `revised_ale_2.tex:109-112`).**
Let `s > N/2`, `\kappa \in \mathbb{R}`, and `p \in \mathbb{N}`. For any initial state
`\psi_0 \in H^s(\mathbb{R}^N, \mathbb{C})`, any real phase
`\phi \in H^{2s}(\mathbb{R}^N, \mathbb{R})`, and any `\varepsilon, T > 0`, there exist a time
`\tau \in [0, T)`, a piecewise constant control `ctrl` on `[0, \tau]`, and a mild solution `\psi`
of `(NLS)` from `\psi_0` satisfying `\|\psi(\tau) - e^{i\phi}\psi_0\|_{H^s} < \varepsilon`. -/
theorem smallTime_controllability {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) (κ : ℝ) (p : ℕ)
    (ψ₀ : StateSpace N s) (φ : RealStateSpace N (2 * s)) {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T) :
    ∃ τ ∈ Ico (0 : ℝ) T, ∃ (ctrl : ControlLaw N) (ψ : ℝ → StateSpace N s),
      IsPiecewiseConstantOn N τ ctrl ∧ IsNlsMildSolution N hs κ p ctrl ψ₀ τ ψ ∧
        ‖ψ τ - expMulCLM N hs
          (imagOfRealState s (ProbabilityTheory.realBesselInclusionCLM
            (by linarith [nonneg_of_half_dim_lt hs] : s ≤ 2 * s) φ))
          ψ₀‖ < ε :=
  (smallTime_controllability_realState hs κ p ψ₀
    (ProbabilityTheory.realBesselInclusionCLM
      (by linarith [nonneg_of_half_dim_lt hs] : s ≤ 2 * s) φ)).to_Ico hε hT

/-- **Corollary 2 (`thm:eigenmodes`, `revised_ale_2.tex:126-129`).**
For any measurable `S \subseteq \mathbb{R}^N` with `0 < |S| < \infty`, smooth compactly supported
cutoff `\rho` equal to `1` on `S`, frequencies `\xi, \nu \in \mathbb{R}^N`, and
`\varepsilon, T > 0`, there exist `\tau \in [0, T)`, a piecewise constant control `ctrl`, and a
mild solution `\psi` starting at `\phi_{\xi,S}` satisfying
`\|\psi(\tau) - \phi_{\nu,S}\|_{H^s(S)} < \varepsilon`. -/
theorem smallTime_eigenmode_controllability {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) (κ : ℝ)
    (p : ℕ) {S : Set (Space N)} (hS_meas : MeasurableSet S) (hS_pos : 0 < volume S)
    (hS_top : volume S ≠ ⊤) {ρ : Space N → ℝ} (hρ_smooth : ContDiff ℝ ∞ ρ)
    (hρ_cpt : HasCompactSupport ρ) (hρ_one : Set.EqOn ρ 1 S) (ξ ν : Space N) {ε T : ℝ}
    (hε : 0 < ε) (hT : 0 < T) :
    ∃ τ ∈ Ico (0 : ℝ) T, ∃ (ctrl : ControlLaw N) (ψ : ℝ → StateSpace N s),
      IsPiecewiseConstantOn N τ ctrl ∧
        IsNlsMildSolution N hs κ p ctrl (eigenmodeState N s S ρ hρ_smooth hρ_cpt ξ) τ ψ ∧
        ‖restrictToSet N (nonneg_of_half_dim_lt hs) S (ψ τ) -
          restrictToSet N (nonneg_of_half_dim_lt hs) S
            (eigenmodeState N s S ρ hρ_smooth hρ_cpt ν)‖ < ε := by
  have _ := hS_pos
  have _ := hS_top
  obtain ⟨τ, hτ, ctrl, ψ, hctrl, hψ, hclose⟩ :=
    smallTime_controllability hs κ p (eigenmodeState N s S ρ hρ_smooth hρ_cpt ξ)
      (eigenmodePhaseRealState N (2 * s) ρ hρ_smooth hρ_cpt ξ ν) hε hT
  rw [realBesselInclusionCLM_eigenmodePhaseRealState] at hclose
  refine ⟨τ, hτ, ctrl, ψ, hctrl, hψ, ?_⟩
  rw [← restrictToSet_expMulCLM_eigenmodeState_eq hs hS_meas hρ_smooth hρ_cpt hρ_one ξ ν,
    ← map_sub]
  exact (norm_restrictToSet_apply_le (nonneg_of_half_dim_lt hs) S _).trans_lt hclose

/-- Existence form of Corollary 2 (`thm:eigenmodes`) on any bounded measurable subset
`S \subseteq \mathbb{R}^N` of positive volume, automatically producing the smooth compactly
supported cutoff `\rho` with `\rho = 1` on `S` and `S \subseteq \mathrm{supp}(\rho)`. -/
theorem smallTime_eigenmode_controllability_of_isBounded {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (κ : ℝ) (p : ℕ) {S : Set (Space N)} (hS_bdd : Bornology.IsBounded S)
    (hS_meas : MeasurableSet S) (hS_pos : 0 < volume S) :
    ∃ (ρ : Space N → ℝ) (hρ_smooth : ContDiff ℝ ∞ ρ) (hρ_cpt : HasCompactSupport ρ),
      Set.EqOn ρ 1 S ∧ S ⊆ Function.support ρ ∧
        ∀ (ξ ν : Space N) {ε T : ℝ}, 0 < ε → 0 < T →
          ∃ τ ∈ Ico (0 : ℝ) T, ∃ (ctrl : ControlLaw N) (ψ : ℝ → StateSpace N s),
            IsPiecewiseConstantOn N τ ctrl ∧
              IsNlsMildSolution N hs κ p ctrl (eigenmodeState N s S ρ hρ_smooth hρ_cpt ξ) τ ψ ∧
              ‖restrictToSet N (nonneg_of_half_dim_lt hs) S (ψ τ) -
                restrictToSet N (nonneg_of_half_dim_lt hs) S
                  (eigenmodeState N s S ρ hρ_smooth hρ_cpt ν)‖ < ε := by
  obtain ⟨R, hSR⟩ := hS_bdd.subset_closedBall (0 : Space N)
  have hS_top : volume S ≠ ⊤ := ((measure_mono hSR).trans_lt measure_closedBall_lt_top).ne
  obtain ⟨ρ, hρ_smooth, hρ_cpt, hρ_one⟩ := exists_contDiff_cutoff_of_isBounded hS_bdd
  exact ⟨ρ, hρ_smooth, hρ_cpt, hρ_one, subset_support_of_eqOn_one hρ_one,
    fun ξ ν {_ _} hε hT ↦
      smallTime_eigenmode_controllability hs κ p hS_meas hS_pos hS_top hρ_smooth hρ_cpt hρ_one
        ξ ν hε hT⟩

private lemma hermiteMultiSobolev_zero_ne_zero {N : ℕ} (s : ℝ) :
    hermiteMultiSobolev N s 0 ≠ 0 := by
  intro h0
  have hs0 : (0 : ℝ) ≤ 0 := le_rfl
  have hae : (toL2 hs0 (BesselPotentialSpace.inclusion (le_refl 0)
      (SchwartzMap.toBesselPotentialSpaceCLM 0 2 (hermiteMultiSchwartz N 0))) :
      Space N → ℂ) =ᵐ[volume] 0 := by
    have hinc : BesselPotentialSpace.inclusion (le_refl 0)
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2 (hermiteMultiSchwartz N 0)) = 0 := by
      have hsub : (hermiteMultiSobolev N s 0).toDistr = 0 := by
        rw [h0, BesselPotentialSpace.toDistr_zero]
      have hsch : (SchwartzMap.toBesselPotentialSpaceCLM (E := Space N) (F := ℂ) 0 2
          (hermiteMultiSchwartz N 0)) = 0 := by
        refine BesselPotentialSpace.ext ?_
        rw [SchwartzMap.toDistr_toBesselPotentialSpaceCLM]
        change (hermiteMultiSchwartz N 0 : 𝓢'(Space N, ℂ)) = 0
        rw [← SchwartzMap.toDistr_toBesselPotentialSpaceCLM (s := s) (p := 2)]
        exact hsub
      rw [hsch, map_zero]
    rw [hinc, map_zero]
    exact Lp.coeFn_zero ℂ 2 volume
  obtain ⟨x, hx0, hxh⟩ := (hae.and (toL2_toBesselPotentialSpaceCLM_ae_eq hs0
    (hermiteMultiSchwartz N 0))).exists
  rw [BesselPotentialSpace.inclusion_self] at hx0
  have hx_eq : (hermiteMultiSchwartz N 0 x : ℂ) = 0 := hxh.symm.trans hx0
  rw [hermiteMultiSchwartz_apply, Complex.ofReal_eq_zero, hermiteMulti_zero_eq] at hx_eq
  have hpos : 0 < Real.pi ^ (-(N : ℝ) / 4) * Real.exp (-‖x‖ ^ 2 / 2) :=
    mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.exp_pos _)
  exact hpos.ne' hx_eq

private lemma exp_I_mul_ofReal_ne_one {r : ℝ} (hr0 : 0 < r) (hr2pi : r < 2 * Real.pi) :
    Complex.exp (Complex.I * (r : ℂ)) ≠ 1 := by
  intro hexp
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
  have h1 : Complex.I * (r : ℂ) = Complex.I * (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
    push_cast
    linear_combination hn
  have hprod : r = (n : ℝ) * (2 * Real.pi) :=
    Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero h1)
  have h2pi_pos : 0 < 2 * Real.pi := by linarith [Real.two_le_pi]
  have hn_pos : (0 : ℤ) < n := by
    rw [← Int.cast_lt (R := ℝ), Int.cast_zero]
    nlinarith
  have hn_lt : n < (1 : ℤ) := by
    rw [← Int.cast_lt (R := ℝ), Int.cast_one]
    nlinarith
  omega

/-- Joint non-vacuity witness for Theorem 1 (`smallTime_controllability`) and Corollary 2
(`smallTime_eigenmode_controllability`): in dimension `N = 1`, `s = 1 > 1/2`, `\kappa = 1`,
`p = 1`, the ground Hermite state `\psi_0 = h_0 \neq 0`, phase `\varphi = h_0 \in H^2 \setminus
\{0\}`, bounded set `S = \overline{B}(0, 1) \subset \mathbb{R}^1`, and distinct frequencies
`\xi = 0 \neq e_0 = \nu` jointly satisfy all hypotheses with nontrivial target
`e^{i\varphi}\psi_0 \neq \psi_0` and distinct eigenmodes `\phi_{\xi,S} \neq \phi_{\nu,S}` in
`H^1(S)`. -/
theorem smallTime_controllability_nonvacuous :
    ∃ (hs : ((1 : ℕ) : ℝ) / 2 < (1 : ℝ)) (ψ₀ : StateSpace 1 1)
      (φ : RealStateSpace 1 (2 * 1)) (S : Set (Space 1))
      (ρ : Space 1 → ℝ) (hρ_smooth : ContDiff ℝ ∞ ρ) (hρ_cpt : HasCompactSupport ρ)
      (ξ ν : Space 1),
      ψ₀ ≠ 0 ∧ φ ≠ 0 ∧
        expMulCLM 1 hs (imagOfRealState 1 (ProbabilityTheory.realBesselInclusionCLM
          (by linarith [nonneg_of_half_dim_lt hs] : (1 : ℝ) ≤ 2 * 1) φ)) ψ₀ ≠ ψ₀ ∧
        Bornology.IsBounded S ∧ MeasurableSet S ∧ 0 < volume S ∧ volume S ≠ ⊤ ∧
        Set.EqOn ρ 1 S ∧ S ⊆ Function.support ρ ∧ ξ ≠ ν ∧
        restrictToSet 1 (nonneg_of_half_dim_lt hs) S
          (eigenmodeState 1 1 S ρ hρ_smooth hρ_cpt ξ) ≠
        restrictToSet 1 (nonneg_of_half_dim_lt hs) S
          (eigenmodeState 1 1 S ρ hρ_smooth hρ_cpt ν) ∧
        (∀ {ε T : ℝ}, 0 < ε → 0 < T →
          ∃ τ ∈ Ico (0 : ℝ) T, ∃ (ctrl : ControlLaw 1) (ψ : ℝ → StateSpace 1 1),
            IsPiecewiseConstantOn 1 τ ctrl ∧ IsNlsMildSolution 1 hs 1 1 ctrl ψ₀ τ ψ ∧
              ‖ψ τ - expMulCLM 1 hs (imagOfRealState 1 (ProbabilityTheory.realBesselInclusionCLM
                (by linarith [nonneg_of_half_dim_lt hs] : (1 : ℝ) ≤ 2 * 1) φ)) ψ₀‖ < ε) ∧
        (∀ {ε T : ℝ}, 0 < ε → 0 < T →
          ∃ τ ∈ Ico (0 : ℝ) T, ∃ (ctrl : ControlLaw 1) (ψ : ℝ → StateSpace 1 1),
            IsPiecewiseConstantOn 1 τ ctrl ∧
              IsNlsMildSolution 1 hs 1 1 ctrl
                (eigenmodeState 1 1 S ρ hρ_smooth hρ_cpt ξ) τ ψ ∧
              ‖restrictToSet 1 (nonneg_of_half_dim_lt hs) S (ψ τ) -
                restrictToSet 1 (nonneg_of_half_dim_lt hs) S
                  (eigenmodeState 1 1 S ρ hρ_smooth hρ_cpt ν)‖ < ε) := by
  have hs : ((1 : ℕ) : ℝ) / 2 < (1 : ℝ) := by norm_num
  have hs0 : (0 : ℝ) ≤ 1 := nonneg_of_half_dim_lt hs
  let ψ₀ : StateSpace 1 1 := hermiteMultiSobolev 1 1 0
  let φ : RealStateSpace 1 (2 * 1) := hermiteMultiRealSobolev 1 (2 * 1) 0
  let S : Set (Space 1) := Metric.closedBall (0 : Space 1) 1
  have hS_bdd : Bornology.IsBounded S := Metric.isBounded_closedBall
  have hS_meas : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hS_pos : 0 < volume S := Metric.measure_closedBall_pos volume (0 : Space 1) zero_lt_one
  have hS_top : volume S ≠ ⊤ := measure_closedBall_lt_top.ne
  obtain ⟨ρ, hρ_smooth, hρ_cpt, hρ_one⟩ := exists_contDiff_cutoff_of_isBounded hS_bdd
  let ξ : Space 1 := 0
  let ν : Space 1 := EuclideanSpace.single 0 (1 : ℝ)
  have hψ₀_ne : ψ₀ ≠ 0 := hermiteMultiSobolev_zero_ne_zero 1
  have hφ_ne : φ ≠ 0 := fun h0 ↦ by
    have hv := congrArg Subtype.val h0
    rw [val_hermiteMultiRealSobolev] at hv
    exact hermiteMultiSobolev_zero_ne_zero (2 * 1) hv
  have hinc_φ : ProbabilityTheory.realBesselInclusionCLM (by linarith : (1 : ℝ) ≤ 2 * 1) φ =
      hermiteMultiRealSobolev 1 1 0 :=
    ProbabilityTheory.realBesselInclusionCLM_realSchwartz _ _
  have hexp_ne : expMulCLM 1 hs (imagOfRealState 1
      (ProbabilityTheory.realBesselInclusionCLM (by linarith : (1 : ℝ) ≤ 2 * 1) φ)) ψ₀ ≠ ψ₀ := by
    intro heq
    rw [hinc_φ, imagOfRealState_hermiteMultiRealSobolev] at heq
    have hL2 : (toL2 hs0 (expMulCLM 1 hs (Complex.I • hermiteMultiSobolev 1 1 0) ψ₀) :
        Space 1 → ℂ) = (toL2 hs0 ψ₀ : Space 1 → ℂ) :=
      congrArg (fun f : Lp ℂ 2 volume ↦ (f : Space 1 → ℂ)) (congrArg (toL2 hs0) heq)
    have hHerm : (toL2 hs0 (Complex.I • hermiteMultiSobolev 1 1 0) : Space 1 → ℂ) =ᵐ[volume]
        fun x : Space 1 ↦ Complex.I * (hermiteMulti 1 0 x : ℂ) := by
      filter_upwards [Lp.coeFn_smul Complex.I (toL2 hs0 (hermiteMultiSobolev 1 1 0)),
        toL2_toBesselPotentialSpaceCLM_ae_eq hs0 (hermiteMultiSchwartz 1 0)] with x hsm hcoe
      have hinc : (toL2 hs0 (Complex.I • hermiteMultiSobolev 1 1 0) : Space 1 → ℂ) x =
          (Complex.I • toL2 hs0 (hermiteMultiSobolev 1 1 0) : Lp ℂ 2 volume) x := by
        rw [map_smul]
      rw [hinc, hsm, Pi.smul_apply, smul_eq_mul]
      change Complex.I * (toL2 hs0 (SchwartzMap.toBesselPotentialSpaceCLM 1 2
        (hermiteMultiSchwartz 1 0)) : Space 1 → ℂ) x = _
      rw [hcoe, hermiteMultiSchwartz_apply]
    obtain ⟨x, hx_exp, hx_im, hx_ψ⟩ :=
      ((toL2_expMulCLM_ae_eq hs (Complex.I • hermiteMultiSobolev 1 1 0) ψ₀).and
        (hHerm.and (toL2_toBesselPotentialSpaceCLM_ae_eq hs0 (hermiteMultiSchwartz 1 0)))).exists
    have hx_pt := congrFun hL2 x
    dsimp only at hx_exp hx_im
    have hx_ψ' : (toL2 hs0 ψ₀ : Space 1 → ℂ) x = (hermiteMulti 1 0 x : ℂ) := by
      change (toL2 hs0 (SchwartzMap.toBesselPotentialSpaceCLM 1 2
        (hermiteMultiSchwartz 1 0)) : Space 1 → ℂ) x = _
      rw [hx_ψ, hermiteMultiSchwartz_apply]
    rw [hx_exp, hx_im, hx_ψ'] at hx_pt
    have hr_pos : 0 < hermiteMulti 1 0 x := by
      rw [hermiteMulti_zero_eq]
      exact mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.exp_pos _)
    have hr_le1 : hermiteMulti 1 0 x ≤ 1 := by
      rw [hermiteMulti_zero_eq]
      have hpi_le : Real.pi ^ (-(1 : ℕ) / 4 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by norm_num)
      have hexp_le : Real.exp (-‖x‖ ^ 2 / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖x‖])
      exact (mul_le_mul hpi_le hexp_le (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
    have hr_2pi : hermiteMulti 1 0 x < 2 * Real.pi :=
      hr_le1.trans_lt (by linarith [Real.two_le_pi])
    have hx_ne : (hermiteMulti 1 0 x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    exact exp_I_mul_ofReal_ne_one hr_pos hr_2pi ((mul_eq_right₀ hx_ne).mp hx_pt)
  have hξν : ξ ≠ ν := fun h ↦ by
    have h0 := congrArg (fun v : Space 1 ↦ v 0) h
    simp [ξ, ν] at h0
  have heig_ne :
      restrictToSet 1 hs0 S (eigenmodeState 1 1 S ρ hρ_smooth hρ_cpt ξ) ≠
      restrictToSet 1 hs0 S (eigenmodeState 1 1 S ρ hρ_smooth hρ_cpt ν) := by
    intro heq
    have hker : eigenmodeState 1 1 S ρ hρ_smooth hρ_cpt ξ -
        eigenmodeState 1 1 S ρ hρ_smooth hρ_cpt ν ∈ zeroOnSetSubmodule 1 hs0 S := by
      rw [← restrictToSet_eq_zero_iff, map_sub, heq, sub_self]
    rw [mem_zeroOnSetSubmodule_iff, map_sub] at hker
    let c : Space 1 := EuclideanSpace.single 0 (1 / 2 : ℝ)
    let B : Set (Space 1) := Metric.ball c (1 / 4 : ℝ)
    have hBS : B ⊆ S := fun x hx ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have hc : ‖c‖ = 1 / 2 := by
        rw [EuclideanSpace.norm_eq]
        simp [c]
      have hlt : ‖x‖ < 1 := calc
        ‖x‖ = ‖(x - c) + c‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - c‖ + ‖c‖ := norm_add_le _ _
        _ < 1 / 4 + 1 / 2 := add_lt_add_of_lt_of_le hx hc.le
        _ < 1 := by norm_num
      exact hlt.le
    have hB_pos : 0 < volume B := Metric.measure_ball_pos volume c (by norm_num)
    have hres_ne : (volume.restrict B : Measure (Space 1)) ≠ 0 :=
      fun h ↦ hB_pos.ne' (Measure.restrict_eq_zero.mp h)
    have hB_neBot : (ae (volume.restrict B : Measure (Space 1))).NeBot := ae_neBot.mpr hres_ne
    have hsub_ae := ae_mono (Measure.restrict_mono hBS le_rfl) hker
    have hae_sub := ae_mono (Measure.restrict_mono hBS le_rfl)
      (ae_restrict_of_ae (Lp.coeFn_sub
        (toL2 hs0 (eigenmodeState 1 1 S ρ hρ_smooth hρ_cpt ξ))
        (toL2 hs0 (eigenmodeState 1 1 S ρ hρ_smooth hρ_cpt ν))))
    have hae_ξ := ae_mono (Measure.restrict_mono hBS le_rfl) (ae_restrict_of_ae
      (toL2_eigenmodeState_ae_eq hs0 S ρ hρ_smooth hρ_cpt ξ))
    have hae_ν := ae_mono (Measure.restrict_mono hBS le_rfl) (ae_restrict_of_ae
      (toL2_eigenmodeState_ae_eq hs0 S ρ hρ_smooth hρ_cpt ν))
    have hae_mem : ∀ᵐ x ∂(volume.restrict B), x ∈ B :=
      ae_restrict_mem Metric.isOpen_ball.measurableSet
    have hall : ∀ᵐ x ∂(volume.restrict B),
        x ∈ B ∧
          ((toL2 hs0 (eigenmodeState 1 1 S ρ hρ_smooth hρ_cpt ξ) -
            toL2 hs0 (eigenmodeState 1 1 S ρ hρ_smooth hρ_cpt ν) : Lp ℂ 2 volume) :
            Space 1 → ℂ) x = 0 ∧
          ((toL2 hs0 (eigenmodeState 1 1 S ρ hρ_smooth hρ_cpt ξ) -
            toL2 hs0 (eigenmodeState 1 1 S ρ hρ_smooth hρ_cpt ν) : Lp ℂ 2 volume) :
            Space 1 → ℂ) x =
            (toL2 hs0 (eigenmodeState 1 1 S ρ hρ_smooth hρ_cpt ξ) : Space 1 → ℂ) x -
              (toL2 hs0 (eigenmodeState 1 1 S ρ hρ_smooth hρ_cpt ν) : Space 1 → ℂ) x ∧
          (toL2 hs0 (eigenmodeState 1 1 S ρ hρ_smooth hρ_cpt ξ) : Space 1 → ℂ) x =
            (((volume S).toReal)⁻¹ * ρ x : ℝ) * Complex.exp (Complex.I * (inner ℝ ξ x : ℂ)) ∧
          (toL2 hs0 (eigenmodeState 1 1 S ρ hρ_smooth hρ_cpt ν) : Space 1 → ℂ) x =
            (((volume S).toReal)⁻¹ * ρ x : ℝ) * Complex.exp (Complex.I * (inner ℝ ν x : ℂ)) := by
      filter_upwards [hae_mem, hsub_ae, hae_sub, hae_ξ, hae_ν] with x h1 h2 h3 h4 h5
      exact ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨x, hx_B, hx_ker, hx_sub, hx_ξ, hx_ν⟩ := hall.exists
    have hx_eq : (toL2 hs0 (eigenmodeState 1 1 S ρ hρ_smooth hρ_cpt ξ) : Space 1 → ℂ) x =
        (toL2 hs0 (eigenmodeState 1 1 S ρ hρ_smooth hρ_cpt ν) : Space 1 → ℂ) x := by
      have h1 : (toL2 hs0 (eigenmodeState 1 1 S ρ hρ_smooth hρ_cpt ξ) : Space 1 → ℂ) x -
          (toL2 hs0 (eigenmodeState 1 1 S ρ hρ_smooth hρ_cpt ν) : Space 1 → ℂ) x = 0 := by
        rw [← hx_sub]
        exact hx_ker
      exact sub_eq_zero.mp h1
    have hx_ρ : ρ x = 1 := hρ_one (hBS hx_B)
    rw [hx_ξ, hx_ν, hx_ρ, mul_one] at hx_eq
    have hvol_pos : 0 < (volume S).toReal := ENNReal.toReal_pos hS_pos.ne' hS_top
    have hvol_ne : (((volume S).toReal⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_ne_zero hvol_pos.ne')
    have hexp_eq := mul_left_cancel₀ hvol_ne hx_eq
    have hin_ξ : inner ℝ ξ x = 0 := by simp [ξ]
    have hin_ν : inner ℝ ν x = x 0 := by
      simp [ν, EuclideanSpace.inner_single_left]
    rw [hin_ξ, hin_ν, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hexp_eq
    have hcoord : |x 0 - 1 / 2| < 1 / 4 := by
      rw [Metric.mem_ball, dist_eq_norm] at hx_B
      have hle : |x 0 - 1 / 2| ≤ ‖x - c‖ := by
        simpa [c, Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - c) 0
      exact hle.trans_lt hx_B
    obtain ⟨hx_lo, hx_hi⟩ := abs_lt.mp hcoord
    have hx_pos : 0 < x 0 := by linarith
    have hx_2pi : x 0 < 2 * Real.pi := by linarith [Real.two_le_pi]
    exact exp_I_mul_ofReal_ne_one hx_pos hx_2pi hexp_eq.symm
  exact ⟨hs, ψ₀, φ, S, ρ, hρ_smooth, hρ_cpt, ξ, ν, hψ₀_ne, hφ_ne, hexp_ne,
    hS_bdd, hS_meas, hS_pos, hS_top, hρ_one, subset_support_of_eqOn_one hρ_one, hξν, heig_ne,
    fun hε hT ↦ smallTime_controllability hs 1 1 ψ₀ φ hε hT,
    fun hε hT ↦ smallTime_eigenmode_controllability hs 1 1 hS_meas hS_pos hS_top
      hρ_smooth hρ_cpt hρ_one ξ ν hε hT⟩

end Papers.arxiv_2307_15819
