module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Rybalko, D. M. Semenov, A. L. Fradkov,
   "Synchronization of Morris-Lecar mathematical models of neural activity", arXiv:2311.06955 (v1),
   https://arxiv.org/abs/2311.06955. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06955.Synchronization
public import Papers.arxiv_2311_06955.WellPosedness

/-!
# End-to-End Unconditional Adaptive Synchronization of Morris–Lecar Neurons

Combines global forward existence, uniqueness, and uniform coordinate boundedness
(`Papers.«arxiv-2311.06955».WellPosedness`) with Fradkov's speed-gradient asymptotic synchronization
and finite-time exact-synchronization exclusion (`Papers.«arxiv-2311.06955».Synchronization`) to
establish unconditional closed-loop synchronization on `[0, ∞)` for arbitrary initial conditions of
the 5D adaptive Morris–Lecar system (`\label{fin_syst}`), together with full instantiation on the
simulation benchmark `(11)` (`\label{init2}`).

## Main declarations

* `ODE.MorrisLecarParams.tendsto_sync_of_isAdaptiveSyncSolOn`: unconditional asymptotic
  synchronization (`V₁ - V₂ → 0`, `N₁ - N₂ → 0`, `morrisLecarGoal → 0`) and monotone bounded
  coupling convergence (`σ → σInf`) along every global trajectory of `(9)` on `[0, ∞)`, without
  assuming external state bounds.
* `ODE.MorrisLecarParams.existsUnique_adaptiveSyncSol_and_tendsto_sync`: for any `p.IsPhysical`,
  `0 < γ`, and arbitrary initial state `(V₁₀, N₁₀, V₂₀, N₂₀, σ₀) ∈ ℝ⁵`, there exists a unique
  global forward trajectory on `[0, ∞)` with uniformly bounded coordinates that synchronizes
  asymptotically while remaining strictly distinct at all finite times whenever `(V₁₀, N₁₀) ≠
  (V₂₀, N₂₀)`.
* `ODE.existsUnique_benchmark_init2_full_dynamics`: complete unconditional theorem for the paper's
  coupled simulation benchmark `(11)` (`\label{init2}`: `V₁₀ = -35, N₁₀ = 0.9, V₂₀ = 10, N₂₀ = 3,
  σ₀ = -1, γ = 0.5`).

## Source correspondence

* Closed-loop speed-gradient adaptive Morris–Lecar system and simulation benchmark (`main.tex`,
  lines 112–166, 200–209, `\label{ML_diff}`, `\label{fin_syst}`, `\label{init2}`) ->
  `ODE.MorrisLecarParams.tendsto_sync_of_isAdaptiveSyncSolOn`,
  `ODE.MorrisLecarParams.existsUnique_adaptiveSyncSol_and_tendsto_sync`,
  `ODE.existsUnique_benchmark_init2_full_dynamics`.

-/

@[expose] public section

open Filter ODE Set Topology

namespace Papers.arxiv_2311_06955

namespace MorrisLecarParams

/-- **Unconditional asymptotic synchronization along `[0, ∞)` trajectories**: for any biophysical
Morris–Lecar parameter set `hp : p.IsPhysical`, positive speed-gradient gain `0 < γ`, and global
closed-loop trajectory `p.IsAdaptiveSyncSolOn γ (Ici 0) V₁ N₁ V₂ N₂ σ` on `[0, ∞)`, the state
bounds hold automatically and `(V₁, N₁)` synchronizes asymptotically with `(V₂, N₂)` while `σ`
converges monotonically to a finite limit `σInf`. -/
theorem tendsto_sync_of_isAdaptiveSyncSolOn {p : MorrisLecarParams} (hp : p.IsPhysical)
    {γ : ℝ} {V₁ N₁ V₂ N₂ σ : ℝ → ℝ} (hγ : 0 < γ)
    (hsol : p.IsAdaptiveSyncSolOn γ (Ici 0) V₁ N₁ V₂ N₂ σ) :
    IsAsymptoticallyCoordSynchronized (fun t ↦ (V₁ t, N₁ t)) (fun t ↦ (V₂ t, N₂ t)) ∧
      Tendsto (fun t ↦ V₁ t - V₂ t) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ N₁ t - N₂ t) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ morrisLecarGoal (V₁ t - V₂ t) (N₁ t - N₂ t)) atTop (𝓝 0) ∧
      MonotoneOn σ (Ici 0) ∧ BddAbove (σ '' Ici 0) ∧
      ∃ σInf : ℝ, Tendsto σ atTop (𝓝 σInf) := by
  obtain ⟨M₁, M₂, M₃, M₄, _, _, _, _, hbdd⟩ := p.adaptiveSyncSol_bounded hp hγ hsol
  exact p.tendsto_sync_of_isAdaptiveSyncSolOn_Ici_bounded hp hγ hsol hbdd

/-- **Complete global well-posedness and adaptive synchronization theorem** for the 5D closed-loop
Morris–Lecar speed-gradient system (`IsAdaptiveSyncSolOn`): for any `hp : p.IsPhysical`, `0 < γ`,
and initial values `V₁₀, N₁₀, V₂₀, N₂₀, σ₀ : ℝ`, there exists a unique global solution on `[0, ∞)`
whose neural variables are uniformly bounded, whose synchronization error converges to zero as
`t → +∞`, whose adaptive coupling `σ` converges monotonically to a finite limit, and whose neuron
states remain distinct at every finite `t ≥ 0` whenever `(V₁₀, N₁₀) ≠ (V₂₀, N₂₀)`. -/
theorem existsUnique_adaptiveSyncSol_and_tendsto_sync {p : MorrisLecarParams} (hp : p.IsPhysical)
    {γ : ℝ} (hγ : 0 < γ) (V₁₀ N₁₀ V₂₀ N₂₀ σ₀ : ℝ) :
    ∃ V₁ N₁ V₂ N₂ σ : ℝ → ℝ,
      V₁ 0 = V₁₀ ∧ N₁ 0 = N₁₀ ∧ V₂ 0 = V₂₀ ∧ N₂ 0 = N₂₀ ∧ σ 0 = σ₀ ∧
      p.IsAdaptiveSyncSolOn γ (Ici 0) V₁ N₁ V₂ N₂ σ ∧
      (∃ M₁ M₂ M₃ M₄ : ℝ, 0 < M₁ ∧ 0 < M₂ ∧ 0 < M₃ ∧ 0 < M₄ ∧
        ∀ t ≥ 0, |V₁ t| ≤ M₁ ∧ |V₂ t| ≤ M₂ ∧ |N₁ t| ≤ M₃ ∧ |N₂ t| ≤ M₄) ∧
      IsAsymptoticallyCoordSynchronized (fun t ↦ (V₁ t, N₁ t)) (fun t ↦ (V₂ t, N₂ t)) ∧
      Tendsto (fun t ↦ V₁ t - V₂ t) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ N₁ t - N₂ t) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ morrisLecarGoal (V₁ t - V₂ t) (N₁ t - N₂ t)) atTop (𝓝 0) ∧
      MonotoneOn σ (Ici 0) ∧ BddAbove (σ '' Ici 0) ∧
      (∃ σInf : ℝ, Tendsto σ atTop (𝓝 σInf)) ∧
      ((V₁₀, N₁₀) ≠ (V₂₀, N₂₀) →
        ∀ t ≥ 0, (V₁ t, N₁ t) ≠ (V₂ t, N₂ t) ∧
          0 < morrisLecarGoal (V₁ t - V₂ t) (N₁ t - N₂ t)) ∧
      ∀ V₁' N₁' V₂' N₂' σ' : ℝ → ℝ,
        V₁' 0 = V₁₀ → N₁' 0 = N₁₀ → V₂' 0 = V₂₀ → N₂' 0 = N₂₀ → σ' 0 = σ₀ →
        p.IsAdaptiveSyncSolOn γ (Ici 0) V₁' N₁' V₂' N₂' σ' →
        EqOn V₁' V₁ (Ici 0) ∧ EqOn N₁' N₁ (Ici 0) ∧
          EqOn V₂' V₂ (Ici 0) ∧ EqOn N₂' N₂ (Ici 0) ∧ EqOn σ' σ (Ici 0) := by
  obtain ⟨V₁, N₁, V₂, N₂, σ, hV₁0, hN₁0, hV₂0, hN₂0, hσ0, hsol, _, _, huniq⟩ :=
    p.existsUnique_adaptiveSyncSol hp hγ V₁₀ N₁₀ V₂₀ N₂₀ σ₀
  obtain ⟨hsync, heV, heN, hQ, hmono, hbdd_σ, hlim_σ⟩ :=
    p.tendsto_sync_of_isAdaptiveSyncSolOn hp hγ hsol
  refine ⟨V₁, N₁, V₂, N₂, σ, hV₁0, hN₁0, hV₂0, hN₂0, hσ0, hsol,
    p.adaptiveSyncSol_bounded hp hγ hsol, hsync, heV, heN, hQ, hmono, hbdd_σ, hlim_σ, ?_, huniq⟩
  intro hne t ht
  have hne0 : (V₁ 0, N₁ 0) ≠ (V₂ 0, N₂ 0) := by rwa [hV₁0, hN₁0, hV₂0, hN₂0]
  exact p.ne_of_isAdaptiveSyncSolOn_of_ne hsol hne0 ht

end MorrisLecarParams

/-- **Complete global dynamics and asymptotic synchronization on the coupled benchmark
configuration**: for `(benchmarkMorrisLecarParams, init2AdaptiveState, init2Gamma)`
(`V₁₀ = -35, N₁₀ = 0.9, V₂₀ = 10, N₂₀ = 3, σ₀ = -1, γ = 0.5`), there exists a unique global
trajectory `(V₁, N₁, V₂, N₂, σ)` on `[0, ∞)` such that:
1. `N₁ t ∈ (0, 1)`, `N₂ t ∈ [0, 3]`, and all four neural variables are globally bounded on `[0, ∞)`;
2. `(V₁ t - V₂ t) → 0`, `(N₁ t - N₂ t) → 0`, and `morrisLecarGoal (V₁ t - V₂ t) (N₁ t - N₂ t) → 0`
   as `t → +∞`, while `σ` increases monotonically to a finite limit `σInf`;
3. `(V₁ t, N₁ t) ≠ (V₂ t, N₂ t)` and `0 < morrisLecarGoal (V₁ t - V₂ t) (N₁ t - N₂ t)` at every
   finite time `t ≥ 0` (so synchronization is strictly asymptotic rather than finite-time). -/
theorem existsUnique_benchmark_init2_full_dynamics :
    ∃ V₁ N₁ V₂ N₂ σ : ℝ → ℝ,
      ((V₁ 0, N₁ 0), (V₂ 0, N₂ 0), σ 0) = init2AdaptiveState ∧
      benchmarkMorrisLecarParams.IsAdaptiveSyncSolOn init2Gamma (Ici 0) V₁ N₁ V₂ N₂ σ ∧
      (∀ t ≥ 0, N₁ t ∈ Ioo 0 1 ∧ N₂ t ∈ Icc 0 3) ∧
      (∃ M₁ M₂ M₃ M₄ : ℝ, 0 < M₁ ∧ 0 < M₂ ∧ 0 < M₃ ∧ 0 < M₄ ∧
        ∀ t ≥ 0, |V₁ t| ≤ M₁ ∧ |V₂ t| ≤ M₂ ∧ |N₁ t| ≤ M₃ ∧ |N₂ t| ≤ M₄) ∧
      IsAsymptoticallyCoordSynchronized (fun t ↦ (V₁ t, N₁ t)) (fun t ↦ (V₂ t, N₂ t)) ∧
      Tendsto (fun t ↦ V₁ t - V₂ t) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ N₁ t - N₂ t) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ morrisLecarGoal (V₁ t - V₂ t) (N₁ t - N₂ t)) atTop (𝓝 0) ∧
      MonotoneOn σ (Ici 0) ∧ BddAbove (σ '' Ici 0) ∧
      (∃ σInf : ℝ, Tendsto σ atTop (𝓝 σInf)) ∧
      (∀ t ≥ 0, (V₁ t, N₁ t) ≠ (V₂ t, N₂ t) ∧
        0 < morrisLecarGoal (V₁ t - V₂ t) (N₁ t - N₂ t)) ∧
      ∀ V₁' N₁' V₂' N₂' σ' : ℝ → ℝ,
        ((V₁' 0, N₁' 0), (V₂' 0, N₂' 0), σ' 0) = init2AdaptiveState →
        benchmarkMorrisLecarParams.IsAdaptiveSyncSolOn init2Gamma (Ici 0) V₁' N₁' V₂' N₂' σ' →
        EqOn V₁' V₁ (Ici 0) ∧ EqOn N₁' N₁ (Ici 0) ∧
          EqOn V₂' V₂ (Ici 0) ∧ EqOn N₂' N₂ (Ici 0) ∧ EqOn σ' σ (Ici 0) := by
  obtain ⟨V₁, N₁, V₂, N₂, σ, hinit, hsol, hgate, hmono, hbdd, huniq⟩ :=
    existsUnique_benchmark_adaptiveSyncSol
  obtain ⟨hsync, heV, heN, hQ, _, hbdd_σ, hlim_σ⟩ :=
    benchmarkMorrisLecarParams.tendsto_sync_of_isAdaptiveSyncSolOn
      benchmarkMorrisLecarParams_isPhysical init2Gamma_pos hsol
  obtain ⟨hne_all, hpos_all, _⟩ := benchmark_init2_never_exact_sync hsol hinit
  exact ⟨V₁, N₁, V₂, N₂, σ, hinit, hsol,
    fun t ht ↦ ⟨(hgate t ht).1, (hgate t ht).2.1⟩, hbdd,
    hsync, heV, heN, hQ, hmono, hbdd_σ, hlim_σ,
    fun t ht ↦ ⟨hne_all t ht, hpos_all t ht⟩, huniq⟩

end Papers.arxiv_2311_06955
