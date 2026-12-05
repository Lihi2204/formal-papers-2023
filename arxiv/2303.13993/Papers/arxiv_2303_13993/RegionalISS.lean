module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilien Flayac, Girish Nair, Iman Shames,
   "Nonlinear Dual control based on Fast Moving Horizon estimation and Model Predictive Control
   with an observability constraint", arXiv:2303.13993 (v1), https://arxiv.org/abs/2303.13993,
   DOI: https://doi.org/10.1109/CDC45484.2021.9683222. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13993.Defs
public import PaperLib.Dynamics.HybridSystem.Stability
public import PaperLib.Optimization.Control.InvariantSet

/-!
# Regional Input-to-State Stability and ISS-Lyapunov Sufficiency

Formalization of Section 5.1 of Flayac, Nair, and Shames (arXiv:2303.13993v1) under standard Lean
axioms, built on `ODE.IsClassK`, `ODE.IsClassKInf`, `ODE.IsClassKL`, `Dynamics.invClassKInf`,
`Dynamics.stateRollout`, and `Dynamics.IsRobustPositiveInvariantSet`:

1. Bounded sequences, $\ell_\infty$ sequence norm, and uniform robust positive invariance.
2. Regional and global Input-to-State Stability (ISS).
3. Regional and global ISS-Lyapunov functions and one-step characterization.
4. Comparison-function closure and inequality helpers for class $\mathcal{K}$,
   $\mathcal{K}_\infty$, and `Dynamics.invClassKInf`.
5. Uniform trajectory ISS bound and sufficiency of a regional ISS-Lyapunov function for regional
   and global ISS.
6. Concrete `EuclideanSpace ℝ (Fin 2)` linear contraction non-vacuity witness.
-/

@[expose] public section

namespace Papers.arxiv_2303_13993

open Filter Metric PaperLib Set Topology

/-! ## 1. Bounded Sequences, Sequence Sup-Norm, and Uniform RPI -/

section SequenceNormAndRPI

/-- A sequence `w : ℕ → W` is bounded if its norms `{‖w t‖ | t : ℕ}` are bounded above. -/
def IsBoundedSeq {W : Type*} [SeminormedAddCommGroup W] (w : ℕ → W) : Prop :=
  BddAbove (Set.range (fun t ↦ ‖w t‖))

/-- Definitional characterization of `IsBoundedSeq`. -/
theorem isBoundedSeq_def {W : Type*} [SeminormedAddCommGroup W] (w : ℕ → W) :
    IsBoundedSeq w = BddAbove (Set.range (fun t ↦ ‖w t‖)) := rfl

/-- Equivalent characterization of `IsBoundedSeq`. -/
@[simp, grind =]
theorem isBoundedSeq_iff {W : Type*} [SeminormedAddCommGroup W] {w : ℕ → W} :
    IsBoundedSeq w ↔ BddAbove (Set.range (fun t ↦ ‖w t‖)) := Iff.rfl

/-- A sequence with uniformly bounded norms is `IsBoundedSeq`. -/
theorem isBoundedSeq_of_forall_norm_le {W : Type*} [SeminormedAddCommGroup W] {w : ℕ → W}
    {M : ℝ} (h : ∀ t : ℕ, ‖w t‖ ≤ M) : IsBoundedSeq w :=
  ⟨M, fun _ ⟨t, ht⟩ ↦ ht ▸ h t⟩

/-- The $\ell_\infty$ sequence norm `sup_{t : ℕ} ‖w t‖`. -/
noncomputable def seqLinfNorm {W : Type*} [SeminormedAddCommGroup W] (w : ℕ → W) : ℝ :=
  sSup (Set.range (fun t ↦ ‖w t‖))

/-- Definitional characterization of `seqLinfNorm`. -/
theorem seqLinfNorm_def {W : Type*} [SeminormedAddCommGroup W] (w : ℕ → W) :
    seqLinfNorm w = sSup (Set.range (fun t ↦ ‖w t‖)) := rfl

/-- The sequence $\ell_\infty$ norm is always nonnegative. -/
theorem seqLinfNorm_nonneg {W : Type*} [SeminormedAddCommGroup W] (w : ℕ → W) :
    0 ≤ seqLinfNorm w :=
  Real.sSup_nonneg fun _ ⟨t, ht⟩ ↦ ht ▸ norm_nonneg (w t)

/-- Every entry norm of a bounded sequence is at most `seqLinfNorm w`. -/
theorem norm_apply_le_seqLinfNorm {W : Type*} [SeminormedAddCommGroup W] {w : ℕ → W}
    (hw : IsBoundedSeq w) (t : ℕ) : ‖w t‖ ≤ seqLinfNorm w :=
  le_csSup hw ⟨t, rfl⟩

/-- Uniform bound on `seqLinfNorm w` from a pointwise norm bound `∀ t, ‖w t‖ ≤ M`. -/
theorem seqLinfNorm_le_of_forall {W : Type*} [SeminormedAddCommGroup W] {w : ℕ → W} {M : ℝ}
    (h : ∀ t : ℕ, ‖w t‖ ≤ M) : seqLinfNorm w ≤ M :=
  csSup_le (Set.range_nonempty _) fun _ ⟨t, ht⟩ ↦ ht ▸ h t

/-- Uniform robust positive invariance (RPI) of `Ω` for time-varying dynamics `g` under `𝒲`. -/
def IsUniformRPI {X W : Type*} (g : ℕ → X → W → X) (𝒲 : Set W) (Ω : Set X) : Prop :=
  ∀ t : ℕ, Dynamics.IsRobustPositiveInvariantSet (g t) Set.univ 𝒲 Ω

/-- Definitional characterization of `IsUniformRPI`. -/
theorem isUniformRPI_def {X W : Type*} (g : ℕ → X → W → X) (𝒲 : Set W) (Ω : Set X) :
    IsUniformRPI g 𝒲 Ω =
      (∀ t : ℕ, Dynamics.IsRobustPositiveInvariantSet (g t) Set.univ 𝒲 Ω) := rfl

/-- Equivalent characterization of `IsUniformRPI`. -/
@[simp, grind =]
theorem isUniformRPI_iff {X W : Type*} {g : ℕ → X → W → X} {𝒲 : Set W} {Ω : Set X} :
    IsUniformRPI g 𝒲 Ω ↔
      ∀ t : ℕ, Dynamics.IsRobustPositiveInvariantSet (g t) Set.univ 𝒲 Ω := Iff.rfl

/-- One-step invariance from `IsUniformRPI`. -/
theorem IsUniformRPI.step_mem {X W : Type*} {g : ℕ → X → W → X} {𝒲 : Set W} {Ω : Set X}
    (h : IsUniformRPI g 𝒲 Ω) {t : ℕ} {χ : X} (hχ : χ ∈ Ω) {w : W} (hw : w ∈ 𝒲) :
    g t χ w ∈ Ω :=
  (h t).step_mem hχ hw

/-- Pointwise invariance criterion for `IsUniformRPI`. -/
theorem isUniformRPI_of_step {X W : Type*} {g : ℕ → X → W → X} {𝒲 : Set W} {Ω : Set X}
    (h : ∀ t : ℕ, ∀ χ ∈ Ω, ∀ w ∈ 𝒲, g t χ w ∈ Ω) : IsUniformRPI g 𝒲 Ω :=
  fun t ↦ ⟨Set.subset_univ _, fun χ hχ w hw ↦ h t χ hχ w hw⟩

/-- State rollouts starting in a uniformly RPI set `Ω` under `𝒲`-valued disturbances remain
in `Ω` for all `t : ℕ`. -/
theorem IsUniformRPI.stateRollout_mem {X W : Type*} {g : ℕ → X → W → X} {𝒲 : Set W}
    {Ω : Set X} (h : IsUniformRPI g 𝒲 Ω) {w : ℕ → W} (hw : ∀ t, w t ∈ 𝒲) {χ₀ : X}
    (hχ₀ : χ₀ ∈ Ω) : ∀ t : ℕ, Dynamics.stateRollout g χ₀ w t ∈ Ω := by
  intro t
  induction t with
  | zero => simpa only [Dynamics.stateRollout_zero] using hχ₀
  | succ k ih =>
    rw [Dynamics.stateRollout_succ]
    exact h.step_mem ih (hw k)

end SequenceNormAndRPI

/-! ## 2. Regional and Global Input-to-State Stability -/

section RegionalISSDef

/-- Regional Input-to-State Stability (ISS) of discrete-time system `g` on `Ω` with respect to
disturbance set `𝒲`. -/
def IsRegionallyISS {X W : Type*} [NormedAddCommGroup X] [NormedAddCommGroup W]
    (g : ℕ → X → W → X) (𝒲 : Set W) (Ω : Set X) : Prop :=
  IsUniformRPI g 𝒲 Ω ∧ (0 : X) ∈ interior Ω ∧
    ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ), ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
      ∀ (w : ℕ → W), (∀ t, w t ∈ 𝒲) → IsBoundedSeq w → ∀ χ₀ ∈ Ω, ∀ t : ℕ,
        ‖Dynamics.stateRollout g χ₀ w t‖ ≤ β ‖χ₀‖ (t : ℝ) + γ (seqLinfNorm w)

/-- Definitional characterization of `IsRegionallyISS`. -/
theorem isRegionallyISS_def {X W : Type*} [NormedAddCommGroup X] [NormedAddCommGroup W]
    (g : ℕ → X → W → X) (𝒲 : Set W) (Ω : Set X) :
    IsRegionallyISS g 𝒲 Ω =
      (IsUniformRPI g 𝒲 Ω ∧ (0 : X) ∈ interior Ω ∧
        ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ), ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
          ∀ (w : ℕ → W), (∀ t, w t ∈ 𝒲) → IsBoundedSeq w → ∀ χ₀ ∈ Ω, ∀ t : ℕ,
            ‖Dynamics.stateRollout g χ₀ w t‖ ≤ β ‖χ₀‖ (t : ℝ) + γ (seqLinfNorm w)) := rfl

/-- Equivalent characterization of `IsRegionallyISS`. -/
@[simp, grind =]
theorem isRegionallyISS_iff {X W : Type*} [NormedAddCommGroup X] [NormedAddCommGroup W]
    {g : ℕ → X → W → X} {𝒲 : Set W} {Ω : Set X} :
    IsRegionallyISS g 𝒲 Ω ↔
      IsUniformRPI g 𝒲 Ω ∧ (0 : X) ∈ interior Ω ∧
        ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ), ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
          ∀ (w : ℕ → W), (∀ t, w t ∈ 𝒲) → IsBoundedSeq w → ∀ χ₀ ∈ Ω, ∀ t : ℕ,
            ‖Dynamics.stateRollout g χ₀ w t‖ ≤ β ‖χ₀‖ (t : ℝ) + γ (seqLinfNorm w) := Iff.rfl

/-- Global Input-to-State Stability (ISS) of discrete-time system `g` under `𝒲`. -/
def IsGloballyISS {X W : Type*} [NormedAddCommGroup X] [NormedAddCommGroup W]
    (g : ℕ → X → W → X) (𝒲 : Set W) : Prop :=
  IsRegionallyISS g 𝒲 Set.univ

/-- Definitional characterization of `IsGloballyISS`. -/
theorem isGloballyISS_def {X W : Type*} [NormedAddCommGroup X] [NormedAddCommGroup W]
    (g : ℕ → X → W → X) (𝒲 : Set W) :
    IsGloballyISS g 𝒲 = IsRegionallyISS g 𝒲 Set.univ := rfl

/-- Equivalent characterization of `IsGloballyISS`. -/
@[simp, grind =]
theorem isGloballyISS_iff {X W : Type*} [NormedAddCommGroup X] [NormedAddCommGroup W]
    {g : ℕ → X → W → X} {𝒲 : Set W} :
    IsGloballyISS g 𝒲 ↔ IsRegionallyISS g 𝒲 Set.univ := Iff.rfl

end RegionalISSDef

/-! ## 3. Regional and Global ISS-Lyapunov Functions -/

section RegionalISSLyapunovDef

/-- Regional ISS-Lyapunov function `V` on `Ω` for discrete-time system `g` under `𝒲`. -/
def IsRegionalISSLyapunov {X W : Type*} [NormedAddCommGroup X] [NormedAddCommGroup W]
    (g : ℕ → X → W → X) (𝒲 : Set W) (Ω : Set X) (V : X → ℝ) : Prop :=
  IsUniformRPI g 𝒲 Ω ∧ (0 : X) ∈ interior Ω ∧ (∀ χ ∈ Ω, 0 ≤ V χ) ∧
    ∃ (αLow αHigh α σ : ℝ → ℝ),
      ODE.IsClassKInf αLow ∧ ODE.IsClassKInf αHigh ∧ ODE.IsClassKInf α ∧ ODE.IsClassK σ ∧
      (∀ χ ∈ Ω, αLow ‖χ‖ ≤ V χ ∧ V χ ≤ αHigh ‖χ‖) ∧
      (∀ (w : ℕ → W), (∀ t, w t ∈ 𝒲) → ∀ χ₀ ∈ Ω, ∀ t : ℕ,
        V (Dynamics.stateRollout g χ₀ w (t + 1)) - V (Dynamics.stateRollout g χ₀ w t) ≤
          -α ‖Dynamics.stateRollout g χ₀ w t‖ + σ ‖w t‖)

/-- Definitional characterization of `IsRegionalISSLyapunov`. -/
theorem isRegionalISSLyapunov_def {X W : Type*} [NormedAddCommGroup X] [NormedAddCommGroup W]
    (g : ℕ → X → W → X) (𝒲 : Set W) (Ω : Set X) (V : X → ℝ) :
    IsRegionalISSLyapunov g 𝒲 Ω V =
      (IsUniformRPI g 𝒲 Ω ∧ (0 : X) ∈ interior Ω ∧ (∀ χ ∈ Ω, 0 ≤ V χ) ∧
        ∃ (αLow αHigh α σ : ℝ → ℝ),
          ODE.IsClassKInf αLow ∧ ODE.IsClassKInf αHigh ∧ ODE.IsClassKInf α ∧ ODE.IsClassK σ ∧
          (∀ χ ∈ Ω, αLow ‖χ‖ ≤ V χ ∧ V χ ≤ αHigh ‖χ‖) ∧
          (∀ (w : ℕ → W), (∀ t, w t ∈ 𝒲) → ∀ χ₀ ∈ Ω, ∀ t : ℕ,
            V (Dynamics.stateRollout g χ₀ w (t + 1)) - V (Dynamics.stateRollout g χ₀ w t) ≤
              -α ‖Dynamics.stateRollout g χ₀ w t‖ + σ ‖w t‖)) := rfl

/-- Equivalent characterization of `IsRegionalISSLyapunov`. -/
@[simp, grind =]
theorem isRegionalISSLyapunov_iff {X W : Type*} [NormedAddCommGroup X] [NormedAddCommGroup W]
    {g : ℕ → X → W → X} {𝒲 : Set W} {Ω : Set X} {V : X → ℝ} :
    IsRegionalISSLyapunov g 𝒲 Ω V ↔
      IsUniformRPI g 𝒲 Ω ∧ (0 : X) ∈ interior Ω ∧ (∀ χ ∈ Ω, 0 ≤ V χ) ∧
        ∃ (αLow αHigh α σ : ℝ → ℝ),
          ODE.IsClassKInf αLow ∧ ODE.IsClassKInf αHigh ∧ ODE.IsClassKInf α ∧ ODE.IsClassK σ ∧
          (∀ χ ∈ Ω, αLow ‖χ‖ ≤ V χ ∧ V χ ≤ αHigh ‖χ‖) ∧
          (∀ (w : ℕ → W), (∀ t, w t ∈ 𝒲) → ∀ χ₀ ∈ Ω, ∀ t : ℕ,
            V (Dynamics.stateRollout g χ₀ w (t + 1)) - V (Dynamics.stateRollout g χ₀ w t) ≤
              -α ‖Dynamics.stateRollout g χ₀ w t‖ + σ ‖w t‖) := Iff.rfl

/-- Global ISS-Lyapunov function `V` for discrete-time system `g` under `𝒲`. -/
def IsGlobalISSLyapunov {X W : Type*} [NormedAddCommGroup X] [NormedAddCommGroup W]
    (g : ℕ → X → W → X) (𝒲 : Set W) (V : X → ℝ) : Prop :=
  IsRegionalISSLyapunov g 𝒲 Set.univ V

/-- Definitional characterization of `IsGlobalISSLyapunov`. -/
theorem isGlobalISSLyapunov_def {X W : Type*} [NormedAddCommGroup X] [NormedAddCommGroup W]
    (g : ℕ → X → W → X) (𝒲 : Set W) (V : X → ℝ) :
    IsGlobalISSLyapunov g 𝒲 V = IsRegionalISSLyapunov g 𝒲 Set.univ V := rfl

/-- Equivalent characterization of `IsGlobalISSLyapunov`. -/
@[simp, grind =]
theorem isGlobalISSLyapunov_iff {X W : Type*} [NormedAddCommGroup X] [NormedAddCommGroup W]
    {g : ℕ → X → W → X} {𝒲 : Set W} {V : X → ℝ} :
    IsGlobalISSLyapunov g 𝒲 V ↔ IsRegionalISSLyapunov g 𝒲 Set.univ V := Iff.rfl

/-- Construct `IsRegionalISSLyapunov` from a pointwise one-step dissipation inequality on `Ω`. -/
theorem isRegionalISSLyapunov_of_step {X W : Type*} [NormedAddCommGroup X] [NormedAddCommGroup W]
    {g : ℕ → X → W → X} {𝒲 : Set W} {Ω : Set X} {V : X → ℝ}
    {αLow αHigh α σ : ℝ → ℝ}
    (hRPI : IsUniformRPI g 𝒲 Ω) (h0 : (0 : X) ∈ interior Ω)
    (hLow : ODE.IsClassKInf αLow) (hHigh : ODE.IsClassKInf αHigh)
    (hα : ODE.IsClassKInf α) (hσ : ODE.IsClassK σ)
    (hbounds : ∀ χ ∈ Ω, αLow ‖χ‖ ≤ V χ ∧ V χ ≤ αHigh ‖χ‖)
    (hstep : ∀ t : ℕ, ∀ χ ∈ Ω, ∀ w ∈ 𝒲, V (g t χ w) - V χ ≤ -α ‖χ‖ + σ ‖w‖) :
    IsRegionalISSLyapunov g 𝒲 Ω V := by
  refine ⟨hRPI, h0, fun χ hχ ↦ (hLow.isClassK.nonneg (norm_nonneg χ)).trans (hbounds χ hχ).1,
    αLow, αHigh, α, σ, hLow, hHigh, hα, hσ, hbounds, fun w hw χ₀ hχ₀ t ↦ ?_⟩
  rw [Dynamics.stateRollout_succ]
  exact hstep t _ (hRPI.stateRollout_mem hw hχ₀ t) (w t) (hw t)

end RegionalISSLyapunovDef

/-! ## 4. Comparison-Function Helpers -/

section ComparisonHelpers

/-- Pointwise minimum of two class-$\mathcal{K}$ functions is class $\mathcal{K}$. -/
theorem isClassK_min {f₁ f₂ : ℝ → ℝ} (hf₁ : ODE.IsClassK f₁) (hf₂ : ODE.IsClassK f₂) :
    ODE.IsClassK (fun r ↦ min (f₁ r) (f₂ r)) :=
  ⟨continuous_min.comp_continuousOn (hf₁.continuousOn.prodMk hf₂.continuousOn),
    by simp [hf₁.map_zero, hf₂.map_zero],
    fun _ ha _ hb hab ↦ min_lt_min (hf₁.strictMonoOn ha hb hab) (hf₂.strictMonoOn ha hb hab)⟩

/-- Pointwise maximum of two class-$\mathcal{K}$ functions is class $\mathcal{K}$. -/
theorem isClassK_max {f₁ f₂ : ℝ → ℝ} (hf₁ : ODE.IsClassK f₁) (hf₂ : ODE.IsClassK f₂) :
    ODE.IsClassK (fun r ↦ max (f₁ r) (f₂ r)) :=
  ⟨continuous_max.comp_continuousOn (hf₁.continuousOn.prodMk hf₂.continuousOn),
    by simp [hf₁.map_zero, hf₂.map_zero],
    fun _ ha _ hb hab ↦ max_lt_max (hf₁.strictMonoOn ha hb hab) (hf₂.strictMonoOn ha hb hab)⟩

/-- Pointwise minimum of two class-$\mathcal{K}_\infty$ functions is class $\mathcal{K}_\infty$. -/
theorem isClassKInf_min {f₁ f₂ : ℝ → ℝ} (hf₁ : ODE.IsClassKInf f₁) (hf₂ : ODE.IsClassKInf f₂) :
    ODE.IsClassKInf (fun r ↦ min (f₁ r) (f₂ r)) := by
  refine ⟨isClassK_min hf₁.isClassK hf₂.isClassK, Filter.tendsto_atTop.mpr fun b ↦ ?_⟩
  filter_upwards [hf₁.tendsto_atTop.eventually_ge_atTop b,
    hf₂.tendsto_atTop.eventually_ge_atTop b] with r hr₁ hr₂
  exact le_min hr₁ hr₂

/-- Pointwise maximum of two class-$\mathcal{K}_\infty$ functions is class $\mathcal{K}_\infty$. -/
theorem isClassKInf_max {f₁ f₂ : ℝ → ℝ} (hf₁ : ODE.IsClassKInf f₁) (hf₂ : ODE.IsClassKInf f₂) :
    ODE.IsClassKInf (fun r ↦ max (f₁ r) (f₂ r)) :=
  ⟨isClassK_max hf₁.isClassK hf₂.isClassK,
    tendsto_atTop_mono (fun _ ↦ le_max_left _ _) hf₁.tendsto_atTop⟩

/-- Composition of a class-$\mathcal{K}$ function with a class-$\mathcal{K}_\infty$ function is
class $\mathcal{K}$. -/
theorem isClassK_comp_kInf {f g : ℝ → ℝ} (hf : ODE.IsClassK f) (hg : ODE.IsClassKInf g) :
    ODE.IsClassK (fun r ↦ f (g r)) :=
  hf.comp hg.isClassK

/-- Sum of a class-$\mathcal{K}$ function and a continuous nondecreasing function vanishing at `0`
is class $\mathcal{K}$. -/
theorem isClassK_add_of_le {f g : ℝ → ℝ} (hf : ODE.IsClassK f)
    (hg_cont : ContinuousOn g (Set.Ici 0)) (hg0 : g 0 = 0) (hg_mono : MonotoneOn g (Set.Ici 0)) :
    ODE.IsClassK (fun r ↦ f r + g r) :=
  ⟨hf.continuousOn.add hg_cont, by simp [hf.map_zero, hg0],
    fun _ ha _ hb hab ↦ add_lt_add_of_lt_of_le (hf.strictMonoOn ha hb hab) (hg_mono ha hb hab.le)⟩

/-- Composition of two class-$\mathcal{K}_\infty$ functions is class $\mathcal{K}_\infty$. -/
theorem isClassKInf_comp_kInf {f g : ℝ → ℝ} (hf : ODE.IsClassKInf f) (hg : ODE.IsClassKInf g) :
    ODE.IsClassKInf (fun r ↦ f (g r)) :=
  hf.comp hg

/-- Triangle-like doubling bound `f (r₁ + r₂) ≤ f (2 * r₁) + f (2 * r₂)` for class $\mathcal{K}$
functions on nonnegative arguments. -/
theorem classK_add_le_double {f : ℝ → ℝ} (hf : ODE.IsClassK f) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) : f (r₁ + r₂) ≤ f (2 * r₁) + f (2 * r₂) := by
  rcases le_total r₁ r₂ with h | h
  · have h1 := hf.monotoneOn (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith))
      (by linarith : r₁ + r₂ ≤ 2 * r₂)
    linarith [hf.nonneg (by linarith : 0 ≤ 2 * r₁)]
  · have h1 := hf.monotoneOn (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith))
      (by linarith : r₁ + r₂ ≤ 2 * r₁)
    linarith [hf.nonneg (by linarith : 0 ≤ 2 * r₂)]

/-- Doubling subadditivity bound for `Dynamics.invClassKInf` of a class-$\mathcal{K}_\infty$
function. -/
theorem invClassKInf_le_add {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Dynamics.invClassKInf α hα (a + b) ≤
      Dynamics.invClassKInf α hα (2 * a) + Dynamics.invClassKInf α hα (2 * b) :=
  classK_add_le_double (Dynamics.isClassKInf_invClassKInf hα).isClassK ha hb

end ComparisonHelpers

/-! ## 5. Proposition 5.1: Regional ISS from a Regional ISS-Lyapunov Function -/

section LyapunovToISS

private noncomputable def decayEnvelope (ρ : ℝ → ℝ) (v : ℝ) : ℝ :=
  sSup ((fun s ↦ max (0 : ℝ) (s - ρ s)) '' Set.Icc 0 v)

private noncomputable def hDecayStep (ρ : ℝ → ℝ) (v : ℝ) : ℝ :=
  (v + decayEnvelope ρ v) / 2

private lemma decayEnvelope_zero (ρ : ℝ → ℝ) (hρ : ODE.IsClassK ρ) :
    decayEnvelope ρ 0 = 0 := by
  simp [decayEnvelope, hρ.map_zero]

private lemma exists_max_decayEnvelope {ρ : ℝ → ℝ} (hρ : ODE.IsClassK ρ) {v : ℝ} (hv : 0 ≤ v) :
    ∃ s ∈ Set.Icc 0 v,
      decayEnvelope ρ v = max (0 : ℝ) (s - ρ s) ∧
        ∀ u ∈ Set.Icc 0 v, max (0 : ℝ) (u - ρ u) ≤ decayEnvelope ρ v := by
  let φ : ℝ → ℝ := fun s ↦ max (0 : ℝ) (s - ρ s)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 v) :=
    continuous_max.comp_continuousOn (continuousOn_const.prodMk
      ((continuousOn_id.sub hρ.continuousOn).mono Set.Icc_subset_Ici_self))
  obtain ⟨s, hs_mem, hs_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, Set.left_mem_Icc.mpr hv⟩ hφ_cont
  have hsup : decayEnvelope ρ v = φ s :=
    csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨φ 0, ⟨0, Set.left_mem_Icc.mpr hv, rfl⟩⟩
      (fun _ ⟨u, hu, hu_eq⟩ ↦ hu_eq ▸ hs_max hu) fun w hw ↦ ⟨φ s, ⟨s, hs_mem, rfl⟩, hw⟩
  exact ⟨s, hs_mem, hsup, fun u hu ↦ hsup ▸ hs_max hu⟩

private lemma le_decayEnvelope {ρ : ℝ → ℝ} (hρ : ODE.IsClassK ρ) {v : ℝ} (hv : 0 ≤ v) :
    max (0 : ℝ) (v - ρ v) ≤ decayEnvelope ρ v :=
  (exists_max_decayEnvelope hρ hv).choose_spec.2.2 v (Set.right_mem_Icc.mpr hv)

private lemma decayEnvelope_lt {ρ : ℝ → ℝ} (hρ : ODE.IsClassK ρ) {v : ℝ} (hv : 0 < v) :
    decayEnvelope ρ v < v := by
  obtain ⟨s, hs_mem, hsup, _⟩ := exists_max_decayEnvelope hρ hv.le
  rw [hsup]
  rcases eq_or_lt_of_le hs_mem.1 with rfl | hs_pos
  · simpa [hρ.map_zero] using hv
  · exact max_lt hv (by linarith [hρ.pos hs_pos, hs_mem.2])

private lemma decayEnvelope_mono {ρ : ℝ → ℝ} (hρ : ODE.IsClassK ρ) :
    MonotoneOn (decayEnvelope ρ) (Set.Ici 0) := by
  intro u hu v hv huv
  obtain ⟨_, _, _, hle⟩ := exists_max_decayEnvelope hρ hv
  exact csSup_le_csSup ⟨decayEnvelope ρ v, fun _ ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ hle x hx⟩
    ⟨_, ⟨0, Set.left_mem_Icc.mpr hu, rfl⟩⟩ (Set.image_mono (Set.Icc_subset_Icc_right huv))

private lemma decayEnvelope_sub_lt {ρ : ℝ → ℝ} (hρ : ODE.IsClassK ρ) {u v ε : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hε : 0 < ε)
    (hφ_close : ∀ s ∈ Set.Icc u v, max (0 : ℝ) (s - ρ s) - max (0 : ℝ) (u - ρ u) < ε) :
    decayEnvelope ρ v - decayEnvelope ρ u < ε := by
  obtain ⟨s, hs_mem, hsup, _⟩ := exists_max_decayEnvelope hρ (hu.trans huv)
  rcases le_or_gt s u with hsu | hsu
  · have hle' : decayEnvelope ρ v ≤ decayEnvelope ρ u := by
      rw [hsup]
      exact (exists_max_decayEnvelope hρ hu).choose_spec.2.2 s ⟨hs_mem.1, hsu⟩
    linarith
  · linarith [hsup, hφ_close s ⟨hsu.le, hs_mem.2⟩, le_decayEnvelope hρ hu]

private lemma decayEnvelope_continuousOn {ρ : ℝ → ℝ} (hρ : ODE.IsClassK ρ) :
    ContinuousOn (decayEnvelope ρ) (Set.Ici 0) := by
  intro v₀ hv₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let φ : ℝ → ℝ := fun s ↦ max (0 : ℝ) (s - ρ s)
  have hφ_cont : ContinuousOn φ (Set.Ici 0) :=
    continuous_max.comp_continuousOn
      (continuousOn_const.prodMk (continuousOn_id.sub hρ.continuousOn))
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousWithinAt_iff.mp (hφ_cont v₀ hv₀) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun v hv hdist ↦ ?_⟩
  rcases le_total v v₀ with hle | hle
  · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (decayEnvelope_mono hρ hv hv₀ hle)), neg_sub]
    refine decayEnvelope_sub_lt hρ hv hle hε fun s hs ↦ ?_
    have hv_dist : v₀ - v < δ := by
      rwa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hdist
    have hs_dist : dist s v₀ < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub]
      linarith [hs.1]
    have hφs := hball (hv.trans hs.1) hs_dist
    have hφv := hball hv hdist
    rw [Real.dist_eq, abs_lt] at hφs hφv
    dsimp only [φ] at hφs hφv
    linarith
  · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (decayEnvelope_mono hρ hv₀ hv hle))]
    refine decayEnvelope_sub_lt hρ hv₀ hle hε fun s hs ↦ ?_
    have hv_dist : v - v₀ < δ := by
      rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)] at hdist
    have hs_dist : dist s v₀ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      linarith [hs.2]
    have hφs := hball (hv₀.trans hs.1) hs_dist
    rw [Real.dist_eq, abs_lt] at hφs
    dsimp only [φ] at hφs
    linarith

private lemma isClassK_hDecayStep {ρ : ℝ → ℝ} (hρ : ODE.IsClassK ρ) :
    ODE.IsClassK (hDecayStep ρ) := by
  have hhalf := (isClassK_add_of_le ODE.isClassK_id (decayEnvelope_continuousOn hρ)
    (decayEnvelope_zero ρ hρ) (decayEnvelope_mono hρ)).const_mul (by norm_num : (0 : ℝ) < 1 / 2)
  have heq : (fun v ↦ (1 / 2 : ℝ) * (id v + decayEnvelope ρ v)) = hDecayStep ρ :=
    funext fun _ ↦ by dsimp only [hDecayStep, id]; ring
  rwa [heq] at hhalf

private lemma le_hDecayStep {ρ : ℝ → ℝ} (hρ : ODE.IsClassK ρ) {v : ℝ} (hv : 0 ≤ v) :
    max (0 : ℝ) (v - ρ v) ≤ hDecayStep ρ v := by
  dsimp only [hDecayStep]
  linarith [max_le hv (by linarith [hρ.nonneg hv] : v - ρ v ≤ v), le_decayEnvelope hρ hv]

private lemma hDecayStep_lt {ρ : ℝ → ℝ} (hρ : ODE.IsClassK ρ) {v : ℝ} (hv : 0 < v) :
    hDecayStep ρ v < v := by
  dsimp only [hDecayStep]; linarith [decayEnvelope_lt hρ hv]

private noncomputable def iterDecayKL (f : ℝ → ℝ) (r t : ℝ) : ℝ :=
  (1 - (t - ↑⌊t⌋₊)) * f^[⌊t⌋₊] r + (t - ↑⌊t⌋₊) * f^[⌊t⌋₊ + 1] r

private lemma iterDecayKL_natCast (f : ℝ → ℝ) (r : ℝ) (k : ℕ) :
    iterDecayKL f r (k : ℝ) = f^[k] r := by simp [iterDecayKL]

private lemma iterate_isClassK {f : ℝ → ℝ} (hf : ODE.IsClassK f) (k : ℕ) :
    ODE.IsClassK (fun r ↦ f^[k] r) := by
  induction k with
  | zero => exact ODE.isClassK_id
  | succ k ih =>
    have hcomp : ODE.IsClassK (fun r ↦ f (f^[k] r)) := hf.comp ih
    simpa only [Function.iterate_succ_apply'] using hcomp

private lemma iterate_antitone {f : ℝ → ℝ} (hf : ODE.IsClassK f)
    (hf_lt : ∀ v > 0, f v < v) {r : ℝ} (hr : 0 ≤ r) :
    Antitone (fun k : ℕ ↦ f^[k] r) := by
  have hnonneg : ∀ k : ℕ, 0 ≤ f^[k] r := fun k ↦ (iterate_isClassK hf k).nonneg hr
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [Function.iterate_succ_apply']
  rcases eq_or_lt_of_le (hnonneg k) with hk | hk
  · rw [← hk, hf.map_zero]
  · exact (hf_lt _ hk).le

private lemma tendsto_iterate_zero {f : ℝ → ℝ} (hf : ODE.IsClassK f)
    (hf_lt : ∀ v > 0, f v < v) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun k : ℕ ↦ f^[k] r) atTop (𝓝 0) := by
  have hanti : Antitone (fun k : ℕ ↦ f^[k] r) := iterate_antitone hf hf_lt hr
  have hnonneg : ∀ k : ℕ, 0 ≤ f^[k] r := fun k ↦ (iterate_isClassK hf k).nonneg hr
  have hlim : Tendsto (fun k : ℕ ↦ f^[k] r) atTop (𝓝 (⨅ k, f^[k] r)) :=
    tendsto_atTop_ciInf hanti ⟨0, Set.forall_mem_range.mpr hnonneg⟩
  let L : ℝ := ⨅ k, f^[k] r
  have hL_nonneg : 0 ≤ L := le_ciInf hnonneg
  have hlim_succ : Tendsto (fun k : ℕ ↦ f^[k + 1] r) atTop (𝓝 L) :=
    (tendsto_add_atTop_iff_nat 1).mpr hlim
  have hlim_f : Tendsto (fun k : ℕ ↦ f (f^[k] r)) atTop (𝓝 (f L)) :=
    (hf.continuousOn L hL_nonneg).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
        (Eventually.of_forall hnonneg))
  have hlim_succ' : Tendsto (fun k : ℕ ↦ f (f^[k] r)) atTop (𝓝 L) := by
    simpa only [Function.iterate_succ_apply'] using hlim_succ
  have hfL : f L = L := tendsto_nhds_unique hlim_f hlim_succ'
  have hL0 : L = 0 := by
    rcases eq_or_lt_of_le hL_nonneg with h0 | hpos
    · exact h0.symm
    · have hlt := hf_lt L hpos
      rw [hfL] at hlt
      exact False.elim (lt_irrefl L hlt)
  change Tendsto (fun k : ℕ ↦ f^[k] r) atTop (𝓝 L) at hlim
  rwa [hL0] at hlim

private lemma isClassKL_iterDecayKL {f : ℝ → ℝ} (hf : ODE.IsClassK f)
    (hf_lt : ∀ v > 0, f v < v) : ODE.IsClassKL (iterDecayKL f) := by
  refine ⟨fun t ht ↦ ?_, fun r hr ↦ ⟨?_, ?_⟩⟩
  · let n : ℕ := ⌊t⌋₊
    let θ : ℝ := t - (n : ℝ)
    have hθ_nonneg : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le ht)
    have hθ_lt : θ < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one t)
    have hk0 : ODE.IsClassK (fun r ↦ (1 - θ) * f^[n] r) :=
      (iterate_isClassK hf n).const_mul (sub_pos.mpr hθ_lt)
    rcases eq_or_lt_of_le hθ_nonneg with hθ0 | hθ_pos
    · simpa [iterDecayKL, n, θ, ← hθ0] using hk0
    · exact hk0.add ((iterate_isClassK hf (n + 1)).const_mul hθ_pos)
  · intro t₁ ht₁ t₂ ht₂ ht₁₂
    have hanti := iterate_antitone hf hf_lt hr
    let n₁ : ℕ := ⌊t₁⌋₊
    let n₂ : ℕ := ⌊t₂⌋₊
    let θ₁ : ℝ := t₁ - (n₁ : ℝ)
    let θ₂ : ℝ := t₂ - (n₂ : ℝ)
    have hθ₁_nonneg : 0 ≤ θ₁ := sub_nonneg.mpr (Nat.floor_le ht₁)
    have hθ₁_lt : θ₁ < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one t₁)
    have hθ₂_nonneg : 0 ≤ θ₂ := sub_nonneg.mpr (Nat.floor_le ht₂)
    have hθ₂_lt : θ₂ < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one t₂)
    have hn₁₂ : n₁ ≤ n₂ := Nat.floor_mono ht₁₂
    rcases eq_or_lt_of_le hn₁₂ with heq | hlt
    · have hθ₁₂ : θ₁ ≤ θ₂ := by dsimp only [θ₁, θ₂]; rw [heq]; linarith
      dsimp only [iterDecayKL]
      change (1 - θ₂) * f^[n₂] r + θ₂ * f^[n₂ + 1] r ≤
        (1 - θ₁) * f^[n₁] r + θ₁ * f^[n₁ + 1] r
      rw [heq]
      nlinarith [hanti (Nat.le_succ n₂)]
    · have h_step₁ : f^[n₁ + 1] r ≤ iterDecayKL f r t₁ := by
        change f^[n₁ + 1] r ≤ (1 - θ₁) * f^[n₁] r + θ₁ * f^[n₁ + 1] r
        nlinarith [hanti (Nat.le_succ n₁)]
      have h_step₂ : iterDecayKL f r t₂ ≤ f^[n₂] r := by
        change (1 - θ₂) * f^[n₂] r + θ₂ * f^[n₂ + 1] r ≤ f^[n₂] r
        nlinarith [hanti (Nat.le_succ n₂)]
      exact h_step₂.trans ((hanti hlt).trans h_step₁)
  · have hanti := iterate_antitone hf hf_lt hr
    have hnonneg : ∀ k : ℕ, 0 ≤ f^[k] r := fun k ↦ (iterate_isClassK hf k).nonneg hr
    have hfloor : Tendsto (fun t : ℝ ↦ ⌊t⌋₊) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨(N : ℝ), fun t ht ↦ Nat.le_floor ht⟩
    have hθ_mem : ∀ t ≥ (0 : ℝ), 0 ≤ t - ↑⌊t⌋₊ ∧ t - ↑⌊t⌋₊ < 1 := fun t ht ↦
      ⟨sub_nonneg.mpr (Nat.floor_le ht), sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one t)⟩
    refine squeeze_zero' ?_ ?_ ((tendsto_iterate_zero hf hf_lt hr).comp hfloor)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      obtain ⟨hθ0, hθ1⟩ := hθ_mem t ht
      exact add_nonneg (mul_nonneg (by linarith) (hnonneg _)) (mul_nonneg hθ0 (hnonneg _))
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      obtain ⟨hθ0, hθ1⟩ := hθ_mem t ht
      dsimp only [iterDecayKL, Function.comp_def]
      nlinarith [hanti (Nat.le_succ ⌊t⌋₊)]

private lemma scalar_iss_sequence_bound {γ₀ ρ : ℝ → ℝ} (hγ₀ : ODE.IsClassKInf γ₀)
    (hρ_eq : ∀ s, ρ s = (1 / 2 : ℝ) * γ₀ s) (hρ : ODE.IsClassK ρ)
    {v : ℕ → ℝ} {D : ℝ} (hD : 0 ≤ D) (hv0 : ∀ t, 0 ≤ v t)
    (hstep : ∀ t, v (t + 1) ≤ v t - γ₀ (v t) + D) :
    ∀ t : ℕ, v t ≤ (hDecayStep ρ)^[t] (v 0) + (Dynamics.invClassKInf γ₀ hγ₀ (2 * D) + D) := by
  let γ₀Inv := Dynamics.invClassKInf γ₀ hγ₀
  let M : ℝ := γ₀Inv (2 * D) + D
  have hM : 0 ≤ M := add_nonneg (Dynamics.invClassKInf_mem_Ici hγ₀ (by linarith)) hD
  have h_inv_step : ∀ k, v k ≤ M → v (k + 1) ≤ M := by
    intro k hk
    rcases le_or_gt (v k) (γ₀Inv (2 * D)) with hle | hgt
    · linarith [hstep k, hγ₀.isClassK.nonneg (hv0 k)]
    · have h2D : 2 * D ≤ γ₀ (v k) := by
        have h1 := hγ₀.isClassK.monotoneOn
          (Dynamics.invClassKInf_mem_Ici hγ₀ (by linarith)) (hv0 k) hgt.le
        rwa [Dynamics.apply_invClassKInf hγ₀ (by linarith)] at h1
      linarith [hstep k]
  have h_stay : ∀ j m, v j ≤ M → v (j + m) ≤ M := by
    intro j m hj
    induction m with
    | zero => simpa using hj
    | succ m ih => rw [← Nat.add_assoc]; exact h_inv_step _ ih
  have h_decay_while : ∀ k, (∀ j < k, M < v j) → v k ≤ (hDecayStep ρ)^[k] (v 0) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk_prev : v k ≤ (hDecayStep ρ)^[k] (v 0) :=
        ih fun j hj ↦ hk j (Nat.lt_succ_of_lt hj)
      have hMk : M < v k := hk k (Nat.lt_succ_self k)
      have h2D_lt : 2 * D < γ₀ (v k) := by
        have h1 := hγ₀.isClassK.strictMonoOn
          (Dynamics.invClassKInf_mem_Ici hγ₀ (by linarith)) (hv0 k)
          (by linarith : γ₀Inv (2 * D) < v k)
        rwa [Dynamics.apply_invClassKInf hγ₀ (by linarith)] at h1
      have hstep_rho : v (k + 1) ≤ max 0 (v k - ρ (v k)) :=
        le_max_of_le_right (by rw [hρ_eq (v k)]; linarith [hstep k])
      have h_mono := (isClassK_hDecayStep hρ).monotoneOn (hv0 k)
        ((iterate_isClassK (isClassK_hDecayStep hρ) k).nonneg (hv0 0)) hk_prev
      rw [Function.iterate_succ_apply']
      exact (hstep_rho.trans (le_hDecayStep hρ (hv0 k))).trans h_mono
  intro t
  by_cases h_all : ∀ j < t, M < v j
  · exact (h_decay_while t h_all).trans (le_add_of_nonneg_right hM)
  · push Not at h_all
    obtain ⟨j, hjt, hjM⟩ := h_all
    have hvt_le_M : v t ≤ M := by
      have htm := h_stay j (t - j) hjM
      rwa [Nat.add_sub_cancel' hjt.le] at htm
    exact hvt_le_M.trans (le_add_of_nonneg_left
      ((iterate_isClassK (isClassK_hDecayStep hρ) t).nonneg (hv0 0)))

/-- Uniform trajectory ISS bound from a discrete-time ISS-Lyapunov function: the comparison
functions `(β, γ)` depend solely on `(αLow, αHigh, α, σ)`, uniformly over all normed state and
disturbance spaces `(X, W)` and trajectories `(χ, w)`. -/
theorem iss_bound_of_lyapunov_trajectory
    {αLow αHigh α σ : ℝ → ℝ}
    (hLow : ODE.IsClassKInf αLow) (hHigh : ODE.IsClassKInf αHigh)
    (hα : ODE.IsClassKInf α) (hσ : ODE.IsClassK σ) :
    ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
      ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
      ∀ {X W : Type*} [NormedAddCommGroup X] [NormedAddCommGroup W]
        (V : X → ℝ) (χ : ℕ → X) (w : ℕ → W),
        IsBoundedSeq w →
        (∀ k, 0 ≤ V (χ k)) →
        (∀ k, αLow ‖χ k‖ ≤ V (χ k) ∧ V (χ k) ≤ αHigh ‖χ k‖) →
        (∀ k, V (χ (k + 1)) - V (χ k) ≤ -α ‖χ k‖ + σ ‖w k‖) →
        ∀ k : ℕ, ‖χ k‖ ≤ β ‖χ 0‖ (k : ℝ) + γ (seqLinfNorm w) := by
  let αHighInv := Dynamics.invClassKInf αHigh hHigh
  let γ₀ : ℝ → ℝ := fun s ↦ α (αHighInv s)
  have hγ₀ : ODE.IsClassKInf γ₀ :=
    isClassKInf_comp_kInf hα (Dynamics.isClassKInf_invClassKInf hHigh)
  let γ₀Inv := Dynamics.invClassKInf γ₀ hγ₀
  let ρ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * γ₀ s
  have hρ : ODE.IsClassK ρ := (hγ₀.const_mul (by norm_num : (0 : ℝ) < 1 / 2)).isClassK
  have hKL_base : ODE.IsClassKL (iterDecayKL (hDecayStep ρ)) :=
    isClassKL_iterDecayKL (isClassK_hDecayStep hρ) fun v hv ↦ hDecayStep_lt hρ hv
  let αLowInv := Dynamics.invClassKInf αLow hLow
  let β : ℝ → ℝ → ℝ := fun r t ↦ αLowInv (2 * iterDecayKL (hDecayStep ρ) (αHigh r) t)
  let γ : ℝ → ℝ := fun r ↦ αLowInv (2 * (γ₀Inv (2 * σ r) + σ r))
  have hβ : ODE.IsClassKL β :=
    ((hKL_base.comp_left hHigh.isClassK).const_mul (by norm_num : (0 : ℝ) < 2)).comp_outer
      (Dynamics.isClassKInf_invClassKInf hLow).isClassK
  have hγ : ODE.IsClassK γ := (Dynamics.isClassKInf_invClassKInf hLow).isClassK.comp
    ((((Dynamics.isClassKInf_invClassKInf hγ₀).isClassK.comp
      (hσ.const_mul (by norm_num : (0 : ℝ) < 2))).add hσ).const_mul
      (by norm_num : (0 : ℝ) < 2))
  refine ⟨β, γ, hβ, hγ, fun {X W} _ _ V χ w hw_bdd hv_nonneg hbounds hdec k ↦ ?_⟩
  let v : ℕ → ℝ := fun j ↦ V (χ j)
  let D : ℝ := σ (seqLinfNorm w)
  have hD : 0 ≤ D := hσ.nonneg (seqLinfNorm_nonneg w)
  have hv_step : ∀ j, v (j + 1) ≤ v j - γ₀ (v j) + D := by
    intro j
    have h_inv_le : αHighInv (v j) ≤ ‖χ j‖ := by
      have h1 := (Dynamics.invClassKInf_strictMonoOn hHigh).monotoneOn (hv_nonneg j)
        (hHigh.isClassK.nonneg (norm_nonneg (χ j))) (hbounds j).2
      rwa [Dynamics.invClassKInf_apply hHigh (norm_nonneg (χ j))] at h1
    have hγ₀_le : γ₀ (v j) ≤ α ‖χ j‖ :=
      hα.isClassK.monotoneOn (Dynamics.invClassKInf_mem_Ici hHigh (hv_nonneg j))
        (norm_nonneg (χ j)) h_inv_le
    have hσ_le : σ ‖w j‖ ≤ D :=
      hσ.monotoneOn (norm_nonneg (w j)) (seqLinfNorm_nonneg w)
        (norm_apply_le_seqLinfNorm hw_bdd j)
    linarith [hdec j]
  have hv_bound := scalar_iss_sequence_bound hγ₀ (fun _ ↦ rfl) hρ hD hv_nonneg hv_step k
  change v k ≤ (hDecayStep ρ)^[k] (v 0) + (γ₀Inv (2 * D) + D) at hv_bound
  rw [← iterDecayKL_natCast (hDecayStep ρ) (v 0) k] at hv_bound
  have hit_le :
      iterDecayKL (hDecayStep ρ) (v 0) (k : ℝ) ≤ iterDecayKL (hDecayStep ρ) (αHigh ‖χ 0‖) (k : ℝ) :=
    (hKL_base.isClassK_left (Nat.cast_nonneg k)).monotoneOn (hv_nonneg 0)
      (hHigh.isClassK.nonneg (norm_nonneg (χ 0))) (hbounds 0).2
  have h_sum_le :
      v k ≤ iterDecayKL (hDecayStep ρ) (αHigh ‖χ 0‖) (k : ℝ) + (γ₀Inv (2 * D) + D) :=
    hv_bound.trans (add_le_add_left hit_le _)
  have h_norm_le_v : ‖χ k‖ ≤ αLowInv (v k) := by
    have h1 := (Dynamics.invClassKInf_strictMonoOn hLow).monotoneOn
      (hLow.isClassK.nonneg (norm_nonneg (χ k))) (hv_nonneg k) (hbounds k).1
    rwa [Dynamics.invClassKInf_apply hLow (norm_nonneg (χ k))] at h1
  have hkl_nonneg : 0 ≤ iterDecayKL (hDecayStep ρ) (αHigh ‖χ 0‖) (k : ℝ) :=
    hKL_base.nonneg (hHigh.isClassK.nonneg (norm_nonneg (χ 0))) (Nat.cast_nonneg k)
  have hM_nonneg : 0 ≤ γ₀Inv (2 * D) + D :=
    add_nonneg (Dynamics.invClassKInf_mem_Ici hγ₀ (mul_nonneg zero_le_two hD)) hD
  have h_v_le_inv :
      αLowInv (v k) ≤ αLowInv (iterDecayKL (hDecayStep ρ) (αHigh ‖χ 0‖) (k : ℝ) +
        (γ₀Inv (2 * D) + D)) :=
    (Dynamics.isClassKInf_invClassKInf hLow).isClassK.monotoneOn (hv_nonneg k)
      (add_nonneg hkl_nonneg hM_nonneg) h_sum_le
  exact h_norm_le_v.trans (h_v_le_inv.trans (invClassKInf_le_add hLow hkl_nonneg hM_nonneg))

/-- **Proposition 5.1**: A regional ISS-Lyapunov function implies regional ISS. -/
theorem isRegionallyISS_of_isRegionalISSLyapunov
    {X W : Type*} [NormedAddCommGroup X] [NormedAddCommGroup W]
    {g : ℕ → X → W → X} {𝒲 : Set W} {Ω : Set X} {V : X → ℝ}
    (hV : IsRegionalISSLyapunov g 𝒲 Ω V) :
    IsRegionallyISS g 𝒲 Ω := by
  rcases hV with ⟨hRPI, h0, hV_nonneg, αLow, αHigh, α, σ, hLow, hHigh, hα, hσ, hbounds, hdec⟩
  obtain ⟨β, γ, hβ, hγ, htraj⟩ := iss_bound_of_lyapunov_trajectory hLow hHigh hα hσ
  refine ⟨hRPI, h0, β, γ, hβ, hγ, fun w hw hw_bdd χ₀ hχ₀ t ↦ ?_⟩
  have hχ_mem : ∀ k, Dynamics.stateRollout g χ₀ w k ∈ Ω := hRPI.stateRollout_mem hw hχ₀
  simpa only [Dynamics.stateRollout_zero] using
    htraj V (Dynamics.stateRollout g χ₀ w) w hw_bdd
      (fun k ↦ hV_nonneg _ (hχ_mem k))
      (fun k ↦ hbounds _ (hχ_mem k))
      (fun k ↦ hdec w hw χ₀ hχ₀ k) t

/-- Global specialization of Proposition 5.1: a global ISS-Lyapunov function implies global ISS. -/
theorem isGloballyISS_of_isGlobalISSLyapunov
    {X W : Type*} [NormedAddCommGroup X] [NormedAddCommGroup W]
    {g : ℕ → X → W → X} {𝒲 : Set W} {V : X → ℝ}
    (hV : IsGlobalISSLyapunov g 𝒲 V) :
    IsGloballyISS g 𝒲 :=
  isRegionallyISS_of_isRegionalISSLyapunov hV

end LyapunovToISS

/-! ## 6. Concrete Linear Contraction Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete regional ISS-Lyapunov and regional ISS witness on `EuclideanSpace ℝ (Fin 2)` for
`g t x w = (1 / 2 : ℝ) • x + w` on `Ω = closedBall 0 2` with `𝒲 = closedBall 0 1` and
`V x = ‖x‖ ^ 2`. -/
theorem exists_isRegionallyISS_linear_contraction :
    ∃ (g : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (𝒲 : Set (EuclideanSpace ℝ (Fin 2)))
      (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      (V : EuclideanSpace ℝ (Fin 2) → ℝ),
      (∀ t x w, g t x w = (1 / 2 : ℝ) • x + w) ∧
        𝒲 = Metric.closedBall 0 1 ∧
        Ω = Metric.closedBall 0 2 ∧
        (∀ x, V x = ‖x‖ ^ 2) ∧
        IsRegionalISSLyapunov g 𝒲 Ω V ∧
        IsRegionallyISS g 𝒲 Ω := by
  let E := EuclideanSpace ℝ (Fin 2)
  let g : ℕ → E → E → E := fun _ x w ↦ (1 / 2 : ℝ) • x + w
  let 𝒲 : Set E := Metric.closedBall 0 1
  let Ω : Set E := Metric.closedBall 0 2
  let V : E → ℝ := fun x ↦ ‖x‖ ^ 2
  have hstep_norm : ∀ x w : E, ‖(1 / 2 : ℝ) • x + w‖ ≤ (1 / 2 : ℝ) * ‖x‖ + ‖w‖ := by
    intro x w
    have htri : ‖(1 / 2 : ℝ) • x + w‖ ≤ ‖(1 / 2 : ℝ) • x‖ + ‖w‖ := norm_add_le _ _
    have hsmul : ‖(1 / 2 : ℝ) • x‖ = (1 / 2 : ℝ) * ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hRPI : IsUniformRPI g 𝒲 Ω := isUniformRPI_of_step fun _ x hx w hw ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hx hw ⊢
    dsimp only [g]
    linarith [hstep_norm x w]
  have h0 : (0 : E) ∈ interior Ω :=
    mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 (by norm_num))
  have hV_lyap : IsRegionalISSLyapunov g 𝒲 Ω V :=
    isRegionalISSLyapunov_of_step (αLow := fun r ↦ r ^ 2) (αHigh := fun r ↦ r ^ 2)
      (α := fun r ↦ (1 / 2 : ℝ) * r ^ 2) (σ := fun r ↦ 2 * r ^ 2)
      hRPI h0 (ODE.isClassKInf_pow two_ne_zero) (ODE.isClassKInf_pow two_ne_zero)
      ((ODE.isClassKInf_pow two_ne_zero).const_mul (by norm_num : (0 : ℝ) < 1 / 2))
      ((ODE.isClassK_pow two_ne_zero).const_mul (by norm_num : (0 : ℝ) < 2))
      (fun χ _ ↦ ⟨le_rfl, le_rfl⟩)
      fun _ χ _ w _ ↦ by
        dsimp only [V, g]
        have h_sq : ‖(1 / 2 : ℝ) • χ + w‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖χ‖ + ‖w‖) ^ 2 := by
          nlinarith [norm_nonneg ((1 / 2 : ℝ) • χ + w), hstep_norm χ w]
        nlinarith [sq_nonneg ((1 / 2 : ℝ) * ‖χ‖ - ‖w‖)]
  exact ⟨g, 𝒲, Ω, V, fun _ _ _ ↦ rfl, rfl, rfl, fun _ ↦ rfl, hV_lyap,
    isRegionallyISS_of_isRegionalISSLyapunov hV_lyap⟩

end NonVacuityWitness

end Papers.arxiv_2303_13993
