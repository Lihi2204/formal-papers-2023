module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Norkin, Alois Pichler, Anton
   Kozyriev, "Constrained Global Optimization by Smoothing", arXiv:2308.08422,
   https://arxiv.org/abs/2308.08422. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08422.Smoothing
public import TauCeti.Topology.Semicontinuity.GammaConvergence

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Epi-Convergence of Smoothed Discontinuous Functions

Formalization of Section 3.2 and the epi-convergence minimization results in Section 4.1 of
Vladimir Norkin, Alois Pichler, and Anton Kozyriev, "Constrained Global Optimization by Smoothing"
(`arXiv:2308.08422`), under standard Lean axioms:
1. Strongly lower semicontinuous functions (`Definition 1`, `paper.tex:164-166`) and preservation
   under continuous monotone transformations and continuous additive perturbations.
2. Pointwise and global epi-convergence (`Definition 2`, `paper.tex:174-183`) and equivalence with
   `TauCeti.TendstoGamma`.
3. Epi-convergence (`Theorem1`, `paper.tex:184-186`) for Steklov-Schwartz smoothing
   (`steklovSmooth`), ball smoothing (`NonsmoothOptimization.ballSmoothedFun`), and Gaussian
   smoothing (`gaussSmoothedFun`).
4. Convergence of global infima and cluster points of minimizers under equicoercivity
   (`paper.tex:173, 369`, Rockafellar–Wets Theorem 7.33).
5. Non-vacuity witness: a discontinuous strongly lower semicontinuous step function on `ℝ` and
   epi-convergence of its Gaussian smoothings.
-/

public section

namespace Papers.arxiv_2308_08422

noncomputable section

open Filter MeasureTheory Metric Module ProbabilityTheory Set TauCeti TauCeti.Probability
  TopologicalSpace Topology
open scoped ENNReal NNReal

/-! ### 1. Strongly Lower Semicontinuous Functions (`Definition 1`) -/

section StronglyLowerSemicontinuous

variable {X : Type*} [TopologicalSpace X]

/-- Strong lower semicontinuity at a point (`Definition 1`, `paper.tex:164-166`):
`F` is lower semicontinuous at `x` and admits a sequence `u k → x` of continuity points of `F`
along which `F (u k) → F x`. -/
def StronglyLowerSemicontinuousAt (F : X → ℝ) (x : X) : Prop :=
  LowerSemicontinuousAt F x ∧
    ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ (∀ k, ContinuousAt F (u k)) ∧
      Tendsto (fun k ↦ F (u k)) atTop (𝓝 (F x))

/-- Unfolding formula for `StronglyLowerSemicontinuousAt`. -/
theorem stronglyLowerSemicontinuousAt_def (F : X → ℝ) (x : X) :
    StronglyLowerSemicontinuousAt F x =
      (LowerSemicontinuousAt F x ∧
        ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ (∀ k, ContinuousAt F (u k)) ∧
          Tendsto (fun k ↦ F (u k)) atTop (𝓝 (F x))) := by
  rw [StronglyLowerSemicontinuousAt]

/-- Characterization of `StronglyLowerSemicontinuousAt`. -/
@[simp] theorem stronglyLowerSemicontinuousAt_iff (F : X → ℝ) (x : X) :
    StronglyLowerSemicontinuousAt F x ↔
      LowerSemicontinuousAt F x ∧
        ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ (∀ k, ContinuousAt F (u k)) ∧
          Tendsto (fun k ↦ F (u k)) atTop (𝓝 (F x)) := by
  rw [StronglyLowerSemicontinuousAt]

/-- Strong lower semicontinuity on a set `s` (`Definition 1`, `paper.tex:166`). -/
def StronglyLowerSemicontinuousOn (F : X → ℝ) (s : Set X) : Prop :=
  ∀ x ∈ s, StronglyLowerSemicontinuousAt F x

/-- Unfolding formula for `StronglyLowerSemicontinuousOn`. -/
theorem stronglyLowerSemicontinuousOn_def (F : X → ℝ) (s : Set X) :
    StronglyLowerSemicontinuousOn F s = ∀ x ∈ s, StronglyLowerSemicontinuousAt F x := by
  rw [StronglyLowerSemicontinuousOn]

/-- Characterization of `StronglyLowerSemicontinuousOn`. -/
@[simp] theorem stronglyLowerSemicontinuousOn_iff (F : X → ℝ) (s : Set X) :
    StronglyLowerSemicontinuousOn F s ↔ ∀ x ∈ s, StronglyLowerSemicontinuousAt F x := by
  rw [StronglyLowerSemicontinuousOn]

/-- Global strong lower semicontinuity (`Definition 1`, `paper.tex:166`). -/
def StronglyLowerSemicontinuous (F : X → ℝ) : Prop :=
  ∀ x, StronglyLowerSemicontinuousAt F x

/-- Unfolding formula for `StronglyLowerSemicontinuous`. -/
theorem stronglyLowerSemicontinuous_def (F : X → ℝ) :
    StronglyLowerSemicontinuous F = ∀ x, StronglyLowerSemicontinuousAt F x := by
  rw [StronglyLowerSemicontinuous]

/-- Characterization of `StronglyLowerSemicontinuous`. -/
@[simp] theorem stronglyLowerSemicontinuous_iff (F : X → ℝ) :
    StronglyLowerSemicontinuous F ↔ ∀ x, StronglyLowerSemicontinuousAt F x := by
  rw [StronglyLowerSemicontinuous]

/-- A function strongly lower semicontinuous at `x` is lower semicontinuous at `x`. -/
theorem StronglyLowerSemicontinuousAt.lowerSemicontinuousAt {F : X → ℝ} {x : X}
    (hF : StronglyLowerSemicontinuousAt F x) : LowerSemicontinuousAt F x :=
  (stronglyLowerSemicontinuousAt_iff F x).1 hF |>.1

/-- A globally strongly lower semicontinuous function is lower semicontinuous. -/
theorem StronglyLowerSemicontinuous.lowerSemicontinuous {F : X → ℝ}
    (hF : StronglyLowerSemicontinuous F) : LowerSemicontinuous F :=
  fun x ↦ ((stronglyLowerSemicontinuous_iff F).1 hF x).lowerSemicontinuousAt

/-- Continuity at `x` implies strong lower semicontinuity at `x` via the constant sequence. -/
theorem stronglyLowerSemicontinuousAt_of_continuousAt {F : X → ℝ} {x : X}
    (hF : ContinuousAt F x) : StronglyLowerSemicontinuousAt F x :=
  (stronglyLowerSemicontinuousAt_iff F x).2
    ⟨hF.lowerSemicontinuousAt, fun _ ↦ x, tendsto_const_nhds, fun _ ↦ hF, tendsto_const_nhds⟩

/-- Every continuous function is strongly lower semicontinuous. -/
theorem Continuous.stronglyLowerSemicontinuous {F : X → ℝ} (hF : Continuous F) :
    StronglyLowerSemicontinuous F :=
  (stronglyLowerSemicontinuous_iff F).2 fun _ ↦
    stronglyLowerSemicontinuousAt_of_continuousAt hF.continuousAt

/-- Strong lower semicontinuity at `x` is preserved under composition with a continuous
monotone nondecreasing transformation `g : ℝ → ℝ` (`paper.tex:167`). -/
theorem StronglyLowerSemicontinuousAt.comp_continuous_monotone {F : X → ℝ} {x : X}
    (hF : StronglyLowerSemicontinuousAt F x) {g : ℝ → ℝ} (hg : Continuous g)
    (hg_mono : Monotone g) : StronglyLowerSemicontinuousAt (g ∘ F) x := by
  rw [stronglyLowerSemicontinuousAt_iff] at hF ⊢
  refine ⟨fun c hc ↦ ?_, ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
      (hg.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hc))
    have hsub : {y : X | F x - δ < F y} ⊆ {y : X | c < (g ∘ F) y} := fun y hy ↦ by
      by_cases hle : F x ≤ F y
      · exact lt_of_lt_of_le hc (hg_mono hle)
      · push Not at hle
        refine hball (Metric.mem_ball.2 ?_)
        rw [Real.dist_eq, abs_of_neg (sub_neg.2 hle)]
        linarith [show F x - δ < F y from hy]
    exact Filter.mem_of_superset (hF.1 (F x - δ) (by linarith)) hsub
  · obtain ⟨u, hu_lim, hu_cont, hu_val⟩ := hF.2
    exact ⟨u, hu_lim, fun k ↦ hg.continuousAt.comp (hu_cont k),
      hg.continuousAt.tendsto.comp hu_val⟩

/-- Global strong lower semicontinuity is preserved under continuous monotone functions. -/
theorem StronglyLowerSemicontinuous.comp_continuous_monotone {F : X → ℝ}
    (hF : StronglyLowerSemicontinuous F) {g : ℝ → ℝ} (hg : Continuous g)
    (hg_mono : Monotone g) : StronglyLowerSemicontinuous (g ∘ F) :=
  (stronglyLowerSemicontinuous_iff _).2 fun x ↦
    ((stronglyLowerSemicontinuous_iff F).1 hF x).comp_continuous_monotone hg hg_mono

/-- Adding a function continuous in a neighborhood of `x` preserves strong lower semicontinuity
at `x`. -/
theorem StronglyLowerSemicontinuousAt.add_eventually_continuousAt {F G : X → ℝ} {x : X}
    (hF : StronglyLowerSemicontinuousAt F x) (hG : ∀ᶠ y in 𝓝 x, ContinuousAt G y) :
    StronglyLowerSemicontinuousAt (fun y ↦ F y + G y) x := by
  have hGx : ContinuousAt G x := hG.self_of_nhds
  rw [stronglyLowerSemicontinuousAt_iff] at hF ⊢
  refine ⟨hF.1.add hGx.lowerSemicontinuousAt, ?_⟩
  obtain ⟨u, hu_lim, hu_cont, hu_val⟩ := hF.2
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu_lim.eventually hG)
  refine ⟨fun k ↦ u (k + N), hu_lim.comp (tendsto_add_atTop_nat N),
    fun k ↦ (hu_cont (k + N)).add (hN (k + N) (Nat.le_add_left N k)), ?_⟩
  exact (hu_val.comp (tendsto_add_atTop_nat N)).add
    (hGx.tendsto.comp (hu_lim.comp (tendsto_add_atTop_nat N)))

/-- Adding a continuous function preserves global strong lower semicontinuity. -/
theorem StronglyLowerSemicontinuous.add_continuous {F G : X → ℝ}
    (hF : StronglyLowerSemicontinuous F) (hG : Continuous G) :
    StronglyLowerSemicontinuous (fun y ↦ F y + G y) :=
  (stronglyLowerSemicontinuous_iff _).2 fun x ↦
    ((stronglyLowerSemicontinuous_iff F).1 hF x).add_eventually_continuousAt
      (Eventually.of_forall fun _ ↦ hG.continuousAt)

end StronglyLowerSemicontinuous

/-! ### 2. Epi-Convergence and Equivalence with Γ-Convergence (`Definition 2`) -/

section EpiConvergenceDef

variable {X : Type*} [TopologicalSpace X]

/-- Pointwise epi-convergence of `F : ℕ → X → EReal` to `f : X → EReal` at `x`
(`Definition 2`, `paper.tex:174-183`). -/
def EpiConvergesAt (F : ℕ → X → EReal) (f : X → EReal) (x : X) : Prop :=
  (∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → f x ≤ liminf (fun k ↦ F k (u k)) atTop) ∧
    (∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ Tendsto (fun k ↦ F k (u k)) atTop (𝓝 (f x)))

/-- Unfolding formula for `EpiConvergesAt`. -/
theorem epiConvergesAt_def (F : ℕ → X → EReal) (f : X → EReal) (x : X) :
    EpiConvergesAt F f x =
      ((∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → f x ≤ liminf (fun k ↦ F k (u k)) atTop) ∧
        (∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ Tendsto (fun k ↦ F k (u k)) atTop (𝓝 (f x)))) := by
  rw [EpiConvergesAt]

/-- Characterization of `EpiConvergesAt`. -/
@[simp] theorem epiConvergesAt_iff (F : ℕ → X → EReal) (f : X → EReal) (x : X) :
    EpiConvergesAt F f x ↔
      (∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → f x ≤ liminf (fun k ↦ F k (u k)) atTop) ∧
        (∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ Tendsto (fun k ↦ F k (u k)) atTop (𝓝 (f x))) := by
  rw [EpiConvergesAt]

/-- Global epi-convergence of `F : ℕ → X → EReal` to `f : X → EReal`
(`Definition 2`, `paper.tex:182-183`). -/
def EpiConverges (F : ℕ → X → EReal) (f : X → EReal) : Prop :=
  ∀ x, EpiConvergesAt F f x

/-- Unfolding formula for `EpiConverges`. -/
theorem epiConverges_def (F : ℕ → X → EReal) (f : X → EReal) :
    EpiConverges F f = ∀ x, EpiConvergesAt F f x := by
  rw [EpiConverges]

/-- Characterization of `EpiConverges`. -/
@[simp] theorem epiConverges_iff (F : ℕ → X → EReal) (f : X → EReal) :
    EpiConverges F f ↔ ∀ x, EpiConvergesAt F f x := by
  rw [EpiConverges]

/-- Epi-convergence (`Definition 2`) is equivalent to sequential Γ-convergence
(`TauCeti.TendstoGamma`) on every topological space. -/
theorem epiConverges_iff_tendstoGamma {F : ℕ → X → EReal} {f : X → EReal} :
    EpiConverges F f ↔ TauCeti.TendstoGamma F f := by
  rw [epiConverges_iff]
  refine ⟨fun h ↦ ⟨fun _ _ hu ↦ ((epiConvergesAt_iff _ _ _).1 (h _)).1 _ hu, fun x ↦ ?_⟩,
    fun h x ↦ (epiConvergesAt_iff _ _ _).2 ⟨fun _ hu ↦ h.le_liminf hu, ?_⟩⟩
  · obtain ⟨u, hu, ht⟩ := ((epiConvergesAt_iff _ _ _).1 (h x)).2
    exact ⟨u, hu, ht.limsup_eq.le⟩
  · obtain ⟨u, hu, hsup⟩ := h.exists_tendsto_limsup_le x
    exact ⟨u, hu, tendsto_of_le_liminf_of_limsup_le (h.le_liminf hu) hsup⟩

/-- Convert `EpiConverges` to `TauCeti.TendstoGamma`. -/
theorem EpiConverges.tendstoGamma {F : ℕ → X → EReal} {f : X → EReal}
    (h : EpiConverges F f) : TauCeti.TendstoGamma F f :=
  epiConverges_iff_tendstoGamma.1 h

end EpiConvergenceDef

/-! ### 3. Diagonal Recovery and Steklov-Schwartz / Ball Epi-Convergence (`Theorem1`) -/

section DiagonalAndSteklov

private lemma le_liminf_coe_ereal_of_forall_lt {a : ℕ → ℝ} {r : ℝ}
    (h : ∀ c < r, ∀ᶠ k in atTop, c ≤ a k) :
    (r : EReal) ≤ liminf (fun k ↦ (a k : EReal)) atTop := by
  refine le_of_forall_lt fun b hb ↦ ?_
  obtain ⟨c, hbc, hcr⟩ := EReal.lt_iff_exists_real_btwn.1 hb
  exact hbc.trans_le (Filter.le_liminf_of_le (by isBoundedDefault)
    ((h c (EReal.coe_lt_coe_iff.1 hcr)).mono fun _ hk ↦ EReal.coe_le_coe_iff.2 hk))

private lemma exists_diagonal_recovery {X : Type*} [TopologicalSpace X]
    {G : ℕ → X → ℝ} {F : X → ℝ} {x : X}
    (hu_lim : ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧
      Tendsto (fun m ↦ F (u m)) atTop (𝓝 (F x)) ∧
      ∀ m, Tendsto (fun k ↦ G k (u m)) atTop (𝓝 (F (u m)))) :
    ∃ v : ℕ → X, Tendsto v atTop (𝓝 x) ∧
      Tendsto (fun k ↦ (G k (v k) : EReal)) atTop (𝓝 (F x : EReal)) := by
  classical
  obtain ⟨u, hu_x, hu_F, hu_G⟩ := hu_lim
  have hN (m : ℕ) : ∃ N : ℕ, ∀ k ≥ N, |G k (u m) - F (u m)| < 1 / ((m : ℝ) + 1) := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (hu_G m)) (1 / ((m : ℝ) + 1)) (by positivity)
    exact ⟨N, fun k hk ↦ by simpa [Real.dist_eq] using hN k hk⟩
  let K : ℕ → ℕ := Nat.rec (Nat.find (hN 0)) fun m km ↦ max (km + 1) (Nat.find (hN (m + 1)))
  have hK_strict : StrictMono K := strictMono_nat_of_lt_succ fun m ↦
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hK_bound (m : ℕ) : ∀ k ≥ K m, |G k (u m) - F (u m)| < 1 / ((m : ℝ) + 1) := by
    cases m with
    | zero => exact Nat.find_spec (hN 0)
    | succ m => exact fun k hk ↦ Nat.find_spec (hN (m + 1)) k ((le_max_right _ _).trans hk)
  have hex_idx (k : ℕ) : ∃ m : ℕ, k < K (m + 1) :=
    ⟨k, lt_of_le_of_lt (hK_strict.id_le k) (hK_strict (Nat.lt_succ_self k))⟩
  let idx : ℕ → ℕ := fun k ↦ Nat.find (hex_idx k)
  have hidx_le (k : ℕ) (hk : K 0 ≤ k) : K (idx k) ≤ k := by
    dsimp only [idx]
    generalize hm : Nat.find (hex_idx k) = m
    cases m with
    | zero => exact hk
    | succ m =>
      by_contra hlt; push Not at hlt
      exact Nat.find_min (hex_idx k) (hm ▸ Nat.lt_succ_self m) hlt
  have hidx_top : Tendsto idx atTop atTop := by
    refine tendsto_atTop_atTop.2 fun M ↦ ⟨K M, fun k hk ↦ ?_⟩
    have hlt : K M < K (idx k + 1) := lt_of_le_of_lt hk (Nat.find_spec (hex_idx k))
    exact Nat.lt_succ_iff.1 (hK_strict.lt_iff_lt.1 hlt)
  refine ⟨fun k ↦ u (idx k), hu_x.comp hidx_top,
    (continuous_coe_real_ereal.tendsto (F x)).comp ?_⟩
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  have h1 : ∀ᶠ k in atTop, 1 / ((idx k : ℝ) + 1) < ε / 2 :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hidx_top).eventually (gt_mem_nhds (half_pos hε))
  have h2 : ∀ᶠ k in atTop, dist (F (u (idx k))) (F x) < ε / 2 :=
    (hu_F.comp hidx_top).eventually (Metric.ball_mem_nhds _ (half_pos hε))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 h1
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 h2
  refine ⟨max (K 0) (max N₁ N₂), fun k hk ↦ ?_⟩
  have hk0 : K 0 ≤ k := (le_max_left _ _).trans hk
  have hk1 : N₁ ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hk2 : N₂ ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  rw [Real.dist_eq]
  have hd1 := hK_bound (idx k) k (hidx_le k hk0)
  have hd2 : |F (u (idx k)) - F x| < ε / 2 := by simpa [Real.dist_eq] using hN₂ k hk2
  have hd3 := hN₁ k hk1
  calc |G k (u (idx k)) - F x|
      ≤ |G k (u (idx k)) - F (u (idx k))| + |F (u (idx k)) - F x| := abs_sub_le _ _ _
    _ < 1 / ((idx k : ℝ) + 1) + ε / 2 := add_lt_add hd1 hd2
    _ < ε / 2 + ε / 2 := add_lt_add_left hd3 (ε / 2)
    _ = ε := add_halves ε

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma exists_nonneg_tsupport_subset_closedBall {μ : E → ℝ} (hμ : HasCompactSupport μ) :
    ∃ R : ℝ, 0 ≤ R ∧ tsupport μ ⊆ closedBall (0 : E) R := by
  obtain ⟨R, hR⟩ := hμ.isBounded.subset_closedBall (0 : E)
  exact ⟨max R 0, le_max_right R 0, hR.trans (closedBall_subset_closedBall (le_max_left R 0))⟩

private lemma quasiMeasurePreserving_add_smul (x₀ : E) {r : ℝ} (hr : r ≠ 0) :
    QuasiMeasurePreserving (fun z : E ↦ x₀ + r • z) volume volume :=
  (measurePreserving_add_left (volume : Measure E) x₀).quasiMeasurePreserving.comp
    (Measure.quasiMeasurePreserving_smul volume hr)

private lemma integrable_mul_kernel_shift {F μ : E → ℝ} (hF_loc : LocallyIntegrable F volume)
    (hμ_nonneg : ∀ z, 0 ≤ μ z) (hμ_int : Integrable μ volume) (hμ_supp : HasCompactSupport μ)
    {Cμ : ℝ} (hμ_bdd : ∀ z, μ z ≤ Cμ) {r : ℝ} (hr : r ≠ 0) (y : E) :
    Integrable (fun z ↦ F (y + r • z) * μ z) volume := by
  obtain ⟨R, -, hR⟩ := exists_nonneg_tsupport_subset_closedBall hμ_supp
  let B := closedBall y (|r| * R)
  have hFB : Integrable (B.indicator F) volume :=
    (hF_loc.integrableOn_isCompact (isCompact_closedBall y (|r| * R))).integrable_indicator
      measurableSet_closedBall
  have hFB_shift : Integrable (fun z ↦ (B.indicator F) (y + r • z)) volume := by
    have h1 := ((measurePreserving_add_left (volume : Measure E) y).integrable_comp_emb
      (Homeomorph.addLeft y).measurableEmbedding).2 hFB
    exact (integrable_comp_smul_iff (volume : Measure E) (fun w ↦ B.indicator F (y + w)) hr).2 h1
  let M := max Cμ 0
  have hM0 : 0 ≤ M := le_max_right Cμ 0
  have hmeas : AEStronglyMeasurable (fun z ↦ F (y + r • z) * μ z) volume :=
    (hF_loc.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_add_smul y hr)).mul hμ_int.aestronglyMeasurable
  refine (hFB_shift.norm.const_mul M).mono' hmeas (Eventually.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ tsupport μ
  · have hzB : y + r • z ∈ B := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 (hR hz)) (abs_nonneg r)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hμ_nonneg z), mul_comm M,
      Set.indicator_of_mem hzB, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hμ_bdd z).trans (le_max_left Cμ 0)) (abs_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, norm_zero]
    exact mul_nonneg hM0 (norm_nonneg _)

/-- Pointwise convergence of Steklov-Schwartz smoothings at any continuity point of `F`. -/
theorem tendsto_steklovSmooth_of_continuousAt {F μ : E → ℝ} {y : E} (hcont : ContinuousAt F y)
    (hF_loc : LocallyIntegrable F volume) (hμ_nonneg : ∀ z, 0 ≤ μ z)
    (hμ_int : Integrable μ volume) (hμ_supp : HasCompactSupport μ)
    {Cμ : ℝ} (hμ_bdd : ∀ z, μ z ≤ Cμ) (hμ_one : ∫ z, μ z = 1)
    {h : ℕ → ℝ} (hh_pos : ∀ k, 0 < h k) (hh_lim : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun k ↦ steklovSmooth F μ (h k) y) atTop (𝓝 (F y)) := by
  obtain ⟨R, -, hR⟩ := exists_nonneg_tsupport_subset_closedBall hμ_supp
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hcont.preimage_mem_nhds
    (Metric.ball_mem_nhds (F y) (half_pos hε)))
  have hev : ∀ᶠ k in atTop, h k * R < δ :=
    (hh_lim.mul_const R).eventually (gt_mem_nhds (by simpa using hδ))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨N, fun k hk ↦ ?_⟩
  have h1 := integrable_mul_kernel_shift hF_loc hμ_nonneg hμ_int hμ_supp hμ_bdd (hh_pos k).ne' y
  have h2 := hμ_int.const_mul (F y)
  have hconst : ∫ z, F y * μ z = F y := by rw [integral_const_mul, hμ_one, mul_one]
  have hsub : steklovSmooth F μ (h k) y - F y = ∫ z, (F (y + h k • z) - F y) * μ z := by
    rw [steklovSmooth_apply]; nth_rw 1 [← hconst]; rw [← integral_sub h1 h2]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only; ring
  have hdom := hμ_int.const_mul (ε / 2)
  have h12 : Integrable (fun z ↦ ‖(F (y + h k • z) - F y) * μ z‖) volume :=
    (h1.sub h2).norm.congr (Eventually.of_forall fun z ↦ by simp only [Pi.sub_apply, sub_mul])
  have hle : |∫ z, (F (y + h k • z) - F y) * μ z| ≤ ε / 2 := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono h12 hdom fun z ↦ ?_).trans_eq
      (by rw [integral_const_mul, hμ_one, mul_one]))
    by_cases hz : z ∈ tsupport μ
    · have hzB : y + h k • z ∈ ball y δ := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (hh_pos k).le]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 (hR hz))
          (hh_pos k).le) (hN k hk)
      have hFz : |F (y + h k • z) - F y| ≤ ε / 2 := by
        simpa [Real.dist_eq] using (Metric.mem_ball.1 (hball hzB)).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hμ_nonneg z)]
      exact mul_le_mul_of_nonneg_right hFz (hμ_nonneg z)
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, norm_zero, mul_zero]
  rw [Real.dist_eq, hsub]; linarith

/-- **Theorem 1 (Steklov-Schwartz smoothing)** (`Theorem1`, `paper.tex:184-186`):
For a strongly lower semicontinuous, locally integrable `F : E → ℝ`, a bounded compactly supported
nonnegative probability density `μ`, and `0 < h k → 0`, the smoothed sequence
`steklovSmooth F μ (h k)` epi-converges to `F`. -/
theorem epiConverges_steklovSmooth {F μ : E → ℝ} (hF_slsc : StronglyLowerSemicontinuous F)
    (hF_loc : LocallyIntegrable F volume) (hμ_nonneg : ∀ z, 0 ≤ μ z)
    (hμ_int : Integrable μ volume) (hμ_supp : HasCompactSupport μ)
    {Cμ : ℝ} (hμ_bdd : ∀ z, μ z ≤ Cμ) (hμ_one : ∫ z, μ z = 1)
    {h : ℕ → ℝ} (hh_pos : ∀ k, 0 < h k) (hh_lim : Tendsto h atTop (𝓝 0)) :
    EpiConverges (fun k x ↦ (steklovSmooth F μ (h k) x : EReal)) (fun x ↦ (F x : EReal)) := by
  obtain ⟨R, -, hR⟩ := exists_nonneg_tsupport_subset_closedBall hμ_supp
  rw [epiConverges_iff]
  intro x
  have hFx := (stronglyLowerSemicontinuous_iff F).1 hF_slsc x
  rw [stronglyLowerSemicontinuousAt_iff] at hFx
  rw [epiConvergesAt_iff]
  refine ⟨fun u hu ↦ le_liminf_coe_ereal_of_forall_lt fun c hc ↦ ?_, ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hFx.1 c hc)
    have hev1 : ∀ᶠ k in atTop, dist (u k) x < δ / 2 := hu (Metric.ball_mem_nhds x (half_pos hδ))
    have hev2 : ∀ᶠ k in atTop, h k * R < δ / 2 :=
      (hh_lim.mul_const R).eventually (gt_mem_nhds (by simpa using half_pos hδ))
    filter_upwards [hev1, hev2] with k hk1 hk2
    have h1 := hμ_int.const_mul c
    have h2 := integrable_mul_kernel_shift hF_loc hμ_nonneg hμ_int hμ_supp hμ_bdd
      (hh_pos k).ne' (u k)
    calc c = ∫ z, c * μ z := by rw [integral_const_mul, hμ_one, mul_one]
      _ ≤ steklovSmooth F μ (h k) (u k) := by
          rw [steklovSmooth_apply]
          refine integral_mono h1 h2 fun z ↦ ?_
          by_cases hz : z ∈ tsupport μ
          · have hzB : u k + h k • z ∈ ball x δ := by
              rw [mem_ball, dist_eq_norm,
                show (u k + h k • z) - x = (u k - x) + h k • z by abel]
              refine (norm_add_le _ _).trans_lt ?_
              rw [norm_smul, Real.norm_of_nonneg (hh_pos k).le]
              have hzR := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 (hR hz))
                (hh_pos k).le
              have hux : ‖u k - x‖ < δ / 2 := by simpa [dist_eq_norm] using hk1
              linarith
            exact mul_le_mul_of_nonneg_right (hball hzB).le (hμ_nonneg z)
          · simp [image_eq_zero_of_notMem_tsupport hz]
  · obtain ⟨u, hu_x, hu_cont, hu_val⟩ := hFx.2
    exact exists_diagonal_recovery ⟨u, hu_x, hu_val, fun m ↦
      tendsto_steklovSmooth_of_continuousAt (hu_cont m) hF_loc hμ_nonneg hμ_int hμ_supp
        hμ_bdd hμ_one hh_pos hh_lim⟩

/-- Γ-convergence form of Theorem 1 for Steklov-Schwartz smoothing. -/
theorem tendstoGamma_steklovSmooth {F μ : E → ℝ} (hF_slsc : StronglyLowerSemicontinuous F)
    (hF_loc : LocallyIntegrable F volume) (hμ_nonneg : ∀ z, 0 ≤ μ z)
    (hμ_int : Integrable μ volume) (hμ_supp : HasCompactSupport μ)
    {Cμ : ℝ} (hμ_bdd : ∀ z, μ z ≤ Cμ) (hμ_one : ∫ z, μ z = 1)
    {h : ℕ → ℝ} (hh_pos : ∀ k, 0 < h k) (hh_lim : Tendsto h atTop (𝓝 0)) :
    TauCeti.TendstoGamma (fun k x ↦ (steklovSmooth F μ (h k) x : EReal))
      (fun x ↦ (F x : EReal)) :=
  (epiConverges_steklovSmooth hF_slsc hF_loc hμ_nonneg hμ_int hμ_supp hμ_bdd hμ_one
    hh_pos hh_lim).tendstoGamma

/-- **Theorem 1 (Ball smoothing corollary)** (`Theorem1`, `paper.tex:137-141, 184-186`):
For a strongly lower semicontinuous, locally integrable `F : E → ℝ` and `0 < h k → 0`, the
ball-smoothed sequence `NonsmoothOptimization.ballSmoothedFun (h k) F` epi-converges to `F`. -/
theorem epiConverges_ballSmoothedFun {F : E → ℝ} (hF_slsc : StronglyLowerSemicontinuous F)
    (hF_loc : LocallyIntegrable F volume) {h : ℕ → ℝ} (hh_pos : ∀ k, 0 < h k)
    (hh_lim : Tendsto h atTop (𝓝 0)) :
    EpiConverges (fun k x ↦ (NonsmoothOptimization.ballSmoothedFun (h k) F x : EReal))
      (fun x ↦ (F x : EReal)) := by
  let c : ℝ := (volume (closedBall (0 : E) 1)).toReal⁻¹
  let μ : E → ℝ := (closedBall (0 : E) 1).indicator (fun _ ↦ c)
  have hvol_pos : 0 < (volume (closedBall (0 : E) 1)).toReal :=
    ENNReal.toReal_pos
      ((Measure.measure_pos_of_nonempty_interior _ ⟨0, by simp [interior_closedBall]⟩).ne')
      measure_closedBall_lt_top.ne
  have hc_nonneg : 0 ≤ c := inv_nonneg.2 hvol_pos.le
  have hμ_nonneg : ∀ z, 0 ≤ μ z := fun z ↦ Set.indicator_nonneg (fun _ _ ↦ hc_nonneg) z
  have hμ_int : Integrable μ volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hμ_supp : HasCompactSupport μ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) 1)
      Set.support_indicator_subset
  have hμ_bdd : ∀ z, μ z ≤ c := fun z ↦ by
    by_cases hz : z ∈ closedBall (0 : E) 1 <;> simp [μ, hz, hc_nonneg]
  have hμ_one : ∫ z, μ z = 1 := by
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
      Measure.real, mul_comm, inv_mul_cancel₀ hvol_pos.ne']
  have heq : (fun k x ↦ (NonsmoothOptimization.ballSmoothedFun (h k) F x : EReal)) =
      (fun k x ↦ (steklovSmooth F μ (h k) x : EReal)) := by
    ext k x; congr 1
    rw [ballSmoothedFun_eq_closedBall, steklovSmooth_apply]
    have hrew : (fun z ↦ F (x + h k • z) * μ z) =
        (closedBall (0 : E) 1).indicator (fun z ↦ c * F (x + h k • z)) := by
      ext z; by_cases hz : z ∈ closedBall (0 : E) 1 <;> simp [μ, hz, mul_comm]
    rw [hrew, integral_indicator measurableSet_closedBall, integral_const_mul]
  rw [heq]
  exact epiConverges_steklovSmooth hF_slsc hF_loc hμ_nonneg hμ_int hμ_supp hμ_bdd hμ_one
    hh_pos hh_lim

/-- Γ-convergence form of Theorem 1 for ball smoothing. -/
theorem tendstoGamma_ballSmoothedFun {F : E → ℝ} (hF_slsc : StronglyLowerSemicontinuous F)
    (hF_loc : LocallyIntegrable F volume) {h : ℕ → ℝ} (hh_pos : ∀ k, 0 < h k)
    (hh_lim : Tendsto h atTop (𝓝 0)) :
    TauCeti.TendstoGamma (fun k x ↦ (NonsmoothOptimization.ballSmoothedFun (h k) F x : EReal))
      (fun x ↦ (F x : EReal)) :=
  (epiConverges_ballSmoothedFun hF_slsc hF_loc hh_pos hh_lim).tendstoGamma

end DiagonalAndSteklov

/-! ### 4. Gaussian Smoothing Epi-Convergence (`Theorem1`) -/

section GaussianEpiConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_norm_rpow_stdGaussian (p : ℝ) (hp : 0 ≤ p) :
    Integrable (fun y : E ↦ ‖y‖ ^ p) (stdGaussian E) := by
  rcases eq_or_lt_of_le hp with rfl | hp
  · simp
  · simpa [ENNReal.toReal_ofReal hp.le] using
      (IsGaussian.memLp_id (stdGaussian E) (ENNReal.ofReal p)
        ENNReal.ofReal_ne_top).integrable_norm_rpow (ENNReal.ofReal_pos.2 hp).ne'
        ENNReal.ofReal_ne_top

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma abs_polyGrowth_shift_le {F : E → ℝ} {c₁ c₂ c₃ : ℝ} (hc₂ : 0 ≤ c₂)
    (hc₃ : 0 ≤ c₃) (hgrowth : ∀ y, |F y| ≤ c₁ + c₂ * ‖y‖ ^ c₃) (r : ℝ) (x z : E) :
    |F (x + r • z)| ≤ (c₁ + c₂ * 2 ^ c₃ * ‖x‖ ^ c₃) + (c₂ * 2 ^ c₃ * |r| ^ c₃) * ‖z‖ ^ c₃ := by
  have hm : max ‖x‖ (|r| * ‖z‖) ^ c₃ ≤ ‖x‖ ^ c₃ + (|r| * ‖z‖) ^ c₃ := by
    rcases max_choice ‖x‖ (|r| * ‖z‖) with hmx | hmx <;> rw [hmx] <;>
      linarith [Real.rpow_nonneg (norm_nonneg x) c₃,
        Real.rpow_nonneg (mul_nonneg (abs_nonneg r) (norm_nonneg z)) c₃]
  have hadd : (‖x‖ + |r| * ‖z‖) ^ c₃ ≤ 2 ^ c₃ * (‖x‖ ^ c₃ + (|r| * ‖z‖) ^ c₃) :=
    (Real.rpow_le_rpow (by positivity)
      (by linarith [le_max_left ‖x‖ (|r| * ‖z‖), le_max_right ‖x‖ (|r| * ‖z‖)]) hc₃).trans
      ((Real.mul_rpow zero_le_two (le_max_of_le_left (norm_nonneg x))).trans_le
        (mul_le_mul_of_nonneg_left hm (by positivity)))
  have hn : ‖x + r • z‖ ≤ ‖x‖ + |r| * ‖z‖ :=
    (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
  refine (hgrowth (x + r • z)).trans ((add_le_add_right (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow (norm_nonneg _) hn hc₃).trans hadd) hc₂) c₁).trans_eq ?_)
  rw [Real.mul_rpow (abs_nonneg r) (norm_nonneg z)]; ring

private lemma integrable_polyGrowth_shift_stdGaussian {F : E → ℝ}
    (hF : AEStronglyMeasurable F volume) {c₁ c₂ c₃ : ℝ} (_hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hc₃ : 0 ≤ c₃) (hgrowth : ∀ y, |F y| ≤ c₁ + c₂ * ‖y‖ ^ c₃) (r : ℝ) (x : E) :
    Integrable (fun z ↦ F (x + r • z)) (stdGaussian E) := by
  have hmeas : AEStronglyMeasurable (fun z ↦ F (x + r • z)) (stdGaussian E) := by
    rcases eq_or_ne r 0 with rfl | hr
    · simp only [zero_smul, add_zero]; exact aestronglyMeasurable_const
    · rw [stdGaussian_eq_withDensity_norm E]
      exact (hF.comp_quasiMeasurePreserving (quasiMeasurePreserving_add_smul x hr)).mono_ac
        (withDensity_absolutelyContinuous _ _)
  exact ((integrable_const (c₁ + c₂ * 2 ^ c₃ * ‖x‖ ^ c₃)).add
    ((integrable_norm_rpow_stdGaussian c₃ hc₃).const_mul (c₂ * 2 ^ c₃ * |r| ^ c₃))).mono'
    hmeas (Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs]; exact abs_polyGrowth_shift_le hc₂ hc₃ hgrowth r x z)

/-- Pointwise convergence of Gaussian smoothings at any continuity point of `F` under polynomial
growth (`paper.tex:167-172`). -/
theorem tendsto_gaussSmoothedFun_of_continuousAt {F : E → ℝ} {y : E} (hcont : ContinuousAt F y)
    (hF_meas : AEStronglyMeasurable F volume) {c₁ c₂ c₃ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hc₃ : 0 ≤ c₃) (hgrowth : ∀ z, |F z| ≤ c₁ + c₂ * ‖z‖ ^ c₃)
    {h : ℕ → ℝ} (hh_pos : ∀ k, 0 < h k) (hh_lim : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun k ↦ gaussSmoothedFun (h k) F y) atTop (𝓝 (F y)) := by
  obtain ⟨M, hM⟩ := hh_lim.isBoundedUnder_le
  let M' := max M 1
  let bound : E → ℝ := fun z ↦
    (c₁ + c₂ * 2 ^ c₃ * ‖y‖ ^ c₃) + (c₂ * 2 ^ c₃ * M' ^ c₃) * ‖z‖ ^ c₃
  have hbound_int : Integrable bound (stdGaussian E) :=
    (integrable_const _).add ((integrable_norm_rpow_stdGaussian c₃ hc₃).const_mul _)
  have hlim : Tendsto (fun k ↦ ∫ z, F (y + h k • z) ∂stdGaussian E) atTop
      (𝓝 (∫ _, F y ∂stdGaussian E)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall fun k ↦
        (integrable_polyGrowth_shift_stdGaussian hF_meas hc₁ hc₂ hc₃ hgrowth (h k) y).1)
      ((eventually_map.1 hM).mono fun k hk ↦ Eventually.of_forall fun z ↦ ?_)
      hbound_int (Eventually.of_forall fun z ↦ ?_)
    · rw [Real.norm_eq_abs]
      refine (abs_polyGrowth_shift_le hc₂ hc₃ hgrowth (h k) y z).trans ?_
      have hhk : |h k| ^ c₃ ≤ M' ^ c₃ := by
        rw [abs_of_pos (hh_pos k)]
        exact Real.rpow_le_rpow (hh_pos k).le (hk.trans (le_max_left M 1)) hc₃
      dsimp only [bound]; gcongr
    · have hyz : Tendsto (fun k ↦ y + h k • z) atTop (𝓝 y) := by
        simpa using tendsto_const_nhds.add (hh_lim.smul_const z)
      exact hcont.tendsto.comp hyz
  simpa [gaussSmoothedFun_apply] using hlim

/-- **Theorem 1 (Gaussian smoothing)** (`Theorem1`, `paper.tex:167-172, 184-186`):
For a strongly lower semicontinuous, measurable, polynomially bounded `F : E → ℝ` and
`0 < h k → 0`, the Gaussian-smoothed sequence `gaussSmoothedFun (h k) F` epi-converges to `F`. -/
theorem epiConverges_gaussSmoothedFun {F : E → ℝ} (hF_slsc : StronglyLowerSemicontinuous F)
    (hF_meas : AEStronglyMeasurable F volume) {c₁ c₂ c₃ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hc₃ : 0 ≤ c₃) (hgrowth : ∀ y, |F y| ≤ c₁ + c₂ * ‖y‖ ^ c₃)
    {h : ℕ → ℝ} (hh_pos : ∀ k, 0 < h k) (hh_lim : Tendsto h atTop (𝓝 0)) :
    EpiConverges (fun k x ↦ (gaussSmoothedFun (h k) F x : EReal)) (fun x ↦ (F x : EReal)) := by
  obtain ⟨M, hM⟩ := hh_lim.isBoundedUnder_le
  let M' := max M 1
  rw [epiConverges_iff]
  intro x
  have hFx := (stronglyLowerSemicontinuous_iff F).1 hF_slsc x
  rw [stronglyLowerSemicontinuousAt_iff] at hFx
  rw [epiConvergesAt_iff]
  refine ⟨fun u hu ↦ le_liminf_coe_ereal_of_forall_lt fun c hc ↦ ?_, ?_⟩
  · let c' := (c + F x) / 2
    have hcc' : c < c' := by dsimp [c']; linarith
    have hc'F : c' < F x := by dsimp [c']; linarith
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hFx.1 c' hc'F)
    obtain ⟨Bx, hBx⟩ := hu.norm.isBoundedUnder_le
    let Bx' := max Bx 0
    let B : E → ℝ := fun z ↦
      (c₁ + c₂ * 2 ^ c₃ * Bx' ^ c₃ + |c'|) + (c₂ * 2 ^ c₃ * M' ^ c₃) * ‖z‖ ^ c₃
    have hB_nonneg (z : E) : 0 ≤ B z := by dsimp only [B]; positivity
    have hB_int : Integrable B (stdGaussian E) :=
      (integrable_const _).add ((integrable_norm_rpow_stdGaussian c₃ hc₃).const_mul _)
    let A (k : ℕ) : Set E := {z : E | h k * ‖z‖ < δ / 2}
    have hA_meas (k : ℕ) : MeasurableSet (A k) :=
      measurableSet_lt (measurable_const.mul measurable_norm) measurable_const
    have htail_lim : Tendsto (fun k ↦ ∫ z, (A k)ᶜ.indicator B z ∂stdGaussian E) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _, (0 : ℝ) ∂stdGaussian E := by simp
      rw [h0]
      refine tendsto_integral_filter_of_dominated_convergence B
        (Eventually.of_forall fun k ↦ hB_int.1.indicator (hA_meas k).compl)
        (Eventually.of_forall fun k ↦ Eventually.of_forall fun z ↦ ?_)
        hB_int (Eventually.of_forall fun z ↦ ?_)
      · rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun w _ ↦ hB_nonneg w) z)]
        by_cases hz' : z ∈ (A k)ᶜ <;> simp [hz', hB_nonneg z]
      · have hev : ∀ᶠ k in atTop, z ∈ A k :=
          (hh_lim.mul_const ‖z‖).eventually (gt_mem_nhds (by simpa [A] using half_pos hδ))
        exact tendsto_const_nhds.congr' (hev.mono fun k hk ↦ by simp [Set.indicator_of_notMem, hk])
    have hev_u : ∀ᶠ k in atTop, dist (u k) x < δ / 2 := hu (Metric.ball_mem_nhds x (half_pos hδ))
    have hev_tail : ∀ᶠ k in atTop, ∫ z, (A k)ᶜ.indicator B z ∂stdGaussian E ≤ c' - c :=
      htail_lim.eventually (ge_mem_nhds (sub_pos.2 hcc'))
    filter_upwards [hev_u, hev_tail, eventually_map.1 hM, eventually_map.1 hBx] with
      k hku hkt hhk hux
    have hF_int := integrable_polyGrowth_shift_stdGaussian hF_meas hc₁ hc₂ hc₃ hgrowth (h k) (u k)
    have hsub : gaussSmoothedFun (h k) F (u k) - c' =
        ∫ z, (F (u k + h k • z) - c') ∂stdGaussian E := by
      rw [gaussSmoothedFun_apply, integral_sub hF_int (integrable_const _), integral_const]; simp
    have hneg_tail : -(∫ z, (A k)ᶜ.indicator B z ∂stdGaussian E) ≤
        gaussSmoothedFun (h k) F (u k) - c' := by
      rw [hsub, ← integral_neg]
      refine integral_mono ((hB_int.indicator (hA_meas k).compl).neg)
        (hF_int.sub (integrable_const _)) fun z ↦ ?_
      by_cases hz : z ∈ A k
      · have hzB : u k + h k • z ∈ ball x δ := by
          rw [mem_ball, dist_eq_norm, show (u k + h k • z) - x = (u k - x) + h k • z by abel]
          refine (norm_add_le _ _).trans_lt ?_
          rw [norm_smul, Real.norm_of_nonneg (hh_pos k).le]
          have hux_dist : ‖u k - x‖ < δ / 2 := by simpa [dist_eq_norm] using hku
          have hzA : h k * ‖z‖ < δ / 2 := hz
          linarith
        have hpos : 0 ≤ F (u k + h k • z) - c' := sub_nonneg.2 (hball hzB).le
        simpa [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hz)] using hpos
      · rw [Set.indicator_of_mem hz]
        have hbd1 : |F (u k + h k • z) - c'| ≤ B z := by
          have h1 := abs_polyGrowth_shift_le hc₂ hc₃ hgrowth (h k) (u k) z
          have hux' : ‖u k‖ ^ c₃ ≤ Bx' ^ c₃ :=
            Real.rpow_le_rpow (norm_nonneg _) (hux.trans (le_max_left Bx 0)) hc₃
          have hhk' : |h k| ^ c₃ ≤ M' ^ c₃ := by
            rw [abs_of_pos (hh_pos k)]
            exact Real.rpow_le_rpow (hh_pos k).le (hhk.trans (le_max_left M 1)) hc₃
          have hB1 : c₁ + c₂ * 2 ^ c₃ * ‖u k‖ ^ c₃ ≤ c₁ + c₂ * 2 ^ c₃ * Bx' ^ c₃ :=
            add_le_add_right (mul_le_mul_of_nonneg_left hux' (by positivity)) c₁
          have hB2 : (c₂ * 2 ^ c₃ * |h k| ^ c₃) * ‖z‖ ^ c₃ ≤
              (c₂ * 2 ^ c₃ * M' ^ c₃) * ‖z‖ ^ c₃ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhk' (by positivity))
              (by positivity)
          have hB_ge : (c₁ + c₂ * 2 ^ c₃ * ‖u k‖ ^ c₃) + (c₂ * 2 ^ c₃ * |h k| ^ c₃) * ‖z‖ ^ c₃ +
              |c'| ≤ B z := by dsimp only [B]; linarith
          linarith [abs_sub (F (u k + h k • z)) c']
        linarith [neg_abs_le (F (u k + h k • z) - c')]
    linarith
  · obtain ⟨u, hu_x, hu_cont, hu_val⟩ := hFx.2
    exact exists_diagonal_recovery ⟨u, hu_x, hu_val, fun m ↦
      tendsto_gaussSmoothedFun_of_continuousAt (hu_cont m) hF_meas hc₁ hc₂ hc₃ hgrowth
        hh_pos hh_lim⟩

/-- Γ-convergence form of Theorem 1 for Gaussian smoothing. -/
theorem tendstoGamma_gaussSmoothedFun {F : E → ℝ} (hF_slsc : StronglyLowerSemicontinuous F)
    (hF_meas : AEStronglyMeasurable F volume) {c₁ c₂ c₃ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hc₃ : 0 ≤ c₃) (hgrowth : ∀ y, |F y| ≤ c₁ + c₂ * ‖y‖ ^ c₃)
    {h : ℕ → ℝ} (hh_pos : ∀ k, 0 < h k) (hh_lim : Tendsto h atTop (𝓝 0)) :
    TauCeti.TendstoGamma (fun k x ↦ (gaussSmoothedFun (h k) F x : EReal))
      (fun x ↦ (F x : EReal)) :=
  (epiConverges_gaussSmoothedFun hF_slsc hF_meas hc₁ hc₂ hc₃ hgrowth hh_pos hh_lim).tendstoGamma

end GaussianEpiConvergence

/-! ### 5. Convergence of Global Infima and Minimizers (`paper.tex:173, 369`) -/

section MinimizationConvergence

/-- Sufficient condition for equicoercivity (`TauCeti.Equicoercive`): if `F : X → ℝ` is coercive
(`Tendsto F (cocompact X) atTop`) and `F x ≤ G k x + C` for all `k` and `x`, then the sequence
`k ↦ (G k · : EReal)` is equicoercive. -/
theorem equicoercive_of_tendsto_cocompact_le {X : Type*} [TopologicalSpace X]
    {F : X → ℝ} {G : ℕ → X → ℝ} (hF_coerc : Tendsto F (cocompact X) atTop)
    {C : ℝ} (hFG : ∀ k x, F x ≤ G k x + C) :
    TauCeti.Equicoercive (fun k x ↦ (G k x : EReal)) := by
  rw [TauCeti.equicoercive_def]
  intro t
  obtain ⟨K, hK, hKsub⟩ := Filter.mem_cocompact.1 (Filter.tendsto_atTop.1 hF_coerc (t + C + 1))
  refine ⟨K, hK, fun k x hGx ↦ ?_⟩
  by_contra hxK
  have hge : t + C + 1 ≤ F x := hKsub hxK
  have hle : G k x ≤ t := EReal.coe_le_coe_iff.1 hGx
  linarith [hFG k x]

/-- Cluster points of global minimizers of an epi-convergent sequence `G k` are global
minimizers of the limit `F` (`paper.tex:173, 369`, Rockafellar–Wets Theorem 7.33). -/
theorem EpiConverges.isMinOn_of_tendsto {X : Type*} [TopologicalSpace X]
    {G : ℕ → X → ℝ} {F : X → ℝ}
    (hepi : EpiConverges (fun k x ↦ (G k x : EReal)) (fun x ↦ (F x : EReal)))
    {u : ℕ → X} (hu : ∀ k, IsMinOn (G k) univ (u k))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {x₀ : X} (hx₀ : Tendsto (u ∘ φ) atTop (𝓝 x₀)) :
    IsMinOn F univ x₀ := by
  have huE : ∀ k, IsMinOn (fun x ↦ (G k x : EReal)) univ (u k) := fun k y hy ↦
    EReal.coe_le_coe_iff.2 (hu k hy)
  have hminE := hepi.tendstoGamma.isMinOn_of_tendsto huE hφ hx₀
  exact fun y hy ↦ EReal.coe_le_coe_iff.1 (hminE hy)

/-- Under equicoercivity on a first-countable space, the global infima of an epi-convergent
sequence converge to the global infimum of the limit (`paper.tex:173, 369`). -/
theorem EpiConverges.tendsto_iInf {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {G : ℕ → X → ℝ} {F : X → ℝ}
    (hepi : EpiConverges (fun k x ↦ (G k x : EReal)) (fun x ↦ (F x : EReal)))
    (hcoerc : TauCeti.Equicoercive (fun k x ↦ (G k x : EReal))) :
    Tendsto (fun k ↦ ⨅ x, (G k x : EReal)) atTop (𝓝 (⨅ x, (F x : EReal))) :=
  hepi.tendstoGamma.tendsto_iInf hcoerc

/-- Under equicoercivity on a nonempty first-countable space, the epi-limit attains its global
minimum. -/
theorem EpiConverges.exists_isMinOn {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [Nonempty X] {G : ℕ → X → ℝ} {F : X → ℝ}
    (hepi : EpiConverges (fun k x ↦ (G k x : EReal)) (fun x ↦ (F x : EReal)))
    (hcoerc : TauCeti.Equicoercive (fun k x ↦ (G k x : EReal))) :
    ∃ x₀, IsMinOn F univ x₀ := by
  obtain ⟨x₀, hx₀⟩ := hepi.tendstoGamma.exists_isMinOn hcoerc
  exact ⟨x₀, fun y hy ↦ EReal.coe_le_coe_iff.1 (hx₀ hy)⟩

/-- End-to-end convergence of infima, existence of minimizers, and minimizer cluster points for
Gaussian smoothing of a coercive strongly lower semicontinuous function (`paper.tex:369`). -/
theorem tendsto_iInf_and_isMinOn_gaussSmoothedFun {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {F : E → ℝ} (hF_slsc : StronglyLowerSemicontinuous F)
    (hF_meas : AEStronglyMeasurable F volume) {c₁ c₂ c₃ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hc₃ : 0 ≤ c₃) (hgrowth : ∀ y, |F y| ≤ c₁ + c₂ * ‖y‖ ^ c₃)
    (hF_coerc : Tendsto F (cocompact E) atTop)
    {h : ℕ → ℝ} (hh_pos : ∀ k, 0 < h k) (hh_lim : Tendsto h atTop (𝓝 0))
    {C : ℝ} (hFG : ∀ k x, F x ≤ gaussSmoothedFun (h k) F x + C) :
    Tendsto (fun k ↦ ⨅ x, (gaussSmoothedFun (h k) F x : EReal)) atTop
      (𝓝 (⨅ x, (F x : EReal))) ∧
    (∃ x₀, IsMinOn F univ x₀) ∧
    (∀ (u : ℕ → E) (φ : ℕ → ℕ) (x₀ : E),
      (∀ k, IsMinOn (gaussSmoothedFun (h k) F) univ (u k)) →
      Tendsto φ atTop atTop → Tendsto (u ∘ φ) atTop (𝓝 x₀) → IsMinOn F univ x₀) := by
  have hepi := epiConverges_gaussSmoothedFun hF_slsc hF_meas hc₁ hc₂ hc₃ hgrowth hh_pos hh_lim
  have hcoerc := equicoercive_of_tendsto_cocompact_le hF_coerc hFG
  exact ⟨hepi.tendsto_iInf hcoerc, hepi.exists_isMinOn hcoerc,
    fun _ _ _ hu hφ hx₀ ↦ hepi.isMinOn_of_tendsto hu hφ hx₀⟩

end MinimizationConvergence

/-! ### 6. Non-Vacuity Witness on `ℝ` -/

section NonVacuityWitness

/-- Discontinuous strongly lower semicontinuous step function `1_{(0, ∞)}` on `ℝ`. -/
def discontinuousStepLsc (x : ℝ) : ℝ :=
  Set.indicator (Set.Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) x

/-- Unfolding formula for `discontinuousStepLsc`. -/
theorem discontinuousStepLsc_def :
    discontinuousStepLsc = Set.indicator (Set.Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) := by
  funext x; rw [discontinuousStepLsc]

/-- Pointwise unfolding formula for `discontinuousStepLsc`. -/
@[simp] theorem discontinuousStepLsc_apply (x : ℝ) :
    discontinuousStepLsc x = Set.indicator (Set.Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) x := by
  rw [discontinuousStepLsc]

/-- `discontinuousStepLsc` is discontinuous at `0`. -/
theorem not_continuousAt_discontinuousStepLsc_zero : ¬ ContinuousAt discontinuousStepLsc 0 := by
  intro hcont
  have ht : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hval : Tendsto (fun k : ℕ ↦ discontinuousStepLsc (1 / ((k : ℝ) + 1))) atTop
      (𝓝 (discontinuousStepLsc 0)) := hcont.tendsto.comp ht
  have h1 : ∀ k : ℕ, discontinuousStepLsc (1 / ((k : ℝ) + 1)) = 1 := fun k ↦
    Set.indicator_of_mem (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity) _
  have h0 : discontinuousStepLsc 0 = 0 := Set.indicator_of_notMem (Set.notMem_Ioi.2 le_rfl) _
  simp_rw [h1, h0] at hval
  have h1' : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := hval
  have h1'' : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique h1'' h1')

/-- `discontinuousStepLsc` is strongly lower semicontinuous on `ℝ` (approached at `0` from the
left by `u k = -1 / (k + 1)`). -/
theorem stronglyLowerSemicontinuous_discontinuousStepLsc :
    StronglyLowerSemicontinuous discontinuousStepLsc := by
  rw [stronglyLowerSemicontinuous_iff]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have heq : discontinuousStepLsc =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦
        Set.indicator_of_notMem (Set.notMem_Ioi.2 (le_of_lt hy)) _
    exact stronglyLowerSemicontinuousAt_of_continuousAt (continuousAt_const.congr heq.symm)
  · rw [stronglyLowerSemicontinuousAt_iff]
    refine ⟨fun c hc ↦ ?_, ?_⟩
    · have h0 : discontinuousStepLsc 0 = 0 :=
        Set.indicator_of_notMem (Set.notMem_Ioi.2 le_rfl) _
      change c < discontinuousStepLsc 0 at hc
      rw [h0] at hc
      exact Filter.univ_mem' fun y ↦ lt_of_lt_of_le hc
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)
    · let u : ℕ → ℝ := fun k ↦ -(1 / ((k : ℝ) + 1))
      have hu_neg (k : ℕ) : u k < 0 := neg_lt_zero.2 (by positivity)
      have hu_cont (k : ℕ) : ContinuousAt discontinuousStepLsc (u k) := by
        have heq : discontinuousStepLsc =ᶠ[𝓝 (u k)] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (Iio_mem_nhds (hu_neg k)) fun y hy ↦
            Set.indicator_of_notMem (Set.notMem_Ioi.2 (le_of_lt hy)) _
        exact continuousAt_const.congr heq.symm
      have hu_val (k : ℕ) : discontinuousStepLsc (u k) = 0 :=
        Set.indicator_of_notMem (Set.notMem_Ioi.2 (hu_neg k).le) _
      refine ⟨u, ?_, hu_cont, ?_⟩
      · have hlim : Tendsto u atTop (𝓝 (-0)) := tendsto_one_div_add_atTop_nhds_zero_nat.neg
        simpa only [neg_zero] using hlim
      · have h0 : discontinuousStepLsc 0 = 0 :=
          Set.indicator_of_notMem (Set.notMem_Ioi.2 le_rfl) _
        simp_rw [hu_val, h0]
        exact tendsto_const_nhds
  · have heq : discontinuousStepLsc =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ Set.indicator_of_mem hy _
    exact stronglyLowerSemicontinuousAt_of_continuousAt (continuousAt_const.congr heq.symm)

/-- Non-vacuity witness: Gaussian smoothings `gaussSmoothedFun (1 / (k + 1)) discontinuousStepLsc`
epi-converge to the discontinuous strongly lsc function `discontinuousStepLsc`. -/
theorem epiConverges_gaussSmoothedFun_discontinuousStepLsc :
    EpiConverges (fun k x ↦ (gaussSmoothedFun (1 / ((k : ℝ) + 1)) discontinuousStepLsc x : EReal))
      (fun x ↦ (discontinuousStepLsc x : EReal)) :=
  epiConverges_gaussSmoothedFun stronglyLowerSemicontinuous_discontinuousStepLsc
    (measurable_const.indicator measurableSet_Ioi).aestronglyMeasurable
    zero_le_one le_rfl le_rfl
    (fun y ↦ by
      rw [discontinuousStepLsc_apply, Real.rpow_zero, mul_one, add_zero,
        abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)]
      by_cases hy : y ∈ Set.Ioi (0 : ℝ) <;> simp [hy])
    (fun _ ↦ by positivity) tendsto_one_div_add_atTop_nhds_zero_nat

end NonVacuityWitness

end

end Papers.arxiv_2308_08422
