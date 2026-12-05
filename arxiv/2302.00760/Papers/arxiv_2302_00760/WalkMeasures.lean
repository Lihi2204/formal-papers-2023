module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Angel, Jacob Richey, Yinon Spinka,
   Amir Yehudayoff, "Random walks on regular trees can not be slowed down", arXiv:2302.00760,
   https://arxiv.org/abs/2302.00760, DOI: https://doi.org/10.1214/24-ejp1109. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_00760/README.md.
-/

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Papers.arxiv_2302_00760.Defs
public import TauCeti.Probability.Kernel.PMF

/-!
# Random Walk Kernels, Trajectory Measures, and Couplings

This module defines the discrete-time Markov transition kernels, iterated one-time distributions,
Ionescu–Tulcea trajectory measures, finite-prefix pushforward laws, and process couplings for
lazy, $\gamma$-lazy, simple (non-lazy), and permuted random walks on locally finite graphs.

## Main declarations

* `Papers.arxiv_2302_00760.lazyStep`, `Papers.arxiv_2302_00760.gammaLazyStep`,
  `Papers.arxiv_2302_00760.simpleStep`, `Papers.arxiv_2302_00760.permutePMF`,
  `Papers.arxiv_2302_00760.stepDist`, `Papers.arxiv_2302_00760.inhomogDist`,
  `Papers.arxiv_2302_00760.permutedDist`.
* `Papers.arxiv_2302_00760.inhomogWalkMeasure`, `Papers.arxiv_2302_00760.lazyWalkMeasure`,
  `Papers.arxiv_2302_00760.permutedLazyWalkMeasure`,
  `Papers.arxiv_2302_00760.gammaLazyWalkMeasure`,
  `Papers.arxiv_2302_00760.permutedGammaLazyWalkMeasure`,
  `Papers.arxiv_2302_00760.simpleWalkMeasure`,
  `Papers.arxiv_2302_00760.permutedSimpleWalkMeasure`.
* `Papers.arxiv_2302_00760.map_eval_inhomogWalkMeasure`,
  `Papers.arxiv_2302_00760.eq_inhomogWalkMeasure_of_map_frestrictLe`,
  `Papers.arxiv_2302_00760.map_inhomogWalkMeasure_timewise`,
  `Papers.arxiv_2302_00760.lintegral_inhomogWalkMeasure_frestrictLe_succ`.
* `Papers.arxiv_2302_00760.IsProcessCoupling`, `Papers.arxiv_2302_00760.deg_pos_of_regular`.

## Source correspondence

* `permuted-RW-20.tex` Sections 1 and 3–5.

## Formalization Notes

None.
-/

public section

open scoped ENNReal BigOperators
open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph

namespace Papers.arxiv_2302_00760

section StepKernels

variable {V : Type*} [DecidableEq V]

private lemma sum_uniformFinsetPMF (s : Finset V) (hs : s.Nonempty) :
    ∑ u ∈ s, (if u ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) = 1 := by
  have hcongr : ∑ u ∈ s, (if u ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) =
      ∑ _u ∈ s, (s.card : ℝ≥0∞)⁻¹ :=
    Finset.sum_congr rfl fun u hu ↦ by simp [hu]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hs.card_pos.ne') (ENNReal.natCast_ne_top _)]

/-- Single step of the lazy random walk on `T`: uniform over $N(v)$. -/
noncomputable def lazyStep (T : SimpleGraph V) [T.LocallyFinite] (v : V) : PMF V :=
  PMF.ofFinset (fun u ↦ if u ∈ closedNhd T v then ((closedNhd T v).card : ℝ≥0∞)⁻¹ else 0)
    (closedNhd T v) (sum_uniformFinsetPMF (closedNhd T v) ⟨v, self_mem_closedNhd T v⟩)
    (fun _ hu ↦ by simp [hu])

theorem lazyStep_def (T : SimpleGraph V) [T.LocallyFinite] (v : V) :
    (lazyStep T v : V → ℝ≥0∞) =
      fun u ↦ if u ∈ closedNhd T v then ((closedNhd T v).card : ℝ≥0∞)⁻¹ else 0 := by
  funext u
  rw [lazyStep, PMF.ofFinset_apply]

@[simp]
theorem lazyStep_apply (T : SimpleGraph V) [T.LocallyFinite] (v u : V) :
    lazyStep T v u = if u ∈ closedNhd T v then ((closedNhd T v).card : ℝ≥0∞)⁻¹ else 0 := by
  rw [lazyStep, PMF.ofFinset_apply]

/-- Single step of the $\gamma$-lazy random walk on `T` ($0 \le \gamma \le 1$, degree $\ge 1$):
stay at $v$ with probability $\gamma$ and move to each neighbor in $N'(v)$ with probability
$(1 - \gamma) / \deg(v)$. -/
noncomputable def gammaLazyStep (T : SimpleGraph V) [T.LocallyFinite] (hdeg : ∀ v, 0 < T.degree v)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (v : V) : PMF V :=
  PMF.ofFinset
    (fun u ↦ if u = v then ENNReal.ofReal γ
      else if u ∈ openNhd T v then ENNReal.ofReal (1 - γ) * (T.degree v : ℝ≥0∞)⁻¹ else 0)
    (closedNhd T v)
    (by
      rw [closedNhd_def, Finset.sum_insert (T.notMem_neighborFinset_self v)]
      simp only [ite_true]
      have hcongr : ∑ u ∈ T.neighborFinset v,
          (if u = v then ENNReal.ofReal γ
            else if u ∈ openNhd T v then ENNReal.ofReal (1 - γ) * (T.degree v : ℝ≥0∞)⁻¹
            else 0) =
          ∑ _u ∈ T.neighborFinset v, ENNReal.ofReal (1 - γ) * (T.degree v : ℝ≥0∞)⁻¹ := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hne : u ≠ v := fun h ↦ T.notMem_neighborFinset_self v (h ▸ hu)
        have hu_mem : u ∈ openNhd T v := (mem_openNhd_iff T).mpr ((T.mem_neighborFinset v u).mp hu)
        simp [hne, hu_mem]
      rw [hcongr, Finset.sum_const, T.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_comm,
        mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (hdeg v).ne')
          (ENNReal.natCast_ne_top _), mul_one,
        ← ENNReal.ofReal_add hγ0 (sub_nonneg.mpr hγ1), add_sub_cancel, ENNReal.ofReal_one])
    (by
      intro u hu
      rw [closedNhd_def, Finset.mem_insert] at hu
      push Not at hu
      have hu_nmem : u ∉ openNhd T v := by simpa [openNhd_def] using hu.2
      simp [hu.1, hu_nmem])

@[simp]
theorem gammaLazyStep_apply (T : SimpleGraph V) [T.LocallyFinite] (hdeg : ∀ v, 0 < T.degree v)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (v u : V) :
    gammaLazyStep T hdeg γ hγ0 hγ1 v u =
      if u = v then ENNReal.ofReal γ
      else if u ∈ openNhd T v then ENNReal.ofReal (1 - γ) * (T.degree v : ℝ≥0∞)⁻¹ else 0 := by
  rw [gammaLazyStep, PMF.ofFinset_apply]

/-- Single step of the simple (non-lazy) random walk on `T`: uniform over $N'(v)$. -/
noncomputable def simpleStep (T : SimpleGraph V) [T.LocallyFinite] (hdeg : ∀ v, 0 < T.degree v)
    (v : V) : PMF V :=
  PMF.ofFinset (fun u ↦ if u ∈ openNhd T v then ((openNhd T v).card : ℝ≥0∞)⁻¹ else 0)
    (openNhd T v)
    (sum_uniformFinsetPMF (openNhd T v)
      (Finset.card_pos.mp (by rw [card_openNhd]; exact hdeg v)))
    (fun _ hu ↦ by simp [hu])

@[simp]
theorem simpleStep_apply (T : SimpleGraph V) [T.LocallyFinite] (hdeg : ∀ v, 0 < T.degree v)
    (v u : V) :
    simpleStep T hdeg v u = if u ∈ openNhd T v then (T.degree v : ℝ≥0∞)⁻¹ else 0 := by
  rw [simpleStep, PMF.ofFinset_apply, card_openNhd]

theorem simpleStep_apply_adj (T : SimpleGraph V) [T.LocallyFinite] (hdeg : ∀ v, 0 < T.degree v)
    (v u : V) [Decidable (T.Adj v u)] :
    simpleStep T hdeg v u = if T.Adj v u then (T.degree v : ℝ≥0∞)⁻¹ else 0 := by
  rw [simpleStep_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ((mem_openNhd_iff T).mp h1) h2
  · exact absurd ((mem_openNhd_iff T).mpr h2) h1
  · rfl

end StepKernels

/-- In a `d`-regular locally finite graph with `1 ≤ d`, every vertex has positive degree. -/
theorem deg_pos_of_regular {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] {d : ℕ} (hd : 1 ≤ d)
    (hReg : T.IsRegularOfDegree d) (v : V) : 0 < T.degree v := by
  rw [hReg v]; omega

section WalkMeasures

variable {V : Type*}

/-- Pushforward of a distribution `p : PMF V` by a permutation `π : Equiv.Perm V`. -/
noncomputable def permutePMF (π : Equiv.Perm V) (p : PMF V) : PMF V :=
  p.map π

@[simp]
theorem permutePMF_apply (π : Equiv.Perm V) (p : PMF V) (v : V) :
    permutePMF π p v = p (π.symm v) := by
  classical
  rw [permutePMF, PMF.map_apply]
  refine (tsum_eq_single (π.symm v) fun u hu ↦ ?_).trans (by simp)
  simp [show v ≠ π u from fun h ↦ hu (π.symm_apply_eq.mpr h).symm]

/-- One-step Markov propagation of a distribution along step kernel `K : V → PMF V`. -/
noncomputable def stepDist (K : V → PMF V) (p : PMF V) : PMF V :=
  p.bind K

theorem stepDist_apply (K : V → PMF V) (p : PMF V) (v : V) :
    stepDist K p v = ∑' u : V, p u * K u v := by
  rw [stepDist, PMF.bind_apply]

/-- Iterated distribution of a time-inhomogeneous walk with step kernels `K : ℕ → V → PMF V`. -/
noncomputable def inhomogDist (K : ℕ → V → PMF V) (v₀ : V) : ℕ → PMF V
  | 0 => PMF.pure v₀
  | t + 1 => (inhomogDist K v₀ t).bind (K t)

@[simp]
theorem inhomogDist_zero (K : ℕ → V → PMF V) (v₀ : V) :
    inhomogDist K v₀ 0 = PMF.pure v₀ := by
  rw [inhomogDist]

@[simp]
theorem inhomogDist_succ (K : ℕ → V → PMF V) (v₀ : V) (t : ℕ) :
    inhomogDist K v₀ (t + 1) = (inhomogDist K v₀ t).bind (K t) := by
  rw [inhomogDist]

/-- Iterated distribution of a time-inhomogeneous permuted walk with step kernel `K` and
permutations `π : ℕ → Equiv.Perm V` (with $\pi_{t+1}$ applied after step $t + 1$). -/
noncomputable def permutedDist (K : V → PMF V) (π : ℕ → Equiv.Perm V) (v₀ : V) : ℕ → PMF V
  | 0 => PMF.pure v₀
  | t + 1 => permutePMF (π (t + 1)) (stepDist K (permutedDist K π v₀ t))

@[simp]
theorem permutedDist_zero (K : V → PMF V) (π : ℕ → Equiv.Perm V) (v₀ : V) :
    permutedDist K π v₀ 0 = PMF.pure v₀ := by
  rw [permutedDist]

@[simp]
theorem permutedDist_succ (K : V → PMF V) (π : ℕ → Equiv.Perm V) (v₀ : V) (t : ℕ) :
    permutedDist K π v₀ (t + 1) =
      permutePMF (π (t + 1)) (stepDist K (permutedDist K π v₀ t)) := by
  rw [permutedDist]

theorem permutedDist_eq_inhomogDist (K : V → PMF V) (π : ℕ → Equiv.Perm V) (v₀ : V) (t : ℕ) :
    permutedDist K π v₀ t = inhomogDist (fun s v ↦ permutePMF (π (s + 1)) (K v)) v₀ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [permutedDist_succ, ih, inhomogDist_succ, permutePMF, stepDist, PMF.map_bind]
    rfl

/-- Trajectory probability measure on `ℕ → V` obtained from a sequence of step kernels
`K : ℕ → V → PMF V` started at `v₀`, via `ProbabilityTheory.Kernel.trajMeasure`. -/
noncomputable def inhomogWalkMeasure [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [Countable V] (K : ℕ → V → PMF V) (v₀ : V) : Measure (ℕ → V) :=
  ProbabilityTheory.Kernel.trajMeasure (X := fun _ ↦ V) (Measure.dirac v₀)
    (fun t ↦ (ProbabilityTheory.Kernel.ofPMF (K t)).comap
      (fun x : (i : Finset.Iic t) → V ↦ x ⟨t, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _))

/-- Trajectory measure of the standard lazy random walk $(X_t)$ on `T` started at `v₀`. -/
noncomputable def lazyWalkMeasure [DecidableEq V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [Countable V] (T : SimpleGraph V) [T.LocallyFinite] (v₀ : V) : Measure (ℕ → V) :=
  inhomogWalkMeasure (fun _ ↦ lazyStep T) v₀

/-- Trajectory measure of the permuted lazy random walk $(Y_t)$ on `T` with permutations
`π : ℕ → Equiv.Perm V` ($Y_{t+1} = \pi_{t+1}(Y'_{t+1})$). -/
noncomputable def permutedLazyWalkMeasure [DecidableEq V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [Countable V] (T : SimpleGraph V) [T.LocallyFinite]
    (π : ℕ → Equiv.Perm V) (v₀ : V) : Measure (ℕ → V) :=
  inhomogWalkMeasure (fun t v ↦ permutePMF (π (t + 1)) (lazyStep T v)) v₀

/-- Trajectory measure of the $\gamma$-lazy random walk on `T` started at `v₀`. -/
noncomputable def gammaLazyWalkMeasure [DecidableEq V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [Countable V] (T : SimpleGraph V) [T.LocallyFinite]
    (hdeg : ∀ v, 0 < T.degree v) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (v₀ : V) :
    Measure (ℕ → V) :=
  inhomogWalkMeasure (fun _ ↦ gammaLazyStep T hdeg γ hγ0 hγ1) v₀

/-- Trajectory measure of the permuted $\gamma$-lazy random walk on `T`. -/
noncomputable def permutedGammaLazyWalkMeasure [DecidableEq V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [Countable V] (T : SimpleGraph V) [T.LocallyFinite]
    (hdeg : ∀ v, 0 < T.degree v) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (π : ℕ → Equiv.Perm V) (v₀ : V) : Measure (ℕ → V) :=
  inhomogWalkMeasure (fun t v ↦ permutePMF (π (t + 1)) (gammaLazyStep T hdeg γ hγ0 hγ1 v)) v₀

/-- Trajectory measure of the standard simple (non-lazy) random walk $(S_t)$ on `T` started
at `v₀`. -/
noncomputable def simpleWalkMeasure [DecidableEq V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [Countable V] (T : SimpleGraph V) [T.LocallyFinite] (hdeg : ∀ v, 0 < T.degree v)
    (v₀ : V) : Measure (ℕ → V) :=
  inhomogWalkMeasure (fun _ ↦ simpleStep T hdeg) v₀

/-- Trajectory measure of the permuted simple (non-lazy) random walk $(Z_t)$ on `T`. -/
noncomputable def permutedSimpleWalkMeasure [DecidableEq V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [Countable V] (T : SimpleGraph V) [T.LocallyFinite]
    (hdeg : ∀ v, 0 < T.degree v) (π : ℕ → Equiv.Perm V) (v₀ : V) : Measure (ℕ → V) :=
  inhomogWalkMeasure (fun t v ↦ permutePMF (π (t + 1)) (simpleStep T hdeg v)) v₀

theorem lazyWalkMeasure_def [DecidableEq V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [Countable V] (T : SimpleGraph V) [T.LocallyFinite] (v₀ : V) :
    lazyWalkMeasure T v₀ = inhomogWalkMeasure (fun _ ↦ lazyStep T) v₀ := by
  rw [lazyWalkMeasure]

theorem permutedLazyWalkMeasure_def [DecidableEq V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [Countable V] (T : SimpleGraph V) [T.LocallyFinite] (π : ℕ → Equiv.Perm V) (v₀ : V) :
    permutedLazyWalkMeasure T π v₀ =
      inhomogWalkMeasure (fun t v ↦ permutePMF (π (t + 1)) (lazyStep T v)) v₀ := by
  rw [permutedLazyWalkMeasure]

theorem gammaLazyWalkMeasure_def [DecidableEq V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [Countable V] (T : SimpleGraph V) [T.LocallyFinite] (hdeg : ∀ v, 0 < T.degree v)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (v₀ : V) :
    gammaLazyWalkMeasure T hdeg γ hγ0 hγ1 v₀ =
      inhomogWalkMeasure (fun _ ↦ gammaLazyStep T hdeg γ hγ0 hγ1) v₀ := by
  rw [gammaLazyWalkMeasure]

theorem permutedGammaLazyWalkMeasure_def [DecidableEq V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [Countable V] (T : SimpleGraph V) [T.LocallyFinite]
    (hdeg : ∀ v, 0 < T.degree v) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (π : ℕ → Equiv.Perm V) (v₀ : V) :
    permutedGammaLazyWalkMeasure T hdeg γ hγ0 hγ1 π v₀ =
      inhomogWalkMeasure
        (fun t v ↦ permutePMF (π (t + 1)) (gammaLazyStep T hdeg γ hγ0 hγ1 v)) v₀ := by
  rw [permutedGammaLazyWalkMeasure]

theorem simpleWalkMeasure_def [DecidableEq V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [Countable V] (T : SimpleGraph V) [T.LocallyFinite] (hdeg : ∀ v, 0 < T.degree v)
    (v₀ : V) :
    simpleWalkMeasure T hdeg v₀ = inhomogWalkMeasure (fun _ ↦ simpleStep T hdeg) v₀ := by
  rw [simpleWalkMeasure]

theorem permutedSimpleWalkMeasure_def [DecidableEq V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [Countable V] (T : SimpleGraph V) [T.LocallyFinite]
    (hdeg : ∀ v, 0 < T.degree v) (π : ℕ → Equiv.Perm V) (v₀ : V) :
    permutedSimpleWalkMeasure T hdeg π v₀ =
      inhomogWalkMeasure (fun t v ↦ permutePMF (π (t + 1)) (simpleStep T hdeg v)) v₀ := by
  rw [permutedSimpleWalkMeasure]

instance instIsProbabilityMeasureInhomogWalkMeasure
    [MeasurableSpace V] [DiscreteMeasurableSpace V] [Countable V]
    (K : ℕ → V → PMF V) (v₀ : V) :
    IsProbabilityMeasure (inhomogWalkMeasure K v₀) := by
  unfold inhomogWalkMeasure
  infer_instance

/-- Marginal law at time `t` of `inhomogWalkMeasure K v₀` equals the iterated `PMF`
distribution. -/
theorem map_eval_inhomogWalkMeasure [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [Countable V] (K : ℕ → V → PMF V) (v₀ : V) (t : ℕ) :
    (inhomogWalkMeasure K v₀).map (fun x : ℕ → V ↦ x t) =
      (inhomogDist K v₀ t).toMeasure := by
  let κ : (n : ℕ) → Kernel (Π i : Finset.Iic n, V) V := fun n ↦
    (ProbabilityTheory.Kernel.ofPMF (K n)).comap
      (fun x : (i : Finset.Iic n) → V ↦ x ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
      (measurable_pi_apply _)
  change (ProbabilityTheory.Kernel.trajMeasure (X := fun _ ↦ V)
    (Measure.dirac v₀) κ).map (fun x ↦ x t) = _
  induction t with
  | zero =>
    have h0 : (fun x : ℕ → V ↦ x 0) =
        (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ V)) ∘ Preorder.frestrictLe 0 := by
      ext x
      have hdef : ((default : Finset.Iic 0) : ℕ) = 0 :=
        congrArg Subtype.val
          (Subsingleton.elim (default : Finset.Iic 0) ⟨0, Finset.mem_Iic.mpr le_rfl⟩)
      simp [Preorder.frestrictLe, hdef]
    rw [h0, ← Measure.map_map (by fun_prop) (by fun_prop), ProbabilityTheory.Kernel.trajMeasure,
      Measure.map_comp _ _ (by fun_prop), ProbabilityTheory.Kernel.traj_map_frestrictLe,
      ProbabilityTheory.Kernel.partialTraj_self, Measure.id_comp,
      Measure.map_map (by fun_prop) (by fun_prop)]
    simp [PMF.toMeasure_pure]
  | succ t ih =>
    have hsnd : (fun x : ℕ → V ↦ x (t + 1)) =
        Prod.snd ∘ (fun x : ℕ → V ↦ (Preorder.frestrictLe t x, x (t + 1))) := rfl
    rw [hsnd, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure]
    have hsnd_eq : ∀ {α β : Type _} [MeasurableSpace α] [MeasurableSpace β]
        (μ : Measure (α × β)), μ.map Prod.snd = μ.snd := fun _ ↦ rfl
    rw [hsnd_eq, Measure.snd_compProd]
    have hcomap : κ t ∘ₘ Measure.map (Preorder.frestrictLe t)
          (ProbabilityTheory.Kernel.trajMeasure (X := fun _ ↦ V) (Measure.dirac v₀) κ) =
        ProbabilityTheory.Kernel.ofPMF (K t) ∘ₘ
          (ProbabilityTheory.Kernel.trajMeasure (X := fun _ ↦ V) (Measure.dirac v₀) κ).map
            (fun x ↦ x t) := by
      have hmap : Measure.map (fun x : ℕ → V ↦ x t)
            (ProbabilityTheory.Kernel.trajMeasure (X := fun _ ↦ V) (Measure.dirac v₀) κ) =
          Measure.map (fun x : (i : Finset.Iic t) → V ↦ x ⟨t, Finset.mem_Iic.mpr le_rfl⟩)
            (Measure.map (Preorder.frestrictLe t)
              (ProbabilityTheory.Kernel.trajMeasure (X := fun _ ↦ V) (Measure.dirac v₀) κ)) :=
        (Measure.map_map (measurable_pi_apply ⟨t, Finset.mem_Iic.mpr le_rfl⟩)
          (Preorder.measurable_frestrictLe t)).symm
      rw [hmap]
      ext s hs
      rw [Measure.bind_apply hs (κ t).aemeasurable,
        Measure.bind_apply hs (ProbabilityTheory.Kernel.ofPMF (K t)).aemeasurable,
        lintegral_map ((ProbabilityTheory.Kernel.ofPMF (K t)).measurable_coe hs)
          (measurable_pi_apply _)]
      rfl
    rw [hcomap, ih, inhomogDist_succ, PMF.toMeasure_bind]

theorem map_eval_lazyWalkMeasure [DecidableEq V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [Countable V] (T : SimpleGraph V) [T.LocallyFinite] (v₀ : V) (t : ℕ) :
    (lazyWalkMeasure T v₀).map (fun x : ℕ → V ↦ x t) =
      (permutedDist (lazyStep T) (fun _ ↦ Equiv.refl V) v₀ t).toMeasure := by
  rw [lazyWalkMeasure, map_eval_inhomogWalkMeasure, permutedDist_eq_inhomogDist]
  congr 2
  funext _ v
  rw [permutePMF, Equiv.coe_refl]
  exact (PMF.map_id _).symm

theorem map_eval_permutedLazyWalkMeasure [DecidableEq V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [Countable V] (T : SimpleGraph V) [T.LocallyFinite]
    (π : ℕ → Equiv.Perm V) (v₀ : V) (t : ℕ) :
    (permutedLazyWalkMeasure T π v₀).map (fun x : ℕ → V ↦ x t) =
      (permutedDist (lazyStep T) π v₀ t).toMeasure := by
  rw [permutedLazyWalkMeasure, map_eval_inhomogWalkMeasure, ← permutedDist_eq_inhomogDist]

theorem map_eval_gammaLazyWalkMeasure [DecidableEq V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [Countable V] (T : SimpleGraph V) [T.LocallyFinite]
    (hdeg : ∀ v, 0 < T.degree v) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (v₀ : V) (t : ℕ) :
    (gammaLazyWalkMeasure T hdeg γ hγ0 hγ1 v₀).map (fun x : ℕ → V ↦ x t) =
      (permutedDist (gammaLazyStep T hdeg γ hγ0 hγ1)
        (fun _ ↦ Equiv.refl V) v₀ t).toMeasure := by
  rw [gammaLazyWalkMeasure, map_eval_inhomogWalkMeasure, permutedDist_eq_inhomogDist]
  congr 2
  funext _ v
  rw [permutePMF, Equiv.coe_refl]
  exact (PMF.map_id _).symm

theorem map_eval_permutedGammaLazyWalkMeasure [DecidableEq V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [Countable V] (T : SimpleGraph V) [T.LocallyFinite]
    (hdeg : ∀ v, 0 < T.degree v) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (π : ℕ → Equiv.Perm V) (v₀ : V) (t : ℕ) :
    (permutedGammaLazyWalkMeasure T hdeg γ hγ0 hγ1 π v₀).map (fun x : ℕ → V ↦ x t) =
      (permutedDist (gammaLazyStep T hdeg γ hγ0 hγ1) π v₀ t).toMeasure := by
  rw [permutedGammaLazyWalkMeasure, map_eval_inhomogWalkMeasure, ← permutedDist_eq_inhomogDist]

theorem map_eval_simpleWalkMeasure [DecidableEq V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [Countable V] (T : SimpleGraph V) [T.LocallyFinite] (hdeg : ∀ v, 0 < T.degree v)
    (v₀ : V) (t : ℕ) :
    (simpleWalkMeasure T hdeg v₀).map (fun x : ℕ → V ↦ x t) =
      (permutedDist (simpleStep T hdeg) (fun _ ↦ Equiv.refl V) v₀ t).toMeasure := by
  rw [simpleWalkMeasure, map_eval_inhomogWalkMeasure, permutedDist_eq_inhomogDist]
  congr 2
  funext _ v
  rw [permutePMF, Equiv.coe_refl]
  exact (PMF.map_id _).symm

theorem map_eval_permutedSimpleWalkMeasure [DecidableEq V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [Countable V] (T : SimpleGraph V) [T.LocallyFinite]
    (hdeg : ∀ v, 0 < T.degree v) (π : ℕ → Equiv.Perm V) (v₀ : V) (t : ℕ) :
    (permutedSimpleWalkMeasure T hdeg π v₀).map (fun x : ℕ → V ↦ x t) =
      (permutedDist (simpleStep T hdeg) π v₀ t).toMeasure := by
  rw [permutedSimpleWalkMeasure, map_eval_inhomogWalkMeasure, ← permutedDist_eq_inhomogDist]

/-- Two measures on `ℕ → V` equal `inhomogWalkMeasure K v₀` if all their finite-prefix
projections `Preorder.frestrictLe n` match. -/
theorem eq_inhomogWalkMeasure_of_map_frestrictLe [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [Countable V] {K : ℕ → V → PMF V} {v₀ : V} {μ : Measure (ℕ → V)}
    (hμ : ∀ n : ℕ, μ.map (Preorder.frestrictLe n) =
      (inhomogWalkMeasure K v₀).map (Preorder.frestrictLe n)) :
    μ = inhomogWalkMeasure K v₀ := by
  have huniv : μ Set.univ = inhomogWalkMeasure K v₀ Set.univ := by
    have h0 := congrArg (fun ν : Measure (Finset.Iic 0 → V) ↦ ν Set.univ) (hμ 0)
    simpa [Measure.map_apply (Preorder.measurable_frestrictLe 0) MeasurableSet.univ] using h0
  have _ : IsFiniteMeasure μ := ⟨by rw [huniv]; exact measure_lt_top _ _⟩
  refine ext_of_generate_finite (MeasureTheory.measurableCylinders (fun _ : ℕ ↦ V))
    MeasureTheory.generateFrom_measurableCylinders.symm
    MeasureTheory.isPiSystem_measurableCylinders (fun s hs ↦ ?_) huniv
  obtain ⟨I, S, hS, rfl⟩ := (MeasureTheory.mem_measurableCylinders _).mp hs
  let S' : Set (Finset.Iic (I.sup id) → V) :=
    (fun (x : Finset.Iic (I.sup id) → V) (i : I) ↦ x ⟨i.1, I.subset_Iic_sup_id i.2⟩) ⁻¹' S
  have hS' : MeasurableSet S' := hS.preimage (measurable_of_countable _)
  have hcyl : MeasureTheory.cylinder I S =
      Preorder.frestrictLe (π := fun _ ↦ V) (I.sup id) ⁻¹' S' := by
    ext x
    rfl
  rw [hcyl, ← Measure.map_apply (Preorder.measurable_frestrictLe (I.sup id)) hS',
    ← Measure.map_apply (Preorder.measurable_frestrictLe (I.sup id)) hS', hμ (I.sup id)]

/-- One-step joint marginal of `(frestrictLe t x, x (t + 1))` under `inhomogWalkMeasure K v₀`. -/
theorem map_frestrictLe_inhomogWalkMeasure_succ [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [Countable V] (K : ℕ → V → PMF V) (v₀ : V) (t : ℕ) :
    (inhomogWalkMeasure K v₀).map (fun x ↦ (Preorder.frestrictLe t x, x (t + 1))) =
      ((inhomogWalkMeasure K v₀).map (Preorder.frestrictLe t)) ⊗ₘ
        ((ProbabilityTheory.Kernel.ofPMF (K t)).comap
          (fun x : (i : Finset.Iic t) → V ↦ x ⟨t, Finset.mem_Iic.mpr le_rfl⟩)
          (measurable_pi_apply _)) :=
  (ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure).symm

/-- Integrating a function of `(frestrictLe t x, x (t + 1))` against `inhomogWalkMeasure K v₀`
reduces to a step sum against the prefix law at time `t`. -/
theorem lintegral_inhomogWalkMeasure_frestrictLe_succ [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [Countable V] (K : ℕ → V → PMF V) (v₀ : V) (t : ℕ)
    (f : (Finset.Iic t → V) → V → ℝ≥0∞) :
    ∫⁻ x, f (Preorder.frestrictLe t x) (x (t + 1)) ∂(inhomogWalkMeasure K v₀) =
      ∫⁻ y, ∑' z : V, K t (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩) z * f y z
        ∂((inhomogWalkMeasure K v₀).map (Preorder.frestrictLe t)) := by
  have hmeas : Measurable (fun p : (Finset.Iic t → V) × V ↦ f p.1 p.2) :=
    measurable_of_countable _
  change ∫⁻ x, (fun p : (Finset.Iic t → V) × V ↦ f p.1 p.2)
      (Preorder.frestrictLe t x, x (t + 1)) ∂(inhomogWalkMeasure K v₀) = _
  rw [← lintegral_map hmeas (by fun_prop), map_frestrictLe_inhomogWalkMeasure_succ,
    Measure.lintegral_compProd hmeas]
  refine lintegral_congr fun y ↦ ?_
  rw [ProbabilityTheory.Kernel.comap_apply, ProbabilityTheory.Kernel.ofPMF_apply,
    lintegral_countable']
  refine tsum_congr fun z ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mul_comm]

/-- Time-dependent state transformations `φ t : V → V` satisfying `φ 0 v₀ = v₀` and
`(K₁ t v).map (φ (t + 1)) = K₂ t (φ t v)` push `inhomogWalkMeasure K₁ v₀` forward to
`inhomogWalkMeasure K₂ v₀`. -/
theorem map_inhomogWalkMeasure_timewise [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [Countable V] {K₁ K₂ : ℕ → V → PMF V} {v₀ : V} (φ : ℕ → V → V) (h0 : φ 0 v₀ = v₀)
    (hstep : ∀ (t : ℕ) (v : V), (K₁ t v).map (φ (t + 1)) = K₂ t (φ t v)) :
    (inhomogWalkMeasure K₁ v₀).map (fun x t ↦ φ t (x t)) = inhomogWalkMeasure K₂ v₀ := by
  let Φ : (ℕ → V) → (ℕ → V) := fun x t ↦ φ t (x t)
  have hΦ : Measurable Φ := Measurable.of_eval fun t ↦
    (measurable_of_countable (φ t)).comp (measurable_pi_apply t)
  refine eq_inhomogWalkMeasure_of_map_frestrictLe fun n ↦ ?_
  induction n with
  | zero =>
    let e0 := (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ V))
    have hdef : ((default : Finset.Iic 0) : ℕ) = 0 :=
      congrArg Subtype.val
        (Subsingleton.elim (default : Finset.Iic 0) ⟨0, Finset.mem_Iic.mpr le_rfl⟩)
    have h_e0_lhs : ((⇑e0 ∘ Preorder.frestrictLe 0) ∘ Φ) = fun x ↦ φ 0 (x 0) := by
      ext x; simp [e0, Preorder.frestrictLe, Φ, hdef]
    have h_e0_rhs : ⇑e0 ∘ Preorder.frestrictLe 0 = fun x : ℕ → V ↦ x 0 := by
      ext x; simp [e0, Preorder.frestrictLe, hdef]
    have h_comp0 : Measure.map (φ 0 ∘ fun x : ℕ → V ↦ x 0) (inhomogWalkMeasure K₁ v₀) =
        Measure.map (φ 0) ((inhomogWalkMeasure K₁ v₀).map (fun x : ℕ → V ↦ x 0)) :=
      (Measure.map_map (measurable_of_countable (φ 0))
        (measurable_pi_apply (X := fun _ ↦ V) 0)).symm
    have hmap_lhs : (((inhomogWalkMeasure K₁ v₀).map Φ).map (Preorder.frestrictLe 0)).map e0 =
        Measure.dirac v₀ := by
      rw [Measure.map_map e0.measurable (Preorder.measurable_frestrictLe 0),
        Measure.map_map (by fun_prop) hΦ, h_e0_lhs,
        show (fun x : ℕ → V ↦ φ 0 (x 0)) = φ 0 ∘ (fun x ↦ x 0) from rfl, h_comp0,
        map_eval_inhomogWalkMeasure, inhomogDist_zero, PMF.toMeasure_pure,
        Measure.map_dirac' (measurable_of_countable _), h0]
    have hmap_rhs : ((inhomogWalkMeasure K₂ v₀).map (Preorder.frestrictLe 0)).map e0 =
        Measure.dirac v₀ := by
      rw [Measure.map_map e0.measurable (Preorder.measurable_frestrictLe 0), h_e0_rhs,
        map_eval_inhomogWalkMeasure, inhomogDist_zero, PMF.toMeasure_pure]
    have heq := hmap_lhs.trans hmap_rhs.symm
    have hinv := congrArg (Measure.map e0.symm) heq
    simpa [Measure.map_map, e0.measurable, e0.symm.measurable] using hinv
  | succ n ih =>
    let split : (Finset.Iic (n + 1) → V) → (Finset.Iic n → V) × V := fun y ↦
      (fun i ↦ y ⟨i.1, Finset.mem_Iic.mpr ((Finset.mem_Iic.mp i.2).trans (Nat.le_succ n))⟩,
        y ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩)
    let join : (Finset.Iic n → V) × V → (Finset.Iic (n + 1) → V) := fun p i ↦
      if h : i.1 ≤ n then p.1 ⟨i.1, Finset.mem_Iic.mpr h⟩ else p.2
    have hleft : Function.LeftInverse join split := fun y ↦ by
      ext i
      dsimp [join, split]
      split_ifs with h
      · rfl
      · have hi : i.1 ≤ n + 1 := Finset.mem_Iic.mp i.2
        have hval : (i : ℕ) = n + 1 := by omega
        have hieq : i = ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩ := Subtype.ext hval
        rw [hieq]
    have hright : Function.RightInverse join split := fun p ↦ by
      ext i
      · simp [join, split, Finset.mem_Iic.mp i.2]
      · dsimp [join, split]; rw [dite_eq_right]; intro h; omega
    let e : (Finset.Iic (n + 1) → V) ≃ᵐ ((Finset.Iic n → V) × V) :=
      { toFun := split
        invFun := join
        left_inv := hleft
        right_inv := hright
        measurable_toFun := measurable_of_countable _
        measurable_invFun := measurable_of_countable _ }
    let Φ_n : (Finset.Iic n → V) → (Finset.Iic n → V) := fun y i ↦ φ i.1 (y i)
    have hΦn : Measurable Φ_n := measurable_of_countable _
    have hcomp_n : Preorder.frestrictLe n ∘ Φ = Φ_n ∘ Preorder.frestrictLe n := by
      ext x i; rfl
    have hsplit_lhs : ((⇑e ∘ Preorder.frestrictLe (n + 1)) ∘ Φ) =
        Prod.map Φ_n (φ (n + 1)) ∘ (fun x ↦ (Preorder.frestrictLe n x, x (n + 1))) := by
      ext x <;> rfl
    have hsplit_rhs : ⇑e ∘ Preorder.frestrictLe (n + 1) =
        (fun x : ℕ → V ↦ (Preorder.frestrictLe n x, x (n + 1))) := by
      ext x <;> rfl
    have h_e_eq : (((inhomogWalkMeasure K₁ v₀).map Φ).map (Preorder.frestrictLe (n + 1))).map e =
        ((inhomogWalkMeasure K₂ v₀).map (Preorder.frestrictLe (n + 1))).map e := by
      have hL :
          (((inhomogWalkMeasure K₁ v₀).map Φ).map (Preorder.frestrictLe (n + 1))).map e =
            ((inhomogWalkMeasure K₁ v₀).map
              (fun x ↦ (Preorder.frestrictLe n x, x (n + 1)))).map
              (Prod.map Φ_n (φ (n + 1))) := by
        rw [Measure.map_map e.measurable (Preorder.measurable_frestrictLe (n + 1)),
          Measure.map_map (by fun_prop) hΦ, hsplit_lhs,
          ← Measure.map_map (measurable_of_countable _) (by fun_prop)]
      have hR :
          ((inhomogWalkMeasure K₂ v₀).map (Preorder.frestrictLe (n + 1))).map e =
            (inhomogWalkMeasure K₂ v₀).map
              (fun x ↦ (Preorder.frestrictLe n x, x (n + 1))) := by
        rw [Measure.map_map e.measurable (Preorder.measurable_frestrictLe (n + 1)), hsplit_rhs]
      rw [hL, hR, map_frestrictLe_inhomogWalkMeasure_succ,
        map_frestrictLe_inhomogWalkMeasure_succ]
      ext s hs
      rw [Measure.map_apply (measurable_of_countable _) hs,
        Measure.compProd_apply (hs.preimage (measurable_of_countable _)),
        Measure.compProd_apply hs]
      have hih : ((inhomogWalkMeasure K₁ v₀).map (Preorder.frestrictLe n)).map Φ_n =
          (inhomogWalkMeasure K₂ v₀).map (Preorder.frestrictLe n) := by
        rw [Measure.map_map hΦn (Preorder.measurable_frestrictLe n), ← hcomp_n,
          ← Measure.map_map (Preorder.measurable_frestrictLe n) hΦ, ih]
      rw [← hih, lintegral_map (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hs) hΦn]
      refine lintegral_congr fun y ↦ ?_
      rw [ProbabilityTheory.Kernel.comap_apply, ProbabilityTheory.Kernel.comap_apply,
        ProbabilityTheory.Kernel.ofPMF_apply, ProbabilityTheory.Kernel.ofPMF_apply]
      have hk : ((K₁ n) (y ⟨n, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure.map (φ (n + 1)) =
          ((K₂ n) (Φ_n y ⟨n, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure := by
        rw [PMF.toMeasure_map _ _ (measurable_of_countable _), hstep]
      rw [← hk, Measure.map_apply (measurable_of_countable _) (measurable_prodMk_left hs)]
      rfl
    have hinv := congrArg (Measure.map e.symm) h_e_eq
    simpa [Measure.map_map, e.measurable, e.symm.measurable] using hinv

/-- A probability space `(Ω, P)` with measurable processes `X Y : Ω → ℕ → α` forms a coupling
of path measures `μ` and `ν` iff `P.map X = μ` and `P.map Y = ν`. -/
def IsProcessCoupling {α : Type*} [MeasurableSpace α] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (μ ν : Measure (ℕ → α)) (X Y : Ω → ℕ → α) : Prop :=
  IsProbabilityMeasure P ∧ Measurable X ∧ Measurable Y ∧ P.map X = μ ∧ P.map Y = ν

theorem isProcessCoupling_iff {α : Type*} [MeasurableSpace α] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (μ ν : Measure (ℕ → α)) (X Y : Ω → ℕ → α) :
    IsProcessCoupling P μ ν X Y ↔
      IsProbabilityMeasure P ∧ Measurable X ∧ Measurable Y ∧ P.map X = μ ∧ P.map Y = ν := by
  rw [IsProcessCoupling]

end WalkMeasures

end Papers.arxiv_2302_00760
