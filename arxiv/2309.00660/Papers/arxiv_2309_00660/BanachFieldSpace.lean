module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Beneduci, Giovanni Mascali,
   "Forest fire spreading: a nonlinear stochastic model continuous in space and time",
   arXiv:2309.00660 (v1), https://arxiv.org/abs/2309.00660. Original paper copyright (c) 2023
   Roberto Beneduci, Giovanni Mascali, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Banach Space of Bounded Time-Continuous Spatial Fields

Formalization in Lean 4 (under standard Lean axioms) of the Banach space
$\mathcal{L}^\infty([a, b]) = L^\infty([a, b] \times \Sigma) \oplus L^\infty([a, b] \times \Sigma)$
of uniformly bounded spatial families of continuous time trajectories on $[a, b]$ with the max
sup-norm $\|(\psi^F, \psi^G)\|_\infty = \max\{\|\psi^F\|_\infty, \|\psi^G\|_\infty\}$, together
with Carathéodory joint measurability and parametric Volterra continuity lemmas used in the
memoryless and memory existence proofs of Roberto Beneduci and Giovanni Mascali,
*Forest fire spreading: a nonlinear stochastic model continuous in space and time*
(`arXiv:2309.00660v1`).

## Main declarations

* `Papers.arxiv_2309_00660.BoundedTimeField`, `Papers.arxiv_2309_00660.BoundedTimePair`:
  Banach space `lp (fun _ : X ↦ (Icc a b →ᵇ ℝ)) ∞` and its direct-sum product with max norm.
* `Papers.arxiv_2309_00660.boundedTimeFieldMk`,
  `Papers.arxiv_2309_00660.boundedTimeFieldExtend`: constructor and `Set.projIcc` extension.
* `Papers.arxiv_2309_00660.measurable_uncurry_of_continuous_of_measurable`,
  `Papers.arxiv_2309_00660.measurable_intervalIntegral_of_continuousOn_of_measurable`:
  Carathéodory joint measurability and interval-integral measurability.
* `Papers.arxiv_2309_00660.continuousOn_volterra_of_locally_bdd`,
  `Papers.arxiv_2309_00660.continuousOn_volterra_shifted_of_locally_bdd`:
  continuity of Volterra convolution integrals on $[0, \infty)$ and $[a, \infty)$.

## Source correspondence

- `Beneduci_Mascali_Manuscript_Arxiv.tex`, Appendix Subsections "Existence and uniqueness of
  solutions I" (lines 886–915) and "Existence and uniqueness of solutions II" (lines 1266–1273).

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter Set Function
open scoped Topology Interval NNReal ENNReal BoundedContinuousFunction

namespace Papers.arxiv_2309_00660

/-! ### 1. Banach Space $\mathcal{L}^\infty([a, b])$ and Trajectory Extension -/

section BanachTrajectorySpace

variable {X : Type*}

/-- Banach space $L^\infty([a, b] \times X)$ of uniformly bounded spatial families of continuous
time trajectories $t \in [a, b] \mapsto u(\mathbf{x})(t) \in \mathbb{R}$, modeled via
`lp (fun _ : X ↦ (Icc a b →ᵇ ℝ)) ∞`. -/
abbrev BoundedTimeField (X : Type*) (a b : ℝ) : Type _ :=
  lp (fun _ : X ↦ (Icc a b →ᵇ ℝ)) ∞

/-- Direct-sum Banach space
$\mathcal{L}^\infty([a, b]) = L^\infty([a, b] \times X) \oplus L^\infty([a, b] \times X)$
equipped with the max sup-norm $\|(\psi^F, \psi^G)\|_\infty = \max\{\|\psi^F\|_\infty,
\|\psi^G\|_\infty\}$. -/
abbrev BoundedTimePair (X : Type*) (a b : ℝ) : Type _ :=
  BoundedTimeField X a b × BoundedTimeField X a b

/-- The norm on `BoundedTimePair X a b` is the maximum of the two component sup-norms
$\|(\psi^F, \psi^G)\|_\infty = \max\{\|\psi^F\|_\infty, \|\psi^G\|_\infty\}$. -/
theorem boundedTimePair_norm_def {a b : ℝ} (psi : BoundedTimePair X a b) :
    ‖psi‖ = max ‖psi.1‖ ‖psi.2‖ := rfl

/-- The metric distance on `BoundedTimePair X a b` is the maximum of the two component
distances. -/
theorem boundedTimePair_dist_eq {a b : ℝ} (psi1 psi2 : BoundedTimePair X a b) :
    dist psi1 psi2 = max (dist psi1.1 psi2.1) (dist psi1.2 psi2.2) := rfl

/-- Pointwise evaluation bound $|u(\mathbf{x})(t)| \le \|u\|_\infty$ for any
`u : BoundedTimeField X a b`. -/
theorem abs_apply_le_norm_boundedTimeField {a b : ℝ} (u : BoundedTimeField X a b)
    (x : X) (t : Icc a b) :
    |u x t| ≤ ‖u‖ := by
  calc |u x t| = ‖u x t‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖u x‖ := BoundedContinuousFunction.norm_coe_le_norm (u x) t
    _ ≤ ‖u‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero u x

/-- Pointwise difference bound $|u_1(\mathbf{x})(t) - u_2(\mathbf{x})(t)| \le \|u_1 - u_2\|_\infty$
for `u1, u2 : BoundedTimeField X a b`. -/
theorem abs_sub_apply_le_norm_boundedTimeField {a b : ℝ} (u1 u2 : BoundedTimeField X a b)
    (x : X) (t : Icc a b) :
    |u1 x t - u2 x t| ≤ ‖u1 - u2‖ := by
  simpa using abs_apply_le_norm_boundedTimeField (u1 - u2) x t

/-- Sup-norm upper bound criterion on `BoundedTimeField X a b`: if $C \ge 0$ and
$|u(\mathbf{x})(t)| \le C$ for all $t \in [a, b]$ and $\mathbf{x} \in X$, then $\|u\|_\infty \le C$.
-/
theorem norm_boundedTimeField_le_of_forall_le {a b : ℝ} {u : BoundedTimeField X a b} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ (t : Icc a b) (x : X), |u x t| ≤ C) :
    ‖u‖ ≤ C := by
  refine lp.norm_le_of_forall_le hC fun x ↦ ?_
  refine (BoundedContinuousFunction.norm_le hC).mpr fun t ↦ ?_
  simpa only [Real.norm_eq_abs] using h t x

/-- Sup-norm difference bound criterion on `BoundedTimeField X a b`. -/
theorem norm_sub_boundedTimeField_le_of_forall_le {a b : ℝ} {u1 u2 : BoundedTimeField X a b}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ (t : Icc a b) (x : X), |u1 x t - u2 x t| ≤ C) :
    ‖u1 - u2‖ ≤ C :=
  norm_boundedTimeField_le_of_forall_le hC fun t x ↦ by simpa using h t x

/-- Pointwise convergence implied by norm convergence in `BoundedTimeField X a b`. -/
theorem tendsto_boundedTimeField_apply {a b : ℝ} {u : ℕ → BoundedTimeField X a b}
    {v : BoundedTimeField X a b} (hu : Tendsto u atTop (𝓝 v)) (t : Icc a b) (x : X) :
    Tendsto (fun n ↦ u n x t) atTop (𝓝 (v x t)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hu ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hu
  simpa only [Real.norm_eq_abs] using abs_sub_apply_le_norm_boundedTimeField (u n) v x t

/-- Constructor building an element of `BoundedTimeField X a b` from a function $f : \mathbb{R} \to
X \to \mathbb{R}$ that is continuous on $[a, b]$ in $t$ for each $\mathbf{x} \in X$ and uniformly
bounded by $C$ on $[a, b] \times X$. -/
@[expose] noncomputable def boundedTimeFieldMk {a b : ℝ} (f : ℝ → X → ℝ)
    (hf_cont : ∀ x, ContinuousOn (fun t ↦ f t x) (Icc a b))
    (C : ℝ) (hf_bdd : ∀ t ∈ Icc a b, ∀ x, |f t x| ≤ C) :
    BoundedTimeField X a b :=
  ⟨fun x ↦ BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t : Icc a b ↦ f t.1 x) (hf_cont x).domRestrict (max C 0)
      (fun t ↦ by
        rw [Real.norm_eq_abs]
        exact (hf_bdd t.1 t.2 x).trans (le_max_left C 0)),
    memℓp_infty ⟨max C 0, by
      rintro _ ⟨x, rfl⟩
      exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le
        (hf_cont x).domRestrict (le_max_right C 0) _⟩⟩

@[simp, grind =]
theorem boundedTimeFieldMk_apply {a b : ℝ} (f : ℝ → X → ℝ)
    (hf_cont : ∀ x, ContinuousOn (fun t ↦ f t x) (Icc a b))
    (C : ℝ) (hf_bdd : ∀ t ∈ Icc a b, ∀ x, |f t x| ≤ C) (x : X) (t : Icc a b) :
    boundedTimeFieldMk f hf_cont C hf_bdd x t = f t.1 x := rfl

/-- Clamped extension of `u : BoundedTimeField X a b` to a global function $\mathbb{R} \to X \to
\mathbb{R}$ via `Set.projIcc a b hab`. -/
@[expose] noncomputable def boundedTimeFieldExtend {a b : ℝ} (hab : a ≤ b)
    (u : BoundedTimeField X a b) (t : ℝ) (x : X) : ℝ :=
  u x (Set.projIcc a b hab t)

/-- Definitional unfolding of `boundedTimeFieldExtend`. -/
theorem boundedTimeFieldExtend_def {a b : ℝ} (hab : a ≤ b)
    (u : BoundedTimeField X a b) (t : ℝ) (x : X) :
    boundedTimeFieldExtend hab u t x = u x (Set.projIcc a b hab t) := rfl

@[simp, grind =]
theorem boundedTimeFieldExtend_coe {a b : ℝ} (hab : a ≤ b)
    (u : BoundedTimeField X a b) (t : Icc a b) (x : X) :
    boundedTimeFieldExtend hab u t.1 x = u x t := by
  simp [boundedTimeFieldExtend]

/-- Restriction of `boundedTimeFieldExtend hab u` to $t \in [a, b]$. -/
theorem boundedTimeFieldExtend_of_mem {a b : ℝ} (hab : a ≤ b)
    (u : BoundedTimeField X a b) {t : ℝ} (ht : t ∈ Icc a b) (x : X) :
    boundedTimeFieldExtend hab u t x = u x ⟨t, ht⟩ := by
  simp [boundedTimeFieldExtend, Set.projIcc_of_mem hab ht]

/-- Continuity in $t \in \mathbb{R}$ of `boundedTimeFieldExtend hab u`. -/
theorem continuous_boundedTimeFieldExtend {a b : ℝ} (hab : a ≤ b)
    (u : BoundedTimeField X a b) (x : X) :
    Continuous (fun t : ℝ ↦ boundedTimeFieldExtend hab u t x) :=
  (u x).continuous.comp continuous_projIcc

/-- Uniform bound on `boundedTimeFieldExtend hab u` by `‖u‖`. -/
theorem abs_boundedTimeFieldExtend_le_norm {a b : ℝ} (hab : a ≤ b)
    (u : BoundedTimeField X a b) (t : ℝ) (x : X) :
    |boundedTimeFieldExtend hab u t x| ≤ ‖u‖ :=
  abs_apply_le_norm_boundedTimeField u x (Set.projIcc a b hab t)

/-- Uniform difference bound on `boundedTimeFieldExtend hab` by `‖u1 - u2‖`. -/
theorem abs_sub_boundedTimeFieldExtend_le_norm {a b : ℝ} (hab : a ≤ b)
    (u1 u2 : BoundedTimeField X a b) (t : ℝ) (x : X) :
    |boundedTimeFieldExtend hab u1 t x - boundedTimeFieldExtend hab u2 t x| ≤ ‖u1 - u2‖ :=
  abs_sub_apply_le_norm_boundedTimeField u1 u2 x (Set.projIcc a b hab t)

end BanachTrajectorySpace

/-! ### 2. Carathéodory Joint Measurability and Volterra Continuity -/

section MeasurabilityAndVolterra

variable {X : Type*} [MeasurableSpace X]

/-- Carathéodory joint measurability on $\mathbb{R} \times X$: if $t \mapsto F(t, \mathbf{x})$
is continuous for every $\mathbf{x}$ and $\mathbf{x} \mapsto F(t, \mathbf{x})$ is measurable for
every $t$, then $(t, \mathbf{x}) \mapsto F(t, \mathbf{x})$ is jointly measurable. -/
theorem measurable_uncurry_of_continuous_of_measurable {F : ℝ → X → ℝ}
    (hcont : ∀ x, Continuous (fun t ↦ F t x)) (hmeas : ∀ t, Measurable (fun x ↦ F t x)) :
    Measurable (fun p : ℝ × X ↦ F p.1 p.2) := by
  let approx : ℕ → ℝ × X → ℝ := fun n p ↦ F ((⌊(n + 1 : ℝ) * p.1⌋ : ℝ) / (n + 1 : ℝ)) p.2
  have happrox_meas : ∀ n, Measurable (approx n) := fun n ↦
    (measurable_from_prod_countable_right
      (f := fun q : ℤ × X ↦ F ((q.1 : ℝ) / (n + 1 : ℝ)) q.2)
      fun k ↦ by dsimp only; exact hmeas ((k : ℝ) / (n + 1 : ℝ))).comp
      ((Int.measurable_floor.comp (measurable_const.mul measurable_fst)).prodMk measurable_snd)
  refine measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr fun p ↦ ?_)
  have hlim : Tendsto (fun n : ℕ ↦ (⌊(n + 1 : ℝ) * p.1⌋ : ℝ) / (n + 1 : ℝ)) atTop (𝓝 p.1) := by
    refine tendsto_iff_dist_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    rw [Real.dist_eq, div_sub' hn_pos.ne', abs_div, abs_of_pos hn_pos,
      div_le_div_iff_of_pos_right hn_pos, abs_le]
    exact ⟨by linarith [Int.sub_one_lt_floor ((n + 1 : ℝ) * p.1)],
      by linarith [Int.floor_le ((n + 1 : ℝ) * p.1)]⟩
  exact (hcont p.2).continuousAt.tendsto.comp hlim

/-- Joint measurability of `Function.uncurry (boundedTimeFieldExtend hab u)` from slicewise spatial
measurability. -/
theorem measurable_boundedTimeFieldExtend_of_measurable {a b : ℝ} (hab : a ≤ b)
    {u : BoundedTimeField X a b} (hu : ∀ s : Icc a b, Measurable (fun x : X ↦ u x s)) :
    Measurable (Function.uncurry (boundedTimeFieldExtend hab u)) :=
  measurable_uncurry_of_continuous_of_measurable
    (continuous_boundedTimeFieldExtend hab u)
    (fun t ↦ hu (Set.projIcc a b hab t))

/-- Spatial measurability of $\mathbf{x} \mapsto \int_0^t F(\tau, \mathbf{x})\,d\tau$ for $t \ge 0$
when $F$ is time-continuous on $[0, \infty)$ and spatially measurable at each $\tau \ge 0$. -/
theorem measurable_intervalIntegral_of_continuousOn_of_measurable {F : ℝ → X → ℝ}
    (hcont : ∀ x, ContinuousOn (fun tau ↦ F tau x) (Ici 0))
    (hmeas : ∀ tau ≥ 0, Measurable (fun x ↦ F tau x)) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (fun x ↦ ∫ tau in (0 : ℝ)..t, F tau x) := by
  let F0 : ℝ → X → ℝ := fun tau x ↦ F (max 0 tau) x
  have hF0_cont : ∀ x, Continuous (fun tau ↦ F0 tau x) := fun x ↦
    (hcont x).comp_continuous (continuous_const.max continuous_id) fun tau ↦ le_max_left 0 tau
  have hF0_meas : ∀ tau, Measurable (fun x ↦ F0 tau x) :=
    fun tau ↦ hmeas (max 0 tau) (le_max_left 0 tau)
  have hjoint :=
    (measurable_uncurry_of_continuous_of_measurable hF0_cont hF0_meas).stronglyMeasurable
  have hcongr : (fun x ↦ ∫ tau in (0 : ℝ)..t, F tau x) =
      fun x ↦ ∫ tau in Ioc 0 t, F0 tau x := by
    ext x; rw [intervalIntegral.integral_of_le ht]
    exact setIntegral_congr_fun measurableSet_Ioc fun tau htau ↦ by
      dsimp [F0]; rw [max_eq_right htau.1.le]
  rw [hcongr]; exact hjoint.integral_prod_left.measurable

/-- Spatial measurability of $\mathbf{x} \mapsto \int_a^t F(\tau, \mathbf{x})\,d\tau$ for $a \le t$
when $F$ is time-continuous on $[a, \infty)$ and spatially measurable at each $\tau \ge a$. -/
theorem measurable_intervalIntegral_shifted_of_continuousOn_of_measurable {F : ℝ → X → ℝ}
    {a t : ℝ} (hat : a ≤ t) (hcont : ∀ x, ContinuousOn (fun tau ↦ F tau x) (Ici a))
    (hmeas : ∀ tau ≥ a, Measurable (fun x ↦ F tau x)) :
    Measurable (fun x ↦ ∫ tau in a..t, F tau x) := by
  let F0 : ℝ → X → ℝ := fun tau x ↦ F (max a tau) x
  have hF0_cont : ∀ x, Continuous (fun tau ↦ F0 tau x) := fun x ↦
    (hcont x).comp_continuous (continuous_const.max continuous_id) fun tau ↦ le_max_left a tau
  have hF0_meas : ∀ tau, Measurable (fun x ↦ F0 tau x) :=
    fun tau ↦ hmeas (max a tau) (le_max_left a tau)
  have hjoint :=
    (measurable_uncurry_of_continuous_of_measurable hF0_cont hF0_meas).stronglyMeasurable
  have hcongr : (fun x ↦ ∫ tau in a..t, F tau x) =
      fun x ↦ ∫ tau in Ioc a t, F0 tau x := by
    ext x; rw [intervalIntegral.integral_of_le hat]
    exact setIntegral_congr_fun measurableSet_Ioc fun tau htau ↦ by
      dsimp [F0]; rw [max_eq_right htau.1.le]
  rw [hcongr]; exact hjoint.integral_prod_left.measurable

/-- Continuity in time $t \in [0, \infty)$ of a Volterra convolution
$t \mapsto \int_0^t g(\tau)\,\pi(t - \tau)\,d\tau$ for any measurable locally bounded
$g : \mathbb{R} \to \mathbb{R}$ and continuous $\pi : \mathbb{R} \to \mathbb{R}$. -/
theorem continuousOn_volterra_of_locally_bdd {g pi : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∀ R ≥ 0, ∃ C ≥ 0, ∀ tau ∈ Icc 0 R, |g tau| ≤ C) (hpi : Continuous pi) :
    ContinuousOn (fun t ↦ ∫ tau in (0 : ℝ)..t, g tau * pi (t - tau)) (Ici 0) := by
  intro t0 ht0
  have ht0_nn : 0 ≤ t0 := ht0
  let g0 : ℝ → ℝ := fun tau ↦ if 0 ≤ tau then g tau else 0
  have hg0_meas : Measurable g0 := Measurable.ite measurableSet_Ici hg_meas measurable_const
  obtain ⟨C1, hC1_nn, hC1⟩ := hg_bdd (t0 + 1) (by linarith)
  obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn hpi.continuousOn
    (s := Icc (-(t0 + 2)) (t0 + 2))
  let bound : ℝ → ℝ := fun _ ↦ C1 * max C2 0
  have ha0_mem : (0 : ℝ) ∈ Ioo (-1) (t0 + 1) := ⟨by norm_num, by linarith⟩
  have hb0_mem : t0 ∈ Ioo (-1) (t0 + 1) := ⟨by linarith, by linarith⟩
  have hparam : ContinuousAt
      (fun p : ℝ × ℝ ↦ ∫ tau in (0 : ℝ)..p.2, g0 tau * pi (p.1 - tau)) (t0, t0) := by
    refine intervalIntegral.continuousAt_parametric_primitive_of_dominated
      (X := ℝ) (F := fun s tau ↦ g0 tau * pi (s - tau)) (bound := bound) (-1) (t0 + 1)
      ?_ ?_ intervalIntegrable_const ?_ ha0_mem hb0_mem Real.volume_singleton
    · exact fun s ↦ (hg0_meas.mul
        (hpi.comp (continuous_const.sub continuous_id)).measurable).aestronglyMeasurable
    · refine Filter.eventually_of_mem
        (Icc_mem_nhds (by linarith : t0 - 1 < t0) (by linarith : t0 < t0 + 1)) fun s hs ↦ ?_
      refine ae_restrict_of_forall_mem measurableSet_uIoc fun tau htau ↦ ?_
      rw [uIoc_of_le (by linarith : (-1 : ℝ) ≤ t0 + 1)] at htau
      rw [Real.norm_eq_abs, abs_mul]
      have hg0_le : |g0 tau| ≤ C1 := by
        dsimp [g0]; split_ifs with htau_nn
        · exact hC1 tau ⟨htau_nn, htau.2⟩
        · simpa using hC1_nn
      have hpi_le : |pi (s - tau)| ≤ max C2 0 :=
        (Real.norm_eq_abs _ ▸ hC2 (s - tau) ⟨by linarith [hs.1, htau.2],
          by linarith [hs.2, htau.1]⟩).trans (le_max_left C2 0)
      exact mul_le_mul hg0_le hpi_le (abs_nonneg _) hC1_nn
    · exact Eventually.of_forall fun tau ↦
        continuousAt_const.mul (hpi.comp (continuous_id.sub continuous_const)).continuousAt
  have hdiag : ContinuousAt (fun t : ℝ ↦ ∫ tau in (0 : ℝ)..t, g0 tau * pi (t - tau)) t0 :=
    hparam.comp_of_eq (continuousAt_id.prodMk continuousAt_id) rfl
  refine hdiag.continuousWithinAt.congr (fun t ht ↦ ?_) ?_
  · refine intervalIntegral.integral_congr fun tau htau ↦ ?_
    rw [uIcc_of_le ht] at htau; simp [g0, htau.1]
  · refine intervalIntegral.integral_congr fun tau htau ↦ ?_
    rw [uIcc_of_le ht0_nn] at htau; simp [g0, htau.1]

/-- Shifted Volterra convolution continuity on $[a, \infty)$:
$t \mapsto \int_a^t g(\tau)\,\pi(t - \tau)\,d\tau$ is continuous on $[a, \infty)$ for any
measurable $g : \mathbb{R} \to \mathbb{R}$ bounded on every $[a, a + R]$ ($R \ge 0$) and
continuous $\pi : \mathbb{R} \to \mathbb{R}$. -/
theorem continuousOn_volterra_shifted_of_locally_bdd {g pi : ℝ → ℝ} (a : ℝ)
    (hg_meas : Measurable g) (hg_bdd : ∀ R ≥ 0, ∃ C ≥ 0, ∀ tau ∈ Icc a (a + R), |g tau| ≤ C)
    (hpi : Continuous pi) :
    ContinuousOn (fun t ↦ ∫ tau in a..t, g tau * pi (t - tau)) (Ici a) := by
  let gShift : ℝ → ℝ := fun u ↦ g (a + u)
  have hgShift_meas : Measurable gShift := hg_meas.comp (measurable_const.add measurable_id)
  have hgShift_bdd : ∀ R ≥ 0, ∃ C ≥ 0, ∀ u ∈ Icc 0 R, |gShift u| ≤ C := by
    intro R hR
    obtain ⟨C, hC_nn, hC⟩ := hg_bdd R hR
    exact ⟨C, hC_nn, fun u hu ↦ hC (a + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
  have hcont0 := continuousOn_volterra_of_locally_bdd hgShift_meas hgShift_bdd hpi
  have hcomp : ContinuousOn
      (fun t ↦ ∫ u in (0 : ℝ)..(t - a), gShift u * pi ((t - a) - u)) (Ici a) :=
    hcont0.comp (continuousOn_id.sub continuousOn_const : ContinuousOn (fun t ↦ t - a) (Ici a))
      fun t ht ↦ sub_nonneg.mpr ht
  refine hcomp.congr fun t _ ↦ ?_
  have heq := intervalIntegral.integral_comp_add_left (fun tau ↦ g tau * pi (t - tau)) a
    (a := (0 : ℝ)) (b := t - a)
  simp only [add_zero, add_sub_cancel] at heq
  refine heq.symm.trans (intervalIntegral.integral_congr fun u _ ↦ ?_)
  dsimp [gShift]
  congr 2
  ring

end MeasurabilityAndVolterra

end Papers.arxiv_2309_00660

end
