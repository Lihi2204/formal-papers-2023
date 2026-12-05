module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Len Bos, Alvise Sommariva, Marco Vianello,
   "A note on polynomial-free unisolvence of polyharmonic splines at random points",
   arXiv:2312.13710, https://arxiv.org/abs/2312.13710. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Probability.Density
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2312_13710.Determinant

import PaperLib.Analysis.Analytic.ZeroSet
import PaperLib.Topology.BorsukUlam.PuncturedManifold

/-!
# Almost Sure Polynomial-Free Unisolvence of Polyharmonic Splines

This module formalizes the main result of Bos, Sommariva, and Vianello
(`arXiv:2312.13710`, Theorem 1): for any open connected subset
$\Omega \subseteq \mathbb{R}^d$ ($d \ge 2$), any probability density
$\sigma \in L^1_+(\Omega)$ with $\int_\Omega \sigma(x)\,dx = 1$, and any sequence of i.i.d.
random variables $\{X_i\}_{i \ge 0}$ distributed in $\Omega$ with density $\sigma$, the
$n \times n$ polyharmonic spline interpolation matrix
$V_n = [\phi(\|X_i - X_j\|_2)]_{0 \le i,j < n}$ is almost surely nonsingular for every
$n \ge 2$ (covering both thin-plate splines $\phi_k(r) = r^{2k}\log r$ and non-integer radial
powers $\psi_\nu(r) = r^\nu$).

## Main declarations

* `ae_notMem_of_indepFun`: Fubini null-slice criterion showing that for two independent random
  variables $(Y, Z)$ and a measurable relation $S$, if for $(P \circ Y^{-1})$-a.e. $y$ the slice
  $\{z \mid (y, z) \in S\}$ is $(P \circ Z^{-1})$-null, then $(Y, Z) \notin S$ almost surely.
* `ae_pairwise_ne_of_iIndepFun_hasLaw`: almost sure pairwise distinctness of finite prefixes
  of an i.i.d. sequence with an absolutely continuous law on $\Omega \subseteq \mathbb{R}^d$
  ($d \ge 1$).
* `ae_eval_norm_sub_ne_zero`, `isUnit_interpolationMatrix_two_ae`, and
  `isUnit_interpolationMatrix_three_ae`: almost sure non-vanishing of pairwise off-diagonal
  entries $\phi(\|X_i - X_j\|_2) \neq 0$ and the $n = 2, 3$ base cases for $d \ge 2$.
* `isUnit_interpolationMatrix_succ_ae`: inductive step from $n$ to $n + 1$ ($n \ge 3$) via
  connectedness of $\Omega \setminus \{x_0, \dots, x_{n-1}\}$
  (`ChartedSpace.isConnected_open_diff_finite`), real analyticity and non-vanishing of
  `borderedDet`, and Mityagin's zero-set theorem (`AnalyticOnNhd.measure_setOf_eq_zero`).
* `interpolationMatrix_ae_nonsingular`, `interpolationMatrix_ae_nonsingular_of_isPreconnected`,
  `interpolationMatrix_ae_nonsingular_subseq`, `tps_interpolationMatrix_ae_nonsingular`,
  `radialPower_interpolationMatrix_ae_nonsingular`, and
  `radialPower_interpolationMatrix_smul_ae_nonsingular`: main theorem (Theorem 1) and
  corollaries for arbitrary distinct sample indices, thin-plate splines, radial powers, and
  positive scaling.
-/

@[expose] public section

open MeasureTheory PaperLib ProbabilityTheory

namespace Papers.arxiv_2312_13710

/-! ### Measure-Theoretic and Probabilistic Preliminaries -/

/-- Fubini null-slice criterion for independent random variables: if `Y` and `Z` are independent
under a probability measure `P`, `S` is measurable, and for `(P.map Y)`-a.e. `y` the fiber
`{z | (y, z) ∈ S}` has `(P.map Z)`-measure zero, then `(Y ω, Z ω) ∉ S` for `P`-a.e. `ω`. -/
theorem ae_notMem_of_indepFun {Ω₀ α β : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {Y : Ω₀ → α} {Z : Ω₀ → β} (hYZ : IndepFun Y Z P)
    (hY_meas : AEMeasurable Y P) (hZ_meas : AEMeasurable Z P)
    {S : Set (α × β)} (hS_meas : MeasurableSet S)
    (hslice : ∀ᵐ y ∂(P.map Y), (P.map Z) {z : β | (y, z) ∈ S} = 0) :
    ∀ᵐ ω ∂P, (Y ω, Z ω) ∉ S := by
  have hprod : Measure.map (fun ω ↦ (Y ω, Z ω)) P = (P.map Y).prod (P.map Z) :=
    (indepFun_iff_map_prod_eq_prod_map_map hY_meas hZ_meas).mp hYZ
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY_meas).mpr inferInstance
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ_meas).mpr inferInstance
  have hzero : P {ω | (Y ω, Z ω) ∈ S} = 0 := by
    change P ((fun ω ↦ (Y ω, Z ω)) ⁻¹' S) = 0
    rw [← Measure.map_apply_of_aemeasurable (hY_meas.prodMk hZ_meas) hS_meas, hprod,
      Measure.prod_apply hS_meas]
    exact lintegral_eq_zero_of_ae_eq_zero hslice
  rw [ae_iff]
  simpa only [not_not] using hzero

private lemma indepFun_prefix_succ_of_iIndepFun {Ω₀ E : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace E] {P : Measure Ω₀} {X : ℕ → Ω₀ → E}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P) (n : ℕ) :
    IndepFun (fun ω (i : Fin n) ↦ X i.1 ω) (X n) P := by
  let X' : ℕ → Ω₀ → E := fun i ↦ (hX_meas i).mk (X i)
  have hX'_ae : ∀ i, X i =ᵐ[P] X' i := fun i ↦ (hX_meas i).ae_eq_mk
  have hX'_meas : ∀ i, Measurable (X' i) := fun i ↦ (hX_meas i).measurable_mk
  have hX'_indep : iIndepFun X' P := hX_indep.congr hX'_ae
  have hdisj : Disjoint (Finset.range n) ({n} : Finset ℕ) :=
    Finset.disjoint_singleton_right.mpr Finset.notMem_range_self
  have hfin := hX'_indep.indepFun_finset (Finset.range n) ({n} : Finset ℕ) hdisj hX'_meas
  let φ₁ : (↥(Finset.range n) → E) → (Fin n → E) :=
    fun f i ↦ f ⟨i.1, Finset.mem_range.mpr i.2⟩
  let φ₂ : (↥({n} : Finset ℕ) → E) → E :=
    fun g ↦ g ⟨n, Finset.mem_singleton_self n⟩
  have hφ₁ : Measurable φ₁ := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hφ₂ : Measurable φ₂ := measurable_pi_apply _
  have hcomp := hfin.comp hφ₁ hφ₂
  have h_left_ae : (fun ω (i : Fin n) ↦ X' i.1 ω) =ᵐ[P] (fun ω (i : Fin n) ↦ X i.1 ω) :=
    (ae_all_iff.mpr fun i : Fin n ↦ (hX'_ae i.1).symm).mono fun _ hω ↦ funext hω
  exact hcomp.congr h_left_ae (hX'_ae n).symm

private lemma volume_singleton_euclideanSpace {d : ℕ} (hd : 1 ≤ d)
    (y : EuclideanSpace ℝ (Fin d)) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) {y} = 0 := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ‖z - y‖ ^ 2
  have hf : AnalyticOnNhd ℝ f Set.univ := RadialBasis.analyticOnNhd_norm_sq_sub y
  let z₀ : EuclideanSpace ℝ (Fin d) := y + EuclideanSpace.single ⟨0, hd⟩ 1
  have hz₀ : f z₀ ≠ 0 := by
    have hnorm : ‖z₀ - y‖ = 1 := by simp [z₀, PiLp.norm_single]
    simp [f, hnorm]
  have hset : {z : EuclideanSpace ℝ (Fin d) | z ∈ Set.univ ∧ f z = 0} = {y} := by
    ext z
    simp [f, sub_eq_zero]
  rw [← hset]
  exact hf.measure_setOf_eq_zero isPreconnected_univ ⟨z₀, Set.mem_univ _, hz₀⟩

private lemma volume_range_euclideanSpace {d n : ℕ} (hd : 1 ≤ d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (Set.range x) = 0 := by
  rw [Set.range_eq_iUnion]
  exact measure_iUnion_null fun i ↦ volume_singleton_euclideanSpace hd (x i)

private lemma isProbabilityMeasure_withDensity_domain {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ_nonneg : ∀ x ∈ Ω, 0 ≤ σ x)
    (hσ_int : IntegrableOn σ Ω)
    (hσ_one : ∫ x in Ω, σ x = 1) :
    IsProbabilityMeasure
      ((volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (σ x))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hae : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume.restrict Ω] σ :=
    ae_restrict_of_forall_mem hΩ_open.measurableSet hσ_nonneg
  rw [← ofReal_integral_eq_lintegral_ofReal hσ_int hae, hσ_one, ENNReal.ofReal_one]

private lemma nonempty_of_setIntegral_eq_one {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ_one : ∫ x in Ω, σ x = 1) : Ω.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  simp [hemp] at hσ_one

private lemma withDensity_domain_compl_eq_zero {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    (f : EuclideanSpace ℝ (Fin d) → ENNReal) :
    ((volume.restrict Ω).withDensity f) Ωᶜ = 0 := by
  rw [withDensity_apply _ hΩ_open.measurableSet.compl]
  have hzero : (volume.restrict Ω) Ωᶜ = 0 := by
    rw [Measure.restrict_apply hΩ_open.measurableSet.compl, Set.compl_inter_self, measure_empty]
  exact setLIntegral_measure_zero Ωᶜ f hzero

private lemma withDensity_domain_null_of_inter {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    (f : EuclideanSpace ℝ (Fin d) → ENNReal)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : volume (Ω ∩ A) = 0) :
    ((volume.restrict Ω).withDensity f) A = 0 := by
  classical
  have h1 : (volume.restrict Ω) (Ω ∩ A) = 0 :=
    le_antisymm ((Measure.restrict_le_self (Ω ∩ A)).trans hA.le) bot_le
  have h2 : ((volume.restrict Ω).withDensity f) (Ω ∩ A) = 0 :=
    withDensity_absolutelyContinuous (volume.restrict Ω) f h1
  have hsub : A ⊆ (Ω ∩ A) ∪ Ωᶜ := fun x hx ↦
    if hxΩ : x ∈ Ω then Or.inl ⟨hxΩ, hx⟩ else Or.inr hxΩ
  have hle : ((volume.restrict Ω).withDensity f) A ≤
      ((volume.restrict Ω).withDensity f) (Ω ∩ A) + ((volume.restrict Ω).withDensity f) Ωᶜ :=
    (measure_mono hsub).trans (measure_union_le _ _)
  rw [h2, withDensity_domain_compl_eq_zero hΩ_open f, add_zero] at hle
  exact le_antisymm hle bot_le

private lemma ae_mem_domain_of_hasLaw {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    (f : EuclideanSpace ℝ (Fin d) → ENNReal)
    {Y : Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hY : HasLaw Y ((volume.restrict Ω).withDensity f) P) :
    ∀ᵐ ω ∂P, Y ω ∈ Ω := by
  have hzero : P {ω | Y ω ∉ Ω} = 0 := by
    change P (Y ⁻¹' Ωᶜ) = 0
    rw [← Measure.map_apply_of_aemeasurable hY.aemeasurable hΩ_open.measurableSet.compl,
      hY.map_eq, withDensity_domain_compl_eq_zero hΩ_open f]
  rw [ae_iff]
  simpa only [not_not] using hzero

/-! ### Pairwise Distinctness and Off-Diagonal Non-Vanishing -/

/-- Any finite prefix of an i.i.d. sequence of random vectors in $\mathbb{R}^d$ ($d \ge 1$) with an
absolutely continuous law on an open domain $\Omega$ is almost surely pairwise distinct. -/
theorem ae_pairwise_ne_of_iIndepFun_hasLaw {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {d : ℕ} (hd : 1 ≤ d) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    (f : EuclideanSpace ℝ (Fin d) → ENNReal)
    {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i : ℕ, HasLaw (X i) ((volume.restrict Ω).withDensity f) P)
    (n : ℕ) :
    ∀ᵐ ω ∂P, Function.Injective (fun i : Fin n ↦ X i.1 ω) := by
  let μ := (volume.restrict Ω).withDensity f
  have h_pair : ∀ i j : Fin n, ∀ᵐ ω ∂P, i < j → X i.1 ω ≠ X j.1 ω := by
    intro i j
    by_cases hij : i < j
    · let S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
        {p | p.1 = p.2}
      have hS_meas : MeasurableSet S := isClosed_diagonal.measurableSet
      have hslice : ∀ᵐ y ∂(P.map (X i.1)), μ {z | (y, z) ∈ S} = 0 := by
        refine Filter.Eventually.of_forall fun y ↦ ?_
        have hset : {z : EuclideanSpace ℝ (Fin d) | (y, z) ∈ S} = {y} := by
          ext z
          simp [S, eq_comm]
        rw [hset]
        refine withDensity_domain_null_of_inter hΩ_open f ?_
        exact le_antisymm
          ((measure_mono Set.inter_subset_right).trans
            (volume_singleton_euclideanSpace hd y).le)
          bot_le
      have hij_ne : i.1 ≠ j.1 := Nat.ne_of_lt hij
      have hind := hX_indep.indepFun hij_ne
      dsimp only [μ] at hslice
      rw [← (hX_law j.1).map_eq] at hslice
      exact (ae_notMem_of_indepFun hind (hX_law i.1).aemeasurable
        (hX_law j.1).aemeasurable hS_meas hslice).mono fun ω h _ ↦ h
    · exact Filter.Eventually.of_forall fun ω h ↦ absurd h hij
  have hall : ∀ᵐ ω ∂P, ∀ i j : Fin n, i < j → X i.1 ω ≠ X j.1 ω :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ h_pair i j
  refine hall.mono fun ω hω i j hij ↦ ?_
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd hij (hω i j hlt)
  · rfl
  · exact absurd hij.symm (hω j i hgt)

/-- For `d ≥ 2`, an open connected set `Ω ⊆ EuclideanSpace ℝ (Fin d)`, and two distinct indices
`i ≠ j`, the off-diagonal kernel evaluation `φ.eval ‖X i ω - X j ω‖` is almost surely nonzero. -/
theorem ae_eval_norm_sub_ne_zero {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (f : EuclideanSpace ℝ (Fin d) → ENNReal)
    {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i : ℕ, HasLaw (X i) ((volume.restrict Ω).withDensity f) P)
    (φ : PolyharmonicSpline) {i j : ℕ} (hij : i ≠ j) :
    ∀ᵐ ω ∂P, φ.eval ‖X i ω - X j ω‖ ≠ 0 := by
  let μ := (volume.restrict Ω).withDensity f
  let S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    {p | φ.eval ‖p.1 - p.2‖ = 0}
  have hS_meas : MeasurableSet S :=
    (isClosed_singleton.preimage (continuous_polyharmonicSpline_norm_pair φ)).measurableSet
  have hy_mem : ∀ᵐ y ∂(P.map (X i)), y ∈ Ω := by
    rw [(hX_law i).map_eq, ae_iff]
    change μ {y | y ∉ Ω} = 0
    exact withDensity_domain_compl_eq_zero hΩ_open f
  have hslice : ∀ᵐ y ∂(P.map (X i)), (P.map (X j)) {z | (y, z) ∈ S} = 0 := by
    rw [(hX_law j).map_eq]
    refine hy_mem.mono fun y hyΩ ↦ ?_
    refine withDensity_domain_null_of_inter hΩ_open f ?_
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ φ.eval ‖z - y‖
    have hg_an : AnalyticOnNhd ℝ g (Ω \ {y}) :=
      (analyticOnNhd_polyharmonicSpline_norm_sub φ y).mono (Set.sdiff_subset_compl Ω {y})
    have hconn_sdiff : IsConnected (Ω \ {y}) :=
      ChartedSpace.isConnected_open_diff_singleton hd hΩ_open hΩ_conn y
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hΩ_open y hyΩ
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he_norm : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
    let t : ℝ := min (r / 2) (1 / 2)
    have ht_pos : 0 < t := lt_min (half_pos hr_pos) (by norm_num)
    have ht_lt_r : t < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
    have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    let z₀ : EuclideanSpace ℝ (Fin d) := y + t • e
    have hnorm_z₀ : ‖z₀ - y‖ = t := by
      simp [z₀, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, he_norm]
    have hz₀_mem : z₀ ∈ Ω \ {y} := by
      refine ⟨hr_ball ?_, fun heq ↦ ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, hnorm_z₀]
        exact ht_lt_r
      · rw [heq, sub_self, norm_zero] at hnorm_z₀
        exact ht_pos.ne hnorm_z₀
    have hz₀_ne : g z₀ ≠ 0 := by
      dsimp only [g]
      rw [hnorm_z₀]
      rcases φ with ⟨k, _⟩ | ⟨ν, _, _⟩
      · rw [PolyharmonicSpline.eval_tps]
        exact (RadialBasis.tpsKernel_neg ht_pos ht_lt_one).ne
      · rw [PolyharmonicSpline.eval_radialPower]
        exact (RadialBasis.radialPowerKernel_pos ht_pos).ne'
    have hvol_sdiff : volume {z ∈ Ω \ {y} | g z = 0} = 0 :=
      hg_an.measure_setOf_eq_zero hconn_sdiff.isPreconnected ⟨z₀, hz₀_mem, hz₀_ne⟩
    have hsub : Ω ∩ {z | (y, z) ∈ S} ⊆ {y} ∪ {z ∈ Ω \ {y} | g z = 0} := by
      rintro z ⟨hzΩ, hzS⟩
      by_cases hzy : z = y
      · exact Or.inl hzy
      · refine Or.inr ⟨⟨hzΩ, hzy⟩, ?_⟩
        simpa [S, g, norm_sub_rev] using hzS
    have hle : volume (Ω ∩ {z | (y, z) ∈ S}) ≤
        volume ({y} : Set (EuclideanSpace ℝ (Fin d))) + volume {z ∈ Ω \ {y} | g z = 0} :=
      (measure_mono hsub).trans (measure_union_le _ _)
    rw [volume_singleton_euclideanSpace (by omega) y, hvol_sdiff, add_zero] at hle
    exact le_antisymm hle bot_le
  exact ae_notMem_of_indepFun (hX_indep.indepFun hij)
    (hX_law i).aemeasurable (hX_law j).aemeasurable hS_meas hslice

/-! ### Base Cases ($n = 2, 3$) and Inductive Step ($n \to n + 1$) -/

/-- Almost sure nonsingularity of the $2 \times 2$ polyharmonic spline interpolation matrix. -/
theorem isUnit_interpolationMatrix_two_ae {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (f : EuclideanSpace ℝ (Fin d) → ENNReal)
    {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i : ℕ, HasLaw (X i) ((volume.restrict Ω).withDensity f) P)
    (φ : PolyharmonicSpline) :
    ∀ᵐ ω ∂P, IsUnit (interpolationMatrix φ (fun i : Fin 2 ↦ X i.1 ω)) := by
  have h01 := ae_eval_norm_sub_ne_zero hd hΩ_open hΩ_conn f hX_indep hX_law φ
    (by decide : (0 : ℕ) ≠ 1)
  refine h01.mono fun ω hω ↦ ?_
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_interpolationMatrix_two]
  exact neg_ne_zero.mpr (pow_ne_zero 2 hω)

/-- Almost sure nonsingularity of the $3 \times 3$ polyharmonic spline interpolation matrix. -/
theorem isUnit_interpolationMatrix_three_ae {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (f : EuclideanSpace ℝ (Fin d) → ENNReal)
    {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i : ℕ, HasLaw (X i) ((volume.restrict Ω).withDensity f) P)
    (φ : PolyharmonicSpline) :
    ∀ᵐ ω ∂P, IsUnit (interpolationMatrix φ (fun i : Fin 3 ↦ X i.1 ω)) := by
  have h01 := ae_eval_norm_sub_ne_zero hd hΩ_open hΩ_conn f hX_indep hX_law φ
    (by decide : (0 : ℕ) ≠ 1)
  have h12 := ae_eval_norm_sub_ne_zero hd hΩ_open hΩ_conn f hX_indep hX_law φ
    (by decide : (1 : ℕ) ≠ 2)
  have h20 := ae_eval_norm_sub_ne_zero hd hΩ_open hΩ_conn f hX_indep hX_law φ
    (by decide : (2 : ℕ) ≠ 0)
  refine (h01.and (h12.and h20)).mono fun ω ⟨h₁, h₂, h₃⟩ ↦ ?_
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_interpolationMatrix_three]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h₁) h₂) h₃

private lemma isOpen_good_prefix (φ : PolyharmonicSpline) (d m : ℕ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) :
    IsOpen
      {x : Fin (m + 1) → EuclideanSpace ℝ (Fin d) |
        (∀ i, x i ∈ Ω) ∧ Function.Injective x ∧
          IsUnit (interpolationMatrix φ (Fin.init x))} := by
  have h1 : IsOpen {x : Fin (m + 1) → EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Ω} := by
    have heq : {x : Fin (m + 1) → EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Ω} =
        ⋂ i : Fin (m + 1), (fun x ↦ x i) ⁻¹' Ω := by
      ext x
      simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ hΩ_open.preimage (continuous_apply i)
  have h2 : IsOpen {x : Fin (m + 1) → EuclideanSpace ℝ (Fin d) | Function.Injective x} := by
    have heq : {x : Fin (m + 1) → EuclideanSpace ℝ (Fin d) | Function.Injective x} =
        ⋂ i : Fin (m + 1), ⋂ j : Fin (m + 1),
          if i = j then Set.univ else {x | x i ≠ x j} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro hx i j
        split_ifs with hij
        · exact Set.mem_univ _
        · exact fun h ↦ hij (hx h)
      · intro hx i j hij
        by_contra hne
        have hmem := hx i j
        simp only [hne, ↓reduceIte] at hmem
        exact hmem hij
    rw [heq]
    refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_
    split_ifs
    · exact isOpen_univ
    · exact (isClosed_eq
        (continuous_apply (A := fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin d)) i)
        (continuous_apply j)).isOpen_compl
  have h3 : IsOpen
      {x : Fin (m + 1) → EuclideanSpace ℝ (Fin d) |
        IsUnit (interpolationMatrix φ (Fin.init x))} := by
    have hinit : Continuous (fun x : Fin (m + 1) → EuclideanSpace ℝ (Fin d) ↦ Fin.init x) :=
      continuous_pi fun i ↦ continuous_apply (Fin.castSucc i)
    have hdet : Continuous
        (fun x : Fin (m + 1) → EuclideanSpace ℝ (Fin d) ↦
          (interpolationMatrix φ (Fin.init x)).det) :=
      (continuous_det_interpolationMatrix φ d m).comp hinit
    have heq :
        {x : Fin (m + 1) → EuclideanSpace ℝ (Fin d) |
          IsUnit (interpolationMatrix φ (Fin.init x))} =
          (fun x ↦ (interpolationMatrix φ (Fin.init x)).det) ⁻¹' {0}ᶜ := by
      ext x
      simp [Matrix.isUnit_iff_isUnit_det]
    rw [heq]
    exact isOpen_ne.preimage hdet
  exact h1.inter (h2.inter h3)

/-- Inductive step from $m + 1$ to $m + 2$ ($m \ge 2$): assuming almost sure nonsingularity of the
$m \times m$ prefix interpolation matrix, the $(m + 2) \times (m + 2)$ interpolation matrix is
almost surely nonsingular. -/
theorem isUnit_interpolationMatrix_succ_ae {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (f : EuclideanSpace ℝ (Fin d) → ENNReal)
    {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i : ℕ, HasLaw (X i) ((volume.restrict Ω).withDensity f) P)
    (φ : PolyharmonicSpline) (m : ℕ)
    (ih_prev : ∀ᵐ ω ∂P, IsUnit (interpolationMatrix φ (fun i : Fin m ↦ X i.1 ω))) :
    ∀ᵐ ω ∂P, IsUnit (interpolationMatrix φ (fun i : Fin (m + 2) ↦ X i.1 ω)) := by
  let Y : Ω₀ → (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) := fun ω i ↦ X i.1 ω
  let Z : Ω₀ → EuclideanSpace ℝ (Fin d) := X (m + 1)
  have hY_meas : AEMeasurable Y P :=
    AEMeasurable.of_eval fun i : Fin (m + 1) ↦ (hX_law i.1).aemeasurable
  have hZ_meas : AEMeasurable Z P := (hX_law (m + 1)).aemeasurable
  have hYZ_ind : IndepFun Y Z P :=
    indepFun_prefix_succ_of_iIndepFun hX_indep (fun i ↦ (hX_law i).aemeasurable) (m + 1)
  have hY_mem : ∀ᵐ ω ∂P, ∀ i : Fin (m + 1), Y ω i ∈ Ω :=
    ae_all_iff.mpr fun i ↦ ae_mem_domain_of_hasLaw hΩ_open f (hX_law i.1)
  have hY_inj : ∀ᵐ ω ∂P, Function.Injective (Y ω) :=
    ae_pairwise_ne_of_iIndepFun_hasLaw (by omega) hΩ_open f hX_indep hX_law (m + 1)
  have hY_init : ∀ᵐ ω ∂P, IsUnit (interpolationMatrix φ (Fin.init (Y ω))) := by
    refine ih_prev.mono fun ω hω ↦ ?_
    have hinit : Fin.init (Y ω) = fun i : Fin m ↦ X i.1 ω := by
      ext i
      rfl
    rwa [hinit]
  let G : Set (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :=
    {x | (∀ i, x i ∈ Ω) ∧ Function.Injective x ∧ IsUnit (interpolationMatrix φ (Fin.init x))}
  have hG_meas : MeasurableSet G := (isOpen_good_prefix φ d m hΩ_open).measurableSet
  have hgood : ∀ᵐ x ∂(P.map Y), x ∈ G :=
    (ae_map_iff hY_meas hG_meas).2 (hY_mem.and (hY_inj.and hY_init))
  let S : Set ((Fin (m + 1) → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :=
    {p | borderedDet φ p.1 p.2 = 0}
  have hS_meas : MeasurableSet S :=
    (isClosed_singleton.preimage (continuous_borderedDet_uncurry φ d (m + 1))).measurableSet
  have hslice : ∀ᵐ x ∂(P.map Y), (P.map Z) {z | (x, z) ∈ S} = 0 := by
    rw [(hX_law (m + 1)).map_eq]
    refine hgood.mono fun x ⟨hx_mem, hx_inj, hV⟩ ↦ ?_
    refine withDensity_domain_null_of_inter hΩ_open f ?_
    have hconn_sdiff : IsConnected (Ω \ Set.range x) :=
      ChartedSpace.isConnected_open_diff_finite hd hΩ_open hΩ_conn (Set.finite_range x)
    have h_an : AnalyticOnNhd ℝ (borderedDet φ x) (Ω \ Set.range x) :=
      analyticOnNhd_borderedDet φ x Ω
    obtain ⟨z₀, hz₀_mem, hz₀_ne⟩ :=
      borderedDet_exists_ne_zero φ (by omega) hΩ_open hx_mem hx_inj hV
    have hvol_sdiff : volume {z ∈ Ω \ Set.range x | borderedDet φ x z = 0} = 0 :=
      h_an.measure_setOf_eq_zero hconn_sdiff.isPreconnected ⟨z₀, hz₀_mem, hz₀_ne⟩
    have hsub : Ω ∩ {z | (x, z) ∈ S} ⊆
        Set.range x ∪ {z ∈ Ω \ Set.range x | borderedDet φ x z = 0} := by
      rintro z ⟨hzΩ, hzS⟩
      by_cases hzx : z ∈ Set.range x
      · exact Or.inl hzx
      · exact Or.inr ⟨⟨hzΩ, hzx⟩, hzS⟩
    have hle : volume (Ω ∩ {z | (x, z) ∈ S}) ≤
        volume (Set.range x) + volume {z ∈ Ω \ Set.range x | borderedDet φ x z = 0} :=
      (measure_mono hsub).trans (measure_union_le _ _)
    rw [volume_range_euclideanSpace (by omega) x, hvol_sdiff, add_zero] at hle
    exact le_antisymm hle bot_le
  have hdet_ae := ae_notMem_of_indepFun hYZ_ind hY_meas hZ_meas hS_meas hslice
  refine hdet_ae.mono fun ω hω ↦ ?_
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have hsnoc : borderedDet φ (Y ω) (Z ω) =
      (interpolationMatrix φ (fun i : Fin (m + 2) ↦ X i.1 ω)).det := by
    have hinit : Fin.init (fun i : Fin (m + 2) ↦ X i.1 ω) = Y ω := by
      ext i
      rfl
    have hlast : (fun i : Fin (m + 2) ↦ X i.1 ω) ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = Z ω := rfl
    rw [← hinit, ← hlast, borderedDet_snoc_last]
  rwa [← hsnoc]

/-! ### Main Theorem (Theorem 1) and Corollaries -/

private theorem interpolationMatrix_ae_nonsingular_withDensity {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (f : EuclideanSpace ℝ (Fin d) → ENNReal)
    {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i : ℕ, HasLaw (X i) ((volume.restrict Ω).withDensity f) P)
    (φ : PolyharmonicSpline) {n : ℕ} (hn : 2 ≤ n) :
    ∀ᵐ ω ∂P, IsUnit (interpolationMatrix φ (fun i : Fin n ↦ X i.1 ω)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_trichotomy n 3 with hlt | rfl | hgt
    · have hn2 : n = 2 := by omega
      subst hn2
      exact isUnit_interpolationMatrix_two_ae hd hΩ_open hΩ_conn f hX_indep hX_law φ
    · exact isUnit_interpolationMatrix_three_ae hd hΩ_open hΩ_conn f hX_indep hX_law φ
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hm_ge : 2 ≤ m := by omega
      have hm_lt : m < m + 2 := by omega
      exact isUnit_interpolationMatrix_succ_ae hd hΩ_open hΩ_conn f hX_indep hX_law φ m
        (ih m hm_lt hm_ge)

/-- **Theorem 1 (Bos, Sommariva, and Vianello, `arXiv:2312.13710`)**: Let
$\Omega \subseteq \mathbb{R}^d$ ($d \ge 2$) be an open connected set and let
$\{X_i\}_{i \ge 0}$ be i.i.d. random variables in $\Omega$ with probability density
$\sigma \in L^1_+(\Omega)$ satisfying $\int_\Omega \sigma(x)\,dx = 1$. Then for every
polyharmonic spline `φ` (thin-plate spline or non-integer radial power) and every sample size
`n ≥ 2`, the interpolation matrix $V_n = [\phi(\|X_i - X_j\|_2)]_{0 \le i,j < n}$ is almost
surely nonsingular. -/
theorem interpolationMatrix_ae_nonsingular {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ_nonneg : ∀ x ∈ Ω, 0 ≤ σ x)
    (hσ_int : IntegrableOn σ Ω)
    (hσ_one : ∫ x in Ω, σ x = 1)
    {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i : ℕ,
      HasLaw (X i) ((volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (σ x))) P)
    (φ : PolyharmonicSpline) {n : ℕ} (hn : 2 ≤ n) :
    ∀ᵐ ω ∂P, IsUnit (interpolationMatrix φ (fun i : Fin n ↦ X i.1 ω)) := by
  have hμ_prob : IsProbabilityMeasure
      ((volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (σ x))) :=
    isProbabilityMeasure_withDensity_domain hΩ_open hσ_nonneg hσ_int hσ_one
  exact interpolationMatrix_ae_nonsingular_withDensity hd hΩ_open hΩ_conn
    (fun x ↦ ENNReal.ofReal (σ x)) hX_indep hX_law φ hn

/-- Variant of `interpolationMatrix_ae_nonsingular` assuming `IsPreconnected Ω` (deducing
nonemptiness of `Ω` from `∫ x in Ω, σ x = 1`). -/
theorem interpolationMatrix_ae_nonsingular_of_isPreconnected {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_pre : IsPreconnected Ω)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ_nonneg : ∀ x ∈ Ω, 0 ≤ σ x)
    (hσ_int : IntegrableOn σ Ω)
    (hσ_one : ∫ x in Ω, σ x = 1)
    {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i : ℕ,
      HasLaw (X i) ((volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (σ x))) P)
    (φ : PolyharmonicSpline) {n : ℕ} (hn : 2 ≤ n) :
    ∀ᵐ ω ∂P, IsUnit (interpolationMatrix φ (fun i : Fin n ↦ X i.1 ω)) :=
  interpolationMatrix_ae_nonsingular hd hΩ_open ⟨nonempty_of_setIntegral_eq_one hσ_one, hΩ_pre⟩
    hσ_nonneg hσ_int hσ_one hX_indep hX_law φ hn

/-- Almost sure nonsingularity for any finite tuple of distinct indices `idx : Fin n → ℕ` (`2 ≤ n`)
drawn from the i.i.d. sequence `{X_k}`. -/
theorem interpolationMatrix_ae_nonsingular_subseq {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ_nonneg : ∀ x ∈ Ω, 0 ≤ σ x)
    (hσ_int : IntegrableOn σ Ω)
    (hσ_one : ∫ x in Ω, σ x = 1)
    {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i : ℕ,
      HasLaw (X i) ((volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (σ x))) P)
    (φ : PolyharmonicSpline) {n : ℕ} (hn : 2 ≤ n)
    {idx : Fin n → ℕ} (hidx : Function.Injective idx) :
    ∀ᵐ ω ∂P, IsUnit (interpolationMatrix φ (fun i : Fin n ↦ X (idx i) ω)) := by
  let extIdx : ℕ → ℕ := fun m ↦
    if hm : m < n then idx ⟨m, hm⟩
    else m + (Finset.univ.image idx).sup id + 1
  have hext_inj : Function.Injective extIdx := by
    intro a b hab
    by_cases ha : a < n <;> by_cases hb : b < n
    · simp only [extIdx, ha, ↓reduceDIte, hb] at hab
      exact congrArg Fin.val (hidx hab)
    · have hle : idx ⟨a, ha⟩ ≤ (Finset.univ.image idx).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image_of_mem idx (Finset.mem_univ (⟨a, ha⟩ : Fin n)))
      simp only [extIdx, ha, ↓reduceDIte, hb] at hab
      omega
    · have hle : idx ⟨b, hb⟩ ≤ (Finset.univ.image idx).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image_of_mem idx (Finset.mem_univ (⟨b, hb⟩ : Fin n)))
      simp only [extIdx, ha, ↓reduceDIte, hb] at hab
      omega
    · simp only [extIdx, ha, ↓reduceDIte, hb] at hab
      omega
  have hY_indep : iIndepFun (fun m ω ↦ X (extIdx m) ω) P := hX_indep.precomp hext_inj
  have hY_law : ∀ m : ℕ,
      HasLaw (X (extIdx m))
        ((volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (σ x))) P :=
    fun m ↦ hX_law (extIdx m)
  have hres := interpolationMatrix_ae_nonsingular hd hΩ_open hΩ_conn hσ_nonneg hσ_int hσ_one
    hY_indep hY_law φ hn
  refine hres.mono fun ω hω ↦ ?_
  have heq : (fun i : Fin n ↦ X (extIdx i.1) ω) = fun i : Fin n ↦ X (idx i) ω := by
    ext i
    simp [extIdx, i.2]
  rwa [heq] at hω

/-- Specialization of `interpolationMatrix_ae_nonsingular` to thin-plate splines
$\phi_k(r) = r^{2k}\log r$ ($k \ge 1$). -/
theorem tps_interpolationMatrix_ae_nonsingular {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ_nonneg : ∀ x ∈ Ω, 0 ≤ σ x)
    (hσ_int : IntegrableOn σ Ω)
    (hσ_one : ∫ x in Ω, σ x = 1)
    {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i : ℕ,
      HasLaw (X i) ((volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (σ x))) P)
    {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : 2 ≤ n) :
    ∀ᵐ ω ∂P, IsUnit (interpolationMatrix (PolyharmonicSpline.tps k hk)
      (fun i : Fin n ↦ X i.1 ω)) :=
  interpolationMatrix_ae_nonsingular hd hΩ_open hΩ_conn hσ_nonneg hσ_int hσ_one hX_indep hX_law
    (PolyharmonicSpline.tps k hk) hn

/-- Specialization of `interpolationMatrix_ae_nonsingular` to non-integer radial powers
$\psi_\nu(r) = r^\nu$ ($0 < \nu \notin \mathbb{Z}$). -/
theorem radialPower_interpolationMatrix_ae_nonsingular {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ_nonneg : ∀ x ∈ Ω, 0 ≤ σ x)
    (hσ_int : IntegrableOn σ Ω)
    (hσ_one : ∫ x in Ω, σ x = 1)
    {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i : ℕ,
      HasLaw (X i) ((volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (σ x))) P)
    {ν : ℝ} (hν_pos : 0 < ν) (hν_not_int : ∀ m : ℤ, ν ≠ m) {n : ℕ} (hn : 2 ≤ n) :
    ∀ᵐ ω ∂P, IsUnit (interpolationMatrix (PolyharmonicSpline.radialPower ν hν_pos hν_not_int)
      (fun i : Fin n ↦ X i.1 ω)) :=
  interpolationMatrix_ae_nonsingular hd hΩ_open hΩ_conn hσ_nonneg hσ_int hσ_one hX_indep hX_law
    (PolyharmonicSpline.radialPower ν hν_pos hν_not_int) hn

/-- Scale-invariant version of `radialPower_interpolationMatrix_ae_nonsingular` for any positive
scale parameter `ε > 0`. -/
theorem radialPower_interpolationMatrix_smul_ae_nonsingular {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ_nonneg : ∀ x ∈ Ω, 0 ≤ σ x)
    (hσ_int : IntegrableOn σ Ω)
    (hσ_one : ∫ x in Ω, σ x = 1)
    {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i : ℕ,
      HasLaw (X i) ((volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (σ x))) P)
    {ν : ℝ} (hν_pos : 0 < ν) (hν_not_int : ∀ m : ℤ, ν ≠ m)
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 2 ≤ n) :
    ∀ᵐ ω ∂P, IsUnit (interpolationMatrix (PolyharmonicSpline.radialPower ν hν_pos hν_not_int)
      (fun i : Fin n ↦ ε • X i.1 ω)) := by
  refine (radialPower_interpolationMatrix_ae_nonsingular hd hΩ_open hΩ_conn hσ_nonneg hσ_int
    hσ_one hX_indep hX_law hν_pos hν_not_int hn).mono fun ω hω ↦ ?_
  exact (isUnit_interpolationMatrix_radialPower_smul_iff hν_pos hν_not_int hε
    (fun i : Fin n ↦ X i.1 ω)).mpr hω

end Papers.arxiv_2312_13710
