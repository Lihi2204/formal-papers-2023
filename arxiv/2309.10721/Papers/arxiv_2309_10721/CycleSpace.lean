module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Galganov, Andrii Ilienko, "Short
   cycles of random permutations with cycle weights: point processes approach",
   arXiv:2309.10721, https://arxiv.org/abs/2309.10721, DOI:
   https://doi.org/10.1016/j.spl.2024.110169. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import PaperLib.Probability.RandomMeasure.FactorialPoissonConvergence
public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Positivity

/-!
# Multi-Level Cycle Space and Poisson Intensity Measure

The multi-level Polish metric space $\mathbb{X} = \bigcup_{k=1}^\infty \mathbb{X}_k$,
the Borel characterization $B \in \mathcal{B}(\mathbb{X}) \iff \forall k,\,
B \cap \mathbb{X}_k \in \mathcal{B}(\mathbb{X}_k)$, and the cycle-weighted intensity
measure $\lambda(B) = \sum_{k=1}^\infty \theta_k \lambda_k(B \cap \mathbb{X}_k)$ of
Section `\ref{sec:main}` in Galganov--Ilienko (2024).

## Main declarations

- `cycleLevelSet`, `CycleLevel`: the Euclidean
  chamber $\mathbb{X}_k = \{\boldsymbol{x} \in [0,1]^k : \min_j x_j = x_1\}$ and its
  compact metric subtype for $k \ge 1$.
- `CycleSpace`, `CycleSpace.levelEmbed`,
  `CycleSpace.levelSet`: the multi-level metric space
  $\mathbb{X} = \bigcup_{k=1}^\infty \mathbb{X}_k$ equipped with the Galganov--Ilienko
  metric $\rho$, proved compact on levels, locally compact, second-countable, complete,
  and Polish.
- `CycleSpace.measurableSet_iff`,
  `CycleSpace.measurableSet_iff_inter`: characterization of the Borel
  $\sigma$-algebra $\mathcal{B}(\mathbb{X})$.
- `volume_cycleLevelSet`,
  `setIntegral_cycleLevelSet_of_permInvariant`: exact Lebesgue
  measure $\lambda_k(\mathbb{X}_k) = 1/k$ and permutation-symmetry integration identity.
- `cycleSpaceIntensity`, `cyclePoissonLaw`:
  intensity measure `\eqref{eq:mu}`, local finiteness, atomlessness, and Poisson random
  measure law $\Psi$ (`poissonLocallyFiniteLaw`).

## Source correspondence

Source file: `Cycles.tex` (`arXiv:2309.10721`):

- Eq. `\eqref{eq:Xk}`: `cycleLevelSet`,
  `CycleLevel`.
- Metric $\rho$ and Polish/Borel structure on $\mathbb{X}$:
  `CycleSpace`, `CycleSpace.instMetricSpace`,
  `CycleSpace.instPolishSpace`,
  `CycleSpace.measurableSet_iff`.
- Eq. `\eqref{eq:mu}` and Poisson process $\Psi$: `cycleSpaceIntensity`,
  `cycleSpaceIntensity_apply`,
  `cyclePoissonLaw`.

-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2309_10721

section CycleLevel

/-- The $k$-th cycle chamber $\mathbb{X}_k \subseteq \mathbb{R}^k$: unit-cube tuples whose
minimum coordinate comes first (`∅` when `k = 0`). -/
def cycleLevelSet (k : ℕ) : Set (EuclideanSpace ℝ (Fin k)) :=
  if hk : 0 < k then
    {x | (∀ j : Fin k, x j ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ j : Fin k, x ⟨0, hk⟩ ≤ x j}
  else ∅

/-- Definitional characterization of `cycleLevelSet k` for `0 < k`. -/
theorem mem_cycleLevelSet_iff {k : ℕ} (hk : 0 < k) (x : EuclideanSpace ℝ (Fin k)) :
    x ∈ cycleLevelSet k ↔
      (∀ j : Fin k, x j ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ j : Fin k, x ⟨0, hk⟩ ≤ x j := by
  simp [cycleLevelSet, hk]

/-- When `k = 0`, `cycleLevelSet 0` is empty. -/
@[simp]
theorem cycleLevelSet_zero : cycleLevelSet 0 = ∅ := by simp [cycleLevelSet]

/-- Each level set `cycleLevelSet k` is closed in `EuclideanSpace ℝ (Fin k)`. -/
theorem isClosed_cycleLevelSet (k : ℕ) : IsClosed (cycleLevelSet k) := by
  by_cases hk : 0 < k
  · rw [cycleLevelSet, dite_eq_left hk]
    have hcube : IsClosed {x : EuclideanSpace ℝ (Fin k) | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1} := by
      rw [show {x : EuclideanSpace ℝ (Fin k) | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1} =
          ⋂ j : Fin k, (fun x : EuclideanSpace ℝ (Fin k) ↦ x j) ⁻¹' Set.Icc 0 1 by
        ext x; simp]
      exact isClosed_iInter fun j ↦
        isClosed_Icc.preimage (PiLp.continuous_apply 2 _ j)
    have hmin : IsClosed {x : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, x ⟨0, hk⟩ ≤ x j} := by
      rw [show {x : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, x ⟨0, hk⟩ ≤ x j} =
          ⋂ j : Fin k, {x : EuclideanSpace ℝ (Fin k) | x ⟨0, hk⟩ ≤ x j} by
        ext x; simp]
      exact isClosed_iInter fun j ↦
        isClosed_le (by fun_prop) (by fun_prop)
    exact hcube.inter hmin
  · simp [cycleLevelSet, hk]

/-- Each level set `cycleLevelSet k` is measurable in `EuclideanSpace ℝ (Fin k)`. -/
theorem measurableSet_cycleLevelSet (k : ℕ) : MeasurableSet (cycleLevelSet k) :=
  (isClosed_cycleLevelSet k).measurableSet

/-- Each level set `cycleLevelSet k` is compact in `EuclideanSpace ℝ (Fin k)`. -/
theorem isCompact_cycleLevelSet (k : ℕ) : IsCompact (cycleLevelSet k) := by
  by_cases hk : 0 < k
  · refine Metric.isCompact_of_isClosed_isBounded (isClosed_cycleLevelSet k) ?_
    rw [isBounded_iff_forall_norm_le]
    refine ⟨Real.sqrt k, fun x hx ↦ ?_⟩
    rw [mem_cycleLevelSet_iff hk] at hx
    rw [PiLp.norm_eq_of_L2]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ j : Fin k, ‖x j‖ ^ (2 : ℕ)
        = ∑ j : Fin k, |x j| ^ (2 : ℕ) := Finset.sum_congr rfl fun j _ ↦ by simp
      _ ≤ ∑ _j : Fin k, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          have hj := hx.1 j
          rw [abs_of_nonneg hj.1]
          nlinarith [hj.1, hj.2]
      _ = k := by simp
  · simp [cycleLevelSet, hk]

/-- Euclidean diameter bound on `cycleLevelSet k`: `dist x y ≤ √k` for all `x, y ∈ cycleLevelSet k`.
-/
theorem dist_le_sqrt_of_mem_cycleLevelSet {k : ℕ} {x y : EuclideanSpace ℝ (Fin k)}
    (hx : x ∈ cycleLevelSet k) (hy : y ∈ cycleLevelSet k) :
    dist x y ≤ Real.sqrt k := by
  by_cases hk : 0 < k
  · rw [mem_cycleLevelSet_iff hk] at hx hy
    rw [PiLp.dist_eq_of_L2]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ j : Fin k, ‖x j - y j‖ ^ (2 : ℕ)
        = ∑ j : Fin k, (x j - y j) ^ (2 : ℕ) := Finset.sum_congr rfl fun j _ ↦ by simp
      _ ≤ ∑ _j : Fin k, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          have hxj := hx.1 j; have hyj := hy.1 j
          nlinarith [hxj.1, hxj.2, hyj.1, hyj.2]
      _ = k := by simp
  · simp [cycleLevelSet, hk] at hx

/-- The Euclidean diameter `√k` of `cycleLevelSet k` is attained between `(0, ..., 0)` and
`(1, ..., 1)`. -/
theorem exists_dist_eq_sqrt_cycleLevelSet {k : ℕ} (hk : 0 < k) :
    ∃ x ∈ cycleLevelSet k, ∃ y ∈ cycleLevelSet k, dist x y = Real.sqrt k := by
  refine ⟨0, (mem_cycleLevelSet_iff hk 0).mpr ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ le_rfl⟩,
    WithLp.toLp 2 (fun _ : Fin k ↦ (1 : ℝ)),
    (mem_cycleLevelSet_iff hk _).mpr ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ ↦ le_rfl⟩, ?_⟩
  rw [PiLp.dist_eq_of_L2]
  simp

/-- The $k$-th cycle level space $\mathbb{X}_k$ as a compact metric subspace of
`EuclideanSpace ℝ (Fin k)`. -/
abbrev CycleLevel (k : ℕ) : Type := {x : EuclideanSpace ℝ (Fin k) // x ∈ cycleLevelSet k}

/-- Each cycle level `CycleLevel k` is a compact metric space. -/
instance instCompactSpaceCycleLevel (k : ℕ) : CompactSpace (CycleLevel k) :=
  isCompact_iff_compactSpace.mp (isCompact_cycleLevelSet k)

end CycleLevel

section CycleLevelVolume

private lemma volume_pi_hyperplane_eq_zero {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    (volume : Measure (Fin k → ℝ)) {x : Fin k → ℝ | x i = x j} = 0 := by
  let S : Submodule ℝ (Fin k → ℝ) :=
    LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) i -
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) j)
  have hS_eq : (S : Set (Fin k → ℝ)) = {x : Fin k → ℝ | x i = x j} := by
    ext x
    simp [S, sub_eq_zero]
  have hS_ne : S ≠ ⊤ := by
    intro htop
    have hmem : Pi.single i (1 : ℝ) ∈ S := htop ▸ Submodule.mem_top
    simp [S, LinearMap.mem_ker, hij] at hmem
  rw [← hS_eq]
  exact MeasureTheory.Measure.addHaar_submodule volume S hS_ne

private lemma measurePreserving_piSwap {k : ℕ} (i j : Fin k) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) (Equiv.swap i j))
      (volume : Measure (Fin k → ℝ)) (volume : Measure (Fin k → ℝ)) :=
  MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (Equiv.swap i j)

private def minChamber (k : ℕ) (j : Fin k) : Set (Fin k → ℝ) :=
  {x | (∀ i : Fin k, x i ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ i : Fin k, x j ≤ x i}

private lemma measurableSet_minChamber (k : ℕ) (j : Fin k) : MeasurableSet (minChamber k j) := by
  have h1 : MeasurableSet {x : Fin k → ℝ | ∀ i : Fin k, x i ∈ Set.Icc (0 : ℝ) 1} := by
    rw [show {x : Fin k → ℝ | ∀ i : Fin k, x i ∈ Set.Icc (0 : ℝ) 1} =
        Set.univ.pi (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1) by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have h2 : MeasurableSet {x : Fin k → ℝ | ∀ i : Fin k, x j ≤ x i} := by
    rw [show {x : Fin k → ℝ | ∀ i : Fin k, x j ≤ x i} =
        ⋂ i : Fin k, {x : Fin k → ℝ | x j ≤ x i} by ext x; simp]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (measurable_pi_apply j)
      (measurable_pi_apply i)
  exact h1.inter h2

private lemma piCongrLeft_swap_apply {k : ℕ} (i j : Fin k) (x : Fin k → ℝ) (l : Fin k) :
    MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) (Equiv.swap i j) x l =
      x (Equiv.swap i j l) := by
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq, Equiv.symm_swap]

private lemma preimage_piCongrLeft_swap_minChamber {k : ℕ} (i j : Fin k) :
    (MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) (Equiv.swap i j)) ⁻¹' minChamber k i =
      minChamber k j := by
  ext x
  simp only [minChamber, Set.mem_preimage, Set.mem_ofPred_eq, piCongrLeft_swap_apply]
  refine and_congr ?_ ?_
  · refine ⟨fun h l ↦ ?_, fun h l ↦ h _⟩
    simpa [Equiv.swap_apply_self] using h (Equiv.swap i j l)
  · refine ⟨fun h l ↦ ?_, fun h l ↦ ?_⟩
    · simpa [Equiv.swap_apply_left, Equiv.swap_apply_self] using h (Equiv.swap i j l)
    · rw [Equiv.swap_apply_left]; exact h _

private lemma volume_minChamber_eq (k : ℕ) (i j : Fin k) :
    (volume : Measure (Fin k → ℝ)) (minChamber k i) = volume (minChamber k j) := by
  have hpres := (measurePreserving_piSwap i j).measure_preimage
    (measurableSet_minChamber k i).nullMeasurableSet
  rw [← hpres, preimage_piCongrLeft_swap_minChamber]

private lemma iUnion_minChamber_eq_cube (k : ℕ) (hk : 0 < k) :
    (⋃ j : Fin k, minChamber k j) = Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1 := by
  ext x
  simp only [Set.mem_iUnion, minChamber, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
    forall_true_left]
  constructor
  · rintro ⟨_, h, -⟩; exact h
  · intro hx
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ x hne
    exact ⟨j, hx, fun i ↦ hj i (Finset.mem_univ i)⟩

private lemma aedisjoint_minChamber (k : ℕ) :
    Pairwise (AEDisjoint (volume : Measure (Fin k → ℝ)) on minChamber k) := fun j₁ j₂ hne ↦ by
  rw [Function.onFun, AEDisjoint]
  exact measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ le_antisymm (hx1.2 j₂) (hx2.2 j₁))
    (volume_pi_hyperplane_eq_zero hne)

/-- Exact $k$-dimensional Lebesgue measure of the cycle chamber $\mathbb{X}_k$:
$\lambda_k(\mathbb{X}_k) = 1/k$ for all $k \ge 1$. -/
theorem volume_cycleLevelSet (k : ℕ) (hk : 0 < k) :
    (volume : Measure (EuclideanSpace ℝ (Fin k))) (cycleLevelSet k) = (k : ℝ≥0∞)⁻¹ := by
  have hpre : (MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm ⁻¹' minChamber k ⟨0, hk⟩ =
      cycleLevelSet k := by
    ext x
    simp [minChamber, mem_cycleLevelSet_iff hk]
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin k))) (cycleLevelSet k) =
      (volume : Measure (Fin k → ℝ)) (minChamber k ⟨0, hk⟩) := by
    have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)
    rw [← hpre, hmp.measure_preimage (measurableSet_minChamber k ⟨0, hk⟩).nullMeasurableSet]
  have hsum : (volume : Measure (Fin k → ℝ)) (⋃ j : Fin k, minChamber k j) =
      ∑ j : Fin k, (volume : Measure (Fin k → ℝ)) (minChamber k j) := by
    rw [measure_iUnion₀ (aedisjoint_minChamber k)
      (fun j ↦ (measurableSet_minChamber k j).nullMeasurableSet), tsum_fintype]
  have hcube : (volume : Measure (Fin k → ℝ))
      (Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1) = 1 := by
    rw [MeasureTheory.volume_pi_pi]
    simp
  rw [iUnion_minChamber_eq_cube k hk, hcube] at hsum
  have hconst : ∀ j : Fin k, (volume : Measure (Fin k → ℝ)) (minChamber k j) =
      volume (minChamber k ⟨0, hk⟩) := fun j ↦ volume_minChamber_eq k j ⟨0, hk⟩
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [hvol]
  have hk0 : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hk_top : (k : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top k
  calc (volume : Measure (Fin k → ℝ)) (minChamber k ⟨0, hk⟩)
      = ((k : ℝ≥0∞) * volume (minChamber k ⟨0, hk⟩)) / (k : ℝ≥0∞) := by
          rw [mul_comm, ENNReal.mul_div_cancel_right hk0 hk_top]
    _ = 1 / (k : ℝ≥0∞) := by rw [← hsum]
    _ = (k : ℝ≥0∞)⁻¹ := one_div _

/-- Lebesgue symmetry identity for permutation-invariant real functions: if $g$ is symmetric
under coordinate swaps on `[0, 1]^k`, then
$\int_{\mathbb{X}_k} g(\boldsymbol{x})\,d\boldsymbol{x} =
\frac{1}{k}\int_{[0, 1]^k} g(\boldsymbol{x})\,d\boldsymbol{x}$. -/
theorem setIntegral_cycleLevelSet_of_permInvariant {k : ℕ} (hk : 0 < k)
    (g : EuclideanSpace ℝ (Fin k) → ℝ)
    (hg_symm : ∀ (j : Fin k) (x : EuclideanSpace ℝ (Fin k)),
      g (WithLp.toLp 2 (WithLp.ofLp x ∘ Equiv.swap ⟨0, hk⟩ j)) = g x)
    (hg_int : IntegrableOn g {x : EuclideanSpace ℝ (Fin k) | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1}
      volume) :
    ∫ x in cycleLevelSet k, g x ∂volume =
      (k : ℝ)⁻¹ *
        ∫ x in {x : EuclideanSpace ℝ (Fin k) | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1}, g x ∂volume := by
  let eLp : (Fin k → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin k) := MeasurableEquiv.toLp 2 (Fin k → ℝ)
  let g0 : (Fin k → ℝ) → ℝ := fun x ↦ g (eLp x)
  have heLp_symm : MeasurePreserving eLp.symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)
  let cubePi : Set (Fin k → ℝ) := Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1
  have hcube_eq : {x : EuclideanSpace ℝ (Fin k) | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1} =
      eLp.symm ⁻¹' cubePi := by
    ext x
    simp only [cubePi, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left]
    rfl
  have hlev_eq : cycleLevelSet k = eLp.symm ⁻¹' minChamber k ⟨0, hk⟩ := by
    ext x
    simp [minChamber, mem_cycleLevelSet_iff hk, eLp]
  have hcomp_eq : g0 ∘ eLp.symm = g := funext fun x ↦ by simp [g0]
  have hg0_int : IntegrableOn g0 cubePi volume := by
    have heq := (heLp_symm.integrableOn_comp_preimage eLp.symm.measurableEmbedding
      (s := cubePi) (f := g0)).mp
    refine heq ?_
    rw [hcomp_eq, ← hcube_eq]
    exact hg_int
  have hInt_cube :
      ∫ x in {x : EuclideanSpace ℝ (Fin k) | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1}, g x ∂volume =
        ∫ x in cubePi, g0 x ∂volume := by
    rw [hcube_eq]
    have hcomp := heLp_symm.setIntegral_preimage_emb eLp.symm.measurableEmbedding g0 cubePi
    simpa [g0, eLp] using hcomp
  have hInt_lev : ∫ x in cycleLevelSet k, g x ∂volume =
      ∫ x in minChamber k ⟨0, hk⟩, g0 x ∂volume := by
    rw [hlev_eq]
    have hcomp := heLp_symm.setIntegral_preimage_emb eLp.symm.measurableEmbedding g0
      (minChamber k ⟨0, hk⟩)
    simpa [g0, eLp] using hcomp
  rw [hInt_lev, hInt_cube]
  have hsum_int : ∫ x in cubePi, g0 x ∂volume =
      ∑ j : Fin k, ∫ x in minChamber k j, g0 x ∂volume := by
    have hg0_union : IntegrableOn g0 (⋃ j : Fin k, minChamber k j) volume := by
      rwa [iUnion_minChamber_eq_cube k hk]
    rw [show cubePi = ⋃ j : Fin k, minChamber k j from (iUnion_minChamber_eq_cube k hk).symm,
      MeasureTheory.integral_iUnion_ae
        (fun j ↦ (measurableSet_minChamber k j).nullMeasurableSet)
        (aedisjoint_minChamber k) hg0_union, tsum_fintype]
  have hswap_int (j : Fin k) :
      ∫ x in minChamber k j, g0 x ∂volume = ∫ x in minChamber k ⟨0, hk⟩, g0 x ∂volume := by
    let sw := MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) (Equiv.swap ⟨0, hk⟩ j)
    have hcomp := (measurePreserving_piSwap ⟨0, hk⟩ j).setIntegral_preimage_emb
      sw.measurableEmbedding g0 (minChamber k ⟨0, hk⟩)
    rw [preimage_piCongrLeft_swap_minChamber ⟨0, hk⟩ j] at hcomp
    have hsymm : ∀ x : Fin k → ℝ, g0 (sw x) = g0 x := fun x ↦ by
      have hx : sw x = x ∘ Equiv.swap ⟨0, hk⟩ j := by
        ext l
        exact piCongrLeft_swap_apply ⟨0, hk⟩ j x l
      rw [hx]
      exact hg_symm j (WithLp.toLp 2 x)
    exact (MeasureTheory.setIntegral_congr_fun (measurableSet_minChamber k j) fun x _ ↦
      (hsymm x).symm).trans hcomp
  rw [hsum_int]
  simp_rw [hswap_int, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  field_simp [hk0]

end CycleLevelVolume

section CycleSpaceMetric

/-- The multi-level cycle space $\mathbb{X} = \bigcup_{k=1}^\infty \mathbb{X}_k$, whose elements
at level $k \ge 1$ lie in $\mathbb{X}_k = \{\boldsymbol{x} \in [0,1]^k : \min_j x_j = x_1\}$. -/
structure CycleSpace where
  /-- Cycle length level $k \ge 1$. -/
  level : ℕ
  /-- Positivity proof $0 < k$. -/
  level_pos : 0 < level
  /-- Normalized coordinates in $\mathbb{R}^k$. -/
  coords : EuclideanSpace ℝ (Fin level)
  /-- Membership in the canonical chamber $\mathbb{X}_k \subseteq [0, 1]^k$. -/
  mem_level : coords ∈ cycleLevelSet level

namespace CycleSpace

/-- Extensionality characterization for `CycleSpace`. -/
theorem ext_iff {x y : CycleSpace} :
    x = y ↔ ∃ h : x.level = y.level, ∀ j : Fin x.level, x.coords j = y.coords (j.cast h) := by
  constructor
  · rintro rfl; exact ⟨rfl, fun _ ↦ rfl⟩
  · rintro ⟨h, hc⟩
    rcases x with ⟨kx, hx, cx, hcx⟩
    rcases y with ⟨ky, hy, cy, hcy⟩
    dsimp only at h hc
    subst h
    have heq : cx = cy := PiLp.ext fun j ↦ hc j
    subst heq
    rfl

/-- Extensionality lemma for `CycleSpace`. -/
@[ext]
theorem ext {x y : CycleSpace} (h : x.level = y.level)
    (hc : ∀ j : Fin x.level, x.coords j = y.coords (j.cast h)) : x = y :=
  ext_iff.mpr ⟨h, hc⟩

/-- Canonical embedding of the $k$-th level space `CycleLevel k` into `CycleSpace` for `0 < k`. -/
def levelEmbed (k : ℕ) (hk : 0 < k) (u : CycleLevel k) : CycleSpace :=
  ⟨k, hk, u.1, u.2⟩

/-- Definitional unfolding of `CycleSpace.levelEmbed`. -/
theorem levelEmbed_def (k : ℕ) (hk : 0 < k) (u : CycleLevel k) :
    levelEmbed k hk u = ⟨k, hk, u.1, u.2⟩ := rfl

@[simp]
theorem level_levelEmbed (k : ℕ) (hk : 0 < k) (u : CycleLevel k) :
    (levelEmbed k hk u).level = k := rfl

@[simp]
theorem coords_levelEmbed (k : ℕ) (hk : 0 < k) (u : CycleLevel k) :
    (levelEmbed k hk u).coords = u.1 := rfl

/-- `levelEmbed k hk` is injective. -/
theorem levelEmbed_injective (k : ℕ) (hk : 0 < k) : Function.Injective (levelEmbed k hk) := by
  intro u v huv
  exact Subtype.ext (PiLp.ext fun j ↦ (ext_iff.mp huv).2 j)

/-- The $k$-th level subset $\mathbb{X}_k \subseteq \mathbb{X}$. -/
def levelSet (k : ℕ) : Set CycleSpace := {x | x.level = k}

/-- Membership in `levelSet k`. -/
@[simp, grind =]
theorem mem_levelSet_iff {k : ℕ} {x : CycleSpace} : x ∈ levelSet k ↔ x.level = k := Iff.rfl

/-- Levels are pairwise disjoint. -/
theorem pairwise_disjoint_levelSet : Pairwise (Disjoint on levelSet) := by
  intro k₁ k₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x h1 h2
  exact hne (h1.symm.trans h2)

/-- `CycleSpace` is covered by the countable union of its positive levels. -/
theorem iUnion_levelSet : (⋃ k : ℕ+, levelSet k.1) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, mem_levelSet_iff, Set.mem_univ, iff_true]
  exact ⟨⟨x.level, x.level_pos⟩, rfl⟩

/-- Multi-level distance function $\rho$ on `CycleSpace`:
Euclidean distance within $\mathbb{X}_k$, and $\sqrt{\max\{k_1, k_2\}}$ across distinct levels. -/
def cycleDist (x y : CycleSpace) : ℝ :=
  if h : x.level = y.level then
    Real.sqrt (∑ j : Fin x.level, (x.coords j - y.coords (j.cast h)) ^ 2)
  else
    Real.sqrt (max (x.level : ℝ) (y.level : ℝ))

/-- Definitional unfolding of `CycleSpace.cycleDist`. -/
theorem cycleDist_def (x y : CycleSpace) :
    cycleDist x y =
      if h : x.level = y.level then
        Real.sqrt (∑ j : Fin x.level, (x.coords j - y.coords (j.cast h)) ^ 2)
      else
        Real.sqrt (max (x.level : ℝ) (y.level : ℝ)) := rfl

/-- Cross-level evaluation of `CycleSpace.cycleDist` when `x.level ≠ y.level`. -/
theorem cycleDist_of_level_ne {x y : CycleSpace} (h : x.level ≠ y.level) :
    cycleDist x y = Real.sqrt (max (x.level : ℝ) (y.level : ℝ)) :=
  dite_eq_right h

/-- On the same level, `cycleDist` equals the Euclidean `L²` distance. -/
theorem cycleDist_eq_dist {k : ℕ} {hk₁ hk₂ : 0 < k} {u v : EuclideanSpace ℝ (Fin k)}
    (hu : u ∈ cycleLevelSet k) (hv : v ∈ cycleLevelSet k) :
    cycleDist ⟨k, hk₁, u, hu⟩ ⟨k, hk₂, v, hv⟩ = dist u v := by
  rw [cycleDist, dite_eq_left rfl, PiLp.dist_eq_of_L2]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.dist_eq, sq_abs, show j.cast _ = j from Fin.ext rfl]

/-- Nonnegativity of `cycleDist`. -/
theorem cycleDist_nonneg (x y : CycleSpace) : 0 ≤ cycleDist x y := by
  dsimp [cycleDist]; split_ifs <;> exact Real.sqrt_nonneg _

/-- Reflexivity `cycleDist x x = 0`. -/
theorem cycleDist_self (x : CycleSpace) : cycleDist x x = 0 := by
  simp [cycleDist]

/-- Symmetry of `cycleDist`. -/
theorem cycleDist_comm (x y : CycleSpace) : cycleDist x y = cycleDist y x := by
  by_cases h : x.level = y.level
  · rcases x with ⟨kx, hx, cx, hcx⟩
    rcases y with ⟨ky, hy, cy, hcy⟩
    dsimp only at h
    subst h
    rw [cycleDist_eq_dist hcx hcy, cycleDist_eq_dist hcy hcx, dist_comm]
  · simp [cycleDist, h, Ne.symm h, max_comm]

/-- Triangle inequality for `cycleDist`. -/
theorem cycleDist_triangle (x y z : CycleSpace) :
    cycleDist x z ≤ cycleDist x y + cycleDist y z := by
  by_cases hxy : x.level = y.level <;> by_cases hyz : y.level = z.level
  · rcases x with ⟨kx, hx, cx, hcx⟩
    rcases y with ⟨ky, hy, cy, hcy⟩
    rcases z with ⟨kz, hz, cz, hcz⟩
    dsimp only at hxy hyz
    subst hxy hyz
    rw [cycleDist_eq_dist hcx hcz, cycleDist_eq_dist hcx hcy, cycleDist_eq_dist hcy hcz]
    exact dist_triangle cx cy cz
  · have hxz : x.level ≠ z.level := fun h ↦ hyz (hxy.symm.trans h)
    rcases x with ⟨kx, hx, cx, hcx⟩
    rcases y with ⟨ky, hy, cy, hcy⟩
    dsimp only at hxy hyz hxz
    subst hxy
    rw [cycleDist, dite_eq_right hxz]
    calc Real.sqrt (max (kx : ℝ) (z.level : ℝ))
        ≤ cycleDist ⟨kx, hx, cx, hcx⟩ ⟨kx, hy, cy, hcy⟩ +
            Real.sqrt (max (kx : ℝ) (z.level : ℝ)) :=
          le_add_of_nonneg_left (cycleDist_nonneg _ _)
      _ = cycleDist ⟨kx, hx, cx, hcx⟩ ⟨kx, hy, cy, hcy⟩ +
            cycleDist ⟨kx, hy, cy, hcy⟩ z := by
          congr 1; rw [cycleDist, dite_eq_right hyz]
  · have hxz : x.level ≠ z.level := fun h ↦ hxy (h.trans hyz.symm)
    rcases y with ⟨ky, hy, cy, hcy⟩
    rcases z with ⟨kz, hz, cz, hcz⟩
    dsimp only at hxy hyz hxz
    subst hyz
    rw [cycleDist, dite_eq_right hxz]
    calc Real.sqrt (max (x.level : ℝ) (ky : ℝ))
        ≤ Real.sqrt (max (x.level : ℝ) (ky : ℝ)) +
            cycleDist ⟨ky, hy, cy, hcy⟩ ⟨ky, hz, cz, hcz⟩ :=
          le_add_of_nonneg_right (cycleDist_nonneg _ _)
      _ = cycleDist x ⟨ky, hy, cy, hcy⟩ +
            cycleDist ⟨ky, hy, cy, hcy⟩ ⟨ky, hz, cz, hcz⟩ := by
          congr 1; rw [cycleDist, dite_eq_right hxy]
  · by_cases hxz : x.level = z.level
    · rcases x with ⟨kx, hx, cx, hcx⟩
      rcases z with ⟨kz, hz, cz, hcz⟩
      dsimp only at hxy hyz hxz
      subst hxz
      rw [cycleDist_eq_dist hcx hcz]
      have hdiam := dist_le_sqrt_of_mem_cycleLevelSet hcx hcz
      have hmax : (kx : ℝ) ≤ max (kx : ℝ) (y.level : ℝ) := le_max_left _ _
      rw [cycleDist, dite_eq_right hxy, cycleDist, dite_eq_right hyz]
      calc dist cx cz ≤ Real.sqrt kx := hdiam
        _ ≤ Real.sqrt (max (kx : ℝ) (y.level : ℝ)) := Real.sqrt_le_sqrt hmax
        _ ≤ Real.sqrt (max (kx : ℝ) (y.level : ℝ)) +
            Real.sqrt (max (y.level : ℝ) (kx : ℝ)) := le_add_of_nonneg_right (Real.sqrt_nonneg _)
    · rw [cycleDist, dite_eq_right hxz, cycleDist, dite_eq_right hxy,
        cycleDist, dite_eq_right hyz]
      have hmax : max (x.level : ℝ) (z.level : ℝ) ≤
          max (max (x.level : ℝ) (y.level : ℝ)) (max (y.level : ℝ) (z.level : ℝ)) :=
        max_le (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))
      have hsqrt := Real.sqrt_le_sqrt hmax
      rcases le_total (max (x.level : ℝ) (y.level : ℝ)) (max (y.level : ℝ) (z.level : ℝ)) with
          h | h
      · rw [max_eq_right h] at hsqrt
        exact hsqrt.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
      · rw [max_eq_left h] at hsqrt
        exact hsqrt.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))

/-- Separation of `cycleDist`: distance zero implies equality. -/
theorem eq_of_cycleDist_eq_zero {x y : CycleSpace} (h : cycleDist x y = 0) : x = y := by
  by_cases hl : x.level = y.level
  · rcases x with ⟨kx, hx, cx, hcx⟩
    rcases y with ⟨ky, hy, cy, hcy⟩
    dsimp only at hl
    subst hl
    rw [cycleDist_eq_dist hcx hcy, dist_eq_zero] at h
    subst h; rfl
  · rw [cycleDist, dite_eq_right hl, Real.sqrt_eq_zero'] at h
    have hpos : (1 : ℝ) ≤ max (x.level : ℝ) (y.level : ℝ) :=
      le_max_of_le_left (by exact_mod_cast x.level_pos)
    linarith

/-- Galganov--Ilienko metric $\rho$ on `CycleSpace`. -/
instance instMetricSpace : MetricSpace CycleSpace where
  dist := cycleDist
  dist_self := cycleDist_self
  dist_comm := cycleDist_comm
  dist_triangle := cycleDist_triangle
  eq_of_dist_eq_zero := @eq_of_cycleDist_eq_zero

/-- Definitional equality for `dist` on `CycleSpace`. -/
theorem dist_eq (x y : CycleSpace) : dist x y = cycleDist x y := rfl

/-- On distinct levels `x.level ≠ y.level`, `1 ≤ dist x y`. -/
theorem one_le_dist_of_level_ne {x y : CycleSpace} (h : x.level ≠ y.level) :
    (1 : ℝ) ≤ dist x y := by
  rw [dist_eq, cycleDist, dite_eq_right h]
  refine Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt ?_)
  exact le_max_of_le_left (by exact_mod_cast x.level_pos)

/-- Embedding the $k$-th level `CycleLevel k` into `CycleSpace` is an isometry. -/
theorem isometry_levelEmbed (k : ℕ) (hk : 0 < k) : Isometry (levelEmbed k hk) := by
  refine Isometry.of_dist_eq fun u v ↦ ?_
  rw [dist_eq]
  exact cycleDist_eq_dist u.2 v.2

/-- Every level subset `levelSet k` is both open and closed in `CycleSpace`. -/
theorem isClopen_levelSet (k : ℕ) : IsClopen (levelSet k) := by
  refine ⟨isOpen_compl_iff.mp ?_, ?_⟩
  · rw [Metric.isOpen_iff]
    intro x hx
    refine ⟨1, zero_lt_one, fun y hy hmem ↦ ?_⟩
    have hne : y.level ≠ x.level := fun h ↦ hx (mem_levelSet_iff.mpr (h.symm.trans hmem))
    linarith [one_le_dist_of_level_ne hne, Metric.mem_ball.mp hy]
  · rw [Metric.isOpen_iff]
    intro x hx
    refine ⟨1, zero_lt_one, fun y hy ↦ ?_⟩
    by_contra hne
    have hdist : (1 : ℝ) ≤ dist y x := one_le_dist_of_level_ne fun h ↦ hne (hx ▸ h)
    linarith [Metric.mem_ball.mp hy]

/-- Every level subset `levelSet k` is compact in `CycleSpace`. -/
theorem isCompact_levelSet (k : ℕ) : IsCompact (levelSet k) := by
  by_cases hk : 0 < k
  · have himg : Set.range (levelEmbed k hk) = levelSet k := by
      ext x
      simp only [Set.mem_range, mem_levelSet_iff]
      constructor
      · rintro ⟨u, rfl⟩; rfl
      · intro hx
        rcases x with ⟨kx, hkx, cx, hcx⟩
        dsimp only at hx
        subst hx
        exact ⟨⟨cx, hcx⟩, rfl⟩
    rw [← himg]
    exact isCompact_range (isometry_levelEmbed k hk).continuous
  · have hempty : levelSet k = ∅ := by
      ext x; simp only [mem_levelSet_iff, Set.mem_empty_iff_false, iff_false]
      exact fun hx ↦ hk (hx ▸ x.level_pos)
    rw [hempty]; exact isCompact_empty

/-- A subset of `CycleSpace` is compact if and only if it meets only finitely many levels and its
intersection with every level is closed (equivalently, compact). -/
theorem isCompact_iff_finite_levels {K : Set CycleSpace} :
    IsCompact K ↔ (Set.Finite {k : ℕ | (K ∩ levelSet k).Nonempty}) ∧ IsClosed K := by
  constructor
  · intro hK
    refine ⟨?_, hK.isClosed⟩
    have hcov : K ⊆ ⋃ k : ℕ+, levelSet k.1 := fun x _ ↦ iUnion_levelSet ▸ Set.mem_univ x
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun k : ℕ+ ↦ levelSet k.1)
      (fun k ↦ (isClopen_levelSet k.1).isOpen) hcov
    refine (t.image PNat.val).finite_toSet.subset fun k hk ↦ ?_
    obtain ⟨x, hxK, hxk⟩ := hk
    obtain ⟨m, hm, hxm⟩ := Set.mem_iUnion₂.mp (ht hxK)
    rw [mem_levelSet_iff] at hxk hxm
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨m, hm, hxm.symm.trans hxk⟩)
  · rintro ⟨hfin, hcl⟩
    let s : Finset ℕ := hfin.toFinset
    have hsub : K ⊆ ⋃ k ∈ s, levelSet k := fun x hx ↦
      Set.mem_biUnion (hfin.mem_toFinset.mpr ⟨x, hx, rfl⟩) rfl
    exact (s.isCompact_biUnion fun k _ ↦ isCompact_levelSet k).of_isClosed_subset hcl hsub

/-- `CycleSpace` is locally compact: every point has arbitrarily small compact closed balls. -/
instance instLocallyCompactSpace : LocallyCompactSpace CycleSpace where
  local_compact_nhds x _n hn := by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hn
    let r : ℝ := min (ε / 2) (1 / 2)
    have hr_pos : 0 < r := lt_min (half_pos hε) (by norm_num)
    have hsub_ball : Metric.closedBall x r ⊆ Metric.ball x ε :=
      Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hε))
    have hsub_lev : Metric.closedBall x r ⊆ levelSet x.level := fun y hy ↦ by
      by_contra hne
      have h1 : (1 : ℝ) ≤ dist y x := one_le_dist_of_level_ne fun h ↦ hne h
      have hle : dist y x ≤ 1 / 2 := (Metric.mem_closedBall.mp hy).trans (min_le_right _ _)
      linarith
    exact ⟨Metric.closedBall x r, Metric.closedBall_mem_nhds x hr_pos, hsub_ball.trans hball,
      (isCompact_levelSet x.level).of_isClosed_subset Metric.isClosed_closedBall hsub_lev⟩

/-- `CycleSpace` is second-countable as the countable union of its second-countable compact
levels. -/
instance instSecondCountableTopology : SecondCountableTopology CycleSpace := by
  let toSigma : CycleSpace → (k : ℕ) × CycleLevel (k + 1) := fun x ↦
    ⟨x.level - 1, ⟨WithLp.toLp 2 (fun j : Fin (x.level - 1 + 1) ↦
      x.coords (j.cast (Nat.sub_add_cancel x.level_pos))), by
      rw [mem_cycleLevelSet_iff (Nat.succ_pos _)]
      have hx := (mem_cycleLevelSet_iff x.level_pos x.coords).mp x.mem_level
      refine ⟨fun j ↦ hx.1 _, fun j ↦ ?_⟩
      change x.coords (Fin.cast (Nat.sub_add_cancel x.level_pos) ⟨0, Nat.succ_pos _⟩) ≤
        x.coords (j.cast (Nat.sub_add_cancel x.level_pos))
      have h0 : Fin.cast (Nat.sub_add_cancel x.level_pos) ⟨0, Nat.succ_pos (x.level - 1)⟩ =
          ⟨0, x.level_pos⟩ := Fin.ext rfl
      rw [h0]
      exact hx.2 _⟩⟩
  let ofSigma : (k : ℕ) × CycleLevel (k + 1) → CycleSpace := fun p ↦
    levelEmbed (p.1 + 1) (Nat.succ_pos p.1) p.2
  have hcont_to : Continuous toSigma := by
    rw [continuous_def]
    intro U hU
    rw [Metric.isOpen_iff]
    intro x hx
    rcases x with ⟨kx, hkx, cx, hcx⟩
    let k := kx - 1
    have hUk : IsOpen {v : CycleLevel (k + 1) | ⟨k, v⟩ ∈ U} := by
      change IsOpen ((@Sigma.mk ℕ (fun m ↦ CycleLevel (m + 1)) k) ⁻¹' U)
      exact hU.preimage continuous_sigmaMk
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hUk
      (toSigma ⟨kx, hkx, cx, hcx⟩).2 hx
    refine ⟨min r 1, lt_min hr_pos zero_lt_one, fun y hy ↦ ?_⟩
    rw [Metric.mem_ball] at hy
    have hyx_lt : dist y ⟨kx, hkx, cx, hcx⟩ < 1 := hy.trans_le (min_le_right r 1)
    have hlev : y.level = kx := by
      by_contra hne
      linarith [one_le_dist_of_level_ne (x := y) (y := ⟨kx, hkx, cx, hcx⟩) hne]
    rcases y with ⟨ky, hky, cy, hcy⟩
    dsimp only at hlev
    subst ky
    have hdist_coords : dist (toSigma ⟨kx, hky, cy, hcy⟩).2
        (toSigma ⟨kx, hkx, cx, hcx⟩).2 < r := by
      have hdist_eq : dist (toSigma ⟨kx, hky, cy, hcy⟩).2
          (toSigma ⟨kx, hkx, cx, hcx⟩).2 = dist cy cx := by
        change dist ((toSigma ⟨kx, hky, cy, hcy⟩).2 : EuclideanSpace ℝ (Fin (k + 1)))
          ((toSigma ⟨kx, hkx, cx, hcx⟩).2 : EuclideanSpace ℝ (Fin (k + 1))) = dist cy cx
        rw [PiLp.dist_eq_of_L2, PiLp.dist_eq_of_L2]
        congr 1
        let e : Fin (k + 1) ≃ Fin kx := Fin.castOrderIso (Nat.sub_add_cancel hkx) |>.toEquiv
        refine Finset.sum_equiv e (fun _ ↦ by simp) fun j _ ↦ ?_
        simp [toSigma, e]
      rw [hdist_eq]
      have hdist_y : dist (⟨kx, hky, cy, hcy⟩ : CycleSpace) ⟨kx, hkx, cx, hcx⟩ = dist cy cx :=
        cycleDist_eq_dist hcy hcx
      exact hdist_y ▸ (hy.trans_le (min_le_left r 1))
    exact hr_sub hdist_coords
  have hhomeo : CycleSpace ≃ₜ (k : ℕ) × CycleLevel (k + 1) :=
    { toFun := toSigma
      invFun := ofSigma
      left_inv := fun ⟨kx, hkx, cx, hcx⟩ ↦ by
        rw [ext_iff]
        refine ⟨Nat.sub_add_cancel hkx, fun j ↦ ?_⟩
        simp [ofSigma, toSigma]
      right_inv := fun ⟨k, ⟨u, hu⟩⟩ ↦ by
        refine Sigma.ext rfl (heq_of_eq (Subtype.ext (PiLp.ext fun j ↦ ?_)))
        dsimp only [toSigma, ofSigma]
        exact congrArg u (Fin.ext rfl)
      continuous_toFun := hcont_to
      continuous_invFun := continuous_sigma_iff.mpr fun k ↦
        (isometry_levelEmbed (k + 1) (Nat.succ_pos k)).continuous }
  exact hhomeo.isEmbedding.secondCountableTopology

/-- `CycleSpace` is complete as a metric space. -/
instance instCompleteSpace : CompleteSpace CycleSpace := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf (1 / 2) (by norm_num)
  have hlev : ∀ n ≥ N, f n ∈ levelSet (f N).level := fun n hn ↦ by
    by_contra hne
    have h1 : (1 : ℝ) ≤ dist (f n) (f N) := one_le_dist_of_level_ne fun h ↦ hne h
    linarith [hN n hn N le_rfl]
  have hmem : levelSet (f N).level ∈ Filter.map f Filter.atTop :=
    Filter.mem_map.mpr (Filter.eventually_atTop.mpr ⟨N, hlev⟩)
  obtain ⟨x, -, hx⟩ := (isCompact_levelSet (f N).level).isComplete
    (Filter.map f Filter.atTop) hf (Filter.le_principal_iff.mpr hmem)
  exact ⟨x, hx⟩

/-- `CycleSpace` is a Polish space. -/
instance instPolishSpace : PolishSpace CycleSpace := inferInstance

/-- Borel measurable space on `CycleSpace`. -/
instance instMeasurableSpace : MeasurableSpace CycleSpace := borel CycleSpace

/-- `CycleSpace` carries its Borel $\sigma$-algebra. -/
instance instBorelSpace : BorelSpace CycleSpace := ⟨rfl⟩

/-- Embedding `levelEmbed k hk` is continuous. -/
@[fun_prop]
theorem continuous_levelEmbed (k : ℕ) (hk : 0 < k) : Continuous (levelEmbed k hk) :=
  (isometry_levelEmbed k hk).continuous

/-- Embedding `levelEmbed k hk` is measurable. -/
@[fun_prop]
theorem measurable_levelEmbed (k : ℕ) (hk : 0 < k) : Measurable (levelEmbed k hk) :=
  (continuous_levelEmbed k hk).measurable

/-- Embedding `levelEmbed k hk` is an open embedding onto `levelSet k`. -/
theorem isOpenEmbedding_levelEmbed (k : ℕ) (hk : 0 < k) : IsOpenEmbedding (levelEmbed k hk) := by
  refine ⟨(isometry_levelEmbed k hk).isEmbedding, ?_⟩
  have himg : Set.range (levelEmbed k hk) = levelSet k := by
    ext x
    simp only [Set.mem_range, mem_levelSet_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, rfl⟩; rfl
    · intro hx
      rcases x with ⟨kx, hkx, cx, hcx⟩
      dsimp only at hx; subst hx
      exact ⟨⟨cx, hcx⟩, rfl⟩
  rw [himg]
  exact (isClopen_levelSet k).isOpen

/-- Embedding `levelEmbed k hk` is a measurable embedding onto `levelSet k`. -/
theorem measurableEmbedding_levelEmbed (k : ℕ) (hk : 0 < k) :
    MeasurableEmbedding (levelEmbed k hk) :=
  (isOpenEmbedding_levelEmbed k hk).measurableEmbedding

/-- A subset `B` of `CycleSpace` is Borel measurable iff its preimage in every level
`CycleLevel k` ($k \ge 1$) is Borel measurable. -/
theorem measurableSet_iff {B : Set CycleSpace} :
    MeasurableSet B ↔ ∀ (k : ℕ) (hk : 0 < k), MeasurableSet (levelEmbed k hk ⁻¹' B) := by
  constructor
  · intro hB k hk
    exact hB.preimage (measurable_levelEmbed k hk)
  · intro hB
    have heq : B = ⋃ k : ℕ, levelEmbed (k + 1) (Nat.succ_pos k) ''
        (levelEmbed (k + 1) (Nat.succ_pos k) ⁻¹' B) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_preimage]
      constructor
      · intro hx
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero x.level_pos.ne'
        rcases x with ⟨kx, hkx, cx, hcx⟩
        dsimp only at hk; subst hk
        exact ⟨k, ⟨cx, hcx⟩, hx, rfl⟩
      · rintro ⟨k, u, hu, rfl⟩; exact hu
    rw [heq]
    exact MeasurableSet.iUnion fun k ↦
      (measurableEmbedding_levelEmbed (k + 1) (Nat.succ_pos k)).measurableSet_image.mpr
        (hB (k + 1) (Nat.succ_pos k))

/-- A subset `B` of `CycleSpace` is Borel measurable iff `B ∩ levelSet k` is Borel measurable for
every `k : ℕ`. -/
theorem measurableSet_iff_inter {B : Set CycleSpace} :
    MeasurableSet B ↔ ∀ k : ℕ, MeasurableSet (B ∩ levelSet k) := by
  constructor
  · intro hB k
    exact hB.inter (isClopen_levelSet k).isOpen.measurableSet
  · intro hB
    have heq : B = ⋃ k : ℕ, B ∩ levelSet k := by
      ext x; simp
    rw [heq]
    exact MeasurableSet.iUnion hB

/-- A function `f : CycleSpace → β` is measurable iff its composition with each level embedding
`levelEmbed k hk` is measurable. -/
theorem measurable_iff {β : Type*} [MeasurableSpace β] {f : CycleSpace → β} :
    Measurable f ↔ ∀ (k : ℕ) (hk : 0 < k), Measurable (f ∘ levelEmbed k hk) := by
  constructor
  · intro hf k hk; exact hf.comp (measurable_levelEmbed k hk)
  · intro hf s hs
    rw [measurableSet_iff]
    intro k hk
    exact hf k hk hs

end CycleSpace

end CycleSpaceMetric

section CycleIntensityAndPoisson

/-- Level-$k$ Lebesgue measure lifted onto `CycleSpace.levelSet k` ($0 < k$). -/
def cycleLevelMeasure (k : ℕ) (hk : 0 < k) : Measure CycleSpace :=
  ((volume : Measure (EuclideanSpace ℝ (Fin k))).comap Subtype.val).map
    (CycleSpace.levelEmbed k hk)

/-- Definitional unfolding of `cycleLevelMeasure`. -/
theorem cycleLevelMeasure_def (k : ℕ) (hk : 0 < k) :
    cycleLevelMeasure k hk =
      ((volume : Measure (EuclideanSpace ℝ (Fin k))).comap Subtype.val).map
        (CycleSpace.levelEmbed k hk) := rfl

/-- Evaluation of `cycleLevelMeasure` on any measurable set `B : Set CycleSpace`. -/
theorem cycleLevelMeasure_apply {k : ℕ} (hk : 0 < k) {B : Set CycleSpace} (hB : MeasurableSet B) :
    cycleLevelMeasure k hk B =
      (volume : Measure (EuclideanSpace ℝ (Fin k)))
        (Subtype.val '' (CycleSpace.levelEmbed k hk ⁻¹' B)) := by
  rw [cycleLevelMeasure_def, Measure.map_apply (CycleSpace.measurable_levelEmbed k hk) hB,
    (MeasurableEmbedding.subtype_coe (measurableSet_cycleLevelSet k)).comap_apply]

/-- Total mass of `cycleLevelMeasure k hk` equals `1 / k`. -/
@[simp]
theorem cycleLevelMeasure_univ (k : ℕ) (hk : 0 < k) :
    cycleLevelMeasure k hk Set.univ = (k : ℝ≥0∞)⁻¹ := by
  rw [cycleLevelMeasure_apply hk MeasurableSet.univ]
  have himg : (Subtype.val '' (CycleSpace.levelEmbed k hk ⁻¹' Set.univ)) = cycleLevelSet k := by
    ext x
    simp only [Set.preimage_univ, Set.image_univ, Subtype.range_coe_subtype, Set.mem_ofPred_eq]
  rw [himg, volume_cycleLevelSet k hk]

/-- Mass of `cycleLevelMeasure k hk` on `CycleSpace.levelSet m` is `1/k` if `m = k` and `0`
otherwise. -/
theorem cycleLevelMeasure_levelSet (k : ℕ) (hk : 0 < k) (m : ℕ) :
    cycleLevelMeasure k hk (CycleSpace.levelSet m) = if m = k then (k : ℝ≥0∞)⁻¹ else 0 := by
  by_cases hmk : m = k
  · subst hmk
    have heq : CycleSpace.levelEmbed m hk ⁻¹' CycleSpace.levelSet m = Set.univ := by
      ext u; simp [CycleSpace.mem_levelSet_iff]
    rw [ite_eq_left rfl,
      cycleLevelMeasure_apply hk (CycleSpace.isClopen_levelSet m).isOpen.measurableSet,
      heq, Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq,
      volume_cycleLevelSet m hk]
  · have heq : CycleSpace.levelEmbed k hk ⁻¹' CycleSpace.levelSet m = ∅ := by
      ext u; simp [CycleSpace.mem_levelSet_iff, Ne.symm hmk]
    rw [ite_eq_right hmk,
      cycleLevelMeasure_apply hk (CycleSpace.isClopen_levelSet m).isOpen.measurableSet,
      heq, Set.image_empty, measure_empty]

/-- Each level Lebesgue measure `cycleLevelMeasure k hk` is finite (total mass `1/k`). -/
instance instIsFiniteMeasureCycleLevelMeasure (k : ℕ) (hk : 0 < k) :
    IsFiniteMeasure (cycleLevelMeasure k hk) :=
  ⟨by
    rw [cycleLevelMeasure_univ]
    exact ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hk.ne'))⟩

private lemma volume_singleton_euclideanSpace {k : ℕ} (hk : 0 < k)
    (c : EuclideanSpace ℝ (Fin k)) :
    (volume : Measure (EuclideanSpace ℝ (Fin k))) {c} = 0 := by
  let S : Set (Fin k → ℝ) := Set.pi Set.univ fun j ↦ {c j}
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton _
  have hS_vol : (volume : Measure (Fin k → ℝ)) S = 0 := by
    rw [MeasureTheory.volume_pi_pi]
    simp_rw [measure_singleton]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hk⟩) rfl
  have hsub : ({c} : Set (EuclideanSpace ℝ (Fin k))) =
      (MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm ⁻¹' S := by
    ext x
    simp [S, PiLp.ext_iff, eq_comm]
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)
  rw [hsub, hmp.measure_preimage hS_meas.nullMeasurableSet, hS_vol]

/-- Each level Lebesgue measure `cycleLevelMeasure k hk` is atomless. -/
instance instNullSingletonClassCycleLevelMeasure (k : ℕ) (hk : 0 < k) :
    NullSingletonClass (cycleLevelMeasure k hk) := by
  refine ⟨fun x ↦ ?_⟩
  rw [cycleLevelMeasure_apply hk (measurableSet_singleton x)]
  by_cases hkx : k = x.level
  · subst hkx
    refine measure_mono_null (fun u hu ↦ ?_)
      (volume_singleton_euclideanSpace x.level_pos x.coords)
    obtain ⟨v, hv, rfl⟩ := hu
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hv
    have he := CycleSpace.ext_iff.mp hv
    exact Set.mem_singleton_iff.mpr (PiLp.ext fun j ↦ by simpa using he.2 j)
  · have heq : CycleSpace.levelEmbed k hk ⁻¹' {x} = ∅ := by
      ext v
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hv
      exact hkx (congrArg CycleSpace.level hv)
    rw [heq, Set.image_empty, measure_empty]

/-- Intensity measure $\lambda$ on `CycleSpace`:
$\lambda(B) = \sum_{k=1}^\infty \theta_k \lambda_k(B \cap \mathbb{X}_k)$. -/
def cycleSpaceIntensity (θ : ℕ → ℝ≥0) : Measure CycleSpace :=
  Measure.sum fun k : ℕ ↦ (θ (k + 1) : ℝ≥0∞) • cycleLevelMeasure (k + 1) (Nat.succ_pos k)

/-- Definitional unfolding of `cycleSpaceIntensity`. -/
theorem cycleSpaceIntensity_def (θ : ℕ → ℝ≥0) :
    cycleSpaceIntensity θ =
      Measure.sum fun k : ℕ ↦ (θ (k + 1) : ℝ≥0∞) • cycleLevelMeasure (k + 1) (Nat.succ_pos k) :=
  rfl

/-- Evaluation of `cycleSpaceIntensity θ` on any measurable set `B : Set CycleSpace`. -/
theorem cycleSpaceIntensity_apply (θ : ℕ → ℝ≥0) {B : Set CycleSpace} (hB : MeasurableSet B) :
    cycleSpaceIntensity θ B =
      ∑' k : ℕ, (θ (k + 1) : ℝ≥0∞) *
        (volume : Measure (EuclideanSpace ℝ (Fin (k + 1))))
          (Subtype.val '' (CycleSpace.levelEmbed (k + 1) (Nat.succ_pos k) ⁻¹' B)) := by
  rw [cycleSpaceIntensity_def, Measure.sum_apply _ hB]
  refine tsum_congr fun k ↦ ?_
  rw [smul_apply, smul_eq_mul, cycleLevelMeasure_apply (Nat.succ_pos k) hB]

/-- Intensity measure $\lambda(\mathbb{X}_k) = \theta_k / k$ for every $k \ge 1$. -/
theorem cycleSpaceIntensity_levelSet (θ : ℕ → ℝ≥0) {k : ℕ} (hk : 0 < k) :
    cycleSpaceIntensity θ (CycleSpace.levelSet k) = (θ k : ℝ≥0∞) / (k : ℝ≥0∞) := by
  rw [cycleSpaceIntensity_def,
    Measure.sum_apply _ (CycleSpace.isClopen_levelSet k).isOpen.measurableSet]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [tsum_eq_single m]
  · rw [smul_apply, smul_eq_mul,
      cycleLevelMeasure_levelSet (m + 1) (Nat.succ_pos m) (m + 1), ite_eq_left rfl,
      ENNReal.div_eq_inv_mul, mul_comm]
  · intro n hn
    rw [smul_apply, smul_eq_mul,
      cycleLevelMeasure_levelSet (n + 1) (Nat.succ_pos n) (m + 1),
      ite_eq_right (by omega), mul_zero]

/-- Real-valued intensity $\lambda(\mathbb{X}_k) = \theta_k / k$ for every $k \ge 1$. -/
theorem cycleSpaceIntensity_real_levelSet (θ : ℕ → ℝ≥0) {k : ℕ} (hk : 0 < k) :
    (cycleSpaceIntensity θ).real (CycleSpace.levelSet k) = (θ k : ℝ) / (k : ℝ) := by
  rw [Measure.real, cycleSpaceIntensity_levelSet θ hk, ENNReal.toReal_div]
  simp

/-- Intensity `cycleSpaceIntensity θ` is locally finite on `CycleSpace` for every weight
sequence `θ : ℕ → ℝ≥0`. -/
instance instIsLocallyFiniteMeasureCycleSpaceIntensity (θ : ℕ → ℝ≥0) :
    IsLocallyFiniteMeasure (cycleSpaceIntensity θ) := by
  refine ⟨fun x ↦ ?_⟩
  refine ⟨CycleSpace.levelSet x.level,
    (CycleSpace.isClopen_levelSet x.level).isOpen.mem_nhds rfl, ?_⟩
  rw [cycleSpaceIntensity_levelSet θ x.level_pos]
  exact ENNReal.div_lt_top ENNReal.coe_ne_top (Nat.cast_ne_zero.mpr x.level_pos.ne')

/-- Intensity `cycleSpaceIntensity θ` is atomless on `CycleSpace` for every weight sequence
`θ : ℕ → ℝ≥0`. -/
instance instNullSingletonClassCycleSpaceIntensity (θ : ℕ → ℝ≥0) :
    NullSingletonClass (cycleSpaceIntensity θ) := by
  refine ⟨fun x ↦ ?_⟩
  rw [cycleSpaceIntensity_def, Measure.sum_apply _ (measurableSet_singleton x)]
  refine tsum_eq_zero_iff.mpr fun k ↦ ?_
  simp [smul_apply, measure_singleton]

/-- Canonical Poisson random measure law $\Psi$ on `LocallyFiniteMeasure CycleSpace` with intensity
`cycleSpaceIntensity θ`. -/
def cyclePoissonLaw (θ : ℕ → ℝ≥0) : ProbabilityMeasure (LocallyFiniteMeasure CycleSpace) :=
  (cycleSpaceIntensity θ).poissonLocallyFiniteLaw

/-- Definitional unfolding of `cyclePoissonLaw`. -/
theorem cyclePoissonLaw_def (θ : ℕ → ℝ≥0) :
    cyclePoissonLaw θ = (cycleSpaceIntensity θ).poissonLocallyFiniteLaw := rfl

/-- The tautological random measure under `cyclePoissonLaw θ` is a Poisson random measure with
intensity `cycleSpaceIntensity θ`. -/
theorem isPoissonRandomMeasure_cyclePoissonLaw (θ : ℕ → ℝ≥0) :
    TauCeti.Probability.IsPoissonRandomMeasure
      (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace))
      LocallyFiniteMeasure.toMeasure (cycleSpaceIntensity θ) :=
  Measure.isPoissonRandomMeasure_poissonLocallyFiniteLaw (cycleSpaceIntensity θ)

end CycleIntensityAndPoisson

end Papers.arxiv_2309_10721
