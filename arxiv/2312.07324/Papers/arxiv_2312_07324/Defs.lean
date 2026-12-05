module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Sébastien Brouillon, Andrea Martin,
   John Lygeros, Florian Dörfler, Giancarlo Ferrari Trecate, "Distributionally robust
   infinite-horizon control: from a pool of samples to the design of dependable controllers",
   arXiv:2312.07324, https://arxiv.org/abs/2312.07324. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.WassersteinDRO.QuadraticDualityExt
public import PaperLib.Optimization.LinearProgramming.RobustDuality
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Laurent

/-!
# Core Definitions for Distributionally Robust Infinite-Horizon Control (`arXiv:2312.07324`)

This module defines the standing geometric, probabilistic, and spectral objects of Brouillon et al.
(`arXiv:2312.07324`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers inside
`namespace Papers.arxiv_2312_07324`:

* Polyhedral uncertainty support `polyhedralSupport`, polytope boundary `polyBoundary`, and
  bounded full-dimensionality `IsFullDimPolytope` (Assumption 2).
* Empirical sample distribution `empiricalNoiseMeasure`, squared type-2 Wasserstein ambiguity ball
  `wassersteinBall` (eq. (6)-(7)), and worst-case quadratic risk `quadRisk` (eq. (16)).
* Maximal eigenvalue `maxEigenvalue` of symmetric matrices and block LMI / Schur-complement
  equivalences for possibly singular positive semidefinite matrices.
-/

open scoped Matrix ENNReal
open MeasureTheory ProbabilityTheory Optimization

public section

namespace Papers.arxiv_2312_07324

section PolyhedralSupport

/-- Polyhedral uncertainty support `Ξ = {ξ ∈ ℝ^d : H *ᵥ ξ ≤ h}` (Assumption 2), pulled back
from `Matrix.matrixPolyhedron H h` via `WithLp.equiv 2 (Fin d → ℝ)`. -/
@[expose]
def polyhedralSupport {nH d : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {ξ | H *ᵥ ξ.ofLp ≤ h}

lemma polyhedralSupport_def {nH d : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ) :
    polyhedralSupport H h = {ξ | H *ᵥ ξ.ofLp ≤ h} :=
  rfl

@[simp]
lemma mem_polyhedralSupport_iff {nH d : ℕ} {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d)} :
    ξ ∈ polyhedralSupport H h ↔ H *ᵥ ξ.ofLp ≤ h :=
  Iff.rfl

lemma mem_polyhedralSupport_iff_matrixPolyhedron {nH d : ℕ} {H : Matrix (Fin nH) (Fin d) ℝ}
    {h : Fin nH → ℝ} {ξ : EuclideanSpace ℝ (Fin d)} :
    ξ ∈ polyhedralSupport H h ↔ ξ.ofLp ∈ Matrix.matrixPolyhedron H h :=
  Iff.rfl

theorem isClosed_polyhedralSupport {nH d : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ) :
    IsClosed (polyhedralSupport H h) := by
  have hpre : polyhedralSupport H h =
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ξ.ofLp) ⁻¹' Matrix.matrixPolyhedron H h := rfl
  rw [hpre]
  exact (Matrix.isClosed_matrixPolyhedron H h).preimage
    (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))

theorem convex_polyhedralSupport {nH d : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ) :
    Convex ℝ (polyhedralSupport H h) := by
  have hpre : polyhedralSupport H h =
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)) ⁻¹' Matrix.matrixPolyhedron H h := rfl
  rw [hpre]
  exact (Matrix.convex_matrixPolyhedron H h).linear_preimage
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap

theorem measurableSet_polyhedralSupport {nH d : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ)
    (h : Fin nH → ℝ) : MeasurableSet (polyhedralSupport H h) :=
  (isClosed_polyhedralSupport H h).measurableSet

/-- Boundary of the polytope `Ξ = {ξ : H *ᵥ ξ ≤ h}` where at least one inequality is tight,
matching `∂Ξ = {ξ : max_k (H_k ξ - h_k) = 0}` (Proposition 2). -/
@[expose]
def polyBoundary {nH d : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {ξ ∈ polyhedralSupport H h | ∃ k : Fin nH, (H *ᵥ ξ.ofLp) k = h k}

lemma polyBoundary_def {nH d : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ) :
    polyBoundary H h = {ξ ∈ polyhedralSupport H h | ∃ k : Fin nH, (H *ᵥ ξ.ofLp) k = h k} :=
  rfl

@[simp]
lemma mem_polyBoundary_iff {nH d : ℕ} {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d)} :
    ξ ∈ polyBoundary H h ↔ ξ ∈ polyhedralSupport H h ∧ ∃ k : Fin nH, (H *ᵥ ξ.ofLp) k = h k :=
  Iff.rfl

theorem frontier_polyhedralSupport_subset_polyBoundary {nH d : ℕ}
    (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ) :
    frontier (polyhedralSupport H h) ⊆ polyBoundary H h := by
  intro ξ hξ
  have hmem : ξ ∈ polyhedralSupport H h :=
    (isClosed_polyhedralSupport H h).closure_eq ▸ hξ.1
  refine ⟨hmem, ?_⟩
  by_contra hnone
  push Not at hnone
  have hopen : IsOpen {η : EuclideanSpace ℝ (Fin d) | ∀ k : Fin nH, (H *ᵥ η.ofLp) k < h k} := by
    simp only [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun k ↦ ?_
    refine isOpen_lt ?_ continuous_const
    exact ((continuous_apply k).comp
      (Matrix.mulVecLin H).continuous_of_finiteDimensional).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))
  have hsub : {η : EuclideanSpace ℝ (Fin d) | ∀ k : Fin nH, (H *ᵥ η.ofLp) k < h k} ⊆
      polyhedralSupport H h := fun η hη k ↦ (hη k).le
  have hint : ξ ∈ interior (polyhedralSupport H h) :=
    mem_interior.mpr ⟨_, hsub, hopen, fun k ↦ lt_of_le_of_ne (hmem k) (hnone k)⟩
  exact hξ.2 hint

/-- Assumption 2 (compact full-dimensional polytope): `Ξ = {H *ᵥ ξ ≤ h}` has nonempty interior
and is bounded. -/
@[expose]
def IsFullDimPolytope {nH d : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ) : Prop :=
  (interior (polyhedralSupport H h)).Nonempty ∧ Bornology.IsBounded (polyhedralSupport H h)

theorem IsFullDimPolytope.nonempty {nH d : ℕ} {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    (hΞ : IsFullDimPolytope H h) : (polyhedralSupport H h).Nonempty :=
  hΞ.1.mono interior_subset

theorem IsFullDimPolytope.isCompact {nH d : ℕ} {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    (hΞ : IsFullDimPolytope H h) : IsCompact (polyhedralSupport H h) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_polyhedralSupport H h) hΞ.2

theorem isCompact_polyhedralSupport_of_isBounded {nH d : ℕ} {H : Matrix (Fin nH) (Fin d) ℝ}
    {h : Fin nH → ℝ} (hb : Bornology.IsBounded (polyhedralSupport H h)) :
    IsCompact (polyhedralSupport H h) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_polyhedralSupport H h) hb

theorem isClosed_polyBoundary {nH d : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ) :
    IsClosed (polyBoundary H h) := by
  have heq : polyBoundary H h = polyhedralSupport H h ∩
      ⋃ k : Fin nH, {ξ : EuclideanSpace ℝ (Fin d) | (H *ᵥ ξ.ofLp) k = h k} := by
    ext ξ
    simp [polyBoundary]
  rw [heq]
  refine (isClosed_polyhedralSupport H h).inter (isClosed_iUnion_of_finite fun k ↦ ?_)
  exact isClosed_eq
    (((continuous_apply k).comp (Matrix.mulVecLin H).continuous_of_finiteDimensional).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))) continuous_const

theorem isCompact_polyBoundary_of_isBounded {nH d : ℕ} {H : Matrix (Fin nH) (Fin d) ℝ}
    {h : Fin nH → ℝ} (hb : Bornology.IsBounded (polyhedralSupport H h)) :
    IsCompact (polyBoundary H h) :=
  (isCompact_polyhedralSupport_of_isBounded hb).of_isClosed_subset (isClosed_polyBoundary H h)
    fun _ hξ ↦ hξ.1

theorem nonempty_frontier_polyhedralSupport_of_isBounded {nH d : ℕ} (hd : 0 < d)
    {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    (hne : (polyhedralSupport H h).Nonempty) (hb : Bornology.IsBounded (polyhedralSupport H h)) :
    (frontier (polyhedralSupport H h)).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro hfr
  rcases frontier_eq_empty_iff.mp hfr with hempty | huniv
  · exact hne.ne_empty hempty
  · obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (|R| + 1)
    have he0 : e0 ∈ polyhedralSupport H h := huniv ▸ Set.mem_univ e0
    have hle : ‖e0‖ ≤ R := by simpa [dist_zero_right] using hR he0
    have hcoord : |e0.ofLp ⟨0, hd⟩| ≤ ‖e0‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le e0 ⟨0, hd⟩
    have hval : e0.ofLp ⟨0, hd⟩ = |R| + 1 := by simp [e0]
    rw [hval] at hcoord
    linarith [le_abs_self R, le_abs_self (|R| + 1)]

theorem nonempty_polyBoundary_of_isBounded {nH d : ℕ} (hd : 0 < d)
    {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    (hne : (polyhedralSupport H h).Nonempty) (hb : Bornology.IsBounded (polyhedralSupport H h)) :
    (polyBoundary H h).Nonempty :=
  (nonempty_frontier_polyhedralSupport_of_isBounded hd hne hb).mono
    (frontier_polyhedralSupport_subset_polyBoundary H h)

end PolyhedralSupport

section AmbiguityAndRisk

/-- Empirical distribution `P̂ = (1/N) ∑_{i=1}^N δ_{ξ_i}` (eq. (5)). -/
@[expose]
noncomputable def empiricalNoiseMeasure {N d : ℕ}
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  finiteProbMeasure ξHat (fun _ ↦ (1 : ℝ) / N)

theorem empiricalNoiseMeasure_def {N d : ℕ} (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) :
    empiricalNoiseMeasure ξHat = finiteProbMeasure ξHat (fun _ ↦ (1 : ℝ) / N) :=
  rfl

theorem isWeightVec_uniform {N : ℕ} (hN : 0 < N) :
    IsWeightVec (fun _ : Fin N ↦ (1 : ℝ) / N) := by
  refine ⟨fun _ ↦ by positivity, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp

theorem isProbabilityMeasure_empiricalNoiseMeasure {N d : ℕ} (hN : 0 < N)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (empiricalNoiseMeasure ξHat) := by
  refine ⟨?_⟩
  rw [empiricalNoiseMeasure_def, finiteProbMeasure_apply _ _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
  have h1 : (N : ℝ) * ((1 : ℝ) / N) = 1 := by field_simp
  rw [h1, ENNReal.ofReal_one]

/-- Type-2 Wasserstein ambiguity ball `B_ε(P̂) = {Q ∈ P(Ξ) : W_2(P̂, Q) ≤ √ε}` (eq. (6)-(7)). -/
@[expose]
noncomputable def wassersteinBall {nH d N : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    Set (Measure (EuclideanSpace ℝ (Fin d))) :=
  ChanceConstrained.wassersteinAmbiguityBall 2 (polyhedralSupport H h)
    (empiricalNoiseMeasure ξHat) (Real.sqrt ε)

lemma wassersteinBall_def {nH d N : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    wassersteinBall H h ξHat ε = ChanceConstrained.wassersteinAmbiguityBall 2
      (polyhedralSupport H h) (empiricalNoiseMeasure ξHat) (Real.sqrt ε) :=
  rfl

theorem empiricalNoiseMeasure_mem_wassersteinBall {nH d N : ℕ} (hN : 0 < N)
    {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h)
    {ε : ℝ} (hε : 0 ≤ ε) :
    empiricalNoiseMeasure ξHat ∈ wassersteinBall H h ξHat ε := by
  have hsupp : (empiricalNoiseMeasure ξHat) (polyhedralSupport H h)ᶜ = 0 := by
    rw [empiricalNoiseMeasure_def,
      finiteProbMeasure_apply _ _ (measurableSet_polyhedralSupport H h).compl]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [hξ i]
  have hprob : IsProbabilityMeasure (empiricalNoiseMeasure ξHat) :=
    isProbabilityMeasure_empiricalNoiseMeasure hN ξHat
  refine ⟨hprob, hsupp, ?_⟩
  rw [TauCeti.wassersteinEDist_self 2 (empiricalNoiseMeasure ξHat), ← ENNReal.ofReal_zero,
    ← Real.sqrt_zero]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hε)

theorem wassersteinBall_nonempty {nH d N : ℕ} (hN : 0 < N)
    {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (wassersteinBall H h ξHat ε).Nonempty :=
  ⟨empiricalNoiseMeasure ξHat, empiricalNoiseMeasure_mem_wassersteinBall hN hξ hε⟩

private lemma wassersteinBall_eq_transportAmbiguityBall {nH d N : ℕ}
    (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 ≤ ε) :
    transportAmbiguityBall
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ edist z.1 z.2 ^ (2 : ℝ))
        (polyhedralSupport H h) (empiricalNoiseMeasure ξHat) ε =
      wassersteinBall H h ξHat ε := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hsqrt : ε ^ (2⁻¹ : ℝ) = Real.sqrt ε := by
    rw [Real.sqrt_eq_rpow, one_div]
  have hball_eq := transportAmbiguityBall_edist_rpow_eq_wassersteinAmbiguityBall
    (Ξ := EuclideanSpace ℝ (Fin d)) (p := 2) (by norm_num) (by simp)
    (polyhedralSupport H h) (empiricalNoiseMeasure ξHat) hε
  rw [h2, hsqrt] at hball_eq
  exact hball_eq

theorem wassersteinBall_convex {nH d N : ℕ} {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} {ε : ℝ} (hε : 0 ≤ ε)
    {Q₁ Q₂ : Measure (EuclideanSpace ℝ (Fin d))}
    (hQ₁ : Q₁ ∈ wassersteinBall H h ξHat ε) (hQ₂ : Q₂ ∈ wassersteinBall H h ξHat ε)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ENNReal.ofReal (1 - t) • Q₁ + ENNReal.ofReal t • Q₂ ∈ wassersteinBall H h ξHat ε := by
  rcases hQ₁ with ⟨hprob₁, hsupp₁, hw₁⟩
  rcases hQ₂ with ⟨hprob₂, hsupp₂, hw₂⟩
  set P₀ := empiricalNoiseMeasure ξHat
  set Q := ENNReal.ofReal (1 - t) • Q₁ + ENNReal.ofReal t • Q₂
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hprobQ : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    simp only [Q, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add h1t ht0]
    simp
  have hsuppQ : Q (polyhedralSupport H h)ᶜ = 0 := by
    simp [Q, hsupp₁, hsupp₂]
  refine ⟨hprobQ, hsuppQ, ?_⟩
  have hball_eq := wassersteinBall_eq_transportAmbiguityBall H h ξHat hε
  let c : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun z ↦ edist z.1 z.2 ^ (2 : ℝ)
  have hball₁ : TauCeti.transportCost c P₀ Q₁ ≤ ENNReal.ofReal ε := by
    have hmem : Q₁ ∈ wassersteinBall H h ξHat ε := ⟨hprob₁, hsupp₁, hw₁⟩
    rw [← hball_eq] at hmem
    exact hmem.2.2
  have hball₂ : TauCeti.transportCost c P₀ Q₂ ≤ ENNReal.ofReal ε := by
    have hmem : Q₂ ∈ wassersteinBall H h ξHat ε := ⟨hprob₂, hsupp₂, hw₂⟩
    rw [← hball_eq] at hmem
    exact hmem.2.2
  have hcostQ : TauCeti.transportCost c P₀ Q ≤ ENNReal.ofReal ε := by
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    have hδ0 : (0 : ℝ) < (δ : ℝ) := hδ
    have hlt : ENNReal.ofReal ε < ENNReal.ofReal (ε + (δ : ℝ)) := by
      rw [ENNReal.ofReal_lt_ofReal_iff (by linarith)]
      linarith
    obtain ⟨π₁, hπ₁, hc₁⟩ := TauCeti.transportCost_lt_iff.mp (hball₁.trans_lt hlt)
    obtain ⟨π₂, hπ₂, hc₂⟩ := TauCeti.transportCost_lt_iff.mp (hball₂.trans_lt hlt)
    have hπ : TauCeti.IsCoupling
        (ENNReal.ofReal (1 - t) • π₁ + ENNReal.ofReal t • π₂) P₀ Q := by
      constructor
      · rw [Measure.fst_add]
        simp only [Measure.fst, Measure.map_smul _ measurable_fst.aemeasurable]
        change ENNReal.ofReal (1 - t) • π₁.fst + ENNReal.ofReal t • π₂.fst = P₀
        rw [hπ₁.1, hπ₂.1, ← add_smul, ← ENNReal.ofReal_add h1t ht0]
        simp
      · rw [Measure.snd_add]
        simp only [Measure.snd, Measure.map_smul _ measurable_snd.aemeasurable]
        change ENNReal.ofReal (1 - t) • π₁.snd + ENNReal.ofReal t • π₂.snd = Q
        rw [hπ₁.2, hπ₂.2]
    have hle : TauCeti.transportCost c P₀ Q ≤ ENNReal.ofReal (ε + (δ : ℝ)) := by
      refine (TauCeti.transportCost_le_lintegral hπ c).trans ?_
      simp only [lintegral_add_measure, lintegral_smul_measure]
      calc
        ENNReal.ofReal (1 - t) * ∫⁻ z, c z ∂π₁ + ENNReal.ofReal t * ∫⁻ z, c z ∂π₂
          ≤ ENNReal.ofReal (1 - t) * ENNReal.ofReal (ε + (δ : ℝ)) +
              ENNReal.ofReal t * ENNReal.ofReal (ε + (δ : ℝ)) := by
            gcongr
        _ = (ENNReal.ofReal (1 - t) + ENNReal.ofReal t) * ENNReal.ofReal (ε + (δ : ℝ)) := by ring
        _ = ENNReal.ofReal (ε + (δ : ℝ)) := by
            rw [← ENNReal.ofReal_add h1t ht0]
            simp
    rwa [ENNReal.ofReal_add hε hδ0.le, ENNReal.ofReal_coe_nnreal] at hle
  have hmem_ball : Q ∈ transportAmbiguityBall c (polyhedralSupport H h) P₀ ε :=
    ⟨hprobQ, hsuppQ, hcostQ⟩
  rw [hball_eq] at hmem_ball
  exact hmem_ball.2.2

/-- Worst-case quadratic risk `R_ε(Q) = sup_{Q ∈ B_ε(P̂)} E_Q[ξ^T Q ξ]` (eq. (16)). -/
@[expose]
noncomputable def quadRisk {nH d N : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sSup ((fun Q' : Measure (EuclideanSpace ℝ (Fin d)) ↦
    ∫ ξ, ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp ∂Q') '' wassersteinBall H h ξHat ε)

theorem quadRisk_def {nH d N : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) :
    quadRisk H h ξHat ε Q =
      sSup ((fun Q' : Measure (EuclideanSpace ℝ (Fin d)) ↦
        ∫ ξ, ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp ∂Q') '' wassersteinBall H h ξHat ε) :=
  rfl

theorem measurable_quadForm {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp) := by
  have hcont_ofLp : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ξ.ofLp) :=
    PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)
  have hcont_mul : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦ Q *ᵥ ξ.ofLp) :=
    (Matrix.mulVecLin Q).continuous_of_finiteDimensional.comp hcont_ofLp
  have hcont_sum : ∀ s : Finset (Fin d),
      Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ∑ i ∈ s, ξ.ofLp i * (Q *ᵥ ξ.ofLp) i) := by
    intro s
    induction s using Finset.induction with
    | empty => simp [continuous_const]
    | @insert i s hi ih =>
        simp_rw [Finset.sum_insert hi]
        exact (((continuous_apply i).comp hcont_ofLp).mul
          ((continuous_apply i).comp hcont_mul)).add ih
  have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp) := by
    simpa [dotProduct] using hcont_sum Finset.univ
  exact hcont.measurable

theorem quadForm_abs_le_opNorm_norm_sq {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    |ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp| ≤ (∑ i, ∑ j, |Q i j|) * ‖ξ‖ ^ 2 := by
  have hcoord : ∀ i : Fin d, |ξ.ofLp i| ≤ ‖ξ‖ := by
    intro i
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i
  calc
    |ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp|
      = |∑ i, ξ.ofLp i * ∑ j, Q i j * ξ.ofLp j| := by simp [dotProduct, Matrix.mulVec]
    _ ≤ ∑ i, |ξ.ofLp i * ∑ j, Q i j * ξ.ofLp j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |ξ.ofLp i| * |∑ j, Q i j * ξ.ofLp j| := by
        refine Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ i, ‖ξ‖ * ∑ j, |Q i j| * ‖ξ‖ := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul (hcoord i) ?_ (abs_nonneg _) (norm_nonneg _)
        calc
          |∑ j, Q i j * ξ.ofLp j| ≤ ∑ j, |Q i j * ξ.ofLp j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j, |Q i j| * ‖ξ‖ := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hcoord j) (abs_nonneg _)
    _ = (∑ i, ∑ j, |Q i j|) * ‖ξ‖ ^ 2 := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
        ring

theorem isProbabilityMeasure_of_mem_wassersteinBall {nH d N : ℕ}
    {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin d))} (hQ : Q ∈ wassersteinBall H h ξHat ε) :
    IsProbabilityMeasure Q :=
  hQ.1

theorem ae_mem_of_mem_wassersteinBall {nH d N : ℕ} {H : Matrix (Fin nH) (Fin d) ℝ}
    {h : Fin nH → ℝ} {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin d))} (hQ : Q ∈ wassersteinBall H h ξHat ε) :
    ∀ᵐ ξ ∂Q, ξ ∈ polyhedralSupport H h :=
  ae_iff.mpr hQ.2.1

theorem wassersteinBall_mono {nH d N : ℕ} {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    wassersteinBall H h ξHat ε₁ ⊆ wassersteinBall H h ξHat ε₂ := by
  intro Q hQ
  refine ⟨hQ.1, hQ.2.1, hQ.2.2.trans ?_⟩
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hε)

theorem integrable_of_mem_wassersteinBall_of_quadGrowth {nH d N : ℕ} (hN : 0 < N)
    {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} {ε : ℝ} (hε : 0 ≤ ε)
    {Q : Measure (EuclideanSpace ℝ (Fin d))} (hQ : Q ∈ wassersteinBall H h ξHat ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    {C₁ C₂ : ℝ} (hgrowth : ∀ ξ ∈ polyhedralSupport H h, |f ξ| ≤ C₁ + C₂ * ‖ξ‖ ^ 2) :
    Integrable f Q := by
  have hmem : Q ∈ transportAmbiguityBall
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ edist z.1 z.2 ^ (2 : ℝ))
      (polyhedralSupport H h) (empiricalNoiseMeasure ξHat) ε := by
    rw [wassersteinBall_eq_transportAmbiguityBall H h ξHat hε]
    exact hQ
  exact integrable_of_mem_quadTransportBall_of_quadGrowth (isWeightVec_uniform hN) hmem hf
    hgrowth

theorem bddAbove_quadRisk_set {nH d N : ℕ} (hN : 0 < N) {H : Matrix (Fin nH) (Fin d) ℝ}
    {h : Fin nH → ℝ} (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 ≤ ε)
    (Q : Matrix (Fin d) (Fin d) ℝ) :
    BddAbove ((fun Q' : Measure (EuclideanSpace ℝ (Fin d)) ↦
      ∫ ξ, ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp ∂Q') '' wassersteinBall H h ξHat ε) := by
  have hbdd := bddAbove_integral_quadTransportBall_of_quadGrowth (S := polyhedralSupport H h)
    (ξHat := ξHat) (w := fun _ ↦ (1 : ℝ) / N) (isWeightVec_uniform hN) hε
    (measurable_quadForm Q) (C₁ := 0) (C₂ := ∑ i, ∑ j, |Q i j|)
    (fun ξ _ ↦ by simpa using quadForm_abs_le_opNorm_norm_sq Q ξ)
  rw [← empiricalNoiseMeasure_def] at hbdd
  rwa [wassersteinBall_eq_transportAmbiguityBall H h ξHat hε] at hbdd

theorem quadRisk_mono_eps {nH d N : ℕ} (hN : 0 < N) {H : Matrix (Fin nH) (Fin d) ℝ}
    {h : Fin nH → ℝ} {ξHat : Fin N → EuclideanSpace ℝ (Fin d)}
    (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) (Q : Matrix (Fin d) (Fin d) ℝ) :
    quadRisk H h ξHat ε₁ Q ≤ quadRisk H h ξHat ε₂ Q := by
  refine csSup_le_csSup (bddAbove_quadRisk_set hN ξHat (hε₁.trans hε) Q) ?_ ?_
  · exact (wassersteinBall_nonempty hN hξ hε₁).image _
  · exact Set.image_mono (wassersteinBall_mono hε)

theorem quadRisk_le_quadRisk_of_le {nH d N : ℕ} (hN : 0 < N) {H : Matrix (Fin nH) (Fin d) ℝ}
    {h : Fin nH → ℝ} {ξHat : Fin N → EuclideanSpace ℝ (Fin d)}
    (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h)
    {ε : ℝ} (hε : 0 ≤ ε) {Q₁ Q₂ : Matrix (Fin d) (Fin d) ℝ}
    (hle : ∀ ξ : Fin d → ℝ, ξ ⬝ᵥ Q₁ *ᵥ ξ ≤ ξ ⬝ᵥ Q₂ *ᵥ ξ) :
    quadRisk H h ξHat ε Q₁ ≤ quadRisk H h ξHat ε Q₂ := by
  refine csSup_le ((wassersteinBall_nonempty hN hξ hε).image _) ?_
  rintro _ ⟨Q', hQ', rfl⟩
  have hint₁ : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ξ.ofLp ⬝ᵥ Q₁ *ᵥ ξ.ofLp) Q' :=
    integrable_of_mem_wassersteinBall_of_quadGrowth hN hε hQ' (measurable_quadForm Q₁)
      (C₁ := 0) (C₂ := ∑ i, ∑ j, |Q₁ i j|)
      (fun ξ _ ↦ by simpa using quadForm_abs_le_opNorm_norm_sq Q₁ ξ)
  have hint₂ : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ξ.ofLp ⬝ᵥ Q₂ *ᵥ ξ.ofLp) Q' :=
    integrable_of_mem_wassersteinBall_of_quadGrowth hN hε hQ' (measurable_quadForm Q₂)
      (C₁ := 0) (C₂ := ∑ i, ∑ j, |Q₂ i j|)
      (fun ξ _ ↦ by simpa using quadForm_abs_le_opNorm_norm_sq Q₂ ξ)
  have hint_le : ∫ ξ, ξ.ofLp ⬝ᵥ Q₁ *ᵥ ξ.ofLp ∂Q' ≤ ∫ ξ, ξ.ofLp ⬝ᵥ Q₂ *ᵥ ξ.ofLp ∂Q' :=
    integral_mono hint₁ hint₂ fun ξ ↦ hle ξ.ofLp
  exact hint_le.trans (le_csSup (bddAbove_quadRisk_set hN ξHat hε Q₂) ⟨Q', hQ', rfl⟩)

theorem quadRisk_nonneg_of_posSemidef {nH d N : ℕ} (hN : 0 < N) {H : Matrix (Fin nH) (Fin d) ℝ}
    {h : Fin nH → ℝ} {ξHat : Fin N → EuclideanSpace ℝ (Fin d)}
    (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h)
    {ε : ℝ} (hε : 0 ≤ ε) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosSemidef) :
    0 ≤ quadRisk H h ξHat ε Q := by
  have hmem := empiricalNoiseMeasure_mem_wassersteinBall hN hξ hε
  refine le_trans ?_ (le_csSup (bddAbove_quadRisk_set hN ξHat hε Q) ⟨_, hmem, rfl⟩)
  exact integral_nonneg fun ξ ↦ hQ.dotProduct_mulVec_nonneg ξ.ofLp

end AmbiguityAndRisk

section SpectralAndLMI

lemma isHermitian_of_isSymm {ι : Type*} {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) :
    Q.IsHermitian := by
  ext i j
  simp [hQ.apply j i]

/-- Largest eigenvalue `λ_max(Q)` of a real symmetric `d × d` matrix (`0` when `d = 0`). -/
@[expose]
noncomputable def maxEigenvalue {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (hQ : Q.IsHermitian) : ℝ :=
  if hd : 0 < d then
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    hQ.eigenvalues₀ ⟨0, by simp [hd]⟩
  else 0

theorem dotProduct_mulVec_le_maxEigenvalue {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsHermitian) (x : Fin d → ℝ) :
    x ⬝ᵥ Q *ᵥ x ≤ maxEigenvalue Q hQ * (x ⬝ᵥ x) := by
  by_cases hd : 0 < d
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hlam_eq : maxEigenvalue Q hQ = hQ.eigenvalues₀ ⟨0, by simp [hd]⟩ := by
      simp [maxEigenvalue, hd]
    let U : Matrix (Fin d) (Fin d) ℝ := (hQ.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
    let y : Fin d → ℝ := Uᵀ *ᵥ x
    have hspec : Q = U * Matrix.diagonal hQ.eigenvalues * Uᵀ := by
      have hs := hQ.spectral_theorem
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hs
    have hquad_spec : x ⬝ᵥ Q *ᵥ x = x ⬝ᵥ (U * Matrix.diagonal hQ.eigenvalues * Uᵀ) *ᵥ x :=
      congrArg (fun M ↦ x ⬝ᵥ M *ᵥ x) hspec
    have hquad : x ⬝ᵥ Q *ᵥ x = ∑ i : Fin d, hQ.eigenvalues i * (y i * y i) := by
      rw [hquad_spec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      have hxU : x ᵥ* U = Uᵀ *ᵥ x := by
        simpa [Matrix.transpose_transpose] using Matrix.vecMul_transpose Uᵀ x
      rw [hxU]
      simp [y, dotProduct, Matrix.mulVec_diagonal, mul_left_comm]
    have hUU : U * Uᵀ = 1 := by
      have hu := Matrix.mem_unitaryGroup_iff.mp hQ.eigenvectorUnitary.prop
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hu
    have hyy : ∑ i : Fin d, y i * y i = x ⬝ᵥ x := by
      calc
        ∑ i : Fin d, y i * y i = (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ x) := rfl
        _ = (U *ᵥ (Uᵀ *ᵥ x)) ⬝ᵥ x := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        _ = ((U * Uᵀ) *ᵥ x) ⬝ᵥ x := by rw [← Matrix.mulVec_mulVec]
        _ = x ⬝ᵥ x := by rw [hUU, Matrix.one_mulVec, dotProduct_comm]
    rw [hquad, hlam_eq]
    calc
      ∑ i : Fin d, hQ.eigenvalues i * (y i * y i)
        ≤ ∑ i : Fin d, hQ.eigenvalues₀ ⟨0, by simp [hd]⟩ * (y i * y i) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          refine mul_le_mul_of_nonneg_right ?_ (mul_self_nonneg (y i))
          let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
          have he : hQ.eigenvalues i = hQ.eigenvalues₀ (e.symm i) := by
            have h0 := hQ.eigenvalues_apply_equivOfCardEq (e.symm i)
            rwa [e.apply_symm_apply] at h0
          rw [he]
          exact hQ.eigenvalues₀_antitone (Fin.zero_le (e.symm i))
      _ = hQ.eigenvalues₀ ⟨0, by simp [hd]⟩ * ∑ i : Fin d, y i * y i := by
          rw [← Finset.mul_sum]
      _ = hQ.eigenvalues₀ ⟨0, by simp [hd]⟩ * (x ⬝ᵥ x) := by rw [hyy]
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hd0
    simp

theorem exists_unit_eigenvector_maxEigenvalue {d : ℕ} (hd : 0 < d) {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsHermitian) :
    ∃ v : Fin d → ℝ,
      v ⬝ᵥ v = 1 ∧ Q *ᵥ v = maxEigenvalue Q hQ • v ∧ v ⬝ᵥ Q *ᵥ v = maxEigenvalue Q hQ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let i₀ : Fin d := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
    ⟨0, by simp [hd]⟩
  let v : Fin d → ℝ := (hQ.eigenvectorBasis i₀).ofLp
  have hlam : hQ.eigenvalues i₀ = maxEigenvalue Q hQ := by
    simp only [maxEigenvalue, hd, ↓reduceDIte]
    exact hQ.eigenvalues_apply_equivOfCardEq ⟨0, by simp [hd]⟩
  have hmul : Q *ᵥ v = maxEigenvalue Q hQ • v := by
    rw [← hlam]
    exact hQ.mulVec_eigenvectorBasis i₀
  have hvv : v ⬝ᵥ v = 1 := by
    have hnorm : ‖hQ.eigenvectorBasis i₀‖ = 1 := hQ.eigenvectorBasis.orthonormal.1 i₀
    have hsq : ‖hQ.eigenvectorBasis i₀‖ ^ 2 = v ⬝ᵥ v := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp [v]
    rw [← hsq, hnorm, one_pow]
  refine ⟨v, hvv, hmul, ?_⟩
  rw [hmul, dotProduct_smul, smul_eq_mul, hvv, mul_one]

theorem maxEigenvalue_nonneg_of_posSemidef {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosSemidef) : 0 ≤ maxEigenvalue Q hQ.isHermitian := by
  by_cases hd : 0 < d
  · obtain ⟨v, _, _, hv⟩ := exists_unit_eigenvector_maxEigenvalue hd hQ.isHermitian
    rw [← hv]
    exact hQ.dotProduct_mulVec_nonneg v
  · simp [maxEigenvalue, hd]

theorem maxEigenvalue_pos_of_posDef {d : ℕ} (hd : 0 < d) {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) : 0 < maxEigenvalue Q hQ.isHermitian := by
  obtain ⟨v, hvv, _, hv⟩ := exists_unit_eigenvector_maxEigenvalue hd hQ.isHermitian
  have hne : v ≠ 0 := fun hv0 ↦ by simp [hv0] at hvv
  rw [← hv]
  exact hQ.dotProduct_mulVec_pos hne

theorem posSemidef_smul_one_sub_of_maxEigenvalue_le {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsHermitian) {lam : ℝ} (hle : maxEigenvalue Q hQ ≤ lam) :
    (lam • (1 : Matrix (Fin d) (Fin d) ℝ) - Q).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · exact isHermitian_of_isSymm ((Matrix.isSymm_one.smul lam).sub hQ.isSymm)
  · simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hbd := (dotProduct_mulVec_le_maxEigenvalue hQ x).trans
      (mul_le_mul_of_nonneg_right hle hxx)
    linarith

theorem sub_smul_one_posSemidef_iff_maxEigenvalue_le {d : ℕ} (hd : 0 < d)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsHermitian) (lam : ℝ) :
    (lam • (1 : Matrix (Fin d) (Fin d) ℝ) - Q).PosSemidef ↔ maxEigenvalue Q hQ ≤ lam := by
  refine ⟨fun hpos ↦ ?_, posSemidef_smul_one_sub_of_maxEigenvalue_le hQ⟩
  obtain ⟨v, hvv, _, hv⟩ := exists_unit_eigenvector_maxEigenvalue hd hQ
  have hnn := hpos.dotProduct_mulVec_nonneg v
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, hvv, mul_one, hv] at hnn
  linarith

/-- Symmetric `1 + |ι|` block LMI matrix `[[c, bᵀ], [b, M]]`. -/
@[expose]
def quadLMI {ι : Type*} (c : ℝ) (b : ι → ℝ) (M : Matrix ι ι ℝ) :
    Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ c) (Matrix.replicateRow Unit b)
    (Matrix.replicateCol Unit b) M

lemma quadLMI_def {ι : Type*} (c : ℝ) (b : ι → ℝ) (M : Matrix ι ι ℝ) :
    quadLMI c b M = Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ c)
      (Matrix.replicateRow Unit b) (Matrix.replicateCol Unit b) M :=
  rfl

private lemma isHermitian_quadLMI {ι : Type*} (c : ℝ) (b : ι → ℝ) {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) : (quadLMI c b M).IsHermitian :=
  Matrix.IsHermitian.fromBlocks (by ext i j; simp) (by ext i j; simp) (isHermitian_of_isSymm hM)

private lemma dotProduct_quadLMI_mulVec {ι : Type*} [Fintype ι] (c : ℝ) (b : ι → ℝ)
    (M : Matrix ι ι ℝ) (t : ℝ) (y : ι → ℝ) :
    Sum.elim (fun _ : Unit ↦ t) y ⬝ᵥ quadLMI c b M *ᵥ Sum.elim (fun _ : Unit ↦ t) y =
      c * t ^ 2 + 2 * t * (b ⬝ᵥ y) + y ⬝ᵥ M *ᵥ y := by
  have hmul : quadLMI c b M *ᵥ Sum.elim (fun _ : Unit ↦ t) y =
      Sum.elim (fun _ : Unit ↦ c * t + b ⬝ᵥ y) (t • b + M *ᵥ y) := by
    ext (u | i)
    · simp [quadLMI, Matrix.mulVec, dotProduct, mul_comm]
    · simp [quadLMI, Matrix.mulVec, dotProduct, mul_comm]
  have hdot : ∀ a₁ a₂ : Unit → ℝ, ∀ b₁ b₂ : ι → ℝ,
      Sum.elim a₁ b₁ ⬝ᵥ Sum.elim a₂ b₂ = a₁ () * a₂ () + b₁ ⬝ᵥ b₂ := by
    intro a₁ a₂ b₁ b₂
    simp [dotProduct]
  rw [hmul, hdot, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm y b]
  ring

theorem posSemidef_quadLMI_iff {ι : Type*} [Fintype ι] (c : ℝ) (b : ι → ℝ)
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    (quadLMI c b M).PosSemidef ↔
      M.PosSemidef ∧ ∀ ξ : ι → ℝ, -(ξ ⬝ᵥ M *ᵥ ξ) + 2 * (b ⬝ᵥ ξ) ≤ c := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hquad⟩ ↦ ⟨?_, fun ξ ↦ ?_⟩,
      fun ⟨hMpos, hle⟩ ↦ ⟨isHermitian_quadLMI c b hM, ?_⟩⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_of_isSymm hM, fun y ↦ ?_⟩
    have h0 := hquad (Sum.elim (fun _ ↦ 0) y)
    simpa [dotProduct_quadLMI_mulVec] using h0
  · have h1 := hquad (Sum.elim (fun _ ↦ 1) (-ξ))
    rw [star_trivial, dotProduct_quadLMI_mulVec, dotProduct_neg, Matrix.mulVec_neg,
      dotProduct_neg, neg_dotProduct] at h1
    linarith
  · intro x
    have hx : x = Sum.elim (fun _ ↦ x (Sum.inl ())) (fun i ↦ x (Sum.inr i)) := by
      ext (u | i) <;> rfl
    rw [hx, star_trivial, dotProduct_quadLMI_mulVec]
    set t := x (Sum.inl ())
    set y : ι → ℝ := fun i ↦ x (Sum.inr i)
    by_cases ht : t = 0
    · rw [ht]
      have hy := hMpos.dotProduct_mulVec_nonneg y
      rw [star_trivial] at hy
      linarith
    · set ξ : ι → ℝ := (-t⁻¹) • y
      have hy : y = (-t) • ξ := by
        ext i
        simp [ξ, ht]
      have hξ := hle ξ
      have hsq : c * t ^ 2 + 2 * t * (b ⬝ᵥ y) + y ⬝ᵥ M *ᵥ y =
          t ^ 2 * (c - 2 * (b ⬝ᵥ ξ) + ξ ⬝ᵥ M *ᵥ ξ) := by
        simp only [hy, dotProduct_smul, smul_dotProduct, Matrix.mulVec_smul, smul_eq_mul]
        ring
      rw [hsq]
      exact mul_nonneg (sq_nonneg t) (by linarith)

theorem posSemidef_quadLMI_four_iff {ι : Type*} [Fintype ι] (c : ℝ) (b : ι → ℝ)
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    (quadLMI c b ((4 : ℝ) • M)).PosSemidef ↔
      M.PosSemidef ∧ ∀ ξ : ι → ℝ, -(ξ ⬝ᵥ M *ᵥ ξ) + b ⬝ᵥ ξ ≤ c := by
  have h4M : ((4 : ℝ) • M).IsSymm := hM.smul 4
  rw [posSemidef_quadLMI_iff c b h4M]
  refine and_congr ?_ ?_
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine and_congr (iff_of_true (isHermitian_of_isSymm h4M) (isHermitian_of_isSymm hM))
        ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
    · have hx := h x
      simp only [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hx
      rw [star_trivial]
      linarith
    · have hx := h x
      rw [star_trivial] at hx
      simp only [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      linarith
  · refine ⟨fun h ξ ↦ ?_, fun h ξ ↦ ?_⟩
    · have hhalf := h (((1 / 2 : ℝ)) • ξ)
      simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul] at hhalf
      linarith
    · have htwo := h ((2 : ℝ) • ξ)
      simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul] at htwo ⊢
      linarith

theorem posSemidef_quadLMI_four_smul_one_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (b : ι → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (quadLMI c b ((4 * a) • (1 : Matrix ι ι ℝ))).PosSemidef ↔
      if a = 0 then b = 0 ∧ 0 ≤ c else (b ⬝ᵥ b) / (4 * a) ≤ c := by
  have heq : (4 * a) • (1 : Matrix ι ι ℝ) = (4 : ℝ) • (a • (1 : Matrix ι ι ℝ)) := by
    rw [smul_smul]
  rw [heq, posSemidef_quadLMI_four_iff c b (Matrix.isSymm_one.smul a)]
  have haM : (a • (1 : Matrix ι ι ℝ)).PosSemidef := Matrix.PosSemidef.one.smul ha
  simp only [haM, true_and, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  split_ifs with ha0
  · subst ha0
    simp only [zero_mul, neg_zero, zero_add]
    refine ⟨fun h ↦ ⟨funext fun i ↦ ?_, by simpa using h 0⟩, fun ⟨hb0, hc⟩ ξ ↦ ?_⟩
    · by_contra hbi
      have hbig := h (Pi.single i ((|c| + 1) / b i))
      have hdot : b ⬝ᵥ Pi.single i ((|c| + 1) / b i) = |c| + 1 := by
        rw [dotProduct_single, mul_div_cancel₀ _ hbi]
      rw [hdot] at hbig
      linarith [le_abs_self c]
    · simp [hb0, hc]
  · refine ⟨fun h ↦ ?_, fun h ξ ↦ ?_⟩
    · have hopt := h ((1 / (2 * a)) • b)
      simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul] at hopt
      have hcalc : -(a * ((1 / (2 * a)) * ((1 / (2 * a)) * (b ⬝ᵥ b)))) +
          (1 / (2 * a)) * (b ⬝ᵥ b) = (b ⬝ᵥ b) / (4 * a) := by
        field_simp
        ring
      linarith
    · have hsq : 0 ≤ a * ((ξ - (1 / (2 * a)) • b) ⬝ᵥ (ξ - (1 / (2 * a)) • b)) :=
        mul_nonneg ha (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      have hid : -(a * (ξ ⬝ᵥ ξ)) + b ⬝ᵥ ξ =
          (b ⬝ᵥ b) / (4 * a) - a * ((ξ - (1 / (2 * a)) • b) ⬝ᵥ (ξ - (1 / (2 * a)) • b)) := by
        simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          dotProduct_comm ξ b]
        field_simp
        ring
      linarith

theorem posSemidef_fromBlocks_diag_iff {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {M₁ : Matrix ι₁ ι₁ ℝ} {M₂ : Matrix ι₂ ι₂ ℝ} :
    (Matrix.fromBlocks M₁ 0 0 M₂).PosSemidef ↔ M₁.PosSemidef ∧ M₂.PosSemidef := by
  let := Fintype.ofFinite ι₁
  let := Fintype.ofFinite ι₂
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.posSemidef_iff_dotProduct_mulVec,
    Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨hsym, hquad⟩ ↦ ?_, fun ⟨⟨hs₁, hq₁⟩, ⟨hs₂, hq₂⟩⟩ ↦ ?_⟩
  · refine ⟨⟨?_, fun x ↦ ?_⟩, ⟨?_, fun y ↦ ?_⟩⟩
    · ext i j
      simpa using hsym.apply (Sum.inl i) (Sum.inl j)
    · simpa [dotProduct, Matrix.mulVec] using hquad (Sum.elim x 0)
    · ext i j
      simpa using hsym.apply (Sum.inr i) (Sum.inr j)
    · simpa [dotProduct, Matrix.mulVec] using hquad (Sum.elim 0 y)
  · refine ⟨Matrix.IsHermitian.fromBlocks hs₁ (by simp) hs₂, fun z ↦ ?_⟩
    have hsum : star z ⬝ᵥ Matrix.fromBlocks M₁ 0 0 M₂ *ᵥ z =
        star (z ∘ Sum.inl) ⬝ᵥ M₁ *ᵥ (z ∘ Sum.inl) +
          star (z ∘ Sum.inr) ⬝ᵥ M₂ *ᵥ (z ∘ Sum.inr) := by
      simp [dotProduct, Matrix.mulVec]
    rw [hsum]
    exact add_nonneg (hq₁ (z ∘ Sum.inl)) (hq₂ (z ∘ Sum.inr))

private lemma quad_fromBlocks_bottomOne {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₂] (Q : Matrix ι₁ ι₁ ℝ) (B : Matrix ι₂ ι₁ ℝ) (u : ι₁ → ℝ) (w : ι₂ → ℝ) :
    Sum.elim u w ⬝ᵥ Matrix.fromBlocks Q Bᵀ B (1 : Matrix ι₂ ι₂ ℝ) *ᵥ Sum.elim u w =
      u ⬝ᵥ Q *ᵥ u + 2 * (w ⬝ᵥ B *ᵥ u) + w ⬝ᵥ w := by
  have hmul : Matrix.fromBlocks Q Bᵀ B (1 : Matrix ι₂ ι₂ ℝ) *ᵥ Sum.elim u w =
      Sum.elim (Q *ᵥ u + Bᵀ *ᵥ w) (B *ᵥ u + w) := by
    ext (i | j) <;> simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  have hdot : ∀ a b c d, (Sum.elim a b : ι₁ ⊕ ι₂ → ℝ) ⬝ᵥ Sum.elim c d = a ⬝ᵥ c + b ⬝ᵥ d := by
    intro a b c d
    simp [dotProduct]
  have hbt : u ⬝ᵥ (Bᵀ *ᵥ w) = w ⬝ᵥ (B *ᵥ u) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [hmul, hdot, dotProduct_add, dotProduct_add, hbt]
  ring

theorem posSemidef_fromBlocks_bottomOne_iff {ι₁ ι₂ : Type*} [Finite ι₁] [Fintype ι₂]
    [DecidableEq ι₂] {Q : Matrix ι₁ ι₁ ℝ} (B : Matrix ι₂ ι₁ ℝ) :
    (Matrix.fromBlocks Q Bᵀ B (1 : Matrix ι₂ ι₂ ℝ)).PosSemidef ↔
      Q.IsSymm ∧ (Q - Bᵀ * B).PosSemidef := by
  let := Fintype.ofFinite ι₁
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hsym_iff : (Matrix.fromBlocks Q Bᵀ B (1 : Matrix ι₂ ι₂ ℝ)).IsHermitian ↔ Q.IsSymm := by
    refine ⟨fun hs ↦ ?_, fun hQ ↦ ?_⟩
    · ext i j
      simpa using hs.apply (Sum.inl i) (Sum.inl j)
    · exact Matrix.IsHermitian.fromBlocks (isHermitian_of_isSymm hQ) (by simp)
        Matrix.isHermitian_one
  have hBB : (Bᵀ * B).IsSymm := by
    ext i j
    simp [Matrix.mul_apply, mul_comm]
  refine ⟨fun ⟨hs, hq⟩ ↦ ⟨hsym_iff.mp hs, isHermitian_of_isSymm ((hsym_iff.mp hs).sub hBB),
      fun x ↦ ?_⟩, fun ⟨hQ, _, hq⟩ ↦ ⟨hsym_iff.mpr hQ, fun z ↦ ?_⟩⟩
  · have htest := hq (Sum.elim x (-(B *ᵥ x)))
    have hbb : x ⬝ᵥ (Bᵀ * B) *ᵥ x = (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hcalc : star (Sum.elim x (-(B *ᵥ x))) ⬝ᵥ
          Matrix.fromBlocks Q Bᵀ B (1 : Matrix ι₂ ι₂ ℝ) *ᵥ Sum.elim x (-(B *ᵥ x)) =
        star x ⬝ᵥ (Q - Bᵀ * B) *ᵥ x := by
      rw [star_trivial, star_trivial, quad_fromBlocks_bottomOne, dotProduct_neg, neg_dotProduct,
        Matrix.sub_mulVec, dotProduct_sub, hbb]
      ring
    rwa [hcalc] at htest
  · have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by
      ext (i | j) <;> rfl
    have hbb : (z ∘ Sum.inl) ⬝ᵥ (Bᵀ * B) *ᵥ (z ∘ Sum.inl) =
        (B *ᵥ (z ∘ Sum.inl)) ⬝ᵥ (B *ᵥ (z ∘ Sum.inl)) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hsplit : star z ⬝ᵥ Matrix.fromBlocks Q Bᵀ B (1 : Matrix ι₂ ι₂ ℝ) *ᵥ z =
        star (z ∘ Sum.inl) ⬝ᵥ (Q - Bᵀ * B) *ᵥ (z ∘ Sum.inl) +
          (z ∘ Sum.inr + B *ᵥ (z ∘ Sum.inl)) ⬝ᵥ (z ∘ Sum.inr + B *ᵥ (z ∘ Sum.inl)) := by
      nth_rw 1 2 [hz]
      rw [star_trivial, star_trivial, quad_fromBlocks_bottomOne, add_dotProduct, dotProduct_add,
        dotProduct_add, Matrix.sub_mulVec, dotProduct_sub, hbb,
        dotProduct_comm (B *ᵥ (z ∘ Sum.inl)) (z ∘ Sum.inr)]
      ring
    rw [hsplit]
    exact add_nonneg (hq (z ∘ Sum.inl)) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

end SpectralAndLMI

end Papers.arxiv_2312_07324
