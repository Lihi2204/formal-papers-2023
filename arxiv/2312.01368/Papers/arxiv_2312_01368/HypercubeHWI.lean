module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Courtade, Max Fathi, "HWI
   inequalities in discrete spaces via couplings", arXiv:2312.01368,
   https://arxiv.org/abs/2312.01368, DOI: https://doi.org/10.1214/24-ecp595. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2312_01368.HypercubeFlow
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# Discrete Hypercube HWI Inequality via Synchronous Coordinate Couplings

This module formalizes Section 3 of Courtade–Fathi (`arXiv:2312.01368`, lines 198–238), proved
under standard Lean axioms:

1. **Hamming metric and $W_1$ Wasserstein distance (`lines 198–202, 236–238`)**: scoped Hamming
   `MetricSpace` on `Fin N → Bool`, `hypercubeW1`, separation of probability measures, coupling
   bounds, and additivity on product measures (`hypercubeW1_prod`, Remark 3.2).
2. **Synchronous coordinate coupling and $\varphi(t)$ (`lines 224–230`)**:
   `hypercubePhi t = exp(-2t) log((1 + exp(-2t)) / (1 - exp(-2t)))`, bounds
   `0 < hypercubePhi t ≤ 2 / (1 - exp(-2t)) - 2`, exact transition KL divergence
   `H(P_t δ_x | P_t δ_y) = d(x, y) φ(t)`, and `H(ν_t | μ) ≤ φ(t) W_1(ν, μ)`.
3. **Theorem 3.1 (`lines 203–205, 231–235`)**: `H(ν | μ) ≤ 2 √(W_1(ν, μ) I(ν | μ)) - 2 W_1(ν, μ)`
   whenever `I(ν | μ) ≥ 4 W_1(ν, μ)`.
4. **Corollaries and non-vacuity (`lines 209–211`)**: Young MLSI improvement, transport-information
   regime `W_1^2 ≤ N I`, and a strict `N = 2` biased product Bernoulli witness.

## Main declarations

* `Papers.arxiv_2312_01368.instMetricSpaceHypercube`,
  `Papers.arxiv_2312_01368.hypercubeW1`,
  `Papers.arxiv_2312_01368.hypercubeW1_nonneg`,
  `Papers.arxiv_2312_01368.hypercubeW1_eq_zero_iff`,
  `Papers.arxiv_2312_01368.hypercubeW1_le_integral_of_isCoupling`,
  `Papers.arxiv_2312_01368.hypercubeW1_prod`: Hamming `MetricSpace` and $W_1$ API (Remark 3.2).
* `Papers.arxiv_2312_01368.hypercubePhi`,
  `Papers.arxiv_2312_01368.hypercubePhi_pos`,
  `Papers.arxiv_2312_01368.hypercubePhi_le`,
  `Papers.arxiv_2312_01368.toReal_klDiv_hypercubeFlow_dirac_eq`,
  `Papers.arxiv_2312_01368.toReal_klDiv_hypercubeFlow_le_mul_hypercubeW1`: Bernoulli KL rate and
  synchronous coupling bound.
* `Papers.arxiv_2312_01368.hypercube_hwi_inequality`: Theorem 3.1 HWI inequality on the
  discrete hypercube.
* `Papers.arxiv_2312_01368.hypercube_hwi_improves_mlsi`,
  `Papers.arxiv_2312_01368.hypercube_hwi_strictly_improves_mlsi`,
  `Papers.arxiv_2312_01368.hypercube_transport_info_regime`,
  `Papers.arxiv_2312_01368.nonvacuity_hypercube_hwi`: Young MLSI comparison, transport-information
  regime, and `N = 2` non-vacuity witness.

## Source correspondence

* `main.tex` (Section 3, lines 198–238):
  - Lines 198–202: `Papers.arxiv_2312_01368.instMetricSpaceHypercube`,
    `Papers.arxiv_2312_01368.hypercubeW1`, `Papers.arxiv_2312_01368.hypercubeW1_eq_zero_iff`,
    `Papers.arxiv_2312_01368.hypercubeW1_le_integral_of_isCoupling`.
  - Lines 203–205: `Papers.arxiv_2312_01368.hypercube_hwi_inequality`.
  - Line 209: `Papers.arxiv_2312_01368.hypercube_hwi_improves_mlsi`,
    `Papers.arxiv_2312_01368.hypercube_hwi_strictly_improves_mlsi`.
  - Line 211: `Papers.arxiv_2312_01368.hypercube_transport_info_regime`,
    `Papers.arxiv_2312_01368.erratum_transport_info_small_ratio`.
  - Lines 224–230: `Papers.arxiv_2312_01368.hypercubePhi`,
    `Papers.arxiv_2312_01368.hypercubePhi_pos`,
    `Papers.arxiv_2312_01368.toReal_klDiv_hypercubeFlow_dirac_eq`,
    `Papers.arxiv_2312_01368.toReal_klDiv_hypercubeFlow_le_mul_hypercubeW1`.
  - Lines 231–235: `Papers.arxiv_2312_01368.hypercubePhi_le`,
    `Papers.arxiv_2312_01368.hypercube_hwi_inequality`,
    `Papers.arxiv_2312_01368.nonvacuity_hypercube_hwi`.
  - Lines 236–238 (Remark 3.2): `Papers.arxiv_2312_01368.hypercubeW1_prod`.

## Formalization Notes

* In `main.tex` line 211, the text states that `W_1^2 \le N I` implies `I \ge 4 W_1`
  `"when I/N is not too large"`. Since `W_1 \le \sqrt{N I}` yields `4 W_1 \le I` when
  `16 N I \le I^2`, i.e., `16 * N ≤ I`, the admissible regime is when `I / N` is not too small
  (`erratum_transport_info_small_ratio` gives a counterexample for small `I / N`).
-/

public section

namespace Papers.arxiv_2312_01368

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

/-! ### Part 1: Hamming Metric and `W_1` Wasserstein Distance on `Fin N → Bool` -/

/-- Scoped metric space structure on `Fin N → Bool` induced by the Hamming distance
`hammingDist x y`. -/
scoped instance instMetricSpaceHypercube (N : ℕ) : MetricSpace (Fin N → Bool) :=
  MetricSpace.ofDistTopology
    (fun x y ↦ (hammingDist x y : ℝ))
    (fun _ ↦ by simp)
    (fun x y ↦ by exact_mod_cast hammingDist_comm x y)
    (fun x y z ↦ by exact_mod_cast hammingDist_triangle x y z)
    (fun s ↦ ⟨fun _ x hx ↦ ⟨1, zero_lt_one, fun y hy ↦ by
      have h0 : hammingDist x y = 0 := Nat.lt_one_iff.mp (by exact_mod_cast hy)
      rwa [← hammingDist_eq_zero.mp h0]⟩, fun _ ↦ isOpen_discrete s⟩)
    (fun {x y} h ↦ hammingDist_eq_zero.mp (Nat.cast_eq_zero.mp h))

/-- `dist x y` under `instMetricSpaceHypercube` equals `(hammingDist x y : ℝ)`. -/
@[simp]
theorem hypercube_dist_eq (N : ℕ) (x y : Fin N → Bool) :
    dist x y = (hammingDist x y : ℝ) :=
  rfl

/-- `edist x y` under `instMetricSpaceHypercube` equals `ENNReal.ofReal (hammingDist x y : ℝ)`. -/
@[simp]
theorem hypercube_edist_eq (N : ℕ) (x y : Fin N → Bool) :
    edist x y = ENNReal.ofReal (hammingDist x y : ℝ) := by
  rw [edist_dist, hypercube_dist_eq]

/-- The `L^1` Wasserstein distance `W_1(ν, μ)` on `Fin N → Bool` with respect to the Hamming
distance. -/
@[expose] noncomputable def hypercubeW1 (N : ℕ) (ν μ : Measure (Fin N → Bool)) : ℝ :=
  (TauCeti.wassersteinEDist 1 ν μ).toReal

/-- Definitional unfolding of `hypercubeW1`. -/
theorem hypercubeW1_def (N : ℕ) (ν μ : Measure (Fin N → Bool)) :
    hypercubeW1 N ν μ = (TauCeti.wassersteinEDist 1 ν μ).toReal :=
  rfl

/-- `hypercubeW1 N ν μ` is always nonnegative. -/
theorem hypercubeW1_nonneg (N : ℕ) (ν μ : Measure (Fin N → Bool)) :
    0 ≤ hypercubeW1 N ν μ :=
  ENNReal.toReal_nonneg

/-- `hypercubeW1 N ν ν = 0` for any measure `ν`. -/
@[simp]
theorem hypercubeW1_self (N : ℕ) (ν : Measure (Fin N → Bool)) :
    hypercubeW1 N ν ν = 0 := by
  simp [hypercubeW1_def, TauCeti.wassersteinEDist_self]

/-- Symmetry of `hypercubeW1`. -/
theorem hypercubeW1_comm (N : ℕ) (ν μ : Measure (Fin N → Bool)) :
    hypercubeW1 N ν μ = hypercubeW1 N μ ν := by
  rw [hypercubeW1_def, hypercubeW1_def,
    TauCeti.wassersteinEDist_comm (hd := Measurable.of_discrete)]

private lemma eLpNorm_one_hamming_eq_ofReal_integral {N : ℕ}
    {π : Measure ((Fin N → Bool) × (Fin N → Bool))} [IsFiniteMeasure π] :
    eLpNorm (fun z : (Fin N → Bool) × (Fin N → Bool) ↦ edist z.1 z.2) 1 π =
      ENNReal.ofReal (∫ z : (Fin N → Bool) × (Fin N → Bool), (hammingDist z.1 z.2 : ℝ) ∂π) := by
  rw [eLpNorm_one_eq_lintegral_eNorm Measurable.of_discrete.aestronglyMeasurable]
  simp only [eNorm_eq_self, hypercube_edist_eq]
  exact (ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
    (.of_forall fun _ ↦ Nat.cast_nonneg _)).symm

private lemma eLpNorm_one_hamming_ne_top {N : ℕ}
    {π : Measure ((Fin N → Bool) × (Fin N → Bool))} [IsFiniteMeasure π] :
    eLpNorm (fun z : (Fin N → Bool) × (Fin N → Bool) ↦ edist z.1 z.2) 1 π ≠ ∞ := by
  rw [eLpNorm_one_hamming_eq_ofReal_integral]; exact ENNReal.ofReal_ne_top

private lemma toReal_eLpNorm_one_hamming_eq_integral {N : ℕ}
    {π : Measure ((Fin N → Bool) × (Fin N → Bool))} [IsFiniteMeasure π] :
    (eLpNorm (fun z : (Fin N → Bool) × (Fin N → Bool) ↦ edist z.1 z.2) 1 π).toReal =
      ∫ z : (Fin N → Bool) × (Fin N → Bool), (hammingDist z.1 z.2 : ℝ) ∂π := by
  rw [eLpNorm_one_hamming_eq_ofReal_integral,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Nat.cast_nonneg _)]

private lemma wassersteinEDist_one_ne_top_of_isCoupling {N : ℕ}
    {ν μ : Measure (Fin N → Bool)} {π : Measure ((Fin N → Bool) × (Fin N → Bool))}
    (hπ : TauCeti.IsCoupling π ν μ) [IsFiniteMeasure π] :
    TauCeti.wassersteinEDist 1 ν μ ≠ ∞ :=
  ne_top_of_le_ne_top eLpNorm_one_hamming_ne_top (TauCeti.wassersteinEDist_le hπ 1)

/-- Any finite coupling `π` of `ν` and `μ` bounds `hypercubeW1 N ν μ` from above by its expected
Hamming distance. -/
theorem hypercubeW1_le_integral_of_isCoupling {N : ℕ}
    {ν μ : Measure (Fin N → Bool)} {π : Measure ((Fin N → Bool) × (Fin N → Bool))}
    (hπ : TauCeti.IsCoupling π ν μ) [IsFiniteMeasure π] :
    hypercubeW1 N ν μ ≤ ∫ z, (hammingDist z.1 z.2 : ℝ) ∂π := by
  rw [hypercubeW1_def, ← toReal_eLpNorm_one_hamming_eq_integral]
  exact ENNReal.toReal_mono eLpNorm_one_hamming_ne_top (TauCeti.wassersteinEDist_le hπ 1)

/-- Separation of probability measures on `Fin N → Bool`: `W_1(ν, μ) = 0 ↔ ν = μ`. -/
theorem hypercubeW1_eq_zero_iff (N : ℕ) (ν μ : Measure (Fin N → Bool))
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    hypercubeW1 N ν μ = 0 ↔ ν = μ := by
  refine ⟨fun h0 ↦ ?_, fun hEq ↦ by subst hEq; simp⟩
  have hne := wassersteinEDist_one_ne_top_of_isCoupling (TauCeti.isCoupling_prod ν μ)
  have hW0 : TauCeti.wassersteinEDist 1 ν μ = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right hne
  exact (TauCeti.wassersteinEDist_eq_zero_iff one_ne_zero ENNReal.one_ne_top ν μ).mp hW0

/-- Existence of an optimal coupling attaining `hypercubeW1 N ν μ` for probability measures. -/
theorem exists_isCoupling_integral_eq_hypercubeW1 (N : ℕ) (ν μ : Measure (Fin N → Bool))
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    ∃ π, TauCeti.IsCoupling π ν μ ∧ ∫ z, (hammingDist z.1 z.2 : ℝ) ∂π = hypercubeW1 N ν μ := by
  obtain ⟨π, hπ, hopt⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    (p := 1) one_ne_zero ENNReal.one_ne_top ν μ ⟨ν.prod μ, TauCeti.isCoupling_prod ν μ⟩
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  refine ⟨π, hπ, ?_⟩
  rw [hypercubeW1_def, ← hopt, toReal_eLpNorm_one_hamming_eq_integral]

private lemma hammingDist_append {M N : ℕ} (x₁ y₁ : Fin M → Bool) (x₂ y₂ : Fin N → Bool) :
    hammingDist (Fin.append x₁ x₂) (Fin.append y₁ y₂) = hammingDist x₁ y₁ + hammingDist x₂ y₂ := by
  simp only [hammingDist, Finset.card_filter, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

private lemma hammingDist_split {M N : ℕ} (z w : Fin (M + N) → Bool) :
    hammingDist z w =
      hammingDist (fun i ↦ z (Fin.castAdd N i)) (fun i ↦ w (Fin.castAdd N i)) +
        hammingDist (fun j ↦ z (Fin.natAdd M j)) (fun j ↦ w (Fin.natAdd M j)) := by
  have hz : Fin.append (fun i ↦ z (Fin.castAdd N i)) (fun j ↦ z (Fin.natAdd M j)) = z := by
    ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
  have hw : Fin.append (fun i ↦ w (Fin.castAdd N i)) (fun j ↦ w (Fin.natAdd M j)) = w := by
    ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
  rw [← hammingDist_append, hz, hw]

private lemma map_castAdd_hypercubeProdMeasure {M N : ℕ}
    (ν₁ : Measure (Fin M → Bool)) (ν₂ : Measure (Fin N → Bool)) [IsProbabilityMeasure ν₂] :
    (hypercubeProdMeasure M N ν₁ ν₂).map (fun x ↦ fun i ↦ x (Fin.castAdd N i)) = ν₁ := by
  rw [hypercubeProdMeasure_def, Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
  have hcomp :
      (fun x : Fin (M + N) → Bool ↦ fun i ↦ x (Fin.castAdd N i)) ∘
        (fun p : (Fin M → Bool) × (Fin N → Bool) ↦ Fin.append p.1 p.2) = Prod.fst := by
    ext p i; simp
  rw [hcomp, ← Measure.fst, Measure.fst_prod]

private lemma map_natAdd_hypercubeProdMeasure {M N : ℕ}
    (ν₁ : Measure (Fin M → Bool)) (ν₂ : Measure (Fin N → Bool)) [IsProbabilityMeasure ν₁] :
    (hypercubeProdMeasure M N ν₁ ν₂).map (fun x ↦ fun j ↦ x (Fin.natAdd M j)) = ν₂ := by
  rw [hypercubeProdMeasure_def, Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
  have hcomp :
      (fun x : Fin (M + N) → Bool ↦ fun j ↦ x (Fin.natAdd M j)) ∘
        (fun p : (Fin M → Bool) × (Fin N → Bool) ↦ Fin.append p.1 p.2) = Prod.snd := by
    ext p j; simp
  rw [hcomp, ← Measure.snd, Measure.snd_prod]

private lemma isCoupling_map_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {π : Measure (α × α)} {ν μ : Measure α} (hπ : TauCeti.IsCoupling π ν μ)
    {f : α → β} (hf : Measurable f) :
    TauCeti.IsCoupling (π.map (Prod.map f f)) (ν.map f) (μ.map f) := by
  refine ⟨?_, ?_⟩
  · rw [Measure.fst, Measure.map_map measurable_fst (hf.prodMap hf)]
    have hcomp : Prod.fst ∘ Prod.map f f = f ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map hf measurable_fst, ← Measure.fst, hπ.fst_eq]
  · rw [Measure.snd, Measure.map_map measurable_snd (hf.prodMap hf)]
    have hcomp : Prod.snd ∘ Prod.map f f = f ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map hf measurable_snd, ← Measure.snd, hπ.snd_eq]

/-- Additivity of `W_1` on product measures (`main.tex`, Remark 3.2, lines 236–238):
`W_1(ν₁ ⊗ ν₂, μ₁ ⊗ μ₂) = W_1(ν₁, μ₁) + W_1(ν₂, μ₂)`. -/
theorem hypercubeW1_prod (M N : ℕ)
    (ν₁ μ₁ : Measure (Fin M → Bool)) (ν₂ μ₂ : Measure (Fin N → Bool))
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure ν₂] [IsProbabilityMeasure μ₂] :
    hypercubeW1 (M + N) (hypercubeProdMeasure M N ν₁ ν₂) (hypercubeProdMeasure M N μ₁ μ₂) =
      hypercubeW1 M ν₁ μ₁ + hypercubeW1 N ν₂ μ₂ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨π₁, hπ₁, hopt₁⟩ := exists_isCoupling_integral_eq_hypercubeW1 M ν₁ μ₁
    obtain ⟨π₂, hπ₂, hopt₂⟩ := exists_isCoupling_integral_eq_hypercubeW1 N ν₂ μ₂
    have : IsProbabilityMeasure π₁ := hπ₁.isProbabilityMeasure
    have : IsProbabilityMeasure π₂ := hπ₂.isProbabilityMeasure
    let glue : ((Fin M → Bool) × (Fin M → Bool)) × ((Fin N → Bool) × (Fin N → Bool)) →
        (Fin (M + N) → Bool) × (Fin (M + N) → Bool) :=
      fun p ↦ (Fin.append p.1.1 p.2.1, Fin.append p.1.2 p.2.2)
    let π := (π₁.prod π₂).map glue
    have hπ : TauCeti.IsCoupling π
        (hypercubeProdMeasure M N ν₁ ν₂) (hypercubeProdMeasure M N μ₁ μ₂) := by
      refine ⟨?_, ?_⟩
      · dsimp only [π]
        rw [Measure.fst, Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
        have hcomp : Prod.fst ∘ glue =
            (fun q : (Fin M → Bool) × (Fin N → Bool) ↦ Fin.append q.1 q.2) ∘
              Prod.map Prod.fst Prod.fst := rfl
        rw [hcomp, ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _),
          ← Measure.map_prod_map _ _ (measurable_of_finite _) (measurable_of_finite _),
          ← Measure.fst, ← Measure.fst, hπ₁.fst_eq, hπ₂.fst_eq, hypercubeProdMeasure_def]
      · dsimp only [π]
        rw [Measure.snd, Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
        have hcomp : Prod.snd ∘ glue =
            (fun q : (Fin M → Bool) × (Fin N → Bool) ↦ Fin.append q.1 q.2) ∘
              Prod.map Prod.snd Prod.snd := rfl
        rw [hcomp, ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _),
          ← Measure.map_prod_map _ _ (measurable_of_finite _) (measurable_of_finite _),
          ← Measure.snd, ← Measure.snd, hπ₁.snd_eq, hπ₂.snd_eq, hypercubeProdMeasure_def]
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    calc
      hypercubeW1 (M + N) (hypercubeProdMeasure M N ν₁ ν₂) (hypercubeProdMeasure M N μ₁ μ₂) ≤
          ∫ z, (hammingDist z.1 z.2 : ℝ) ∂π :=
        hypercubeW1_le_integral_of_isCoupling hπ
      _ = ∫ p, ((hammingDist p.1.1 p.1.2 : ℝ) + (hammingDist p.2.1 p.2.2 : ℝ)) ∂(π₁.prod π₂) := by
        rw [integral_map (measurable_of_finite _).aemeasurable
          (Measurable.of_discrete.aestronglyMeasurable)]
        refine integral_congr_ae (.of_forall fun p ↦ ?_)
        simp only [glue, hammingDist_append, Nat.cast_add]
      _ = (∫ p, (hammingDist p.1.1 p.1.2 : ℝ) ∂(π₁.prod π₂)) +
            ∫ p, (hammingDist p.2.1 p.2.2 : ℝ) ∂(π₁.prod π₂) :=
        integral_add Integrable.of_finite Integrable.of_finite
      _ = (∫ x, (hammingDist x.1 x.2 : ℝ) ∂π₁) + ∫ y, (hammingDist y.1 y.2 : ℝ) ∂π₂ := by
        have h1 : (∫ p, (hammingDist p.1.1 p.1.2 : ℝ) ∂(π₁.prod π₂)) =
            ∫ x, (hammingDist x.1 x.2 : ℝ) ∂((π₁.prod π₂).map Prod.fst) :=
          (integral_map (measurable_of_finite _).aemeasurable
            (Measurable.of_discrete (f := fun x : (Fin M → Bool) × (Fin M → Bool) ↦
              (hammingDist x.1 x.2 : ℝ))).aestronglyMeasurable).symm
        have h2 : (∫ p, (hammingDist p.2.1 p.2.2 : ℝ) ∂(π₁.prod π₂)) =
            ∫ y, (hammingDist y.1 y.2 : ℝ) ∂((π₁.prod π₂).map Prod.snd) :=
          (integral_map (measurable_of_finite _).aemeasurable
            (Measurable.of_discrete (f := fun y : (Fin N → Bool) × (Fin N → Bool) ↦
              (hammingDist y.1 y.2 : ℝ))).aestronglyMeasurable).symm
        rw [h1, h2, ← Measure.fst, ← Measure.snd, Measure.fst_prod, Measure.snd_prod]
      _ = hypercubeW1 M ν₁ μ₁ + hypercubeW1 N ν₂ μ₂ := by rw [hopt₁, hopt₂]
  · obtain ⟨π, hπ, hopt⟩ := exists_isCoupling_integral_eq_hypercubeW1 (M + N)
      (hypercubeProdMeasure M N ν₁ ν₂) (hypercubeProdMeasure M N μ₁ μ₂)
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    let f₁ : (Fin (M + N) → Bool) → (Fin M → Bool) := fun x i ↦ x (Fin.castAdd N i)
    let f₂ : (Fin (M + N) → Bool) → (Fin N → Bool) := fun x j ↦ x (Fin.natAdd M j)
    let proj₁ := Prod.map f₁ f₁
    let proj₂ := Prod.map f₂ f₂
    have hπ₁ : TauCeti.IsCoupling (π.map proj₁) ν₁ μ₁ := by
      simpa [proj₁, f₁, map_castAdd_hypercubeProdMeasure] using
        isCoupling_map_prod hπ (measurable_of_finite f₁)
    have hπ₂ : TauCeti.IsCoupling (π.map proj₂) ν₂ μ₂ := by
      simpa [proj₂, f₂, map_natAdd_hypercubeProdMeasure] using
        isCoupling_map_prod hπ (measurable_of_finite f₂)
    have : IsProbabilityMeasure (π.map proj₁) := hπ₁.isProbabilityMeasure
    have : IsProbabilityMeasure (π.map proj₂) := hπ₂.isProbabilityMeasure
    calc
      hypercubeW1 M ν₁ μ₁ + hypercubeW1 N ν₂ μ₂ ≤
          (∫ w, (hammingDist w.1 w.2 : ℝ) ∂(π.map proj₁)) +
            ∫ w, (hammingDist w.1 w.2 : ℝ) ∂(π.map proj₂) :=
        add_le_add (hypercubeW1_le_integral_of_isCoupling hπ₁)
          (hypercubeW1_le_integral_of_isCoupling hπ₂)
      _ = (∫ z, (hammingDist (proj₁ z).1 (proj₁ z).2 : ℝ) ∂π) +
            ∫ z, (hammingDist (proj₂ z).1 (proj₂ z).2 : ℝ) ∂π := by
        rw [integral_map (measurable_of_finite _).aemeasurable
              (Measurable.of_discrete.aestronglyMeasurable),
            integral_map (measurable_of_finite _).aemeasurable
              (Measurable.of_discrete.aestronglyMeasurable)]
      _ = ∫ z, ((hammingDist (proj₁ z).1 (proj₁ z).2 : ℝ) +
            (hammingDist (proj₂ z).1 (proj₂ z).2 : ℝ)) ∂π :=
        (integral_add Integrable.of_finite Integrable.of_finite).symm
      _ = ∫ z, (hammingDist z.1 z.2 : ℝ) ∂π := by
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        simp only [proj₁, proj₂, f₁, f₂, Prod.map_fst, Prod.map_snd,
          ← Nat.cast_add, ← hammingDist_split]
      _ = hypercubeW1 (M + N) (hypercubeProdMeasure M N ν₁ ν₂)
            (hypercubeProdMeasure M N μ₁ μ₂) := hopt

/-! ### Part 2: Bernoulli KL Function `\varphi(t)` and Synchronous Coordinate Coupling -/

/-- Bernoulli relative entropy rate function
`\varphi(t) = e^{-2t} \log((1 + e^{-2t}) / (1 - e^{-2t}))` (`main.tex` line 225). -/
@[expose] noncomputable def hypercubePhi (t : ℝ) : ℝ :=
  Real.exp (-2 * t) * Real.log ((1 + Real.exp (-2 * t)) / (1 - Real.exp (-2 * t)))

/-- Definitional unfolding of `hypercubePhi`. -/
theorem hypercubePhi_def (t : ℝ) :
    hypercubePhi t =
      Real.exp (-2 * t) * Real.log ((1 + Real.exp (-2 * t)) / (1 - Real.exp (-2 * t))) :=
  rfl

/-- Strict positivity `0 < \varphi(t)` for `0 < t`. -/
theorem hypercubePhi_pos {t : ℝ} (ht : 0 < t) : 0 < hypercubePhi t := by
  set u := Real.exp (-2 * t)
  have hu0 : 0 < u := Real.exp_pos _
  have hu1 : u < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgt : 1 < (1 + u) / (1 - u) := (one_lt_div (by linarith)).mpr (by linarith)
  rw [hypercubePhi_def]
  exact mul_pos hu0 (Real.log_pos hgt)

/-- Upper bound `\varphi(t) \le 2 / (1 - e^{-2t}) - 2` for `0 < t` (`main.tex` line 234). -/
theorem hypercubePhi_le {t : ℝ} (ht : 0 < t) :
    hypercubePhi t ≤ 2 / (1 - Real.exp (-2 * t)) - 2 := by
  set u := Real.exp (-2 * t)
  have hu0 : 0 < u := Real.exp_pos _
  have hu1 : u < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpos : 0 < (1 + u) / (1 - u) := div_pos (by linarith) (by linarith)
  have hlog : Real.log ((1 + u) / (1 - u)) ≤ 2 * u / (1 - u) := by
    refine (Real.log_le_sub_one_of_pos hpos).trans_eq ?_
    have hne : 1 - u ≠ 0 := by linarith
    field_simp
    ring
  rw [hypercubePhi_def]
  calc
    u * Real.log ((1 + u) / (1 - u)) ≤ u * (2 * u / (1 - u)) :=
      mul_le_mul_of_nonneg_left hlog hu0.le
    _ ≤ 2 / (1 - u) - 2 := by
      rw [← sub_nonneg]
      have hne : 1 - u ≠ 0 := by linarith
      have hident : 2 / (1 - u) - 2 - u * (2 * u / (1 - u)) = 2 * u * (1 - u) / (1 - u) := by
        field_simp
        ring
      rw [hident]
      exact div_nonneg (by nlinarith) (by linarith)

private lemma hypercubeFlow_dirac_real_singleton (N : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (x y : Fin N → Bool) :
    (hypercubeFlow N t (Measure.dirac x)).real {y} = hypercubeTransProb N t x y := by
  rw [hypercubeFlow_real_singleton N ht (Measure.dirac x) y]
  have hdirac : ∀ w : Fin N → Bool, (Measure.dirac x).real {w} = if w = x then 1 else 0 := by
    intro w
    rw [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton w)]
    by_cases h : w = x <;> simp [h]
  simp only [hdirac, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma one_dim_step_kl_eq {t : ℝ} (ht : 0 < t) (b₁ b₂ : Bool) :
    ∑ b : Bool, hypercubeStepProb t b₁ b *
        Real.log (hypercubeStepProb t b₁ b / hypercubeStepProb t b₂ b) =
      if b₁ = b₂ then 0 else hypercubePhi t := by
  set u := Real.exp (-2 * t)
  have hu0 : 0 < u := Real.exp_pos _
  have hu1 : u < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1pu : 0 < (1 + u) / 2 := by linarith
  have h1mu : 0 < (1 - u) / 2 := by linarith
  have hratio : ((1 + u) / 2) / ((1 - u) / 2) = (1 + u) / (1 - u) := by
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    field_simp
  have hinv_ratio : ((1 - u) / 2) / ((1 + u) / 2) = ((1 + u) / (1 - u))⁻¹ := by
    rw [← hratio, inv_div]
  rw [Fintype.sum_bool]
  cases b₁ <;> cases b₂ <;>
    simp only [hypercubeStepProb_def, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte,
      div_self h1pu.ne', div_self h1mu.ne', Real.log_one, mul_zero, add_zero, hratio, hinv_ratio,
      Real.log_inv, hypercubePhi_def, u] <;> ring

private def coordRemoveEquiv {N : ℕ} (i : Fin N) :
    (Fin N → Bool) ≃ Bool × ({j : Fin N // j ≠ i} → Bool) where
  toFun z := (z i, fun j ↦ z j.1)
  invFun p k := if hk : k = i then p.1 else p.2 ⟨k, hk⟩
  left_inv z := by ext k; by_cases hk : k = i <;> simp [hk]
  right_inv p := by
    ext k
    · simp
    · simp [k.2]

private lemma hypercubeFlow_dirac_absolutelyContinuous (N : ℕ) {t : ℝ} (ht : 0 < t)
    (x y : Fin N → Bool) :
    hypercubeFlow N t (Measure.dirac x) ≪ hypercubeFlow N t (Measure.dirac y) := by
  have : IsProbabilityMeasure (hypercubeFlow N t (Measure.dirac y)) :=
    isProbabilityMeasure_hypercubeFlow N ht.le (Measure.dirac y)
  intro s hs
  have hempty : s = ∅ := by
    ext z
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hz
    have hle : (hypercubeFlow N t (Measure.dirac y)).real {z} ≤
        (hypercubeFlow N t (Measure.dirac y)).real s :=
      measureReal_mono (Set.singleton_subset_iff.mpr hz)
    have hs0 : (hypercubeFlow N t (Measure.dirac y)).real s = 0 := by
      simp [Measure.real, hs]
    rw [hs0, hypercubeFlow_dirac_real_singleton N ht.le] at hle
    exact not_le_of_gt (hypercubeTransProb_pos N ht y z) hle
  simp [hempty]

/-- Exact KL divergence between time-`t` hypercube flows started from deterministic vertices `x`
and `y` (`main.tex` line 225): `H(X_t | Y_t) = d(x, y) \varphi(t)`. -/
theorem toReal_klDiv_hypercubeFlow_dirac_eq (N : ℕ) {t : ℝ} (ht : 0 < t)
    (x y : Fin N → Bool) :
    (InformationTheory.klDiv (hypercubeFlow N t (Measure.dirac x))
      (hypercubeFlow N t (Measure.dirac y))).toReal =
      (hammingDist x y : ℝ) * hypercubePhi t := by
  have : IsProbabilityMeasure (hypercubeFlow N t (Measure.dirac x)) :=
    isProbabilityMeasure_hypercubeFlow N ht.le (Measure.dirac x)
  have : IsProbabilityMeasure (hypercubeFlow N t (Measure.dirac y)) :=
    isProbabilityMeasure_hypercubeFlow N ht.le (Measure.dirac y)
  have hac := hypercubeFlow_dirac_absolutelyContinuous N ht x y
  have hy_ne_zero : ∀ z : Fin N → Bool, hypercubeFlow N t (Measure.dirac y) {z} ≠ 0 := by
    intro z h0
    have hreal : (hypercubeFlow N t (Measure.dirac y)).real {z} = 0 := by
      simp [Measure.real, h0]
    rw [hypercubeFlow_dirac_real_singleton N ht.le] at hreal
    exact (hypercubeTransProb_pos N ht y z).ne' hreal
  rw [InformationTheory.toReal_klDiv_of_measure_eq hac (by simp),
    MeasureTheory.integral_fintype Integrable.of_finite]
  have hterm : ∀ z : Fin N → Bool,
      (hypercubeFlow N t (Measure.dirac x)).real {z} •
        MeasureTheory.llr (hypercubeFlow N t (Measure.dirac x))
          (hypercubeFlow N t (Measure.dirac y)) z =
      hypercubeTransProb N t x z *
        ∑ i : Fin N,
          Real.log (hypercubeStepProb t (x i) (z i) / hypercubeStepProb t (y i) (z i)) := by
    intro z
    rw [smul_eq_mul, MeasureTheory.Measure.llr_eq_log_real_div_real_singleton
      (hypercubeFlow N t (Measure.dirac x)) (hypercubeFlow N t (Measure.dirac y)) z
      (hy_ne_zero z) (measure_ne_top _ _),
      hypercubeFlow_dirac_real_singleton N ht.le, hypercubeFlow_dirac_real_singleton N ht.le]
    congr 1
    rw [hypercubeTransProb_def, hypercubeTransProb_def, ← Finset.prod_div_distrib,
      Real.log_prod fun i _ ↦
        (div_pos (hypercubeStepProb_pos ht (x i) (z i))
          (hypercubeStepProb_pos ht (y i) (z i))).ne']
  simp_rw [hterm, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcoord : ∀ i : Fin N,
      (∑ z : Fin N → Bool, hypercubeTransProb N t x z *
        Real.log (hypercubeStepProb t (x i) (z i) / hypercubeStepProb t (y i) (z i))) =
      if x i = y i then 0 else hypercubePhi t := by
    intro i
    rw [← Equiv.sum_comp (coordRemoveEquiv i).symm, Fintype.sum_prod_type]
    have hsplit : ∀ (b : Bool) (w : {j : Fin N // j ≠ i} → Bool),
        hypercubeTransProb N t x ((coordRemoveEquiv i).symm (b, w)) *
          Real.log (hypercubeStepProb t (x i) (((coordRemoveEquiv i).symm (b, w)) i) /
            hypercubeStepProb t (y i) (((coordRemoveEquiv i).symm (b, w)) i)) =
        (hypercubeStepProb t (x i) b *
          Real.log (hypercubeStepProb t (x i) b / hypercubeStepProb t (y i) b)) *
          ∏ j : {j : Fin N // j ≠ i}, hypercubeStepProb t (x j.1) (w j) := by
      intro b w
      have hi_apply : ((coordRemoveEquiv i).symm (b, w)) i = b := by simp [coordRemoveEquiv]
      rw [hi_apply, hypercubeTransProb_def,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hi_apply]
      have herase : ∏ j ∈ Finset.univ.erase i,
          hypercubeStepProb t (x j) (((coordRemoveEquiv i).symm (b, w)) j) =
          ∏ j : {j : Fin N // j ≠ i}, hypercubeStepProb t (x j.1) (w j) := by
        refine Finset.prod_bij (fun (j : Fin N) (hj : j ∈ Finset.univ.erase i) ↦
            (⟨j, Finset.ne_of_mem_erase hj⟩ : {j : Fin N // j ≠ i})) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ _ j₂ _ h; exact Subtype.mk.inj h
        · intro j _; exact ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩
        · intro j hj
          simp [coordRemoveEquiv, Finset.ne_of_mem_erase hj]
      rw [herase]
      ring
    simp_rw [hsplit, ← Finset.mul_sum]
    have hprod_sum : (∑ w : {j : Fin N // j ≠ i} → Bool,
        ∏ j : {j : Fin N // j ≠ i}, hypercubeStepProb t (x j.1) (w j)) = 1 := by
      rw [← Fintype.prod_sum]
      simp_rw [sum_hypercubeStepProb_right, Finset.prod_const_one]
    simp_rw [hprod_sum, mul_one]
    exact one_dim_step_kl_eq ht (x i) (y i)
  simp_rw [hcoord, hammingDist, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : x i = y i <;> simp [h]

private lemma ext_of_real_singleton {α : Type*} [MeasurableSpace α] [Countable α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ x : α, μ.real {x} = ν.real {x}) : μ = ν := by
  refine Measure.ext_of_singleton fun x ↦ ?_
  have h1 := congrArg ENNReal.ofReal (h x)
  simp only [Measure.real] at h1
  rwa [ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)] at h1

private lemma finset_sum_nnreal_smul_real_singleton {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (w : ι → ℝ≥0) (μ : ι → Measure α) [∀ i, IsFiniteMeasure (μ i)] (y : α) :
    (∑ i ∈ s, w i • μ i).real {y} = ∑ i ∈ s, (w i : ℝ) * (μ i).real {y} := by
  classical
  have hne : ∀ t : Finset ι, (∑ i ∈ t, w i • μ i) {y} ≠ ∞ := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha iht =>
      rw [Finset.sum_insert ha, add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul]
      exact ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _), iht⟩
  induction s using Finset.induction_on with
  | empty => simp [Measure.real]
  | @insert a s ha ih =>
    have ha_ne : (w a • μ a) {y} ≠ ∞ := by
      rw [smul_apply, ENNReal.smul_def, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
    rw [Finset.sum_insert ha, Measure.real, add_apply, ENNReal.toReal_add ha_ne (hne s),
      smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
      ← Measure.real, ← Measure.real, ih, Finset.sum_insert ha]

private lemma prod_fst_real_singleton {α β : Type*} [Finite α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (π : Measure (α × β)) [IsFiniteMeasure π] (a : α) :
    π.fst.real {a} = ∑ b : β, π.real {(a, b)} := by
  classical
  rw [Measure.fst, Measure.real,
    Measure.map_apply (measurable_of_finite _) (measurableSet_singleton a)]
  have hpre : (Prod.fst ⁻¹' ({a} : Set α)) =
      ⋃ b ∈ (Finset.univ : Finset β), ({(a, b)} : Set _) := by
    ext ⟨u, v⟩; simp [eq_comm]
  rw [hpre, measure_biUnion_finset
    (fun b₁ _ b₂ _ hne ↦ Set.disjoint_singleton.mpr (by simp [hne]))
    (fun _ _ ↦ measurableSet_singleton _), ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  rfl

private lemma prod_snd_real_singleton {α β : Type*} [Fintype α] [Finite β]
    [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (π : Measure (α × β)) [IsFiniteMeasure π] (b : β) :
    π.snd.real {b} = ∑ a : α, π.real {(a, b)} := by
  classical
  rw [Measure.snd, Measure.real,
    Measure.map_apply (measurable_of_finite _) (measurableSet_singleton b)]
  have hpre : (Prod.snd ⁻¹' ({b} : Set β)) =
      ⋃ a ∈ (Finset.univ : Finset α), ({(a, b)} : Set _) := by
    ext ⟨u, v⟩; simp [eq_comm]
  rw [hpre, measure_biUnion_finset
    (fun a₁ _ a₂ _ hne ↦ Set.disjoint_singleton.mpr (by simp [hne]))
    (fun _ _ ↦ measurableSet_singleton _), ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  rfl

/-- Synchronous coupling bound along the hypercube flow (`main.tex` lines 227–230):
`H(ν_t | μ) ≤ \varphi(t) W_1(ν, μ)` for all `0 < t`. -/
theorem toReal_klDiv_hypercubeFlow_le_mul_hypercubeW1 (N : ℕ) (ν : Measure (Fin N → Bool))
    [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 < t) :
    (InformationTheory.klDiv (hypercubeFlow N t ν) (hypercubeUniformMeasure N)).toReal ≤
      hypercubePhi t * hypercubeW1 N ν (hypercubeUniformMeasure N) := by
  obtain ⟨π, hπ, hopt⟩ := exists_isCoupling_integral_eq_hypercubeW1 N ν (hypercubeUniformMeasure N)
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have : IsProbabilityMeasure (hypercubeFlow N t ν) :=
    isProbabilityMeasure_hypercubeFlow N ht.le ν
  have : IsProbabilityMeasure (hypercubeFlow N t (hypercubeUniformMeasure N)) :=
    isProbabilityMeasure_hypercubeFlow N ht.le (hypercubeUniformMeasure N)
  let w : (Fin N → Bool) × (Fin N → Bool) → ℝ≥0 := fun z ↦ ⟨π.real {z}, measureReal_nonneg⟩
  have hw_sum : ∑ z : (Fin N → Bool) × (Fin N → Bool), w z = 1 := by
    ext
    rw [NNReal.coe_sum, NNReal.coe_one]
    change ∑ z : (Fin N → Bool) × (Fin N → Bool), π.real {z} = 1
    simp only [Measure.real]
    rw [← ENNReal.toReal_sum (fun z _ ↦ measure_ne_top π {z}), sum_measure_singleton,
      Finset.coe_univ, measure_univ, ENNReal.toReal_one]
  have : ∀ z : (Fin N → Bool) × (Fin N → Bool),
      IsProbabilityMeasure (hypercubeFlow N t (Measure.dirac z.1)) :=
    fun z ↦ isProbabilityMeasure_hypercubeFlow N ht.le (Measure.dirac z.1)
  have : ∀ z : (Fin N → Bool) × (Fin N → Bool),
      IsProbabilityMeasure (hypercubeFlow N t (Measure.dirac z.2)) :=
    fun z ↦ isProbabilityMeasure_hypercubeFlow N ht.le (Measure.dirac z.2)
  have hflow_ν : hypercubeFlow N t ν =
      ∑ z : (Fin N → Bool) × (Fin N → Bool), w z • hypercubeFlow N t (Measure.dirac z.1) := by
    refine ext_of_real_singleton fun y ↦ ?_
    rw [finset_sum_nnreal_smul_real_singleton, hypercubeFlow_real_singleton N ht.le ν y,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hmarg : ν.real {x} = ∑ b : Fin N → Bool, π.real {(x, b)} := by
      rw [← hπ.fst_eq, prod_fst_real_singleton]
    rw [hmarg, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [w, hypercubeFlow_dirac_real_singleton N ht.le]
    rfl
  have hflow_μ : hypercubeUniformMeasure N =
      ∑ z : (Fin N → Bool) × (Fin N → Bool), w z • hypercubeFlow N t (Measure.dirac z.2) := by
    rw [← hypercubeFlow_uniform N t]
    refine ext_of_real_singleton fun y ↦ ?_
    rw [finset_sum_nnreal_smul_real_singleton,
      hypercubeFlow_real_singleton N ht.le (hypercubeUniformMeasure N) y,
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hmarg : (hypercubeUniformMeasure N).real {b} = ∑ a : Fin N → Bool, π.real {(a, b)} := by
      rw [← hπ.snd_eq, prod_snd_real_singleton]
    rw [hmarg, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [w, hypercubeFlow_dirac_real_singleton N ht.le]
    rfl
  have hcvx : InformationTheory.klDiv (hypercubeFlow N t ν) (hypercubeUniformMeasure N) ≤
      ∑ z : (Fin N → Bool) × (Fin N → Bool),
        (w z : ℝ≥0∞) * InformationTheory.klDiv (hypercubeFlow N t (Measure.dirac z.1))
          (hypercubeFlow N t (Measure.dirac z.2)) := by
    rw [hflow_ν, hflow_μ]
    exact InformationTheory.klDiv_finset_sum_le hw_sum
  have hterm_ne_top : ∀ z : (Fin N → Bool) × (Fin N → Bool),
      (w z : ℝ≥0∞) * InformationTheory.klDiv (hypercubeFlow N t (Measure.dirac z.1))
        (hypercubeFlow N t (Measure.dirac z.2)) ≠ ∞ := fun z ↦
    ENNReal.mul_ne_top ENNReal.coe_ne_top ((InformationTheory.klDiv_ne_top_iff).mpr
      ⟨hypercubeFlow_dirac_absolutelyContinuous N ht z.1 z.2, Integrable.of_finite⟩)
  have hsum_ne_top : (∑ z : (Fin N → Bool) × (Fin N → Bool),
      (w z : ℝ≥0∞) * InformationTheory.klDiv (hypercubeFlow N t (Measure.dirac z.1))
        (hypercubeFlow N t (Measure.dirac z.2))) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun z _ ↦ hterm_ne_top z
  calc
    (InformationTheory.klDiv (hypercubeFlow N t ν) (hypercubeUniformMeasure N)).toReal ≤
        (∑ z : (Fin N → Bool) × (Fin N → Bool),
          (w z : ℝ≥0∞) * InformationTheory.klDiv (hypercubeFlow N t (Measure.dirac z.1))
            (hypercubeFlow N t (Measure.dirac z.2))).toReal :=
      ENNReal.toReal_mono hsum_ne_top hcvx
    _ = ∑ z : (Fin N → Bool) × (Fin N → Bool),
          π.real {z} * ((hammingDist z.1 z.2 : ℝ) * hypercubePhi t) := by
      rw [ENNReal.toReal_sum (fun z _ ↦ hterm_ne_top z)]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal,
        toReal_klDiv_hypercubeFlow_dirac_eq N ht z.1 z.2]
      rfl
    _ = hypercubePhi t * ∑ z : (Fin N → Bool) × (Fin N → Bool),
          π.real {z} * (hammingDist z.1 z.2 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ by ring
    _ = hypercubePhi t * ∫ z, (hammingDist z.1 z.2 : ℝ) ∂π := by
      rw [MeasureTheory.integral_fintype Integrable.of_finite]
      rfl
    _ = hypercubePhi t * hypercubeW1 N ν (hypercubeUniformMeasure N) := by rw [hopt]

/-! ### Part 3: Theorem 3.1 — HWI Inequality for the Discrete Hypercube -/

/-- **Theorem 3.1 (HWI inequality for the discrete hypercube, `main.tex`, lines 203–205)**:
for any strictly positive probability measure `ν` on `Fin N → Bool` satisfying
`I(ν | μ) ≥ 4 W_1(ν, μ)`,
`H(ν | μ) ≤ 2 √(W_1(ν, μ) I(ν | μ)) - 2 W_1(ν, μ)`. -/
theorem hypercube_hwi_inequality (N : ℕ) (ν : Measure (Fin N → Bool))
    [IsProbabilityMeasure ν] (hpos : ∀ x : Fin N → Bool, 0 < ν.real {x})
    (hreg : 4 * hypercubeW1 N ν (hypercubeUniformMeasure N) ≤ hypercubeFisherInfo N ν) :
    (InformationTheory.klDiv ν (hypercubeUniformMeasure N)).toReal ≤
      2 * Real.sqrt (hypercubeW1 N ν (hypercubeUniformMeasure N) * hypercubeFisherInfo N ν) -
        2 * hypercubeW1 N ν (hypercubeUniformMeasure N) := by
  set W := hypercubeW1 N ν (hypercubeUniformMeasure N)
  set I := hypercubeFisherInfo N ν
  have hW0 : 0 ≤ W := hypercubeW1_nonneg N ν (hypercubeUniformMeasure N)
  have hI0 : 0 ≤ I := hypercubeFisherInfo_nonneg N ν hpos
  rcases hW0.eq_or_lt with hW_zero | hW_pos
  · have hν_eq : ν = hypercubeUniformMeasure N :=
      (hypercubeW1_eq_zero_iff N ν (hypercubeUniformMeasure N)).mp hW_zero.symm
    subst hν_eq
    simp [W]
  rcases hreg.eq_or_lt with hEq | hLt
  · calc
      (InformationTheory.klDiv ν (hypercubeUniformMeasure N)).toReal ≤ (1 / 2 : ℝ) * I :=
        hypercube_modified_log_sobolev N ν hpos
      _ = 2 * W := by linarith
      _ = 2 * Real.sqrt ((2 * W) ^ 2) - 2 * W := by
        rw [Real.sqrt_sq (by linarith)]
        ring
      _ = 2 * Real.sqrt (W * I) - 2 * W := by
        congr 2
        rw [← hEq]
        ring
  · have hI_pos : 0 < I := by linarith
    set s := 2 * Real.sqrt (W / I)
    have hs_pos : 0 < s := mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos hW_pos hI_pos))
    have hs_sq : s ^ 2 = 4 * W / I := by
      dsimp [s]
      rw [mul_pow, Real.sq_sqrt (div_nonneg hW0 hI0)]
      ring
    have hs_lt_one : s < 1 := by
      have hsq_lt : s ^ 2 < 1 := by
        rw [hs_sq, div_lt_one hI_pos]
        exact hLt
      nlinarith
    set t := -(1 / 2 : ℝ) * Real.log (1 - s)
    have ht_pos : 0 < t := by
      have hlog_neg : Real.log (1 - s) < 0 := Real.log_neg (by linarith) (by linarith)
      dsimp [t]
      linarith
    have hexp_eq : 1 - Real.exp (-2 * t) = s := by
      have h2t : -2 * t = Real.log (1 - s) := by
        dsimp [t]
        ring
      rw [h2t, Real.exp_log (by linarith)]
      ring
    have hphi_mul : hypercubePhi t * W ≤ (2 / s - 2) * W := by
      refine mul_le_mul_of_nonneg_right ?_ hW0
      exact (hypercubePhi_le ht_pos).trans_eq (by rw [hexp_eq])
    calc
      (InformationTheory.klDiv ν (hypercubeUniformMeasure N)).toReal ≤
          (InformationTheory.klDiv (hypercubeFlow N t ν) (hypercubeUniformMeasure N)).toReal +
            ((1 - Real.exp (-2 * t)) / 2) * I :=
        klDiv_le_klDiv_hypercubeFlow_add_fisherInfo N ν hpos ht_pos.le
      _ ≤ hypercubePhi t * W + (s / 2) * I := by
        rw [hexp_eq]
        gcongr
        exact toReal_klDiv_hypercubeFlow_le_mul_hypercubeW1 N ν ht_pos
      _ ≤ (2 / s - 2) * W + (s / 2) * I := by
        gcongr
      _ = 2 * Real.sqrt (W * I) - 2 * W := by
        have hsqrtW : 0 < Real.sqrt W := Real.sqrt_pos.mpr hW_pos
        have hsqrtI : 0 < Real.sqrt I := Real.sqrt_pos.mpr hI_pos
        have hsqW : Real.sqrt W ^ 2 = W := Real.sq_sqrt hW0
        have hsqI : Real.sqrt I ^ 2 = I := Real.sq_sqrt hI0
        have hs_eq : s = 2 * Real.sqrt W / Real.sqrt I := by
          dsimp [s]
          rw [Real.sqrt_div hW0]
          ring
        rw [Real.sqrt_mul hW0, hs_eq]
        calc
          (2 / (2 * Real.sqrt W / Real.sqrt I) - 2) * W +
              (2 * Real.sqrt W / Real.sqrt I / 2) * I =
              (Real.sqrt I / Real.sqrt W) * (Real.sqrt W ^ 2) +
                (Real.sqrt W / Real.sqrt I) * (Real.sqrt I ^ 2) - 2 * W := by
            rw [hsqW, hsqI]
            field_simp
            ring
          _ = 2 * (Real.sqrt W * Real.sqrt I) - 2 * W := by
            field_simp
            ring

private lemma klDiv_hypercubeUniformMeasure_ne_top (N : ℕ) (ν : Measure (Fin N → Bool))
    [IsProbabilityMeasure ν] :
    InformationTheory.klDiv ν (hypercubeUniformMeasure N) ≠ ⊤ := by
  refine InformationTheory.klDiv_ne_top_iff.mpr ⟨?_, Integrable.of_finite⟩
  refine Measure.AbsolutelyContinuous.mk fun s _ hμs ↦ ?_
  have hsub : ∀ x ∈ s, False := fun x hx ↦ by
    have hpos_x : 0 < (hypercubeUniformMeasure N).real {x} := by
      rw [hypercubeUniformMeasure_real_singleton]; positivity
    have h0 : (hypercubeUniformMeasure N) {x} = 0 :=
      nonpos_iff_eq_zero.mp (hμs ▸ measure_mono (Set.singleton_subset_iff.mpr hx))
    simp [Measure.real, h0] at hpos_x
  simp [Set.eq_empty_iff_forall_notMem.mpr hsub]

/-- Extended-nonnegative Bobkov–Tetali modified log-Sobolev inequality on the discrete hypercube,
valid for all probability measures `ν` without a full-support assumption. -/
theorem hypercube_modified_log_sobolev_ennreal (N : ℕ) (ν : Measure (Fin N → Bool))
    [IsProbabilityMeasure ν] :
    InformationTheory.klDiv ν (hypercubeUniformMeasure N) ≤
      ENNReal.ofReal (1 / 2 : ℝ) * hypercubeFisherInfoENNReal N ν := by
  by_cases hpos : ∀ x : Fin N → Bool, 0 < ν.real {x}
  · rw [← ENNReal.ofReal_toReal (klDiv_hypercubeUniformMeasure_ne_top N ν),
      hypercubeFisherInfoENNReal_of_pos N _ hpos, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hypercube_modified_log_sobolev N ν hpos)
  · have htop : hypercubeFisherInfoENNReal N ν = ⊤ :=
      (hypercubeFisherInfoENNReal_eq_top_iff N ν).mpr (not_forall.mp hpos)
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.2 (by positivity))]
    exact le_top

/-- **Theorem 3.1 (`ℝ≥0∞` form, `main.tex`, lines 203–205)**:
for every probability measure `ν` on `Fin N → Bool` (without a full-support assumption) satisfying
`4 W_1(ν, μ) ≤ I(ν | μ)` in `ℝ≥0∞`,
`H(ν | μ) + 2 W_1(ν, μ) ≤ 2 √W_1(ν, μ) * I(ν | μ) ^ (1 / 2)`. -/
theorem hypercube_hwi_inequality_ennreal (N : ℕ) (ν : Measure (Fin N → Bool))
    [IsProbabilityMeasure ν]
    (hreg : ENNReal.ofReal (4 * hypercubeW1 N ν (hypercubeUniformMeasure N)) ≤
      hypercubeFisherInfoENNReal N ν) :
    InformationTheory.klDiv ν (hypercubeUniformMeasure N) +
        ENNReal.ofReal (2 * hypercubeW1 N ν (hypercubeUniformMeasure N)) ≤
      ENNReal.ofReal (2 * Real.sqrt (hypercubeW1 N ν (hypercubeUniformMeasure N))) *
        (hypercubeFisherInfoENNReal N ν) ^ (1 / 2 : ℝ) := by
  set W := hypercubeW1 N ν (hypercubeUniformMeasure N)
  have hW0 : 0 ≤ W := hypercubeW1_nonneg N ν (hypercubeUniformMeasure N)
  by_cases hpos : ∀ x : Fin N → Bool, 0 < ν.real {x}
  · have hI0 : 0 ≤ hypercubeFisherInfo N ν := hypercubeFisherInfo_nonneg N ν hpos
    have hreg_real : 4 * W ≤ hypercubeFisherInfo N ν := by
      rw [hypercubeFisherInfoENNReal_of_pos N _ hpos] at hreg
      exact (ENNReal.ofReal_le_ofReal_iff hI0).mp hreg
    have hreal := hypercube_hwi_inequality N ν hpos hreg_real
    have hadd : (InformationTheory.klDiv ν (hypercubeUniformMeasure N)).toReal + 2 * W ≤
        (2 * Real.sqrt W) * Real.sqrt (hypercubeFisherInfo N ν) := by
      rw [Real.sqrt_mul hW0] at hreal; linarith
    have hrhs_eq : ENNReal.ofReal (2 * Real.sqrt W) *
          (hypercubeFisherInfoENNReal N ν) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal ((2 * Real.sqrt W) * Real.sqrt (hypercubeFisherInfo N ν)) := by
      rw [hypercubeFisherInfoENNReal_of_pos N _ hpos,
        ENNReal.ofReal_rpow_of_nonneg hI0 (by norm_num), ← Real.sqrt_eq_rpow,
        ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))]
    rw [← ENNReal.ofReal_toReal (klDiv_hypercubeUniformMeasure_ne_top N ν),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), hrhs_eq]
    exact ENNReal.ofReal_le_ofReal hadd
  · have htop : hypercubeFisherInfoENNReal N ν = ⊤ :=
      (hypercubeFisherInfoENNReal_eq_top_iff N ν).mpr (not_forall.mp hpos)
    obtain ⟨x₀, hx₀⟩ := not_forall.mp hpos
    have hν_ne : ν ≠ hypercubeUniformMeasure N := by
      intro heq
      have hpos_x : 0 < (hypercubeUniformMeasure N).real {x₀} := by
        rw [hypercubeUniformMeasure_real_singleton]; positivity
      exact hx₀ (heq ▸ hpos_x)
    have hW_pos : 0 < W := lt_of_le_of_ne hW0 fun h0 ↦
      hν_ne ((hypercubeW1_eq_zero_iff N ν (hypercubeUniformMeasure N)).mp h0.symm)
    have hcoeff_pos : ENNReal.ofReal (2 * Real.sqrt W) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.2 (mul_pos (by norm_num) (Real.sqrt_pos.mpr hW_pos))
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top hcoeff_pos]
    exact le_top

/-! ### Part 4: Young MLSI Improvement, Transport-Information Regime, and Witness -/

/-- The HWI upper bound `2 √(W_1 I) - 2 W_1` is always at most the modified log-Sobolev bound
`(1 / 2) I` (`main.tex` line 209, via Young's inequality `(2 √W_1 - √I)^2 ≥ 0`). -/
theorem hypercube_hwi_improves_mlsi {W₁ I : ℝ} (hW₁ : 0 ≤ W₁) (hreg : 4 * W₁ ≤ I) :
    2 * Real.sqrt (W₁ * I) - 2 * W₁ ≤ (1 / 2 : ℝ) * I := by
  have hI : 0 ≤ I := by linarith
  have hsqW : Real.sqrt W₁ ^ 2 = W₁ := Real.sq_sqrt hW₁
  have hsqI : Real.sqrt I ^ 2 = I := Real.sq_sqrt hI
  rw [Real.sqrt_mul hW₁]
  nlinarith [sq_nonneg (2 * Real.sqrt W₁ - Real.sqrt I)]

/-- Strict improvement `2 √(W_1 I) - 2 W_1 < (1 / 2) I` whenever `0 < W_1` and `4 W_1 < I`. -/
theorem hypercube_hwi_strictly_improves_mlsi {W₁ I : ℝ} (hW₁ : 0 < W₁) (hreg : 4 * W₁ < I) :
    2 * Real.sqrt (W₁ * I) - 2 * W₁ < (1 / 2 : ℝ) * I := by
  have hI : 0 < I := by linarith
  have hsqW : Real.sqrt W₁ ^ 2 = W₁ := Real.sq_sqrt hW₁.le
  have hsqI : Real.sqrt I ^ 2 = I := Real.sq_sqrt hI.le
  have hne : 2 * Real.sqrt W₁ - Real.sqrt I ≠ 0 := by
    intro hsub
    have heq : 2 * Real.sqrt W₁ = Real.sqrt I := sub_eq_zero.mp hsub
    have hsq : (2 * Real.sqrt W₁) ^ 2 = Real.sqrt I ^ 2 := congrArg (· ^ 2) heq
    linarith
  rw [Real.sqrt_mul hW₁.le]
  nlinarith [sq_pos_of_ne_zero hne]

/-- Transport-information admissibility regime (`main.tex` line 211): if `W_1^2 ≤ N I` and
`16 N ≤ I` (with `0 ≤ W_1`, `0 ≤ I`), then `4 W_1 ≤ I`. -/
theorem hypercube_transport_info_regime (N : ℕ) {W₁ I : ℝ}
    (hW₁ : 0 ≤ W₁) (hI : 0 ≤ I) (hTI : W₁ ^ 2 ≤ (N : ℝ) * I)
    (hregime : 16 * (N : ℝ) ≤ I) :
    4 * W₁ ≤ I := by
  nlinarith

/-- Counterexample showing that `W_1^2 ≤ N I` together with small `I / N` (`16 I ≤ N`) does not
imply `4 W_1 ≤ I` (clarifying `main.tex` line 211, where `"not too large"` stands for
`"not too small"`). -/
theorem erratum_transport_info_small_ratio :
    ∃ (N : ℕ) (W₁ I : ℝ), 0 ≤ W₁ ∧ 0 ≤ I ∧ W₁ ^ 2 ≤ (N : ℝ) * I ∧ 16 * I ≤ (N : ℝ) ∧
      ¬ (4 * W₁ ≤ I) := by
  refine ⟨16, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private noncomputable def biasedOneCube : Measure (Fin 1 → Bool) :=
  Measure.count.withDensity fun x ↦ ENNReal.ofReal (if x 0 then 9 / 10 else 1 / 10)

private lemma biasedOneCube_real_singleton (x : Fin 1 → Bool) :
    biasedOneCube.real {x} = if x 0 then 9 / 10 else 1 / 10 := by
  rw [biasedOneCube, Measure.real, withDensity_apply _ (measurableSet_singleton x),
    lintegral_singleton]
  simp only [Measure.count_singleton, mul_one]
  split_ifs
  · exact ENNReal.toReal_ofReal (by norm_num)
  · exact ENNReal.toReal_ofReal (by norm_num)

private lemma oneCube_univ :
    (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ ↦ true, fun _ ↦ false} := by
  ext x
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  cases hx : x 0
  · right; ext i; fin_cases i; exact hx
  · left; ext i; fin_cases i; exact hx

private lemma oneCube_ne : (fun _ : Fin 1 ↦ true) ≠ (fun _ : Fin 1 ↦ false) := by
  intro h; have := congrFun h 0; simp at this

private lemma oneCube_sum_pair (f : (Fin 1 → Bool) → ℝ) :
    ∑ x : Fin 1 → Bool, f x = f (fun _ ↦ true) + f (fun _ ↦ false) := by
  rw [oneCube_univ, Finset.sum_pair oneCube_ne]

private instance isProbabilityMeasure_biasedOneCube : IsProbabilityMeasure biasedOneCube where
  measure_univ := by
    rw [biasedOneCube, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lintegral_fintype,
      oneCube_univ, Finset.sum_pair oneCube_ne]
    simp only [Measure.count_singleton, mul_one, ↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

private lemma biasedOneCube_w1 :
    hypercubeW1 1 biasedOneCube (hypercubeUniformMeasure 1) = 2 / 5 := by
  let xT : Fin 1 → Bool := fun _ ↦ true
  let xF : Fin 1 → Bool := fun _ ↦ false
  have hxTF : xT ≠ xF := oneCube_ne
  have hdTF : hammingDist xT xF = 1 := by simp [hammingDist, xT, xF]
  have hdFT : hammingDist xF xT = 1 := by simp [hammingDist, xT, xF]
  refine le_antisymm ?_ ?_
  · let w : (Fin 1 → Bool) × (Fin 1 → Bool) → ℝ := fun z ↦
      if z = (xT, xT) then 1 / 2
      else if z = (xT, xF) then 2 / 5
      else if z = (xF, xF) then 1 / 10
      else 0
    have hw_nn : ∀ z, 0 ≤ w z := by intro z; dsimp [w]; split_ifs <;> norm_num
    let π : Measure ((Fin 1 → Bool) × (Fin 1 → Bool)) :=
      Measure.count.withDensity fun z ↦ ENNReal.ofReal (w z)
    have hπ_real : ∀ z, π.real {z} = w z := fun z ↦ by
      rw [Measure.real, withDensity_apply _ (measurableSet_singleton z), lintegral_singleton]
      simp [ENNReal.toReal_ofReal (hw_nn z)]
    have : IsFiniteMeasure π := ⟨by
      dsimp only [π]
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lintegral_fintype]
      exact ENNReal.sum_lt_top.mpr fun z _ ↦ by simp⟩
    have hπ : TauCeti.IsCoupling π biasedOneCube (hypercubeUniformMeasure 1) := by
      refine ⟨ext_of_real_singleton fun a ↦ ?_, ext_of_real_singleton fun b ↦ ?_⟩
      · rw [prod_fst_real_singleton, oneCube_sum_pair]
        change π.real {(a, xT)} + π.real {(a, xF)} = biasedOneCube.real {a}
        rw [hπ_real, hπ_real, biasedOneCube_real_singleton]
        cases ha : a 0
        · have haF : a = xF := by ext i; fin_cases i; exact ha
          subst haF; simp [w, hxTF, hxTF.symm, xF]
        · have haT : a = xT := by ext i; fin_cases i; exact ha
          subst haT; simp [w, hxTF.symm, xT]; norm_num
      · rw [prod_snd_real_singleton, oneCube_sum_pair]
        change π.real {(xT, b)} + π.real {(xF, b)} = (hypercubeUniformMeasure 1).real {b}
        rw [hπ_real, hπ_real, hypercubeUniformMeasure_real_singleton]
        cases hb : b 0
        · have hbF : b = xF := by ext i; fin_cases i; exact hb
          subst hbF; simp [w, hxTF.symm]; norm_num
        · have hbT : b = xT := by ext i; fin_cases i; exact hb
          subst hbT; simp [w, hxTF, hxTF.symm]
    calc
      hypercubeW1 1 biasedOneCube (hypercubeUniformMeasure 1) ≤
          ∫ z, (hammingDist z.1 z.2 : ℝ) ∂π := hypercubeW1_le_integral_of_isCoupling hπ
      _ = ∑ z : (Fin 1 → Bool) × (Fin 1 → Bool), π.real {z} * (hammingDist z.1 z.2 : ℝ) := by
        rw [MeasureTheory.integral_fintype Integrable.of_finite]; rfl
      _ = 2 / 5 := by
        rw [Fintype.sum_prod_type, oneCube_sum_pair]
        simp only [oneCube_sum_pair, hπ_real, w, xT, xF, Prod.mk.injEq, oneCube_ne,
          oneCube_ne.symm, and_self, and_false, ↓reduceIte, hammingDist_self, hdTF, hdFT]
        norm_num
  · obtain ⟨π, hπ, hopt⟩ :=
      exists_isCoupling_integral_eq_hypercubeW1 1 biasedOneCube (hypercubeUniformMeasure 1)
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    have hfst_T : π.real {(xT, xT)} + π.real {(xT, xF)} = 9 / 10 := by
      have h1 : biasedOneCube.real {xT} = π.fst.real {xT} := by rw [hπ.fst_eq]
      rw [biasedOneCube_real_singleton, prod_fst_real_singleton, oneCube_sum_pair] at h1
      simpa [xT] using h1.symm
    have hsnd_T : π.real {(xT, xT)} + π.real {(xF, xT)} = 1 / 2 := by
      have h1 : (hypercubeUniformMeasure 1).real {xT} = π.snd.real {xT} := by rw [hπ.snd_eq]
      rw [hypercubeUniformMeasure_real_singleton, prod_snd_real_singleton, oneCube_sum_pair] at h1
      norm_num at h1; exact h1.symm
    rw [← hopt, MeasureTheory.integral_fintype Integrable.of_finite]
    simp only [smul_eq_mul, Fintype.sum_prod_type, oneCube_sum_pair, xT, xF, hammingDist_self,
      hdTF, hdFT, Nat.cast_zero, mul_zero, Nat.cast_one, mul_one, zero_add, add_zero]
    linarith [hfst_T, hsnd_T, (measureReal_nonneg : 0 ≤ π.real {(xF, xT)})]

private lemma biasedOneCube_fisherInfo :
    hypercubeFisherInfo 1 biasedOneCube = (4 / 5 : ℝ) * Real.log 9 := by
  let xT : Fin 1 → Bool := fun _ ↦ true
  let xF : Fin 1 → Bool := fun _ ↦ false
  have hflipT : flipCoord xT 0 = xF := by ext i; fin_cases i; simp [xT, xF]
  have hflipF : flipCoord xF 0 = xT := by ext i; fin_cases i; simp [xT, xF]
  have hdensT : hypercubeDensity 1 biasedOneCube xT = 9 / 5 := by
    rw [hypercubeDensity_def, biasedOneCube_real_singleton]; simp [xT]; norm_num
  have hdensF : hypercubeDensity 1 biasedOneCube xF = 1 / 5 := by
    rw [hypercubeDensity_def, biasedOneCube_real_singleton]; simp [xF]; norm_num
  rw [hypercubeFisherInfo_def, oneCube_sum_pair]
  simp only [Fin.sum_univ_one, xT, xF, hflipT, hflipF, hdensT, hdensF,
    hypercubeUniformMeasure_real_singleton]
  have hlog : Real.log (1 / 5 : ℝ) - Real.log (9 / 5 : ℝ) = -Real.log 9 := by
    rw [← Real.log_div (by norm_num) (by norm_num),
      show (1 / 5 : ℝ) / (9 / 5) = (9 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hlog' : Real.log (9 / 5 : ℝ) - Real.log (1 / 5 : ℝ) = Real.log 9 := by
    rw [← Real.log_div (by norm_num) (by norm_num), show (9 / 5 : ℝ) / (1 / 5) = 9 by norm_num]
  rw [hlog, hlog']; norm_num; ring

private lemma uniform_prod_one_one :
    hypercubeProdMeasure 1 1 (hypercubeUniformMeasure 1) (hypercubeUniformMeasure 1) =
      hypercubeUniformMeasure 2 := by
  refine ext_of_real_singleton fun z ↦ ?_
  simp only [hypercubeProdMeasure_real_singleton, hypercubeUniformMeasure_real_singleton]
  norm_num

/-- **Joint non-vacuity witness for Theorem 3.1 on `N = 2`**: the product of two biased Bernoulli
laws with parameter `9 / 10` is a strictly positive probability measure on `Fin 2 → Bool`
satisfying `4 W_1(ν, μ) < I(ν | μ)` and the strict HWI inequality. -/
theorem nonvacuity_hypercube_hwi :
    ∃ (ν : Measure (Fin 2 → Bool)),
      IsProbabilityMeasure ν ∧
      (∀ x : Fin 2 → Bool, 0 < ν.real {x}) ∧
      4 * hypercubeW1 2 ν (hypercubeUniformMeasure 2) < hypercubeFisherInfo 2 ν ∧
      (InformationTheory.klDiv ν (hypercubeUniformMeasure 2)).toReal <
        2 * Real.sqrt (hypercubeW1 2 ν (hypercubeUniformMeasure 2) * hypercubeFisherInfo 2 ν) -
          2 * hypercubeW1 2 ν (hypercubeUniformMeasure 2) := by
  let ν := hypercubeProdMeasure 1 1 biasedOneCube biasedOneCube
  have hprob : IsProbabilityMeasure ν := inferInstance
  have hpos1 : ∀ x : Fin 1 → Bool, 0 < biasedOneCube.real {x} := fun x ↦ by
    rw [biasedOneCube_real_singleton]; split_ifs <;> norm_num
  have hpos : ∀ x : Fin 2 → Bool, 0 < ν.real {x} := fun x ↦ by
    dsimp [ν]; rw [hypercubeProdMeasure_real_singleton]; exact mul_pos (hpos1 _) (hpos1 _)
  have hW1 : hypercubeW1 2 ν (hypercubeUniformMeasure 2) = 4 / 5 := by
    dsimp [ν]; rw [← uniform_prod_one_one]
    exact (hypercubeW1_prod 1 1 biasedOneCube (hypercubeUniformMeasure 1)
      biasedOneCube (hypercubeUniformMeasure 1)).trans (by rw [biasedOneCube_w1]; norm_num)
  have hI : hypercubeFisherInfo 2 ν = (8 / 5 : ℝ) * Real.log 9 := by
    dsimp [ν]; rw [hypercubeFisherInfo_add 1 1 biasedOneCube biasedOneCube hpos1 hpos1,
      biasedOneCube_fisherInfo]; ring
  have hexp1_lt : Real.exp 1 < (8 / 7 : ℝ) ^ 8 := by
    have h8 : (7 / 8 : ℝ) < Real.exp (-(1 / 8 : ℝ)) := by
      linarith [Real.add_one_lt_exp (by norm_num : (-(1 / 8 : ℝ)) ≠ 0)]
    rw [Real.exp_neg] at h8
    have hp : 0 < Real.exp (1 / 8 : ℝ) := Real.exp_pos _
    have hmul : (7 / 8 : ℝ) * Real.exp (1 / 8 : ℝ) < 1 := by
      simpa [inv_mul_cancel₀ hp.ne'] using mul_lt_mul_of_pos_right h8 hp
    have hinv : Real.exp (1 / 8 : ℝ) < 8 / 7 := by linarith
    calc
      Real.exp 1 = Real.exp (1 / 8 : ℝ) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
      _ < (8 / 7 : ℝ) ^ 8 := by gcongr
  have hlog9_gt : 2 < Real.log 9 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    calc
      Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ < ((8 / 7 : ℝ) ^ 8) ^ 2 := by gcongr
      _ < 9 := by norm_num
  have hreg_strict : 4 * hypercubeW1 2 ν (hypercubeUniformMeasure 2) < hypercubeFisherInfo 2 ν := by
    rw [hW1, hI]; linarith
  refine ⟨ν, hprob, hpos, hreg_strict, ?_⟩
  have hkl_eval : (InformationTheory.klDiv ν (hypercubeUniformMeasure 2)).toReal =
      (9 / 5 : ℝ) * Real.log 9 - 2 * Real.log 5 := by
    have huniv : (Finset.univ : Finset (Fin 2 → Bool)) =
        {![true, true], ![true, false], ![false, true], ![false, false]} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases hx0 : x 0 <;> cases hx1 : x 1
      · right; right; right; ext i; fin_cases i <;> simp [hx0, hx1]
      · right; right; left; ext i; fin_cases i <;> simp [hx0, hx1]
      · right; left; ext i; fin_cases i <;> simp [hx0, hx1]
      · left; ext i; fin_cases i <;> simp [hx0, hx1]
    have hm : ∀ b₀ b₁ : Bool, ν.real {![b₀, b₁]} =
        (if b₀ then 9 / 10 else 1 / 10) * (if b₁ then 9 / 10 else 1 / 10) := fun b₀ b₁ ↦ by
      dsimp [ν]; rw [hypercubeProdMeasure_real_singleton, biasedOneCube_real_singleton,
        biasedOneCube_real_singleton]; simp
    have hd : ∀ b₀ b₁ : Bool, hypercubeDensity 2 ν ![b₀, b₁] = 4 * ν.real {![b₀, b₁]} :=
      fun b₀ b₁ ↦ by rw [hypercubeDensity_def]; norm_num
    rw [toReal_klDiv_hypercubeUniformMeasure 2 ν, huniv, Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
      hd, hd, hd, hd, hm, hm, hm, hm]
    norm_num
    rw [show (81 / 25 : ℝ) = (9 / 5) * (9 / 5) by norm_num,
      show (9 / 25 : ℝ) = (9 / 5) * (1 / 5) by norm_num,
      show (1 / 25 : ℝ) = (1 / 5) * (1 / 5) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_one]
    ring
  have hlog9_lt : Real.log 9 < 5 / 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hq : (5 / 4 : ℝ) < Real.exp (1 / 4 : ℝ) := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 / 4 : ℝ) ≠ 0)]
    have hsq : (9 : ℝ) ^ 2 < Real.exp (5 / 2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
      calc
        (81 : ℝ) < (5 / 4 : ℝ) ^ 20 := by norm_num
        _ < Real.exp (1 / 4 : ℝ) ^ 20 := by gcongr
        _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_nonneg (5 / 2 : ℝ)]
  have hlog5_gt : (3 / 2 : ℝ) < Real.log 5 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hsq : Real.exp (3 / 2 : ℝ) ^ 2 < (5 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
      calc
        Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        _ < ((8 / 7 : ℝ) ^ 8) ^ 3 := by gcongr
        _ < 25 := by norm_num
    nlinarith [Real.exp_nonneg (3 / 2 : ℝ)]
  have hrhs_gt : (8 / 5 : ℝ) <
      2 * Real.sqrt (hypercubeW1 2 ν (hypercubeUniformMeasure 2) * hypercubeFisherInfo 2 ν) -
        2 * hypercubeW1 2 ν (hypercubeUniformMeasure 2) := by
    rw [hW1, hI]
    have hprod : (4 / 5 : ℝ) * ((8 / 5 : ℝ) * Real.log 9) = (4 / 5 : ℝ) ^ 2 * (2 * Real.log 9) := by
      ring
    rw [hprod, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have hsqrt_gt : 2 < Real.sqrt (2 * Real.log 9) := by
      calc
        (2 : ℝ) = Real.sqrt ((2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt (2 * Real.log 9) :=
          Real.sqrt_lt_sqrt (by norm_num) (by linarith [show (2 : ℝ) ^ 2 = 4 by norm_num])
    linarith
  linarith

end Papers.arxiv_2312_01368
