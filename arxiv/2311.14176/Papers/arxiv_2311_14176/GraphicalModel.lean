module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Sau, "Concentration and local
   smoothness of the averaging process", arXiv:2311.14176, https://arxiv.org/abs/2311.14176,
   DOI: https://doi.org/10.1214/24-ejp1154. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.PointProcess.PoissonConfigMeasure
public import PaperLib.Probability.RandomWalk.DiscreteTorus.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Graphical Averaging Process on the Discrete Torus

Formalizes the deterministic edge-averaging updates, infinitesimal generator, and Poisson point
process graphical construction of the averaging process $\mathrm{Avg}(\mathbb{T}^d_N)$ on the
discrete $d$-dimensional torus `Fin d → ZMod N`.

## Main declarations

* `Papers.«arxiv-2311.14176».edgeAvgUpdate`: single-edge mass-averaging map $\eta^{xy}$.
* `Papers.«arxiv-2311.14176».edgeAvgMatrix`, `Papers.«arxiv-2311.14176».sym2EdgeAvgMatrix`:
  symmetric doubly-stochastic single-edge averaging matrices.
* `Papers.«arxiv-2311.14176».avgGenerator`: infinitesimal generator $\mathcal{L}$ of
  $\mathrm{Avg}(\mathbb{T}^d_N)$.
* `Papers.«arxiv-2311.14176».AvgEnv`, `Papers.«arxiv-2311.14176».avgEnvLaw`: graphical Poisson
  clock environment and product probability measure $\mathbb{P}$.
* `Papers.«arxiv-2311.14176».etaTransition`, `Papers.«arxiv-2311.14176».etaProcess`,
  `Papers.«arxiv-2311.14176».etaKernel`: random transition matrix $U_{s, t}$, trajectory
  $\eta_t^\xi$, and point-mass kernel $\eta_t(x, y)$.
* `Papers.«arxiv-2311.14176».etaTransition_mul_etaTransition`,
  `Papers.«arxiv-2311.14176».etaTransition_zero_sub_eq_sum`: Chapman–Kolmogorov identities.
* `Papers.«arxiv-2311.14176».indepFun_etaTransition_of_le`,
  `Papers.«arxiv-2311.14176».map_etaTransition_eq_sub`,
  `Papers.«arxiv-2311.14176».map_etaTransition_translate`,
  `Papers.«arxiv-2311.14176».l2Sq_etaProcess_antitoneOn`: independent increments, time-shift
  stationarity, torus symmetry invariance, and pathwise $L^2(\pi)$ energy monotonicity.

## Source correspondence

* `main.tex` (`arXiv:2311.14176v1`), Section 1.1 (`eq:gen-avg`,
  `eq:eta-xy`) and Section 6 (`eq:chapman-kolmogorov`).

## Formalization notes

None.
-/
public section

noncomputable section

namespace Papers.arxiv_2311_14176

open Bornology MeasureTheory ProbabilityTheory Set SimpleGraph TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

/-- Discrete measurable space on `ZMod N`. -/
local instance instMeasurableSpaceZMod (N : ℕ) : MeasurableSpace (ZMod N) := ⊤

/-- Discrete measurable-singleton structure on `ZMod N`. -/
local instance instDiscreteMeasurableSpaceZMod (N : ℕ) : DiscreteMeasurableSpace (ZMod N) :=
  ⟨fun _ ↦ trivial⟩

/-! ### 1. Deterministic Edge-Averaging Update and Infinitesimal Generator -/
/-- Single-edge averaging update on `Fin d → ZMod N` replacing `x, y` by `(η x + η y) / 2`. -/
def edgeAvgUpdate {d N : ℕ} (x y : Fin d → ZMod N) (η : (Fin d → ZMod N) → ℝ)
    (z : Fin d → ZMod N) : ℝ := if z = x ∨ z = y then (η x + η y) / 2 else η z
/-- Definitional expansion of `edgeAvgUpdate`. -/
theorem edgeAvgUpdate_def {d N : ℕ} (x y : Fin d → ZMod N) (η : (Fin d → ZMod N) → ℝ) :
    edgeAvgUpdate x y η = fun z ↦ if z = x ∨ z = y then (η x + η y) / 2 else η z := by rfl
@[simp, grind =] theorem edgeAvgUpdate_apply {d N : ℕ} (x y : Fin d → ZMod N)
    (η : (Fin d → ZMod N) → ℝ) (z : Fin d → ZMod N) :
    edgeAvgUpdate x y η z = if z = x ∨ z = y then (η x + η y) / 2 else η z := by rfl
/-- Symmetry of `edgeAvgUpdate` in the updated vertex pair `(x, y)`. -/
theorem edgeAvgUpdate_comm {d N : ℕ} (x y : Fin d → ZMod N) :
    edgeAvgUpdate x y = edgeAvgUpdate y x := by
  ext η z; simp only [edgeAvgUpdate_apply]; by_cases h : z = x ∨ z = y
  · simp only [h, h.symm, ↓reduceIte]; ring
  · simp only [h, mt Or.symm h, ↓reduceIte]
/-- Updating a vertex with itself acts as the identity on all configurations. -/
@[simp, grind =] theorem edgeAvgUpdate_self {d N : ℕ} (x : Fin d → ZMod N)
    (η : (Fin d → ZMod N) → ℝ) : edgeAvgUpdate x x η = η := by
  ext z; simp only [edgeAvgUpdate_apply, or_self]; split_ifs with h
  · subst h; ring
  · rfl
/-- Total mass conservation under `edgeAvgUpdate x y`. -/
theorem sum_edgeAvgUpdate {d N : ℕ} [NeZero N] (x y : Fin d → ZMod N) (η : (Fin d → ZMod N) → ℝ) :
    ∑ z : Fin d → ZMod N, edgeAvgUpdate x y η z = ∑ z : Fin d → ZMod N, η z := by
  by_cases hxy : x = y
  · subst hxy; rw [edgeAvgUpdate_self]
  · have hdiff : ∑ z : Fin d → ZMod N, (edgeAvgUpdate x y η z - η z) = 0 := by
      rw [← Finset.sum_subset (s₁ := {x, y}) (Finset.subset_univ _) (fun z _ hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz; simp [hz.1, hz.2]),
        Finset.sum_pair hxy]
      simp only [edgeAvgUpdate_apply, true_or, or_true, ↓reduceIte]; ring
    linarith [Finset.sum_sub_distrib (s := (Finset.univ : Finset (Fin d → ZMod N)))
      (f := edgeAvgUpdate x y η) (g := η)]
/-- `edgeAvgUpdate` preserves `ProbabilityTheory.IsProbDist`. -/
theorem isProbDist_edgeAvgUpdate {d N : ℕ} [NeZero N] (x y : Fin d → ZMod N)
    {η : (Fin d → ZMod N) → ℝ} (hη : IsProbDist η) : IsProbDist (edgeAvgUpdate x y η) := by
  refine ⟨fun z ↦ ?_, (sum_edgeAvgUpdate x y η).trans hη.2⟩
  rw [edgeAvgUpdate_apply]; split_ifs
  · linarith [hη.1 x, hη.1 y]
  · exact hη.1 z
/-- Constant profiles are fixed points of `edgeAvgUpdate`. -/
@[simp] theorem edgeAvgUpdate_const {d N : ℕ} (x y : Fin d → ZMod N) (c : ℝ) :
    edgeAvgUpdate x y (fun _ ↦ c) = fun _ ↦ c := by
  ext z; rw [edgeAvgUpdate_apply]; split_ifs <;> ring
/-- The uniform distribution `torusUniform d N` is a fixed point of `edgeAvgUpdate`. -/
@[simp, grind =] theorem edgeAvgUpdate_torusUniform {d N : ℕ} (x y : Fin d → ZMod N) :
    edgeAvgUpdate x y (torusUniform d N) = torusUniform d N := edgeAvgUpdate_const x y _
/-- Symmetric doubly-stochastic single-edge averaging matrix on `Fin d → ZMod N`. -/
def edgeAvgMatrix {d N : ℕ} (x y : Fin d → ZMod N) : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ :=
  Matrix.of fun u v ↦ edgeAvgUpdate x y (Pi.single u 1) v
/-- Definitional expansion of `edgeAvgMatrix`. -/
theorem edgeAvgMatrix_def {d N : ℕ} (x y : Fin d → ZMod N) :
    edgeAvgMatrix x y = Matrix.of fun u v ↦ edgeAvgUpdate x y (Pi.single u 1) v := by rfl
@[simp, grind =] theorem edgeAvgMatrix_apply {d N : ℕ} (x y u v : Fin d → ZMod N) :
    edgeAvgMatrix x y u v = edgeAvgUpdate x y (Pi.single u 1) v := by rfl
/-- Symmetry of `edgeAvgMatrix x y` in the edge endpoints `(x, y)`. -/
theorem edgeAvgMatrix_comm {d N : ℕ} (x y : Fin d → ZMod N) :
    edgeAvgMatrix x y = edgeAvgMatrix y x := by
  ext u v; rw [edgeAvgMatrix_apply, edgeAvgMatrix_apply, edgeAvgUpdate_comm]
/-- `edgeAvgMatrix x x` is the identity matrix. -/
@[simp, grind =] theorem edgeAvgMatrix_self {d N : ℕ} (x : Fin d → ZMod N) :
    edgeAvgMatrix x x = 1 := by
  ext u v; rw [edgeAvgMatrix_apply, edgeAvgUpdate_self, Matrix.one_apply, Pi.single_apply]
  by_cases huv : u = v <;> simp [huv, eq_comm]
/-- Left vector-matrix multiplication `(ξ ᵥ* edgeAvgMatrix x y)` computes `edgeAvgUpdate x y ξ`. -/
@[simp, grind =] theorem vecMul_edgeAvgMatrix {d N : ℕ} [NeZero N] (x y : Fin d → ZMod N)
    (ξ : (Fin d → ZMod N) → ℝ) : ξ ᵥ* edgeAvgMatrix x y = edgeAvgUpdate x y ξ := by
  ext v; change (∑ u, ξ u * edgeAvgUpdate x y (Pi.single u 1) v) = edgeAvgUpdate x y ξ v
  have hsum : ∀ w : Fin d → ZMod N,
      ∑ u, ξ u * (Pi.single u 1 : (Fin d → ZMod N) → ℝ) w = ξ w := fun w ↦ by
    rw [Finset.sum_eq_single w (fun u _ hu ↦ by simp [hu.symm])
      (fun hw ↦ False.elim (hw (Finset.mem_univ w)))]; simp
  by_cases hv : v = x ∨ v = y <;>
    simp only [edgeAvgUpdate_apply, hv, ↓reduceIte, mul_div_assoc', ← Finset.sum_div,
      mul_add, Finset.sum_add_distrib, hsum]
/-- Matrix symmetry `(edgeAvgMatrix x y)ᵀ = edgeAvgMatrix x y`. -/
theorem isSymm_edgeAvgMatrix {d N : ℕ} (x y : Fin d → ZMod N) : (edgeAvgMatrix x y).IsSymm := by
  ext u v; simp only [Matrix.transpose_apply, edgeAvgMatrix_apply, edgeAvgUpdate_apply,
    Pi.single_apply]
  by_cases hux : x = u <;> by_cases huy : y = u <;>
    by_cases hvx : x = v <;> by_cases hvy : y = v <;> by_cases huv : u = v <;> simp_all [eq_comm]
/-- Right matrix-vector multiplication `edgeAvgMatrix x y *ᵥ ψ` computes `edgeAvgUpdate x y ψ`. -/
@[simp, grind =] theorem edgeAvgMatrix_mulVec {d N : ℕ} [NeZero N] (x y : Fin d → ZMod N)
    (ψ : (Fin d → ZMod N) → ℝ) : edgeAvgMatrix x y *ᵥ ψ = edgeAvgUpdate x y ψ := by
  rw [← (isSymm_edgeAvgMatrix x y).eq, Matrix.mulVec_transpose, vecMul_edgeAvgMatrix]
/-- `edgeAvgMatrix x y` is row-stochastic (`IsStochasticMatrix`). -/
theorem isStochasticMatrix_edgeAvgMatrix {d N : ℕ} [NeZero N] (x y : Fin d → ZMod N) :
    IsStochasticMatrix (edgeAvgMatrix x y) :=
  ⟨fun u v ↦ (isProbDist_edgeAvgUpdate x y (isProbDist_pi_single u)).1 v,
    fun u ↦ (isProbDist_edgeAvgUpdate x y (isProbDist_pi_single u)).2⟩
/-- `edgeAvgUpdate x y` is idempotent. -/
@[simp, grind =] theorem edgeAvgUpdate_idem {d N : ℕ} (x y : Fin d → ZMod N)
    (η : (Fin d → ZMod N) → ℝ) : edgeAvgUpdate x y (edgeAvgUpdate x y η) = edgeAvgUpdate x y η := by
  ext z; by_cases hz : z = x ∨ z = y
  · simp only [edgeAvgUpdate_apply, hz, true_or, or_true, ↓reduceIte]; ring
  · simp only [edgeAvgUpdate_apply, hz, ↓reduceIte]
/-- Orthogonal projection identity `(edgeAvgMatrix x y) ^ 2 = edgeAvgMatrix x y`. -/
@[simp, grind =] theorem edgeAvgMatrix_sq {d N : ℕ} [NeZero N] (x y : Fin d → ZMod N) :
    edgeAvgMatrix x y ^ 2 = edgeAvgMatrix x y := by
  rw [sq]; ext u v; change (edgeAvgMatrix x y u ᵥ* edgeAvgMatrix x y) v = edgeAvgMatrix x y u v
  rw [vecMul_edgeAvgMatrix]; exact congrFun (edgeAvgUpdate_idem x y (Pi.single u 1)) v
/-- Single-edge averaging matrix indexed by an unordered pair `e : Sym2 (Fin d → ZMod N)`. -/
def sym2EdgeAvgMatrix {d N : ℕ} (e : Sym2 (Fin d → ZMod N)) :
    Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ := Sym2.lift ⟨edgeAvgMatrix, edgeAvgMatrix_comm⟩ e
/-- Definitional expansion of `sym2EdgeAvgMatrix`. -/
theorem sym2EdgeAvgMatrix_def {d N : ℕ} (e : Sym2 (Fin d → ZMod N)) :
    sym2EdgeAvgMatrix e = Sym2.lift ⟨edgeAvgMatrix, edgeAvgMatrix_comm⟩ e := by rfl
@[simp, grind =] theorem sym2EdgeAvgMatrix_mk {d N : ℕ} (x y : Fin d → ZMod N) :
    sym2EdgeAvgMatrix s(x, y) = edgeAvgMatrix x y := by rfl
/-- Matrix symmetry of `sym2EdgeAvgMatrix e`. -/
theorem isSymm_sym2EdgeAvgMatrix {d N : ℕ} (e : Sym2 (Fin d → ZMod N)) :
    (sym2EdgeAvgMatrix e).IsSymm := by
  induction e using Sym2.ind with | _ x y => exact isSymm_edgeAvgMatrix x y
/-- Row-stochasticity of `sym2EdgeAvgMatrix e`. -/
theorem isStochasticMatrix_sym2EdgeAvgMatrix {d N : ℕ} [NeZero N]
    (e : Sym2 (Fin d → ZMod N)) : IsStochasticMatrix (sym2EdgeAvgMatrix e) := by
  induction e using Sym2.ind with | _ x y => exact isStochasticMatrix_edgeAvgMatrix x y
/-- Every column of `sym2EdgeAvgMatrix e` sums to `1`. -/
theorem sum_col_sym2EdgeAvgMatrix {d N : ℕ} [NeZero N] (e : Sym2 (Fin d → ZMod N))
    (v : Fin d → ZMod N) : ∑ u : Fin d → ZMod N, sym2EdgeAvgMatrix e u v = 1 := by
  change ∑ u : Fin d → ZMod N, (sym2EdgeAvgMatrix e)ᵀ v u = 1
  rw [(isSymm_sym2EdgeAvgMatrix e).eq]; exact (isStochasticMatrix_sym2EdgeAvgMatrix e).row_sum v
/-- Infinitesimal generator of $\mathrm{Avg}(\mathbb{T}^d_N)$ on configuration observables. -/
def avgGenerator (d N : ℕ) [NeZero N] (f : ((Fin d → ZMod N) → ℝ) → ℝ)
    (η : (Fin d → ZMod N) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : Fin d → ZMod N,
    ∑ y ∈ (discreteTorusGraph d N).neighborFinset x, (f (edgeAvgUpdate x y η) - f η)
/-- Definitional expansion of `avgGenerator`. -/
theorem avgGenerator_def (d N : ℕ) [NeZero N] (f : ((Fin d → ZMod N) → ℝ) → ℝ)
    (η : (Fin d → ZMod N) → ℝ) : avgGenerator d N f η = (1 / 2 : ℝ) * ∑ x : Fin d → ZMod N,
      ∑ y ∈ (discreteTorusGraph d N).neighborFinset x, (f (edgeAvgUpdate x y η) - f η) := by rfl
/-- Edge-sum representation of `avgGenerator` over `(discreteTorusGraph d N).edgeFinset`. -/
theorem avgGenerator_eq_sum_edgeFinset (d N : ℕ) [NeZero N]
    (f : ((Fin d → ZMod N) → ℝ) → ℝ) (ξ : (Fin d → ZMod N) → ℝ) : avgGenerator d N f ξ =
      ∑ e ∈ (discreteTorusGraph d N).edgeFinset, (f (ξ ᵥ* sym2EdgeAvgMatrix e) - f ξ) := by
  let G := discreteTorusGraph d N
  let g : Sym2 (Fin d → ZMod N) → ℝ := fun e ↦ f (ξ ᵥ* sym2EdgeAvgMatrix e) - f ξ
  have hdart : ∑ x : Fin d → ZMod N, ∑ y ∈ G.neighborFinset x, (f (edgeAvgUpdate x y ξ) - f ξ) =
      ∑ p : G.Dart, g p.edge := by
    rw [← Finset.sum_sigma (s := Finset.univ) (t := fun x ↦ G.neighborFinset x)
      (f := fun p ↦ f (edgeAvgUpdate p.1 p.2 ξ) - f ξ)]
    exact Finset.sum_bij
      (fun p hp ↦ ⟨(p.1, p.2), (mem_neighborFinset G p.1 p.2).mp (Finset.mem_sigma.mp hp).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
      (fun p _ ↦ ⟨⟨p.fst, p.snd⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        (mem_neighborFinset G _ _).mpr p.adj⟩, rfl⟩)
      (fun ⟨x, y⟩ _ ↦ by simp [g, Dart.edge])
  have hfiber : ∑ p : G.Dart, g p.edge = 2 * ∑ e ∈ G.edgeFinset, g e := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Dart.edge) (t := G.edgeFinset)
      (fun p _ ↦ mem_edgeFinset.mpr p.edge_mem), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [Finset.sum_congr rfl (fun p hp ↦ congrArg g (Finset.mem_filter.mp hp).2),
      Finset.sum_const, G.dart_edge_fiber_card e (mem_edgeFinset.mp he), nsmul_eq_mul, Nat.cast_two]
  rw [avgGenerator_def, hdart, hfiber]; ring

/-! ### 2. Poisson Graphical Construction, Measurability, and Symmetries -/
/-- Graphical Poisson clock environment on unordered pairs in `Sym2 (Fin d → ZMod N)`. -/
abbrev AvgEnv (d N : ℕ) : Type := Sym2 (Fin d → ZMod N) → PointConfig ℝ
/-- Definitional expansion of `AvgEnv`. -/
theorem avgEnv_def (d N : ℕ) : AvgEnv d N = (Sym2 (Fin d → ZMod N) → PointConfig ℝ) := by rfl
/-- Product probability law on `AvgEnv d N` with independent unit-rate Poisson clocks on edges. -/
def avgEnvLaw (d N : ℕ) [NeZero N] : Measure (AvgEnv d N) :=
  Measure.pi fun e ↦ if e ∈ (discreteTorusGraph d N).edgeFinset then
    poissonConfigMeasure 1 (volume : Measure ℝ) else Measure.dirac PointConfig.empty
/-- Definitional expansion of `avgEnvLaw`. -/
theorem avgEnvLaw_def (d N : ℕ) [NeZero N] :
    avgEnvLaw d N = Measure.pi fun e ↦ if e ∈ (discreteTorusGraph d N).edgeFinset then
      poissonConfigMeasure 1 (volume : Measure ℝ) else Measure.dirac PointConfig.empty := by rfl
private abbrev Site (d N : ℕ) := Fin d → ZMod N
private abbrev Mat (d N : ℕ) := Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ
private def avgEnvMarginal (d N : ℕ) [NeZero N] (e : Sym2 (Site d N)) : Measure (PointConfig ℝ) :=
  if e ∈ (discreteTorusGraph d N).edgeFinset then poissonConfigMeasure 1 (volume : Measure ℝ)
  else Measure.dirac PointConfig.empty
private instance instIsProbabilityMeasureAvgEnvMarginal (d N : ℕ) [NeZero N]
    (e : Sym2 (Site d N)) : IsProbabilityMeasure (avgEnvMarginal d N e) := by
  unfold avgEnvMarginal; split_ifs <;> infer_instance
/-- `avgEnvLaw d N` is a probability measure on `AvgEnv d N`. -/
instance instIsProbabilityMeasureAvgEnvLaw (d N : ℕ) [NeZero N] :
    IsProbabilityMeasure (avgEnvLaw d N) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (avgEnvMarginal d N)))
private abbrev AvgLexEvent (d N : ℕ) [NeZero N] : Type := ℝ ×ₗ Fin (Fintype.card (Sym2 (Site d N)))
private def avgEdgeEquiv (d N : ℕ) [NeZero N] :
    Sym2 (Site d N) ≃ Fin (Fintype.card (Sym2 (Site d N))) := Fintype.equivFin (Sym2 (Site d N))
private def avgEventFinset (d N : ℕ) [NeZero N] (s t : ℝ) (ω : AvgEnv d N) :
    Finset (AvgLexEvent d N) :=
  (discreteTorusGraph d N).edgeFinset.biUnion fun e ↦
    (((ω e).finite_inter (Metric.isBounded_Ioc (a := s) (b := t))).toFinset).map
      ⟨fun τ ↦ toLex (τ, avgEdgeEquiv d N e), fun _ _ h ↦ congrArg (fun q ↦ (ofLex q).1) h⟩
private lemma mem_avgEventFinset {d N : ℕ} [NeZero N] {s t : ℝ} {ω : AvgEnv d N}
    {p : AvgLexEvent d N} : p ∈ avgEventFinset d N s t ω ↔
      (avgEdgeEquiv d N).symm (ofLex p).2 ∈ (discreteTorusGraph d N).edgeFinset ∧
        (ofLex p).1 ∈ (ω ((avgEdgeEquiv d N).symm (ofLex p).2)).pts ∩ Set.Ioc s t := by
  unfold avgEventFinset; simp only [Finset.mem_biUnion, Finset.mem_map, Set.Finite.mem_toFinset]
  refine ⟨?_, fun ⟨he, hτ⟩ ↦ ⟨(avgEdgeEquiv d N).symm (ofLex p).2, he, (ofLex p).1, hτ, by simp⟩⟩
  rintro ⟨e, he, τ, hτ, rfl⟩; change (avgEdgeEquiv d N).symm (avgEdgeEquiv d N e) ∈ _ ∧
    τ ∈ (ω ((avgEdgeEquiv d N).symm (avgEdgeEquiv d N e))).pts ∩ _
  simpa only [Equiv.symm_apply_apply] using ⟨he, hτ⟩
/-- Random transition matrix of $\mathrm{Avg}(\mathbb{T}^d_N)$ over `(s, t]`, multiplying
`sym2EdgeAvgMatrix e` in chronological `(τ, rank e)` order over edge clock rings in `(s, t]`. -/
def etaTransition (d N : ℕ) [NeZero N] (s t : ℝ) (ω : AvgEnv d N) :
    Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ :=
  (((avgEventFinset d N s t ω).sort (· ≤ ·)).map fun p ↦
    sym2EdgeAvgMatrix ((avgEdgeEquiv d N).symm (ofLex p).2)).prod
/-- Trajectory $\eta_t^\xi = \xi \cdot U_{0, t}$ of the averaging process started from `ξ`. -/
def etaProcess (d N : ℕ) [NeZero N] (ξ : (Fin d → ZMod N) → ℝ) (t : ℝ) (ω : AvgEnv d N) :
    (Fin d → ZMod N) → ℝ := ξ ᵥ* etaTransition d N 0 t ω
/-- Definitional expansion of `etaProcess`. -/
theorem etaProcess_def (d N : ℕ) [NeZero N] (ξ : (Fin d → ZMod N) → ℝ) (t : ℝ)
    (ω : AvgEnv d N) : etaProcess d N ξ t ω = ξ ᵥ* etaTransition d N 0 t ω := by rfl
/-- Point-mass kernel $\eta_t(x, y) = U_{0, t}(x, y)$ of the averaging process over `[0, t]`. -/
def etaKernel (d N : ℕ) [NeZero N] (t : ℝ) (x y : Fin d → ZMod N) (ω : AvgEnv d N) : ℝ :=
  etaTransition d N 0 t ω x y
/-- Definitional expansion of `etaKernel`. -/
theorem etaKernel_def (d N : ℕ) [NeZero N] (t : ℝ) (x y : Fin d → ZMod N) (ω : AvgEnv d N) :
    etaKernel d N t x y ω = etaTransition d N 0 t ω x y := by rfl
/-- Starting `etaProcess` from `Pi.single x 1` yields `etaKernel d N t x y ω`. -/
@[simp, grind =] theorem etaProcess_pi_single (d N : ℕ) [NeZero N] (x y : Fin d → ZMod N) (t : ℝ)
    (ω : AvgEnv d N) : etaProcess d N (Pi.single x 1) t ω y = etaKernel d N t x y ω := by
  rw [etaProcess_def, etaKernel_def]
  change (∑ u, (Pi.single x (1 : ℝ) : (Fin d → ZMod N) → ℝ) u * etaTransition d N 0 t ω u y) = _
  rw [Finset.sum_eq_single x (fun u _ hu ↦ by simp [hu])
    (fun hx ↦ False.elim (hx (Finset.mem_univ _)))]; simp
/-- Linearity of `etaProcess` in the initial profile `ξ` via `etaKernel`. -/
theorem etaProcess_eq_sum_etaKernel (d N : ℕ) [NeZero N] (ξ : (Fin d → ZMod N) → ℝ) (t : ℝ)
    (ω : AvgEnv d N) (y : Fin d → ZMod N) :
    etaProcess d N ξ t ω y = ∑ x : Fin d → ZMod N, ξ x * etaKernel d N t x y ω := by rfl
/-- When `t ≤ s`, `(s, t]` is empty and `etaTransition d N s t ω = 1`. -/
theorem etaTransition_of_le (d N : ℕ) [NeZero N] {s t : ℝ} (hts : t ≤ s) (ω : AvgEnv d N) :
    etaTransition d N s t ω = 1 := by
  have hemp : avgEventFinset d N s t ω = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
    have hmem := (mem_avgEventFinset.mp hp).2.2; rwa [Set.Ioc_eq_empty (not_lt.mpr hts)] at hmem
  simp [etaTransition, hemp]
/-- At equal times `s = t`, `etaTransition d N t t ω = 1`. -/
@[simp, grind =] theorem etaTransition_self (d N : ℕ) [NeZero N] (t : ℝ) (ω : AvgEnv d N) :
    etaTransition d N t t ω = 1 := etaTransition_of_le d N le_rfl ω
/-- At time `0`, `etaProcess d N ξ 0 ω = ξ`. -/
@[simp, grind =] theorem etaProcess_zero (d N : ℕ) [NeZero N] (ξ : (Fin d → ZMod N) → ℝ)
    (ω : AvgEnv d N) : etaProcess d N ξ 0 ω = ξ := by simp [etaProcess_def]
private lemma isStochasticMatrix_list_prod {V : Type*} [Fintype V] [DecidableEq V]
    {L : List (Matrix V V ℝ)} (hL : ∀ M ∈ L, IsStochasticMatrix M) : IsStochasticMatrix L.prod := by
  induction L with
  | nil => exact isStochasticMatrix_one
  | cons M rest ih =>
    rw [List.prod_cons]
    exact (hL M List.mem_cons_self).mul (ih fun N hN ↦ hL N (List.mem_cons_of_mem M hN))
private lemma sum_col_list_prod_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {L : List (Matrix V V ℝ)} (hL : ∀ M ∈ L, ∀ y, ∑ x, M x y = 1) (y : V) :
    ∑ x : V, L.prod x y = 1 := by
  induction L generalizing y with
  | nil => simp [Matrix.one_apply]
  | cons M rest ih =>
    rw [List.prod_cons]; simp only [Matrix.mul_apply]; rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hL M List.mem_cons_self, one_mul]
    exact ih (fun N hN ↦ hL N (List.mem_cons_of_mem M hN)) y
/-- For every realization `ω`, `etaTransition d N s t ω` is row-stochastic. -/
theorem isStochasticMatrix_etaTransition (d N : ℕ) [NeZero N] (s t : ℝ) (ω : AvgEnv d N) :
    IsStochasticMatrix (etaTransition d N s t ω) :=
  isStochasticMatrix_list_prod fun _ hM ↦ by
    rcases List.mem_map.mp hM with ⟨_, _, rfl⟩; exact isStochasticMatrix_sym2EdgeAvgMatrix _
/-- Entrywise nonnegativity of `etaTransition d N s t ω`. -/
theorem etaTransition_nonneg (d N : ℕ) [NeZero N] (s t : ℝ) (ω : AvgEnv d N)
    (x y : Fin d → ZMod N) : 0 ≤ etaTransition d N s t ω x y :=
  (isStochasticMatrix_etaTransition d N s t ω).nonneg x y
/-- Entrywise upper bound `etaTransition d N s t ω x y ≤ 1`. -/
theorem etaTransition_le_one (d N : ℕ) [NeZero N] (s t : ℝ) (ω : AvgEnv d N)
    (x y : Fin d → ZMod N) : etaTransition d N s t ω x y ≤ 1 := by
  have hstoch := isStochasticMatrix_etaTransition d N s t ω; rw [← hstoch.row_sum x]
  exact Finset.single_le_sum (fun z _ ↦ hstoch.nonneg x z) (Finset.mem_univ y)
/-- Double stochasticity: every column of `etaTransition d N s t ω` sums to `1`. -/
theorem sum_col_etaTransition_eq_one (d N : ℕ) [NeZero N] (s t : ℝ) (ω : AvgEnv d N)
    (y : Fin d → ZMod N) : ∑ x : Fin d → ZMod N, etaTransition d N s t ω x y = 1 :=
  sum_col_list_prod_eq_one (fun _ hM v ↦ by
    rcases List.mem_map.mp hM with ⟨_, _, rfl⟩; exact sum_col_sym2EdgeAvgMatrix _ v) y
/-- `etaProcess` preserves `IsProbDist` deterministically for every `ω` and `t`. -/
theorem isProbDist_etaProcess (d N : ℕ) [NeZero N] {ξ : (Fin d → ZMod N) → ℝ}
    (hξ : IsProbDist ξ) (t : ℝ) (ω : AvgEnv d N) : IsProbDist (etaProcess d N ξ t ω) := by
  have hstoch := isStochasticMatrix_etaTransition d N 0 t ω
  refine ⟨fun y ↦ Finset.sum_nonneg fun x _ ↦ mul_nonneg (hξ.nonneg x) (hstoch.nonneg x y), ?_⟩
  simp only [etaProcess_def, Matrix.vecMul, dotProduct]
  rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hstoch.row_sum, mul_one]; exact hξ.sum_eq_one
/-- `torusUniform d N` is a deterministic fixed point of `etaProcess`. -/
@[simp, grind =] theorem etaProcess_torusUniform (d N : ℕ) [NeZero N] (t : ℝ) (ω : AvgEnv d N) :
    etaProcess d N (torusUniform d N) t ω = torusUniform d N := by
  ext y; simp only [etaProcess_def, Matrix.vecMul, dotProduct, torusUniform_apply,
    ← Finset.mul_sum, sum_col_etaTransition_eq_one, mul_one]
private lemma finset_sort_union_of_lt {α : Type*} [LinearOrder α] {s₁ s₂ : Finset α}
    (hlt : ∀ a ∈ s₁, ∀ b ∈ s₂, a < b) :
    (s₁ ∪ s₂).sort (· ≤ ·) = s₁.sort (· ≤ ·) ++ s₂.sort (· ≤ ·) := by
  classical
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦ (hlt a ha₁ a ha₂).false
  have hnodup : (s₁.sort (· ≤ ·) ++ s₂.sort (· ≤ ·)).Nodup :=
    List.nodup_append.mpr ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _, fun a ha₁ b hb₂ hab ↦ by
      subst hab; exact Finset.disjoint_left.mp hdisj ((Finset.mem_sort _).mp ha₁)
        ((Finset.mem_sort _).mp hb₂)⟩
  rw [← (by rw [List.toFinset_append, Finset.sort_toFinset, Finset.sort_toFinset] :
    (s₁.sort (· ≤ ·) ++ s₂.sort (· ≤ ·)).toFinset = s₁ ∪ s₂)]
  exact (List.toFinset_sort (r := (· ≤ ·)) hnodup).mpr
    (List.pairwise_append.mpr ⟨Finset.pairwise_sort _ _, Finset.pairwise_sort _ _,
      fun a ha b hb ↦ (hlt a ((Finset.mem_sort _).mp ha) b ((Finset.mem_sort _).mp hb)).le⟩)
/-- Exact deterministic Chapman–Kolmogorov multiplicativity `U_{r, t} = U_{r, s} * U_{s, t}`. -/
theorem etaTransition_mul_etaTransition (d N : ℕ) [NeZero N] {r s t : ℝ}
    (hrs : r ≤ s) (hst : s ≤ t) (ω : AvgEnv d N) :
    etaTransition d N r t ω = etaTransition d N r s ω * etaTransition d N s t ω := by
  have hunion : avgEventFinset d N r t ω = avgEventFinset d N r s ω ∪ avgEventFinset d N s t ω := by
    ext p; simp only [Finset.mem_union, mem_avgEventFinset, Set.mem_inter_iff,
      ← Set.Ioc_union_Ioc_eq_Ioc hrs hst, Set.mem_union]; tauto
  have hlt : ∀ a ∈ avgEventFinset d N r s ω, ∀ b ∈ avgEventFinset d N s t ω, a < b :=
    fun _ ha _ hb ↦ Prod.Lex.lt_iff.mpr (Or.inl (lt_of_le_of_lt
      (mem_avgEventFinset.mp ha).2.2.2 (mem_avgEventFinset.mp hb).2.2.1))
  unfold etaTransition; rw [hunion, finset_sort_union_of_lt hlt, List.map_append, List.prod_append]
/-- Evolution of `etaProcess` from time `s` to time `t` (`0 ≤ s ≤ t`). -/
theorem etaProcess_eq_vecMul_etaTransition (d N : ℕ) [NeZero N] (ξ : (Fin d → ZMod N) → ℝ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ω : AvgEnv d N) :
    etaProcess d N ξ t ω = etaProcess d N ξ s ω ᵥ* etaTransition d N s t ω := by
  rw [etaProcess_def, etaProcess_def, etaTransition_mul_etaTransition d N hs hst ω,
    Matrix.vecMul_vecMul]
/-- Chapman–Kolmogorov difference identity (`eq:chapman-kolmogorov`, `main.tex` line 858). -/
theorem etaTransition_zero_sub_eq_sum (d N : ℕ) [NeZero N] {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (x y : Fin d → ZMod N) (ω : AvgEnv d N) :
    etaTransition d N 0 t ω 0 x - etaTransition d N 0 t ω 0 y =
      ∑ z : Fin d → ZMod N, etaTransition d N 0 s ω 0 z *
        (etaTransition d N s t ω z x - etaTransition d N s t ω z y) := by
  rw [etaTransition_mul_etaTransition d N hs hst ω, Matrix.mul_apply, Matrix.mul_apply,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ ↦ (mul_sub _ _ _).symm
private def dyadicEndpt (s t : ℝ) (m k : ℕ) : ℝ := s + (k : ℝ) / (2 : ℝ) ^ m * (t - s)
private def dyadicStepMatrix (d N : ℕ) [NeZero N] (s t : ℝ) (m j : ℕ) (ω : AvgEnv d N) : Mat d N :=
  let I := Set.Ioc (dyadicEndpt s t m j) (dyadicEndpt s t m (j + 1))
  (((List.finRange (Fintype.card (Sym2 (Site d N)))).map fun r ↦
    let e := (avgEdgeEquiv d N).symm r
    if e ∈ (discreteTorusGraph d N).edgeFinset ∧ 1 ≤ ((ω e).pts ∩ I).ncard then
      sym2EdgeAvgMatrix e else 1)).prod
private def dyadicApproxTransition (d N : ℕ) [NeZero N] (s t : ℝ) (m : ℕ) (ω : AvgEnv d N) :
    Mat d N := (((List.range (2 ^ m)).map fun j ↦ dyadicStepMatrix d N s t m j ω)).prod
private lemma measurable_list_map_prod {Ω V α : Type*} [MeasurableSpace Ω] [Fintype V]
    [DecidableEq V] (l : List α) (f : α → Ω → Matrix V V ℝ) (hf : ∀ a ∈ l, Measurable (f a)) :
    Measurable fun ω ↦ (l.map fun a ↦ f a ω).prod := by
  induction l with
  | nil => exact measurable_const
  | cons a rest ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (hf a List.mem_cons_self).mul (ih fun b hb ↦ hf b (List.mem_cons_of_mem a hb))
private lemma measurable_dyadicApproxTransition (d N : ℕ) [NeZero N] (s t : ℝ) (m : ℕ) :
    Measurable (dyadicApproxTransition d N s t m) := by
  refine measurable_list_map_prod _ _ fun j _ ↦ measurable_list_map_prod _ _ fun r _ ↦ ?_
  have hcnt : Measurable fun ω : AvgEnv d N ↦ ((ω ((avgEdgeEquiv d N).symm r)).pts ∩
      Set.Ioc (dyadicEndpt s t m j) (dyadicEndpt s t m (j + 1))).ncard :=
    (measurable_ncard_inter_of_isBounded (Metric.isBounded_Ioc (a := _) (b := _))
      measurableSet_Ioc).comp (measurable_pi_apply _)
  exact Measurable.ite ((MeasurableSet.const _).inter (measurableSet_le measurable_const hcnt))
    measurable_const measurable_const
private lemma etaTransition_eq_prod_dyadic (d N : ℕ) [NeZero N] {s t : ℝ} (hst : s ≤ t)
    (m : ℕ) (ω : AvgEnv d N) : etaTransition d N s t ω = (((List.range (2 ^ m)).map fun j ↦
      etaTransition d N (dyadicEndpt s t m j) (dyadicEndpt s t m (j + 1)) ω)).prod := by
  have hmono : ∀ k : ℕ, dyadicEndpt s t m k ≤ dyadicEndpt s t m (k + 1) := fun k ↦ by
    unfold dyadicEndpt
    have hk : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    linarith [mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hk (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)) (sub_nonneg.mpr hst)]
  have hprefix : ∀ K : ℕ, etaTransition d N (dyadicEndpt s t m 0) (dyadicEndpt s t m K) ω =
      (((List.range K).map fun j ↦
        etaTransition d N (dyadicEndpt s t m j) (dyadicEndpt s t m (j + 1)) ω)).prod := fun K ↦ by
    induction K with
    | zero => simp [etaTransition_self]
    | succ K ih =>
      have h0K : dyadicEndpt s t m 0 ≤ dyadicEndpt s t m K := by
        clear ih; induction K with | zero => exact le_rfl | succ n ihn => exact ihn.trans (hmono n)
      rw [etaTransition_mul_etaTransition d N h0K (hmono K) ω, ih, List.range_succ,
        List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
  have hlast : dyadicEndpt s t m (2 ^ m) = t := by
    unfold dyadicEndpt; have h2m : ((2 : ℝ) ^ m) ≠ 0 := by positivity
    push_cast; field_simp [h2m]; ring
  rw [← hprefix (2 ^ m), show dyadicEndpt s t m 0 = s by simp [dyadicEndpt], hlast]
private lemma list_prod_filter_eq {M α : Type*} [Monoid M] (l : List α) (p : α → Prop)
    [DecidablePred p] (f : α → M) :
    (l.map fun a ↦ if p a then f a else 1).prod = ((l.filter p).map f).prod := by
  induction l with | nil => simp | cons a rest ih => by_cases ha : p a <;> simp [ha, ih]
private lemma etaTransition_eq_dyadicStep_of_atMostOneTimestamp (d N : ℕ) [NeZero N]
    {s t : ℝ} {m j : ℕ} {ω : AvgEnv d N} (hone : ∀ p q : AvgLexEvent d N,
      p ∈ avgEventFinset d N (dyadicEndpt s t m j) (dyadicEndpt s t m (j + 1)) ω →
      q ∈ avgEventFinset d N (dyadicEndpt s t m j) (dyadicEndpt s t m (j + 1)) ω →
      (ofLex p).1 = (ofLex q).1) :
    etaTransition d N (dyadicEndpt s t m j) (dyadicEndpt s t m (j + 1)) ω =
      dyadicStepMatrix d N s t m j ω := by
  classical
  let a := dyadicEndpt s t m j; let b := dyadicEndpt s t m (j + 1)
  let S := avgEventFinset d N a b ω
  let τ₀ : ℝ := if hS : S.Nonempty then (ofLex hS.choose).1 else 0
  have hτ_eq : ∀ p ∈ S, (ofLex p).1 = τ₀ := fun p hp ↦ by
    have hne : S.Nonempty := ⟨p, hp⟩; simp only [τ₀, hne, ↓reduceDIte]
    exact hone p hne.choose hp hne.choose_spec
  let R : Finset (Fin (Fintype.card (Sym2 (Site d N)))) := Finset.univ.filter fun r ↦
    let e := (avgEdgeEquiv d N).symm r
    e ∈ (discreteTorusGraph d N).edgeFinset ∧ 1 ≤ ((ω e).pts ∩ Set.Ioc a b).ncard
  have hmem_R : ∀ r, r ∈ R ↔ (toLex (τ₀, r) : AvgLexEvent d N) ∈ S := fun r ↦ by
    let e := (avgEdgeEquiv d N).symm r
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ r), mem_avgEventFinset]
    simp only [ofLex_toLex]
    refine ⟨fun ⟨he, h1⟩ ↦ ⟨he, ?_⟩, fun ⟨he, hτ₀⟩ ↦ ⟨he, Nat.succ_le_iff.mpr
      ((Set.ncard_pos ((ω e).finite_inter (Metric.isBounded_Ioc (a := a) (b := b)))).mpr
        ⟨τ₀, hτ₀⟩)⟩⟩
    obtain ⟨τ, hτ⟩ := Set.nonempty_of_ncard_ne_zero (Nat.one_le_iff_ne_zero.mp h1)
    rwa [← hτ_eq (toLex (τ, r)) (mem_avgEventFinset.mpr ⟨he, hτ⟩)]
  let emb : Fin (Fintype.card (Sym2 (Site d N))) ↪ AvgLexEvent d N :=
    ⟨fun r ↦ toLex (τ₀, r), fun _ _ h ↦ congrArg Prod.snd (congrArg ofLex h)⟩
  have hS_eq : S = R.map emb := by
    ext p; simp only [Finset.mem_map, emb]
    exact ⟨fun hp ↦ ⟨(ofLex p).2, (hmem_R (ofLex p).2).mpr (by rw [← hτ_eq p hp]; exact hp),
        ofLex.injective (Prod.ext (hτ_eq p hp).symm rfl)⟩,
      fun ⟨r, hr, hpr⟩ ↦ hpr ▸ (hmem_R r).mp hr⟩
  have hsort_S : S.sort (· ≤ ·) = (R.sort (· ≤ ·)).map emb := hS_eq ▸
    (StrictMonoOn.map_finsetSort emb R
      (fun _ _ _ _ hlt ↦ Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hlt⟩))).symm
  have hsort_R : R.sort (· ≤ ·) =
      (List.finRange (Fintype.card (Sym2 (Site d N)))).filter (· ∈ R) := by
    have hsub := List.Nodup.filter (· ∈ R) (List.nodup_finRange _)
    have hpair : List.Pairwise (· ≤ ·)
        ((List.finRange (Fintype.card (Sym2 (Site d N)))).filter (· ∈ R)) := by
      rw [← Fin.sort_univ]
      exact (Finset.pairwise_sort (Finset.univ : Finset (Fin (Fintype.card (Sym2 (Site d N)))))
        (· ≤ ·)).filter _
    have hto : ((List.finRange (Fintype.card (Sym2 (Site d N)))).filter (· ∈ R)).toFinset = R := by
      ext r; simp [R]
    conv_lhs => rw [← hto]
    exact (List.toFinset_sort (r := (· ≤ ·)) hsub).mpr hpair
  unfold etaTransition dyadicStepMatrix
  change (((S.sort (· ≤ ·)).map fun p ↦
    sym2EdgeAvgMatrix ((avgEdgeEquiv d N).symm (ofLex p).2)).prod) = _
  rw [hsort_S, List.map_map, hsort_R]; dsimp only [emb, Function.comp_apply]
  exact (list_prod_filter_eq (List.finRange _) (· ∈ R)
    (fun r ↦ sym2EdgeAvgMatrix ((avgEdgeEquiv d N).symm r))).symm.trans (by
      congr 1; refine List.map_congr_left fun r _ ↦ ?_
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]; rfl)
/-- Measurability of the graphical transition matrix `ω ↦ etaTransition d N s t ω`. -/
theorem measurable_etaTransition (d N : ℕ) [NeZero N] (s t : ℝ) :
    Measurable (etaTransition d N s t) := by
  by_cases hts : t ≤ s
  · rw [funext (etaTransition_of_le d N hts)]; exact measurable_const
  · push Not at hts
    let _ : TopologicalSpace.PseudoMetrizableSpace (Mat d N) :=
      inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Site d N → Site d N → ℝ))
    refine measurable_of_tendsto_metrizable (measurable_dyadicApproxTransition d N s t) ?_
    rw [tendsto_pi_nhds]; intro ω; classical
    let Ppairs := ((avgEventFinset d N s t ω).product (avgEventFinset d N s t ω)).filter
      fun pq ↦ (ofLex pq.1).1 ≠ (ofLex pq.2).1
    let δ : ℝ := if hP : Ppairs.Nonempty then
      Ppairs.inf' hP (fun pq ↦ |(ofLex pq.1).1 - (ofLex pq.2).1|) else 1
    have hδ_pos : 0 < δ := by
      dsimp only [δ]; split_ifs with hP
      · exact (Finset.lt_inf'_iff _).mpr fun pq hpq ↦
          abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hpq).2)
      · exact zero_lt_one
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt ((t - s) / δ)
    refine tendsto_atTop_of_eventually_const (i₀ := m₀) fun m hm ↦ ?_
    have hm2 : (m₀ : ℝ) ≤ (2 : ℝ) ^ m := by
      exact_mod_cast le_trans hm (Nat.lt_two_pow_self (n := m)).le
    have hwidth : (t - s) / (2 : ℝ) ^ m < δ := (div_lt_iff₀ (by positivity)).mpr <|
      (((div_lt_iff₀ hδ_pos).mp (hm₀.trans_le hm2)).trans_eq (mul_comm _ _))
    rw [etaTransition_eq_prod_dyadic d N hts.le m ω]; unfold dyadicApproxTransition; congr 1
    refine List.map_congr_left fun j hj ↦ (etaTransition_eq_dyadicStep_of_atMostOneTimestamp d N
      fun p q hp hq ↦ ?_).symm
    by_contra hne
    have hsub_Ioc : Set.Ioc (dyadicEndpt s t m j) (dyadicEndpt s t m (j + 1)) ⊆ Set.Ioc s t := by
      intro x ⟨hx1, hx2⟩
      have hle : ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m ≤ 1 := (div_le_one (by positivity)).mpr
        (by exact_mod_cast Nat.succ_le_of_lt (List.mem_range.mp hj))
      exact ⟨lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg (by positivity)
          (sub_nonneg.mpr hts.le))) hx1, hx2.trans (by
          unfold dyadicEndpt; linarith [mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hts.le)])⟩
    have hall : ∀ {r}, r ∈ avgEventFinset d N (dyadicEndpt s t m j)
        (dyadicEndpt s t m (j + 1)) ω → r ∈ avgEventFinset d N s t ω := fun hr ↦
      mem_avgEventFinset.mpr ⟨(mem_avgEventFinset.mp hr).1, (mem_avgEventFinset.mp hr).2.1,
        hsub_Ioc (mem_avgEventFinset.mp hr).2.2⟩
    have hpq_mem : (p, q) ∈ Ppairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hall hp, hall hq⟩, hne⟩
    have hge_δ : δ ≤ |(ofLex p).1 - (ofLex q).1| := by
      have hne_P : Ppairs.Nonempty := ⟨(p, q), hpq_mem⟩
      simp only [δ, hne_P, ↓reduceDIte]; exact Finset.inf'_le _ hpq_mem
    have hp_int := (mem_avgEventFinset.mp hp).2.2; have hq_int := (mem_avgEventFinset.mp hq).2.2
    have hlen : dyadicEndpt s t m (j + 1) - dyadicEndpt s t m j = (t - s) / (2 : ℝ) ^ m := by
      unfold dyadicEndpt; push_cast; ring
    have habs_le : |(ofLex p).1 - (ofLex q).1| ≤ (t - s) / (2 : ℝ) ^ m := by
      rw [← hlen, abs_le]
      exact ⟨by linarith [hp_int.1, hq_int.2], by linarith [hp_int.2, hq_int.1]⟩
    linarith
/-- Measurability of `ω ↦ etaProcess d N ξ t ω`. -/
theorem measurable_etaProcess (d N : ℕ) [NeZero N] (ξ : (Fin d → ZMod N) → ℝ) (t : ℝ) :
    Measurable (etaProcess d N ξ t) :=
  (continuous_pi fun y ↦ by simp only [Matrix.vecMul, dotProduct]; fun_prop).measurable.comp
    (measurable_etaTransition d N 0 t)
/-- Measurability of `ω ↦ etaKernel d N t x y ω`. -/
theorem measurable_etaKernel (d N : ℕ) [NeZero N] (t : ℝ) (x y : Fin d → ZMod N) :
    Measurable (etaKernel d N t x y) :=
  (Matrix.measurable_apply (i := x) (j := y)).comp (measurable_etaTransition d N 0 t)
private lemma etaTransition_window_eq (d N : ℕ) [NeZero N] {s t : ℝ} {W : Set ℝ}
    (hsub : Set.Ioc s t ⊆ W) (ω : AvgEnv d N) :
    etaTransition d N s t (fun e ↦ (ω e).window W) = etaTransition d N s t ω := by
  have hev : avgEventFinset d N s t (fun e ↦ (ω e).window W) = avgEventFinset d N s t ω := by
    ext p; rw [mem_avgEventFinset, mem_avgEventFinset, PointConfig.pts_window, Set.inter_assoc,
      Set.inter_eq_right.mpr hsub]
  simp only [etaTransition, hev]
private lemma indepFun_pi_pointwise {ι α β γ : Type*} [Fintype ι] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {μ : ι → Measure α} [∀ i, IsProbabilityMeasure (μ i)]
    {f : ι → α → β} {g : ι → α → γ} (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (hind : ∀ i, IndepFun (f i) (g i) (μ i)) :
    IndepFun (fun ω i ↦ f i (ω i)) (fun ω i ↦ g i (ω i)) (Measure.pi μ) := by
  have hmf : Measurable fun ω : ι → α ↦ fun i ↦ f i (ω i) :=
    measurable_pi_iff.mpr fun i ↦ (hf i).comp (measurable_pi_apply i)
  have hmg : Measurable fun ω : ι → α ↦ fun i ↦ g i (ω i) :=
    measurable_pi_iff.mpr fun i ↦ (hg i).comp (measurable_pi_apply i)
  have hm_pair : Measurable fun ω : ι → α ↦ fun i ↦ (f i (ω i), g i (ω i)) :=
    measurable_pi_iff.mpr fun i ↦
      ((hf i).comp (measurable_pi_apply i)).prodMk ((hg i).comp (measurable_pi_apply i))
  rw [indepFun_iff_map_prod_eq_prod_map_map hmf.aemeasurable hmg.aemeasurable]
  have heq := (measurePreserving_arrowProdEquivProdArrow β γ ι
    (fun i ↦ (μ i).map (f i)) (fun i ↦ (μ i).map (g i))).map_eq
  have hcoord : ∀ i, ((μ i).map (fun x ↦ (f i x, g i x))) =
      ((μ i).map (f i)).prod ((μ i).map (g i)) :=
    fun i ↦ (hind i).map_prod_eq_prod_map_map (hf i).aemeasurable (hg i).aemeasurable
  have : ∀ i, SigmaFinite ((μ i).map (fun x ↦ (f i x, g i x))) :=
    fun i ↦ by rw [hcoord i]; infer_instance
  have hpi_prod : Measure.pi (fun i ↦ ((μ i).map (f i)).prod ((μ i).map (g i))) =
      (Measure.pi μ).map (fun ω i ↦ (f i (ω i), g i (ω i))) := by
    symm; rw [Measure.pi_map_pi (μ := μ) (f := fun i x ↦ (f i x, g i x))
      fun i ↦ ((hf i).prodMk (hg i)).aemeasurable]; simp_rw [hcoord]
  rw [hpi_prod, Measure.map_map (MeasurableEquiv.arrowProdEquivProdArrow β γ ι).measurable
    hm_pair] at heq
  have : ∀ i, SigmaFinite ((μ i).map (f i)) := fun i ↦ by
    have : IsProbabilityMeasure ((μ i).map (f i)) :=
      ⟨by rw [Measure.map_apply (hf i) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    infer_instance
  have : ∀ i, SigmaFinite ((μ i).map (g i)) := fun i ↦ by
    have : IsProbabilityMeasure ((μ i).map (g i)) :=
      ⟨by rw [Measure.map_apply (hg i) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    infer_instance
  rwa [← Measure.pi_map_pi (μ := μ) (f := f) fun i ↦ (hf i).aemeasurable,
    ← Measure.pi_map_pi (μ := μ) (f := g) fun i ↦ (hg i).aemeasurable] at heq
/-- Independent increments of `etaTransition` on `(r, s]` and `(u, v]` (`s ≤ u`). -/
theorem indepFun_etaTransition_of_le (d N : ℕ) [NeZero N] (r : ℝ) {s u : ℝ} (hsu : s ≤ u)
    (v : ℝ) : IndepFun (etaTransition d N r s) (etaTransition d N u v) (avgEnvLaw d N) := by
  let W := Set.Ioc r s; have hW : MeasurableSet W := measurableSet_Ioc
  have hsub_uv : Set.Ioc u v ⊆ Wᶜ := fun x ⟨hux, _⟩ ⟨_, hxs⟩ ↦ (lt_of_le_of_lt hsu hux).not_ge hxs
  rw [show etaTransition d N r s = etaTransition d N r s ∘ fun ω e ↦ (ω e).window W from
      funext fun ω ↦ (etaTransition_window_eq d N Subset.rfl ω).symm,
    show etaTransition d N u v = etaTransition d N u v ∘ fun ω e ↦ (ω e).window Wᶜ from
      funext fun ω ↦ (etaTransition_window_eq d N hsub_uv ω).symm, avgEnvLaw_def]
  refine (indepFun_pi_pointwise (fun _ ↦ measurable_window_of_measurableSet hW)
    (fun _ ↦ measurable_window_of_measurableSet hW.compl) (fun e ↦ ?_)).comp
    (measurable_etaTransition d N r s) (measurable_etaTransition d N u v)
  split_ifs
  · exact indepFun_window_compl_poissonConfigMeasure 1 (volume : Measure ℝ) hW
  · rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s₁ s₂ hs₁ hs₂
    have hm1 := hs₁.preimage (measurable_window_of_measurableSet hW)
    have hm2 := hs₂.preimage (measurable_window_of_measurableSet hW.compl)
    simp only [Measure.dirac_apply' _ (hm1.inter hm2), Measure.dirac_apply' _ hm1,
      Measure.dirac_apply' _ hm2]
    by_cases h1 : PointConfig.empty ∈ PointConfig.window W ⁻¹' s₁ <;>
      by_cases h2 : PointConfig.empty ∈ PointConfig.window Wᶜ ⁻¹' s₂ <;> simp [h1, h2]
private def shiftPointConfig (c : ℝ) (ω : PointConfig ℝ) : PointConfig ℝ where
  pts := (· + c) ⁻¹' ω.pts
  isLocallyFinite := isLocallyFiniteSet_iff.mpr fun _ hΛb ↦
    ((ω.finite_inter ((Isometry.of_dist_eq fun x y : ℝ ↦
      dist_add_right x y c).lipschitzWith.isBounded_image hΛb)).image (· - c)).subset
      fun x ⟨hxω, hxΛ⟩ ↦ ⟨x + c, ⟨hxω, x, hxΛ, rfl⟩, add_sub_cancel_right x c⟩
private lemma measurable_shiftPointConfig (c : ℝ) : Measurable (shiftPointConfig c) := by
  rw [measurable_pointConfig_iff]; intro Λ hΛb hΛm
  have himg_b : IsBounded ((· + c) '' Λ) :=
    (Isometry.of_dist_eq fun x y : ℝ ↦ dist_add_right x y c).lipschitzWith.isBounded_image hΛb
  have himg_eq : (· + c) '' Λ = (· - c) ⁻¹' Λ := Set.ext fun y ↦
    ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx, fun hy ↦ ⟨y - c, hy, sub_add_cancel y c⟩⟩
  have hcard : (fun ω : PointConfig ℝ ↦ ((shiftPointConfig c ω).pts ∩ Λ).ncard) =
      fun ω ↦ (ω.pts ∩ (· + c) '' Λ).ncard := funext fun ω ↦ by
    have heq : (· + c) '' ((shiftPointConfig c ω).pts ∩ Λ) = ω.pts ∩ (· + c) '' Λ :=
      Set.ext fun y ↦ ⟨fun ⟨x, ⟨hxω, hxΛ⟩, hxy⟩ ↦ ⟨hxy ▸ hxω, x, hxΛ, hxy⟩,
        fun ⟨hyω, x, hxΛ, hxy⟩ ↦ ⟨x, ⟨by dsimp only at hxy; change x + c ∈ ω.pts; rwa [hxy],
          hxΛ⟩, hxy⟩⟩
    rw [← heq, Set.ncard_image_of_injective _ (add_left_injective c)]
  rw [hcard]; exact measurable_ncard_inter_of_isBounded himg_b
    (himg_eq ▸ hΛm.preimage (measurable_id.sub_const c))
private lemma measurePreserving_shiftPointConfig (c : ℝ) :
    MeasurePreserving (shiftPointConfig c) (poissonConfigMeasure 1 (volume : Measure ℝ))
      (poissonConfigMeasure 1 (volume : Measure ℝ)) := by
  let P := poissonConfigMeasure 1 (volume : Measure ℝ); have hm := measurable_shiftPointConfig c
  refine ⟨hm, ?_⟩
  have hto : ∀ ω : PointConfig ℝ,
      (shiftPointConfig c ω).toMeasure = ω.toMeasure.map (· - c) := fun ω ↦ by
    ext A hA; have hm_sub : Measurable (fun x : ℝ ↦ x - c) := measurable_id.sub_const c
    rw [PointConfig.toMeasure_apply _ hA, Measure.map_apply hm_sub hA,
      PointConfig.toMeasure_apply _ (hA.preimage hm_sub)]; congr 1
    have heq : (· + c) '' ((shiftPointConfig c ω).pts ∩ A) = ω.pts ∩ (· - c) ⁻¹' A :=
      Set.ext fun y ↦ ⟨fun ⟨x, ⟨hxω, hxA⟩, hxy⟩ ↦ ⟨hxy ▸ hxω, by simpa [← hxy] using hxA⟩,
        fun ⟨hyω, hyA⟩ ↦
          ⟨y - c, ⟨by change y - c + c ∈ ω.pts; rwa [sub_add_cancel], hyA⟩, sub_add_cancel y c⟩⟩
    rw [← heq, (add_left_injective c).encard_image]
  have hprm1 := isPoissonRandomMeasure_toMeasure_poissonConfigMeasure 1 (volume : Measure ℝ)
  have hprm_shift : IsPoissonRandomMeasure P (PointConfig.toMeasure ∘ shiftPointConfig c)
      ((1 : ℝ≥0) • (volume : Measure ℝ)) := by
    have hmap := hprm1.map (f := fun x : ℝ ↦ x - c) (measurable_id.sub_const c)
    rw [show ((1 : ℝ≥0) • (volume : Measure ℝ)).map (fun x : ℝ ↦ x - c) =
      (1 : ℝ≥0) • (volume : Measure ℝ) by
        simp only [one_smul]; exact (measurePreserving_sub_right (volume : Measure ℝ) c).map_eq]
      at hmap
    exact hmap.congr (PointConfig.measurable_toMeasure.comp hm)
      (Filter.Eventually.of_forall fun ω ↦ (hto ω).symm)
  have hlaw_eq : (P.map (shiftPointConfig c)).map PointConfig.toMeasure =
      P.map PointConfig.toMeasure := by
    rw [Measure.map_map PointConfig.measurable_toMeasure hm]; exact hprm_shift.map_eq hprm1
  simpa only [Measure.map_map PointConfig.measurable_ofMeasure PointConfig.measurable_toMeasure,
    show PointConfig.ofMeasure ∘ (PointConfig.toMeasure : PointConfig ℝ → Measure ℝ) = id from
      funext PointConfig.ofMeasure_toMeasure, Measure.map_id] using
    congrArg (fun M : Measure (Measure ℝ) ↦ M.map PointConfig.ofMeasure) hlaw_eq
private def shiftAvgEnv (d N : ℕ) (c : ℝ) (ω : AvgEnv d N) : AvgEnv d N :=
  fun e ↦ shiftPointConfig c (ω e)
private lemma measurePreserving_shiftAvgEnv (d N : ℕ) [NeZero N] (c : ℝ) :
    MeasurePreserving (shiftAvgEnv d N c) (avgEnvLaw d N) (avgEnvLaw d N) := by
  refine measurePreserving_pi (avgEnvMarginal d N) (avgEnvMarginal d N) fun e ↦ ?_
  unfold avgEnvMarginal; split_ifs
  · exact measurePreserving_shiftPointConfig c
  · refine ⟨measurable_shiftPointConfig c, ?_⟩
    rw [Measure.map_dirac' (measurable_shiftPointConfig c)]; congr 1; ext x; simp [shiftPointConfig]
private lemma etaTransition_shiftAvgEnv (d N : ℕ) [NeZero N] (s t : ℝ) (ω : AvgEnv d N) :
    etaTransition d N 0 (t - s) (shiftAvgEnv d N s ω) = etaTransition d N s t ω := by
  let emb : AvgLexEvent d N ↪ AvgLexEvent d N :=
    ⟨fun p ↦ toLex ((ofLex p).1 - s, (ofLex p).2), fun p q h ↦ by
      have h' := congrArg ofLex h; simp only [ofLex_toLex, Prod.mk.injEq] at h'
      exact (congrArg toLex (Prod.ext (sub_left_injective h'.1) h'.2) : p = q)⟩
  have hfinset : avgEventFinset d N 0 (t - s) (shiftAvgEnv d N s ω) =
      (avgEventFinset d N s t ω).map emb := by
    ext q; rw [Finset.mem_map, mem_avgEventFinset]; constructor
    · rintro ⟨he, hpts, h0, hts⟩
      refine ⟨toLex ((ofLex q).1 + s, (ofLex q).2), mem_avgEventFinset.mpr ?_,
        congrArg toLex (Prod.ext (add_sub_cancel_right _ s) rfl)⟩
      simp only [ofLex_toLex]; exact ⟨he, hpts, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨p, hp, rfl⟩
      rcases mem_avgEventFinset.mp hp with ⟨he, hpts, hs_lt, hle_t⟩
      change (avgEdgeEquiv d N).symm (ofLex p).2 ∈ _ ∧
        ((ofLex p).1 - s + s) ∈ (ω ((avgEdgeEquiv d N).symm (ofLex p).2)).pts ∧
        0 < (ofLex p).1 - s ∧ (ofLex p).1 - s ≤ t - s
      exact ⟨he, by simpa [sub_add_cancel] using hpts, by linarith, by linarith⟩
  have hmono : StrictMonoOn emb (↑(avgEventFinset d N s t ω) : Set _) := fun p _ q _ hpq ↦ by
    rw [Prod.Lex.lt_iff] at hpq ⊢; change (ofLex p).1 - s < (ofLex q).1 - s ∨
      (ofLex p).1 - s = (ofLex q).1 - s ∧ (ofLex p).2 < (ofLex q).2
    exact hpq.imp (fun hlt ↦ sub_lt_sub_right hlt s) fun ⟨heq, hlt2⟩ ↦ ⟨congrArg (· - s) heq, hlt2⟩
  unfold etaTransition
  rw [hfinset, ← StrictMonoOn.map_finsetSort emb (avgEventFinset d N s t ω) hmono, List.map_map]
  congr 1
/-- Time-shift stationarity of the law of `etaTransition d N s t` under `avgEnvLaw d N`. -/
theorem map_etaTransition_eq_sub (d N : ℕ) [NeZero N] (s t : ℝ) :
    Measure.map (etaTransition d N s t) (avgEnvLaw d N) =
      Measure.map (etaTransition d N 0 (t - s)) (avgEnvLaw d N) := by
  conv_rhs =>
    rw [← (measurePreserving_shiftAvgEnv d N s).map_eq,
      Measure.map_map (measurable_etaTransition d N 0 (t - s))
        (measurePreserving_shiftAvgEnv d N s).measurable]
  congr 1; funext ω; exact (etaTransition_shiftAvgEnv d N s t ω).symm
private lemma reindex_sym2EdgeAvgMatrix {d N : ℕ} [NeZero N]
    (φ : (Fin d → ZMod N) ≃ (Fin d → ZMod N)) (e : Sym2 (Fin d → ZMod N)) :
    Matrix.reindexAlgEquiv ℝ ℝ φ (sym2EdgeAvgMatrix e) = sym2EdgeAvgMatrix (Sym2.map φ e) := by
  induction e using Sym2.ind with
  | _ x y =>
    ext u v; simp only [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
      Sym2.map_mk, sym2EdgeAvgMatrix_mk, edgeAvgMatrix_apply, edgeAvgUpdate_apply, Pi.single_apply]
    simp_rw [show (φ.symm v = x ∨ φ.symm v = y) ↔ (v = φ x ∨ v = φ y) by
        rw [φ.symm_apply_eq, φ.symm_apply_eq],
      show (if x = φ.symm u then (1 : ℝ) else 0) = if φ x = u then 1 else 0 by
        simp [φ.eq_symm_apply, eq_comm],
      show (if y = φ.symm u then (1 : ℝ) else 0) = if φ y = u then 1 else 0 by
        simp [φ.eq_symm_apply, eq_comm],
      show (if φ.symm v = φ.symm u then (1 : ℝ) else 0) = if v = u then 1 else 0 by
        simp [φ.symm.injective.eq_iff]]
private lemma ae_disjoint_pts_avgEnvLaw (d N : ℕ) [NeZero N] (s t : ℝ) :
    ∀ᵐ ω ∂avgEnvLaw d N, ∀ e₁ ∈ (discreteTorusGraph d N).edgeFinset,
      ∀ e₂ ∈ (discreteTorusGraph d N).edgeFinset, e₁ ≠ e₂ →
        Disjoint ((ω e₁).pts ∩ Set.Ioc s t) ((ω e₂).pts ∩ Set.Ioc s t) := by
  rw [Filter.eventually_all_finset]; intro e₁ he₁; rw [Filter.eventually_all_finset]; intro e₂ he₂
  by_cases hne : e₁ = e₂
  · exact Filter.Eventually.of_forall fun _ h ↦ False.elim (h hne)
  · let P := poissonConfigMeasure 1 (volume : Measure ℝ)
    let g : PointConfig ℝ × ℝ → ℝ≥0∞ :=
      fun q ↦ {r : ℝ × PointConfig ℝ | r.1 ∈ r.2.pts}.indicator 1 (q.2, q.1)
    have hg : Measurable g := measurable_one.indicator
      (measurableSet_mem_pts.preimage (measurable_snd.prodMk measurable_fst))
    let Φ : PointConfig ℝ × PointConfig ℝ → ℝ≥0∞ :=
      fun p ↦ ∑' y : ↑(p.2.pts ∩ Set.Ioc s t), g (p.1, y.1)
    have hΦ : Measurable Φ :=
      measurable_tsum_window_prod (Metric.isBounded_Ioc s t) measurableSet_Ioc hg
    have hint0 : ∫⁻ p, Φ p ∂P.prod P = 0 := by
      rw [lintegral_prod_symm _ hΦ.aemeasurable]
      refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun ω₂ ↦ ?_)
      have _ : Countable ↑(ω₂.pts ∩ Set.Ioc s t) :=
        (ω₂.finite_inter (Metric.isBounded_Ioc s t)).countable.to_subtype
      dsimp only [Φ]
      rw [Pi.zero_apply, lintegral_tsum (f := fun (y : ↑(ω₂.pts ∩ Set.Ioc s t)) x ↦ g (x, y.1))
        fun y ↦ (hg.comp (measurable_id.prodMk measurable_const)).aemeasurable]
      refine tsum_eq_zero_iff.mpr fun y ↦ ?_
      have hs_meas : MeasurableSet {ω' : PointConfig ℝ | y.1 ∈ ω'.pts} :=
        measurableSet_mem_pts.preimage (measurable_const.prodMk measurable_id)
      change ∫⁻ ω₁, ({ω' : PointConfig ℝ | y.1 ∈ ω'.pts}.indicator (1 : PointConfig ℝ → ℝ≥0∞)) ω₁
        ∂P = 0
      rw [lintegral_indicator_one hs_meas]
      exact poissonConfigMeasure_mem_pts 1 (volume : Measure ℝ) y.1
    have hind12 : IndepFun (fun ω : AvgEnv d N ↦ ω e₁) (fun ω : AvgEnv d N ↦ ω e₂)
        (avgEnvLaw d N) := by
      rw [avgEnvLaw_def]; exact (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).indepFun hne
    have hmp_e : ∀ e ∈ (discreteTorusGraph d N).edgeFinset,
        (avgEnvLaw d N).map (fun ω : AvgEnv d N ↦ ω e) = P := fun e he ↦ by
      have hmp := (measurePreserving_eval (avgEnvMarginal d N) e).map_eq
      dsimp only [Function.eval, avgEnvMarginal] at hmp; simp only [he, ↓reduceIte] at hmp
      exact hmp
    have hΦ_comp0 : ∫⁻ ω, Φ (ω e₁, ω e₂) ∂avgEnvLaw d N = 0 := by
      rw [← lintegral_map hΦ ((measurable_pi_apply e₁).prodMk (measurable_pi_apply e₂)),
        hind12.map_prod_eq_prod_map_map (measurable_pi_apply e₁).aemeasurable
          (measurable_pi_apply e₂).aemeasurable, hmp_e e₁ he₁, hmp_e e₂ he₂, hint0]
    filter_upwards [(lintegral_eq_zero_iff
      (hΦ.comp ((measurable_pi_apply e₁).prodMk (measurable_pi_apply e₂)))).mp hΦ_comp0]
      with ω hω0 _
    dsimp only [Function.comp_apply, Φ] at hω0; rw [Pi.zero_apply, tsum_eq_zero_iff] at hω0
    refine Set.disjoint_left.mpr fun τ hτ₁ hτ₂ ↦ ?_
    have hz := hω0 ⟨τ, hτ₂⟩
    have hmem : (τ, ω e₁) ∈ {r : ℝ × PointConfig ℝ | r.1 ∈ r.2.pts} := hτ₁.1
    dsimp only [g] at hz; rw [Set.indicator_of_mem hmem, Pi.one_apply] at hz; exact one_ne_zero hz
/-- Graph-automorphism invariance of the law of `etaTransition d N s t` under `avgEnvLaw d N`. -/
theorem map_etaTransition_reindex_iso (d N : ℕ) [NeZero N]
    (φ : discreteTorusGraph d N ≃g discreteTorusGraph d N) (s t : ℝ) :
    Measure.map (fun ω ↦ Matrix.reindex φ.toEquiv φ.toEquiv (etaTransition d N s t ω))
        (avgEnvLaw d N) = Measure.map (etaTransition d N s t) (avgEnvLaw d N) := by
  let ePerm : Sym2 (Fin d → ZMod N) ≃ Sym2 (Fin d → ZMod N) :=
    { toFun := Sym2.map φ.toEquiv, invFun := Sym2.map φ.toEquiv.symm
      left_inv := fun e ↦ by
        induction e using Sym2.ind with
        | _ x y => exact congrArg₂ (fun a b ↦ s(a, b)) (φ.symm_apply_apply x) (φ.symm_apply_apply y)
      right_inv := fun e ↦ by
        induction e using Sym2.ind with
        | _ x y =>
          exact congrArg₂ (fun a b ↦ s(a, b)) (φ.apply_symm_apply x) (φ.apply_symm_apply y) }
  have he_mem : ∀ e, e ∈ (discreteTorusGraph d N).edgeFinset ↔
      ePerm e ∈ (discreteTorusGraph d N).edgeFinset := fun e ↦ by
    induction e using Sym2.ind with
    | _ x y => simp only [ePerm, mem_edgeFinset, mem_edgeSet]; exact φ.map_rel_iff.symm
  have hmp_perm : MeasurePreserving (fun ω : AvgEnv d N ↦ fun e ↦ ω (ePerm.symm e))
      (avgEnvLaw d N) (avgEnvLaw d N) := by
    have hmp := measurePreserving_piCongrLeft (avgEnvMarginal d N) ePerm
    have hdom : (Measure.pi fun e ↦ avgEnvMarginal d N (ePerm e)) = avgEnvLaw d N := by
      change (Measure.pi fun e ↦ avgEnvMarginal d N (ePerm e)) = Measure.pi (avgEnvMarginal d N)
      congr 1; ext e; unfold avgEnvMarginal; simp only [← he_mem e]
    have hfn : ⇑(MeasurableEquiv.piCongrLeft (fun _ ↦ PointConfig ℝ) ePerm) =
        fun ω : AvgEnv d N ↦ fun e ↦ ω (ePerm.symm e) := by
      ext ω e; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    rwa [hdom, hfn] at hmp
  have hae_eq :
      (fun ω ↦ Matrix.reindex φ.toEquiv φ.toEquiv (etaTransition d N s t ω)) =ᵐ[avgEnvLaw d N]
      fun ω ↦ etaTransition d N s t (fun e ↦ ω (ePerm.symm e)) := by
    filter_upwards [ae_disjoint_pts_avgEnvLaw d N s t] with ω hdisj
    change Matrix.reindexAlgEquiv ℝ ℝ φ.toEquiv (etaTransition d N s t ω) =
      etaTransition d N s t (fun e ↦ ω (ePerm.symm e))
    unfold etaTransition; rw [map_list_prod, List.map_map]
    rw [show (⇑(Matrix.reindexAlgEquiv ℝ ℝ φ.toEquiv) ∘ fun p : AvgLexEvent d N ↦
        sym2EdgeAvgMatrix ((avgEdgeEquiv d N).symm (ofLex p).2)) =
      fun p ↦ sym2EdgeAvgMatrix (ePerm ((avgEdgeEquiv d N).symm (ofLex p).2)) from
        funext fun _ ↦ reindex_sym2EdgeAvgMatrix φ.toEquiv _]
    let mapEv : AvgLexEvent d N ↪ AvgLexEvent d N :=
      ⟨fun p ↦ toLex ((ofLex p).1, avgEdgeEquiv d N (ePerm ((avgEdgeEquiv d N).symm (ofLex p).2))),
        fun p q h ↦ by
          have h' := congrArg ofLex h; simp only [ofLex_toLex, Prod.mk.injEq] at h'
          exact (congrArg toLex (Prod.ext h'.1 ((avgEdgeEquiv d N).symm.injective
            (ePerm.injective ((avgEdgeEquiv d N).injective h'.2)))) : p = q)⟩
    have hfinset_eq : avgEventFinset d N s t (fun e ↦ ω (ePerm.symm e)) =
        (avgEventFinset d N s t ω).map mapEv := by
      ext q; rw [Finset.mem_map, mem_avgEventFinset]; constructor
      · rintro ⟨he, hpts⟩
        let e₀ := ePerm.symm ((avgEdgeEquiv d N).symm (ofLex q).2)
        refine ⟨toLex ((ofLex q).1, avgEdgeEquiv d N e₀), mem_avgEventFinset.mpr ?_, ?_⟩
        · simp only [ofLex_toLex, Equiv.symm_apply_apply]
          exact ⟨(he_mem e₀).mpr (by simp [e₀, he]), hpts⟩
        · have h2 : avgEdgeEquiv d N (ePerm ((avgEdgeEquiv d N).symm (avgEdgeEquiv d N e₀))) =
              (ofLex q).2 := by simp [e₀]
          change toLex ((ofLex q).1,
            avgEdgeEquiv d N (ePerm ((avgEdgeEquiv d N).symm (avgEdgeEquiv d N e₀)))) = q
          rw [h2]; rfl
      · rintro ⟨p, hp, rfl⟩
        rcases mem_avgEventFinset.mp hp with ⟨he, hpts⟩
        let r' := avgEdgeEquiv d N (ePerm ((avgEdgeEquiv d N).symm (ofLex p).2))
        change (avgEdgeEquiv d N).symm r' ∈ _ ∧
          (ofLex p).1 ∈ (ω (ePerm.symm ((avgEdgeEquiv d N).symm r'))).pts ∩ _
        simpa only [r', Equiv.symm_apply_apply] using ⟨(he_mem _).mp he, hpts⟩
    have hmono : StrictMonoOn mapEv (↑(avgEventFinset d N s t ω) : Set _) :=
      fun p hp q hq hpq ↦ by
        rw [Prod.Lex.lt_iff] at hpq ⊢
        change (ofLex p).1 < (ofLex q).1 ∨ (ofLex p).1 = (ofLex q).1 ∧ _
        rcases hpq with hlt | ⟨heq_t, hlt_r⟩
        · exact Or.inl hlt
        · exfalso
          have hp' := mem_avgEventFinset.mp hp; have hq' := mem_avgEventFinset.mp hq
          exact Set.disjoint_left.mp (hdisj _ hp'.1 _ hq'.1 fun h ↦
            hlt_r.ne ((avgEdgeEquiv d N).symm.injective h)) hp'.2 (heq_t ▸ hq'.2)
    rw [hfinset_eq, ← StrictMonoOn.map_finsetSort mapEv (avgEventFinset d N s t ω) hmono,
      List.map_map]; congr 1; refine List.map_congr_left fun p _ ↦ ?_
    change sym2EdgeAvgMatrix (ePerm ((avgEdgeEquiv d N).symm (ofLex p).2)) = sym2EdgeAvgMatrix
      ((avgEdgeEquiv d N).symm (avgEdgeEquiv d N (ePerm ((avgEdgeEquiv d N).symm (ofLex p).2))))
    rw [Equiv.symm_apply_apply]
  rw [Measure.map_congr hae_eq,
    show (fun ω : AvgEnv d N ↦ etaTransition d N s t (fun e ↦ ω (ePerm.symm e))) =
      etaTransition d N s t ∘ fun ω e ↦ ω (ePerm.symm e) from rfl,
    ← Measure.map_map (measurable_etaTransition d N s t) hmp_perm.measurable, hmp_perm.map_eq]
/-- Lattice-translation invariance of the law of `etaTransition d N s t` on `Fin d → ZMod N`. -/
theorem map_etaTransition_translate (d N : ℕ) [NeZero N] (z : Fin d → ZMod N) (s t : ℝ) :
    Measure.map (fun ω ↦ Matrix.of fun x y ↦ etaTransition d N s t ω (x + z) (y + z))
        (avgEnvLaw d N) = Measure.map (etaTransition d N s t) (avgEnvLaw d N) := by
  have heq : (fun ω ↦ Matrix.of fun x y ↦ etaTransition d N s t ω (x + z) (y + z)) =
      fun ω ↦ Matrix.reindex (discreteTorusTranslateIso d N (-z)).toEquiv
        (discreteTorusTranslateIso d N (-z)).toEquiv (etaTransition d N s t ω) := by
    ext ω x y; change etaTransition d N s t ω (x + z) (y + z) =
      etaTransition d N s t ω ((discreteTorusTranslateIso d N (-z)).symm x)
        ((discreteTorusTranslateIso d N (-z)).symm y); simp [sub_neg_eq_add]
  rw [heq]; exact map_etaTransition_reindex_iso d N (discreteTorusTranslateIso d N (-z)) s t
/-- Reflection (negation) invariance of the law of `etaTransition d N s t` on `Fin d → ZMod N`. -/
theorem map_etaTransition_neg (d N : ℕ) [NeZero N] (s t : ℝ) :
    Measure.map (fun ω ↦ Matrix.of fun x y ↦ etaTransition d N s t ω (-x) (-y))
        (avgEnvLaw d N) = Measure.map (etaTransition d N s t) (avgEnvLaw d N) :=
  map_etaTransition_reindex_iso d N (discreteTorusNegIso d N) s t
/-- Coordinate-permutation invariance of the law of `etaTransition d N s t` on `Fin d → ZMod N`. -/
theorem map_etaTransition_perm (d N : ℕ) [NeZero N] (σ : Fin d ≃ Fin d) (s t : ℝ) :
    Measure.map (fun ω ↦ Matrix.of fun x y ↦ etaTransition d N s t ω (x ∘ σ) (y ∘ σ))
        (avgEnvLaw d N) = Measure.map (etaTransition d N s t) (avgEnvLaw d N) :=
  map_etaTransition_reindex_iso d N (discreteTorusPermIso d N σ.symm) s t

/-- When no edge clock rings in `(s, t]`, `etaTransition d N s t ω = 1`. -/
theorem etaTransition_eq_one_of_forall_ncard_eq_zero (d N : ℕ) [NeZero N] {s t : ℝ}
    {ω : AvgEnv d N}
    (h0 : ∀ e ∈ (discreteTorusGraph d N).edgeFinset, ((ω e).pts ∩ Set.Ioc s t).ncard = 0) :
    etaTransition d N s t ω = 1 := by
  have hemp : avgEventFinset d N s t ω = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
    rcases mem_avgEventFinset.mp hp with ⟨he, hτ⟩
    rwa [(Set.ncard_eq_zero ((ω _).finite_inter (Metric.isBounded_Ioc s t))).mp (h0 _ he)] at hτ
  simp [etaTransition, hemp]

/-- When exactly one clock ring occurs in `(s, t]` on edge `e₀`, `etaTransition d N s t ω`
equals `sym2EdgeAvgMatrix e₀`. -/
theorem etaTransition_eq_of_single_edge_ncard_eq_one (d N : ℕ) [NeZero N] {s t : ℝ}
    {e₀ : Sym2 (Fin d → ZMod N)} (he₀ : e₀ ∈ (discreteTorusGraph d N).edgeFinset)
    {ω : AvgEnv d N} (h1 : ((ω e₀).pts ∩ Set.Ioc s t).ncard = 1)
    (h0 : ∀ e ∈ (discreteTorusGraph d N).edgeFinset, e ≠ e₀ →
      ((ω e).pts ∩ Set.Ioc s t).ncard = 0) :
    etaTransition d N s t ω = sym2EdgeAvgMatrix e₀ := by
  obtain ⟨τ₀, hτ₀⟩ := Set.ncard_eq_one.mp h1
  have hS : avgEventFinset d N s t ω = {toLex (τ₀, avgEdgeEquiv d N e₀)} := by
    ext p; rw [Finset.mem_singleton, mem_avgEventFinset]; constructor
    · rintro ⟨he, hmem⟩
      let e := (avgEdgeEquiv d N).symm (ofLex p).2; by_cases hee₀ : e = e₀
      · have hm : (ofLex p).1 ∈ (ω e₀).pts ∩ Set.Ioc s t := hee₀ ▸ hmem
        rw [hτ₀, Set.mem_singleton_iff] at hm; exact congrArg toLex (Prod.ext hm
          (hee₀ ▸ ((avgEdgeEquiv d N).apply_symm_apply (ofLex p).2).symm))
      · rw [(Set.ncard_eq_zero ((ω e).finite_inter (Metric.isBounded_Ioc s t))).mp
          (h0 e he hee₀)] at hmem
        exact False.elim hmem
    · rintro rfl; simp only [ofLex_toLex, Equiv.symm_apply_apply]
      exact ⟨he₀, hτ₀ ▸ Set.mem_singleton τ₀⟩
  simp [etaTransition, hS]

private lemma l2Sq_sym2EdgeAvgMatrix_le (d N : ℕ) [NeZero N]
    (e : Sym2 (Fin d → ZMod N)) (η : (Fin d → ZMod N) → ℝ) :
    (∑ z : Fin d → ZMod N, torusUniform d N z *
        ((η ᵥ* sym2EdgeAvgMatrix e) z / torusUniform d N z - 1) ^ 2) ≤
      ∑ z : Fin d → ZMod N, torusUniform d N z * (η z / torusUniform d N z - 1) ^ 2 := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [sym2EdgeAvgMatrix_mk, vecMul_edgeAvgMatrix]
    by_cases hxy : x = y
    · subst hxy; rw [edgeAvgUpdate_self]
    · have hzero : ∀ z ∈ (Finset.univ : Finset (Fin d → ZMod N)), z ∉ ({x, y} : Finset _) →
          torusUniform d N z * (edgeAvgUpdate x y η z / torusUniform d N z - 1) ^ 2 -
            torusUniform d N z * (η z / torusUniform d N z - 1) ^ 2 = 0 := fun z _ hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        simp [edgeAvgUpdate_apply, hz.1, hz.2]
      have hdiff : (∑ z : Fin d → ZMod N,
          torusUniform d N z * (edgeAvgUpdate x y η z / torusUniform d N z - 1) ^ 2) -
          ∑ z : Fin d → ZMod N, torusUniform d N z * (η z / torusUniform d N z - 1) ^ 2 =
          -(1 / (2 * (N : ℝ) ^ d)) * (η x / torusUniform d N x - η y / torusUniform d N y) ^ 2 := by
        rw [← Finset.sum_sub_distrib,
          ← Finset.sum_subset (s₁ := {x, y}) (Finset.subset_univ _) hzero, Finset.sum_pair hxy]
        simp only [edgeAvgUpdate_apply, true_or, or_true, ↓reduceIte, torusUniform_apply]
        have hNd : ((N : ℝ) ^ d) ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne N))
        field_simp [hNd]; ring
      have hnn : 0 ≤ (1 / (2 * (N : ℝ) ^ d)) *
          (η x / torusUniform d N x - η y / torusUniform d N y) ^ 2 := by positivity
      linarith

private lemma l2Sq_list_prod_sym2EdgeAvgMatrix_le (d N : ℕ) [NeZero N]
    (L : List (Sym2 (Fin d → ZMod N))) (η : (Fin d → ZMod N) → ℝ) :
    (∑ z : Fin d → ZMod N, torusUniform d N z *
        ((η ᵥ* (L.map sym2EdgeAvgMatrix).prod) z / torusUniform d N z - 1) ^ 2) ≤
      ∑ z : Fin d → ZMod N, torusUniform d N z * (η z / torusUniform d N z - 1) ^ 2 := by
  induction L generalizing η with
  | nil => simp
  | cons e L ih =>
    simp only [List.map_cons, List.prod_cons, ← Matrix.vecMul_vecMul]
    exact (ih (η ᵥ* sym2EdgeAvgMatrix e)).trans (l2Sq_sym2EdgeAvgMatrix_le d N e η)

/-- Pathwise $L^2(\pi)$ energy of `etaProcess d N ξ t ω` is non-increasing in `t ≥ 0` for every
clock realization `ω`. -/
theorem l2Sq_etaProcess_antitoneOn (d N : ℕ) [NeZero N]
    (ξ : (Fin d → ZMod N) → ℝ) (ω : AvgEnv d N) :
    AntitoneOn (fun t : ℝ ↦ ∑ z : Fin d → ZMod N, torusUniform d N z *
      (etaProcess d N ξ t ω z / torusUniform d N z - 1) ^ 2) (Set.Ici 0) := by
  intro s hs t _ hst
  dsimp only
  rw [etaProcess_eq_vecMul_etaTransition d N ξ hs hst ω]
  unfold etaTransition
  let L : List (Sym2 (Fin d → ZMod N)) :=
    ((avgEventFinset d N s t ω).sort (· ≤ ·)).map fun p ↦ (avgEdgeEquiv d N).symm (ofLex p).2
  have hmap : (((avgEventFinset d N s t ω).sort (· ≤ ·)).map fun p ↦
      sym2EdgeAvgMatrix ((avgEdgeEquiv d N).symm (ofLex p).2)) = L.map sym2EdgeAvgMatrix := by
    simp [L]
  rw [hmap]
  exact l2Sq_list_prod_sym2EdgeAvgMatrix_le d N L (etaProcess d N ξ s ω)

end Papers.arxiv_2311_14176
end
