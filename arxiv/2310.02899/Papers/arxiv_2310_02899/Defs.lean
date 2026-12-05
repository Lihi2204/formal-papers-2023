module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalle Koskinen, "Infinite volume Gibbs
   states of the generalized mean-field orthoplicial model", arXiv:2310.02899 (v1),
   https://arxiv.org/abs/2310.02899v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Monoid

/-!
# Core Domains, Macrostates, and Microcanonical Measures

Domains (`domainA`, `domainABoundary`, `domainAClosureNZ`, `domainAE2`), macrostates
(`magnetization`, `particleNumber`), infinite-volume weak convergence (`LocallyWeaklyConverges`,
`limitingStates`), simplex measures via flag coordinates (`simplexMeasure`), and microcanonical
measures and partition functions (`microMeasureRaw`, `microPartitionFn`, `microProb`) for
`arXiv:2310.02899v1`.

## Main declarations

- Domains & Euclidean bridge: `domainA`, `domainABoundary`, `domainAClosureNZ`, `prodToE2`,
  `domainAE2`.
- Macrostates & weak convergence: `magnetization`, `particleNumber`, `spinZeroPad`, `projFin`,
  `projNat`, `LocallyWeaklyConverges`, `limitingStates`.
- Simplex & microcanonical ensemble: `flagSimplexSet`, `flagSimplexMap`, `simplexMeasureFin`,
  `simplexMeasure`, `posSignIdx`, `negSignIdx`, `combineSign`, `microSignTerm`,
  `microMeasureRaw`, `microPartitionFn`, `microProb`.

## Source correspondence

Read against `main.tex` (`arXiv:2310.02899v1`):

- `sec:Heuristics` (`main.tex:104-116`, `158-168`): `domainA`, `magnetization`,
  `particleNumber`, `LocallyWeaklyConverges`, `limitingStates`.
- `sec:Microcanonical probability measures` (`main.tex:671-695`, `754-781`): `flagSimplexSet`,
  `flagSimplexMap`, `simplexMeasure`, `microMeasureRaw`, `microPartitionFn`, `microProb`.

## Formalization Notes

- At `main.tex:757`, `Z_n(M, N)[f]` on `∂𝒜 \ {0}` wrote `S_n(N)[f]` uniformly without flipping
  spin signs when `M = -N`; `microMeasureRaw` applies `fun x i ↦ -x i` when `M = -N`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2310_02899

/-! ### Domains and Euclidean Bridges -/

section Domains

/-- The open triangular cone `𝒜 = {(m, ρ) : ρ > 0 ∧ |m| < ρ}`. -/
def domainA : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.2 ∧ |p.1| < p.2}

/-- Definitional expansion of `domainA`. -/
theorem domainA_def : domainA = {p : ℝ × ℝ | 0 < p.2 ∧ |p.1| < p.2} := by rfl

@[simp]
theorem mem_domainA_iff {m ρ : ℝ} : (m, ρ) ∈ domainA ↔ 0 < ρ ∧ |m| < ρ := by rfl

/-- Strict positivity of `ρ` on `domainA`. -/
theorem pos_snd_of_mem_domainA {m ρ : ℝ} (h : (m, ρ) ∈ domainA) : 0 < ρ :=
  (mem_domainA_iff.mp h).1

/-- Positivity of `(ρ + m) / 2` on `domainA`. -/
theorem pos_add_div_two_of_mem_domainA {m ρ : ℝ} (h : (m, ρ) ∈ domainA) :
    0 < (ρ + m) / 2 := by
  have habs := abs_lt.mp (mem_domainA_iff.mp h).2
  linarith

/-- Positivity of `(ρ - m) / 2` on `domainA`. -/
theorem pos_sub_div_two_of_mem_domainA {m ρ : ℝ} (h : (m, ρ) ∈ domainA) :
    0 < (ρ - m) / 2 := by
  have habs := abs_lt.mp (mem_domainA_iff.mp h).2
  linarith

/-- Openness of `domainA` in `ℝ × ℝ`. -/
theorem isOpen_domainA : IsOpen domainA := by
  have h1 : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
  have h2 : IsOpen {p : ℝ × ℝ | |p.1| < p.2} :=
    isOpen_lt (continuous_abs.comp continuous_fst) continuous_snd
  rw [domainA_def]
  exact h1.inter h2

/-- Convexity of `domainA` in `ℝ × ℝ`. -/
theorem convex_domainA : Convex ℝ domainA := by
  intro p hp q hq a b ha hb hab
  rw [mem_domainA_iff] at hp hq ⊢
  change 0 < (a * p.2 + b * q.2) ∧ |a * p.1 + b * q.1| < a * p.2 + b * q.2
  have hpos : 0 < a * p.2 + b * q.2 := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hq.1
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hp.1) (mul_nonneg hb hq.1.le)
  refine ⟨hpos, ?_⟩
  have htri : |a * p.1 + b * q.1| ≤ |a * p.1| + |b * q.1| := abs_add_le _ _
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at htri
  have hlt1 : a * |p.1| ≤ a * p.2 := mul_le_mul_of_nonneg_left hp.2.le ha
  have hlt2 : b * |q.1| ≤ b * q.2 := mul_le_mul_of_nonneg_left hq.2.le hb
  have hstrict : a * |p.1| + b * |q.1| < a * p.2 + b * q.2 := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hq.2
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp.2 ha_pos) hlt2
  linarith

/-- Nonzero boundary `∂𝒜 \ {0} = {(m, ρ) : ρ > 0 ∧ |m| = ρ}`. -/
def domainABoundary : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.2 ∧ |p.1| = p.2}

@[simp]
theorem mem_domainABoundary_iff {m ρ : ℝ} :
    (m, ρ) ∈ domainABoundary ↔ 0 < ρ ∧ |m| = ρ := by rfl

/-- Punctured closure `𝒜̄ \ {0} = {(m, ρ) : ρ > 0 ∧ |m| ≤ ρ}`. -/
def domainAClosureNZ : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.2 ∧ |p.1| ≤ p.2}

@[simp]
theorem mem_domainAClosureNZ_iff {m ρ : ℝ} :
    (m, ρ) ∈ domainAClosureNZ ↔ 0 < ρ ∧ |m| ≤ ρ := by rfl

/-- Continuous linear equivalence between `ℝ × ℝ` and `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def prodToE2 : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := WithLp.toLp 2 ![p.1, p.2]
  invFun v := (v 0, v 1)
  left_inv _ := rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl
  map_add' p q := by
    ext i
    fin_cases i <;> rfl
  map_smul' c p := by
    ext i
    fin_cases i <;> rfl
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  continuous_invFun :=
    ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))).prodMk
      ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)))

/-- Evaluates `prodToE2 (m, ρ)` at index `0`. -/
@[simp]
theorem prodToE2_apply_zero (m ρ : ℝ) : prodToE2 (m, ρ) 0 = m := by rfl

/-- Evaluates `prodToE2 (m, ρ)` at index `1`. -/
@[simp]
theorem prodToE2_apply_one (m ρ : ℝ) : prodToE2 (m, ρ) 1 = ρ := by rfl

/-- Evaluates `prodToE2.symm v` in `ℝ × ℝ`. -/
@[simp]
theorem prodToE2_symm_apply (v : EuclideanSpace ℝ (Fin 2)) :
    prodToE2.symm v = (v 0, v 1) := by rfl

/-- The open triangular cone `𝒜` viewed inside `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def domainAE2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  prodToE2 '' domainA

@[simp]
theorem mem_domainAE2_iff {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ domainAE2 ↔ (v 0, v 1) ∈ domainA := by
  rw [domainAE2, Set.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [prodToE2_apply_zero, prodToE2_apply_one]
    exact hp
  · intro hv
    exact ⟨(v 0, v 1), hv, by ext i; fin_cases i <;> rfl⟩

/-- Openness of `domainAE2` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_domainAE2 : IsOpen domainAE2 :=
  prodToE2.toHomeomorph.isOpen_image.mpr isOpen_domainA

/-- Convexity of `domainAE2` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem convex_domainAE2 : Convex ℝ domainAE2 :=
  convex_domainA.linear_image (prodToE2 : (ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))

end Domains

/-! ### Macrostates, Projections, and Infinite-Volume Weak Convergence -/

section MacrostatesAndWeakLimit

/-- Total magnetization `M_n(ϕ) = ∑_{i=1}^n ϕ_i`. -/
def magnetization (n : ℕ) (ϕ : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ϕ i

/-- Definitional expansion of `magnetization`. -/
theorem magnetization_def (n : ℕ) (ϕ : Fin n → ℝ) :
    magnetization n ϕ = ∑ i : Fin n, ϕ i := by rfl

/-- Total particle number / $\ell^1$-norm `N_n(ϕ) = ∑_{i=1}^n |ϕ_i|`. -/
def particleNumber (n : ℕ) (ϕ : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, |ϕ i|

/-- Definitional expansion of `particleNumber`. -/
theorem particleNumber_def (n : ℕ) (ϕ : Fin n → ℝ) :
    particleNumber n ϕ = ∑ i : Fin n, |ϕ i| := by rfl

/-- Bound `|M_n(ϕ)| ≤ N_n(ϕ)`. -/
theorem abs_magnetization_le_particleNumber (n : ℕ) (ϕ : Fin n → ℝ) :
    |magnetization n ϕ| ≤ particleNumber n ϕ := by
  rw [magnetization_def, particleNumber_def]
  exact Finset.abs_sum_le_sum_abs _ _

private lemma continuous_sum_fin {n : ℕ} (f : Fin n → (Fin n → ℝ) → ℝ)
    (hf : ∀ i, Continuous (f i)) : Continuous (fun ϕ ↦ ∑ i : Fin n, f i ϕ) := by
  classical
  have hgen : ∀ s : Finset (Fin n), Continuous (fun ϕ ↦ ∑ i ∈ s, f i ϕ) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s _ ih =>
      have heq : (fun ϕ ↦ ∑ i ∈ insert a s, f i ϕ) = fun ϕ ↦ f a ϕ + ∑ i ∈ s, f i ϕ := by
        funext ϕ; exact Finset.sum_insert ‹a ∉ s›
      rw [heq]; exact (hf a).add ih
  exact hgen Finset.univ

/-- Continuity of `magnetization n`. -/
theorem continuous_magnetization (n : ℕ) : Continuous (magnetization n) := by
  have heq : magnetization n = fun ϕ ↦ ∑ i : Fin n, ϕ i := funext (magnetization_def n)
  rw [heq]
  exact continuous_sum_fin (fun i ϕ ↦ ϕ i) fun i ↦ continuous_apply i

/-- Measurability of `magnetization n`. -/
theorem measurable_magnetization (n : ℕ) : Measurable (magnetization n) :=
  (continuous_magnetization n).measurable

/-- Continuity of `particleNumber n`. -/
theorem continuous_particleNumber (n : ℕ) : Continuous (particleNumber n) := by
  have heq : particleNumber n = fun ϕ ↦ ∑ i : Fin n, |ϕ i| := funext (particleNumber_def n)
  rw [heq]
  exact continuous_sum_fin (fun i ϕ ↦ |ϕ i|) fun i ↦ continuous_abs.comp (continuous_apply i)

/-- Measurability of `particleNumber n`. -/
theorem measurable_particleNumber (n : ℕ) : Measurable (particleNumber n) :=
  (continuous_particleNumber n).measurable

/-- Zero-padding extension `(Fin n → ℝ) → (ℕ → ℝ)` putting `0` on `i ≥ n`. -/
def spinZeroPad (n : ℕ) (ϕ : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : i < n then ϕ ⟨i, h⟩ else 0

theorem spinZeroPad_def (n : ℕ) (ϕ : Fin n → ℝ) (i : ℕ) :
    spinZeroPad n ϕ i = if h : i < n then ϕ ⟨i, h⟩ else 0 := by rfl

@[simp]
theorem spinZeroPad_of_lt {n : ℕ} (ϕ : Fin n → ℝ) {i : ℕ} (h : i < n) :
    spinZeroPad n ϕ i = ϕ ⟨i, h⟩ := by
  rw [spinZeroPad_def]
  split_ifs
  rfl

@[simp]
theorem spinZeroPad_of_le {n : ℕ} (ϕ : Fin n → ℝ) {i : ℕ} (h : n ≤ i) :
    spinZeroPad n ϕ i = 0 := by
  rw [spinZeroPad_def]
  split_ifs with hlt
  · exact absurd hlt (not_lt_of_ge h)
  · rfl

/-- Continuity of `spinZeroPad n`. -/
theorem continuous_spinZeroPad (n : ℕ) : Continuous (spinZeroPad n) := by
  refine continuous_pi fun i ↦ ?_
  by_cases h : i < n
  · have heq : (fun ϕ : Fin n → ℝ ↦ spinZeroPad n ϕ i) = fun ϕ ↦ ϕ ⟨i, h⟩ := by
      funext ϕ; exact spinZeroPad_of_lt ϕ h
    rw [heq]; exact continuous_apply _
  · have heq : (fun ϕ : Fin n → ℝ ↦ spinZeroPad n ϕ i) = fun _ ↦ 0 := by
      funext ϕ; exact spinZeroPad_of_le ϕ (not_lt.mp h)
    rw [heq]; exact continuous_const

/-- Measurability of `spinZeroPad n`. -/
theorem measurable_spinZeroPad (n : ℕ) : Measurable (spinZeroPad n) :=
  (continuous_spinZeroPad n).measurable

/-- Coordinate projection `(Fin n → ℝ) → (I → ℝ)` when `∀ i ∈ I, i < n`. -/
def projFin (n : ℕ) (I : Finset ℕ) (hI : ∀ i ∈ I, i < n) (ϕ : Fin n → ℝ) (i : I) : ℝ :=
  ϕ ⟨i.1, hI i.1 i.2⟩

theorem projFin_apply (n : ℕ) (I : Finset ℕ) (hI : ∀ i ∈ I, i < n) (ϕ : Fin n → ℝ) (i : I) :
    projFin n I hI ϕ i = ϕ ⟨i.1, hI i.1 i.2⟩ := by rfl

/-- Coordinate projection `(ℕ → ℝ) → (I → ℝ)`. -/
def projNat (I : Finset ℕ) (ϕ : ℕ → ℝ) (i : I) : ℝ :=
  ϕ i.1

theorem projNat_apply (I : Finset ℕ) (ϕ : ℕ → ℝ) (i : I) :
    projNat I ϕ i = ϕ i.1 := by rfl

@[simp]
theorem projNat_comp_spinZeroPad {n : ℕ} {I : Finset ℕ} (hI : ∀ i ∈ I, i < n) (ϕ : Fin n → ℝ) :
    projNat I (spinZeroPad n ϕ) = projFin n I hI ϕ := by
  ext i
  rw [projNat_apply, projFin_apply, spinZeroPad_of_lt ϕ (hI i.1 i.2)]

/-- Continuity of `projFin`. -/
theorem continuous_projFin {n : ℕ} {I : Finset ℕ} (hI : ∀ i ∈ I, i < n) :
    Continuous (projFin n I hI) :=
  continuous_pi fun i ↦ by
    simpa only [projFin_apply] using
      (continuous_apply (⟨i.1, hI i.1 i.2⟩ : Fin n) : Continuous fun ϕ : Fin n → ℝ ↦ ϕ _)

/-- Continuity of `projNat`. -/
theorem continuous_projNat (I : Finset ℕ) : Continuous (projNat I) :=
  continuous_pi fun i ↦ by simpa only [projNat_apply] using continuous_apply i.1

/-- Infinite-volume local weak convergence `μ_n → μ_∞` on local bounded continuous
observables `f ∈ C_b(ℝ^I)` (`main.tex:104-108`). -/
def LocallyWeaklyConverges (μ : (n : ℕ) → Measure (Fin n → ℝ))
    (μ_inf : Measure (ℕ → ℝ)) : Prop :=
  ∀ (I : Finset ℕ) (f : (I → ℝ) →ᵇ ℝ),
    Tendsto (fun n ↦ ∫ ϕ : Fin n → ℝ, f (projNat I (spinZeroPad n ϕ)) ∂(μ n))
      atTop (𝓝 (∫ ϕ : ℕ → ℝ, f (projNat I ϕ) ∂μ_inf))

theorem locallyWeaklyConverges_def (μ : (n : ℕ) → Measure (Fin n → ℝ))
    (μ_inf : Measure (ℕ → ℝ)) :
    LocallyWeaklyConverges μ μ_inf ↔
      ∀ (I : Finset ℕ) (f : (I → ℝ) →ᵇ ℝ),
        Tendsto (fun n ↦ ∫ ϕ : Fin n → ℝ, f (projNat I (spinZeroPad n ϕ)) ∂(μ n))
          atTop (𝓝 (∫ ϕ : ℕ → ℝ, f (projNat I ϕ) ∂μ_inf)) := by rfl

/-- Set of infinite-volume limit points `𝒢_∞` in `ProbabilityMeasure (ℕ → ℝ)`
(`main.tex:111-116`). -/
def limitingStates (μ : (n : ℕ) → Measure (Fin n → ℝ)) :
    Set (ProbabilityMeasure (ℕ → ℝ)) :=
  {ν : ProbabilityMeasure (ℕ → ℝ) |
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ (I : Finset ℕ) (f : (I → ℝ) →ᵇ ℝ),
        Tendsto (fun k ↦ ∫ ϕ : Fin (ns k) → ℝ, f (projNat I (spinZeroPad (ns k) ϕ)) ∂(μ (ns k)))
          atTop (𝓝 (∫ ϕ : ℕ → ℝ, f (projNat I ϕ) ∂(ν : Measure (ℕ → ℝ))))}

theorem mem_limitingStates_iff (μ : (n : ℕ) → Measure (Fin n → ℝ))
    (ν : ProbabilityMeasure (ℕ → ℝ)) :
    ν ∈ limitingStates μ ↔
      ∃ ns : ℕ → ℕ, StrictMono ns ∧
        ∀ (I : Finset ℕ) (f : (I → ℝ) →ᵇ ℝ),
          Tendsto
            (fun k ↦ ∫ ϕ : Fin (ns k) → ℝ, f (projNat I (spinZeroPad (ns k) ϕ)) ∂(μ (ns k)))
            atTop (𝓝 (∫ ϕ : ℕ → ℝ, f (projNat I ϕ) ∂(ν : Measure (ℕ → ℝ)))) := by rfl

end MacrostatesAndWeakLimit

/-! ### Simplex Measures and Microcanonical Probability Measures -/

section MicrocanonicalDefs

/-- Flag simplex region `{y ∈ ℝ^m : 0 ≤ y_0 ≤ ... ≤ y_{m-1} ≤ r}`. -/
def flagSimplexSet (m : ℕ) (r : ℝ) : Set (Fin m → ℝ) :=
  {y : Fin m → ℝ | (∀ i, 0 ≤ y i ∧ y i ≤ r) ∧ Monotone y}

theorem mem_flagSimplexSet_iff {m : ℕ} {r : ℝ} {y : Fin m → ℝ} :
    y ∈ flagSimplexSet m r ↔ (∀ i, 0 ≤ y i ∧ y i ≤ r) ∧ Monotone y := by rfl

/-- Flag-coordinate inverse map sending `y : Fin m → ℝ` to simplex differences in
`Fin (m + 1) → ℝ`. -/
def flagSimplexMap (m : ℕ) (r : ℝ) (y : Fin m → ℝ) (j : Fin (m + 1)) : ℝ :=
  (if h1 : j.1 < m then y ⟨j.1, h1⟩ else r) -
    (if h0 : 0 < j.1 then y ⟨j.1 - 1, by omega⟩ else 0)

theorem flagSimplexMap_def (m : ℕ) (r : ℝ) (y : Fin m → ℝ) (j : Fin (m + 1)) :
    flagSimplexMap m r y j =
      (if h1 : j.1 < m then y ⟨j.1, h1⟩ else r) -
        (if h0 : 0 < j.1 then y ⟨j.1 - 1, by omega⟩ else 0) := by rfl

/-- Continuity of `flagSimplexMap m r`. -/
theorem continuous_flagSimplexMap (m : ℕ) (r : ℝ) : Continuous (flagSimplexMap m r) := by
  refine continuous_pi fun j ↦ ?_
  have heq : (fun y : Fin m → ℝ ↦ flagSimplexMap m r y j) =
      fun y ↦ (if h1 : j.1 < m then y ⟨j.1, h1⟩ else r) -
        (if h0 : 0 < j.1 then y ⟨j.1 - 1, by omega⟩ else 0) := by
    funext y; exact flagSimplexMap_def m r y j
  rw [heq]
  refine Continuous.sub ?_ ?_
  · split_ifs
    · exact continuous_apply _
    · exact continuous_const
  · split_ifs
    · exact continuous_apply _
    · exact continuous_const

/-- Measurability of `flagSimplexMap m r`. -/
theorem measurable_flagSimplexMap (m : ℕ) (r : ℝ) : Measurable (flagSimplexMap m r) :=
  (continuous_flagSimplexMap m r).measurable

/-- Measurability of `flagSimplexSet m r`. -/
theorem measurableSet_flagSimplexSet (m : ℕ) (r : ℝ) : MeasurableSet (flagSimplexSet m r) := by
  have heq : flagSimplexSet m r =
      (⋂ i : Fin m, {y : Fin m → ℝ | 0 ≤ y i ∧ y i ≤ r}) ∩
        (⋂ p : {p : Fin m × Fin m // p.1 ≤ p.2}, {y : Fin m → ℝ | y p.1.1 ≤ y p.1.2}) := by
    ext y
    simp only [mem_flagSimplexSet_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq, Subtype.forall,
      Prod.forall]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i j hij ↦ h2 hij⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun i j hij ↦ h2 i j hij⟩⟩
  rw [heq]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i ↦ ?_) (MeasurableSet.iInter fun p ↦ ?_)
  · exact (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) r)).preimage (measurable_pi_apply i)
  · exact measurableSet_le (measurable_pi_apply p.1.1) (measurable_pi_apply p.1.2)

/-- Uniform `(k - 1)`-dimensional `r`-scaled simplex measure on `Fin k → ℝ` (`main.tex:690`). -/
noncomputable def simplexMeasureFin : (k : ℕ) → ℝ → Measure (Fin k → ℝ)
  | 0, _ => 0
  | m + 1, r =>
      if 0 < r then (volume.restrict (flagSimplexSet m r)).map (flagSimplexMap m r) else 0

theorem simplexMeasureFin_zero (r : ℝ) : simplexMeasureFin 0 r = 0 := by rfl

theorem simplexMeasureFin_succ (m : ℕ) (r : ℝ) :
    simplexMeasureFin (m + 1) r =
      if 0 < r then (volume.restrict (flagSimplexSet m r)).map (flagSimplexMap m r) else 0 := by
  rfl

/-- Uniform `(I.card - 1)`-dimensional `r`-scaled simplex measure `S_I(r)` on `I → ℝ`. -/
noncomputable def simplexMeasure (I : Type*) [Fintype I] (r : ℝ) : Measure (I → ℝ) :=
  (simplexMeasureFin (Fintype.card I) r).map (fun x i ↦ x (Fintype.equivFin I i))

theorem simplexMeasure_def (I : Type*) [Fintype I] (r : ℝ) :
    simplexMeasure I r =
      (simplexMeasureFin (Fintype.card I) r).map (fun x i ↦ x (Fintype.equivFin I i)) := by rfl

private lemma volume_flagSimplexSet_lt_top (m : ℕ) (r : ℝ) :
    volume (flagSimplexSet m r) < ⊤ := by
  have hsub : flagSimplexSet m r ⊆ Set.univ.pi fun _ : Fin m ↦ Icc (0 : ℝ) (max r 0) := by
    intro y hy i _
    exact ⟨(hy.1 i).1, (hy.1 i).2.trans (le_max_left r 0)⟩
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  rw [MeasureTheory.volume_pi, Measure.pi_pi]
  exact ENNReal.prod_lt_top fun _ _ ↦ by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top

/-- Finiteness of `simplexMeasureFin`. -/
instance instIsFiniteMeasureSimplexMeasureFin (k : ℕ) (r : ℝ) :
    IsFiniteMeasure (simplexMeasureFin k r) where
  measure_univ_lt_top := by
    cases k with
    | zero => simp [simplexMeasureFin_zero]
    | succ m =>
      rw [simplexMeasureFin_succ]
      split_ifs
      · rw [Measure.map_apply (measurable_flagSimplexMap m r) MeasurableSet.univ,
          preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
        exact volume_flagSimplexSet_lt_top m r
      · simp

/-- Finiteness of `simplexMeasure`. -/
instance instIsFiniteMeasureSimplexMeasure (I : Type*) [Fintype I] (r : ℝ) :
    IsFiniteMeasure (simplexMeasure I r) := by
  rw [simplexMeasure_def]
  exact Measure.isFiniteMeasure_map (simplexMeasureFin (Fintype.card I) r) _

/-- Positive-spin index subtype for a sign vector `σ : Fin n → Bool`. -/
abbrev posSignIdx {n : ℕ} (σ : Fin n → Bool) : Type :=
  {i : Fin n // σ i = true}

/-- Negative-spin index subtype for a sign vector `σ : Fin n → Bool`. -/
abbrev negSignIdx {n : ℕ} (σ : Fin n → Bool) : Type :=
  {i : Fin n // σ i = false}

/-- Combines positive and negative sign coordinates into `Fin n → ℝ`. -/
def combineSign {n : ℕ} (σ : Fin n → Bool)
    (xy : (posSignIdx σ → ℝ) × (negSignIdx σ → ℝ)) (i : Fin n) : ℝ :=
  if h : σ i = true then xy.1 ⟨i, h⟩ else -xy.2 ⟨i, Bool.eq_false_iff.mpr h⟩

theorem combineSign_apply {n : ℕ} (σ : Fin n → Bool)
    (xy : (posSignIdx σ → ℝ) × (negSignIdx σ → ℝ)) (i : Fin n) :
    combineSign σ xy i =
      if h : σ i = true then xy.1 ⟨i, h⟩ else -xy.2 ⟨i, Bool.eq_false_iff.mpr h⟩ := by rfl

/-- Continuity of `combineSign σ`. -/
theorem continuous_combineSign {n : ℕ} (σ : Fin n → Bool) : Continuous (combineSign σ) := by
  refine continuous_pi fun i ↦ ?_
  have heq : (fun xy : (posSignIdx σ → ℝ) × (negSignIdx σ → ℝ) ↦ combineSign σ xy i) =
      fun xy ↦ if h : σ i = true then xy.1 ⟨i, h⟩ else -xy.2 ⟨i, Bool.eq_false_iff.mpr h⟩ := by
    funext xy; exact combineSign_apply σ xy i
  rw [heq]
  split_ifs
  · exact (continuous_apply _).comp continuous_fst
  · exact ((continuous_apply _).comp continuous_snd).neg

/-- Measurability of `combineSign σ`. -/
theorem measurable_combineSign {n : ℕ} (σ : Fin n → Bool) : Measurable (combineSign σ) :=
  (continuous_combineSign σ).measurable

/-- Single orthant contribution to `Z_n(M, N)` for a mixed sign vector `σ`. -/
noncomputable def microSignTerm (n : ℕ) (σ : Fin n → Bool) (M N : ℝ) :
    Measure (Fin n → ℝ) :=
  if (∃ i, σ i = true) ∧ (∃ i, σ i = false) then
    ((simplexMeasure (posSignIdx σ) ((N + M) / 2)).prod
      (simplexMeasure (negSignIdx σ) ((N - M) / 2))).map (combineSign σ)
  else 0

theorem microSignTerm_def (n : ℕ) (σ : Fin n → Bool) (M N : ℝ) :
    microSignTerm n σ M N =
      if (∃ i, σ i = true) ∧ (∃ i, σ i = false) then
        ((simplexMeasure (posSignIdx σ) ((N + M) / 2)).prod
          (simplexMeasure (negSignIdx σ) ((N - M) / 2))).map (combineSign σ)
      else 0 := by rfl

/-- Unnormalized microcanonical measure `Z_n(M, N)` on `Fin n → ℝ` (`main.tex:754-765`). -/
noncomputable def microMeasureRaw (n : ℕ) (M N : ℝ) : Measure (Fin n → ℝ) :=
  if 0 < N ∧ |M| < N then
    (1 / 2 : ℝ≥0∞) • ∑ σ : Fin n → Bool, microSignTerm n σ M N
  else if 0 < N ∧ M = N then
    if 0 < n then simplexMeasure (Fin n) N else 0
  else if 0 < N ∧ M = -N then
    if 0 < n then (simplexMeasure (Fin n) N).map (fun x i ↦ -x i) else 0
  else 0

theorem microMeasureRaw_def (n : ℕ) (M N : ℝ) :
    microMeasureRaw n M N =
      if 0 < N ∧ |M| < N then
        (1 / 2 : ℝ≥0∞) • ∑ σ : Fin n → Bool, microSignTerm n σ M N
      else if 0 < N ∧ M = N then
        if 0 < n then simplexMeasure (Fin n) N else 0
      else if 0 < N ∧ M = -N then
        if 0 < n then (simplexMeasure (Fin n) N).map (fun x i ↦ -x i) else 0
      else 0 := by rfl

theorem microMeasureRaw_of_mem_domainA {n : ℕ} {M N : ℝ} (h : (M, N) ∈ domainA) :
    microMeasureRaw n M N =
      (1 / 2 : ℝ≥0∞) • ∑ σ : Fin n → Bool, microSignTerm n σ M N := by
  rw [microMeasureRaw_def]; simp [h.1, h.2]

theorem microMeasureRaw_of_eq {n : ℕ} (hn : 0 < n) {N : ℝ} (hN : 0 < N) :
    microMeasureRaw n N N = simplexMeasure (Fin n) N := by
  rw [microMeasureRaw_def]
  simp [hN, hn, abs_of_pos hN]

theorem microMeasureRaw_of_neg {n : ℕ} (hn : 0 < n) {N : ℝ} (hN : 0 < N) :
    microMeasureRaw n (-N) N = (simplexMeasure (Fin n) N).map (fun x i ↦ -x i) := by
  rw [microMeasureRaw_def]
  have hne : -N ≠ N := by linarith
  simp [hN, hn, hne, abs_of_pos hN]

/-- Finiteness of `microSignTerm`. -/
instance instIsFiniteMeasureMicroSignTerm (n : ℕ) (σ : Fin n → Bool) (M N : ℝ) :
    IsFiniteMeasure (microSignTerm n σ M N) := by
  rw [microSignTerm_def]
  split_ifs
  · exact Measure.isFiniteMeasure_map _ (combineSign σ)
  · infer_instance

/-- Finiteness of `microMeasureRaw`. -/
instance instIsFiniteMeasureMicroMeasureRaw (n : ℕ) (M N : ℝ) :
    IsFiniteMeasure (microMeasureRaw n M N) := by
  rw [microMeasureRaw_def]
  split_ifs
  · have hsum : IsFiniteMeasure (∑ σ : Fin n → Bool, microSignTerm n σ M N) :=
      Finset.sum_induction _ (fun μ ↦ IsFiniteMeasure μ) (fun _ _ _ _ ↦ inferInstance)
        inferInstance fun σ _ ↦ inferInstance
    refine ⟨?_⟩
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (by norm_num) hsum.measure_univ_lt_top
  · infer_instance
  · infer_instance
  · exact Measure.isFiniteMeasure_map (simplexMeasure (Fin n) N) _
  · infer_instance
  · infer_instance

/-- Microcanonical partition function `Z_n(M, N) := Z_n(M, N)[1]` (`main.tex:776`). -/
noncomputable def microPartitionFn (n : ℕ) (M N : ℝ) : ℝ :=
  (microMeasureRaw n M N Set.univ).toReal

theorem microPartitionFn_def (n : ℕ) (M N : ℝ) :
    microPartitionFn n M N = (microMeasureRaw n M N Set.univ).toReal := by rfl

theorem microPartitionFn_nonneg (n : ℕ) (M N : ℝ) : 0 ≤ microPartitionFn n M N :=
  ENNReal.toReal_nonneg

/-- Normalized microcanonical probability measure `ν_n(m, ρ)` on `Fin n → ℝ`
(`main.tex:771-775`). -/
noncomputable def microProb (n : ℕ) (m ρ : ℝ) : Measure (Fin n → ℝ) :=
  if 0 < ρ ∧ |m| ≤ ρ ∧ (2 ≤ n ∨ (1 ≤ n ∧ |m| = ρ)) then
    (microMeasureRaw n (m * n) (ρ * n) Set.univ)⁻¹ • microMeasureRaw n (m * n) (ρ * n)
  else 0

theorem microProb_def (n : ℕ) (m ρ : ℝ) :
    microProb n m ρ =
      if 0 < ρ ∧ |m| ≤ ρ ∧ (2 ≤ n ∨ (1 ≤ n ∧ |m| = ρ)) then
        (microMeasureRaw n (m * n) (ρ * n) Set.univ)⁻¹ • microMeasureRaw n (m * n) (ρ * n)
      else 0 := by rfl

end MicrocanonicalDefs

end Papers.arxiv_2310_02899
