module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Müller, Emerson Melo, Ruben
   Schlotter, "A Distributionally Robust Random Utility Model", arXiv:2303.05888 (v1),
   https://arxiv.org/abs/2303.05888. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.InformationTheory.FDivergence.Finite
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Core Definitions and Shared Carriers for `arxiv-2303.05888`

This module defines the shared mathematical objects, normalized spaces, assumptions, and
unfolding API for the formalization of *A Distributionally Robust Random Utility Model*
(`arXiv:2303.05888v1`) inside `Papers.«arxiv-2303.05888»`.

## Main declarations

* **Utility space, normalization, and simplex geometry**:
  `onesVec`, `utilSubspace`, `embedU`, `projU`, `fullSimplex`, `reducedSimplex`, `reducedToFull`.
* **Random utility kernel, Assumption 1, surplus, and choice probabilities**:
  `surplusKernel`, `IsRumNominal`, `rumSurplus`, `choiceEvent`, `strictChoiceEvent`,
  `choiceProb`, `choiceProbVec`.
* **$\phi$-divergences, conjugates, DRO surplus, Assumption 2, and dual objectives**:
  `IsPhiDivGen`, `erealToENNReal`, `phiDivergence`, `phiConj`, `perspConj`,
  `uncertaintySet`, `droSurplus`, `IsSmoothDualPhiGen`, `dualObj`, `realDualObj`.

## Source correspondence

Compiled source `Robust_RUM_March_2023_copy.tex`
(`arXiv:2303.05888v1`):
* Sec. 2 (The Random Utility Model): Assumption 1 (`IsRumNominal`),
  Eq. (2) (`rumSurplus`), choice probabilities (`choiceProb`, `choiceProbVec`).
* Sec. 3.1: Class `Φ` (`IsPhiDivGen`), Def. 1, Eq. (7) (`phiDivergence`),
  Eq. (8) (generator axioms), Eq. (11) (conjugate `phiConj`).
* Sec. 3.2: Eq. (12) (`uncertaintySet`), Eq. (13) (`droSurplus`),
  Eq. (14) (`dualObj`, `realDualObj`).
* Sec. 3.3: Assumption 2 (`IsSmoothDualPhiGen`).
* Sec. 4.1 (Empirical content of the DRO-RUM): normalized utility space `\mathcal{U}`
  (`utilSubspace`, `embedU`), probability simplex (`fullSimplex`, `reducedSimplex`).

## Formalization notes

See `README.md#formalization-notes` for compiled statement discrepancies addressed in the
downstream theorem modules (`RumAndDivergence`, `Duality`, `RobustWDZ`, `DemandInversion`,
`RandomCoeffAndWitnesses`, `Errata`).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2303_05888

/-! ### Utility vectors, outside-option normalization, and probability simplices -/

section Spaces

/-- The all-ones vector `(1, ..., 1)` in `EuclideanSpace ℝ (Fin (J + 1))`. -/
def onesVec (J : ℕ) : EuclideanSpace ℝ (Fin (J + 1)) :=
  WithLp.toLp 2 (fun _ : Fin (J + 1) ↦ (1 : ℝ))

/-- Definitional unfolding of `onesVec`. -/
theorem onesVec_def (J : ℕ) :
    onesVec J = WithLp.toLp 2 (fun _ : Fin (J + 1) ↦ (1 : ℝ)) := by rfl

@[simp]
theorem onesVec_apply (J : ℕ) (j : Fin (J + 1)) : onesVec J j = 1 := by
  simp [onesVec_def]

/-- The normalized utility subspace `{u ∈ ℝ^{J+1} : u 0 = 0}` corresponding to fixing the
outside option utility to zero. -/
def utilSubspace (J : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin (J + 1))) where
  carrier := { u | u 0 = 0 }
  zero_mem' := rfl
  add_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq, PiLp.add_apply] at hu hv ⊢; linarith
  smul_mem' c {u} hu := by
    simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at hu ⊢; simp [hu]

@[simp]
theorem mem_utilSubspace_iff {J : ℕ} {u : EuclideanSpace ℝ (Fin (J + 1))} :
    u ∈ utilSubspace J ↔ u 0 = 0 := Iff.rfl

/-- Canonical isometric embedding of reduced utility vectors `v : EuclideanSpace ℝ (Fin J)` into
the normalized subspace `utilSubspace J ⊆ EuclideanSpace ℝ (Fin (J + 1))` via `0` at index `0`. -/
def embedU (J : ℕ) : EuclideanSpace ℝ (Fin J) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (J + 1)) where
  toFun v := WithLp.toLp 2 (Fin.cons 0 v)
  map_add' v₁ v₂ := by
    ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [PiLp.add_apply]
  map_smul' c v := by
    ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [PiLp.smul_apply]
  norm_map' v := by
    simp only [PiLp.norm_eq_of_L2]
    congr 1
    rw [Fin.sum_univ_succ]
    simp

theorem embedU_def (J : ℕ) (v : EuclideanSpace ℝ (Fin J)) :
    embedU J v = WithLp.toLp 2 (Fin.cons 0 v.ofLp) := by rfl

@[simp]
theorem embedU_zero (J : ℕ) (v : EuclideanSpace ℝ (Fin J)) : embedU J v 0 = 0 := by
  rw [embedU_def]; simp

@[simp]
theorem embedU_succ (J : ℕ) (v : EuclideanSpace ℝ (Fin J)) (i : Fin J) :
    embedU J v i.succ = v i := by
  rw [embedU_def]; simp

theorem mem_utilSubspace_embedU (J : ℕ) (v : EuclideanSpace ℝ (Fin J)) :
    embedU J v ∈ utilSubspace J := by
  rw [mem_utilSubspace_iff, embedU_zero]

theorem range_embedU_eq_utilSubspace (J : ℕ) :
    Set.range (embedU J) = (utilSubspace J : Set (EuclideanSpace ℝ (Fin (J + 1)))) := by
  ext u
  constructor
  · rintro ⟨v, rfl⟩; exact mem_utilSubspace_embedU J v
  · intro hu
    refine ⟨WithLp.toLp 2 (fun i : Fin J ↦ u i.succ), ?_⟩
    ext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simpa [mem_utilSubspace_iff] using hu.symm
    · simp

/-- Continuous linear projection dropping coordinate `0`, mapping `EuclideanSpace ℝ (Fin (J + 1))`
onto `EuclideanSpace ℝ (Fin J)`. -/
def projU (J : ℕ) : EuclideanSpace ℝ (Fin (J + 1)) →L[ℝ] EuclideanSpace ℝ (Fin J) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ WithLp.toLp 2 (fun i : Fin J ↦ p i.succ)
      map_add' := fun p q ↦ by ext i; rfl
      map_smul' := fun c p ↦ by ext i; rfl }

@[simp]
theorem projU_apply (J : ℕ) (p : EuclideanSpace ℝ (Fin (J + 1))) (i : Fin J) :
    projU J p i = p i.succ := by rfl

@[simp]
theorem projU_embedU (J : ℕ) (v : EuclideanSpace ℝ (Fin J)) : projU J (embedU J v) = v := by
  ext i; simp

theorem inner_embedU_eq_projU (J : ℕ) (v : EuclideanSpace ℝ (Fin J))
    (p : EuclideanSpace ℝ (Fin (J + 1))) :
    ⟪embedU J v, p⟫_ℝ = ⟪v, projU J p⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ]
  simp [mul_comm]

/-- The probability simplex `Δ_{J+1}` in `EuclideanSpace ℝ (Fin (J + 1))`. -/
def fullSimplex (J : ℕ) : Set (EuclideanSpace ℝ (Fin (J + 1))) :=
  { p | (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 }

@[simp]
theorem mem_fullSimplex_iff {J : ℕ} {p : EuclideanSpace ℝ (Fin (J + 1))} :
    p ∈ fullSimplex J ↔ (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 := Iff.rfl

theorem mem_fullSimplex_iff_stdSimplex {J : ℕ} {p : EuclideanSpace ℝ (Fin (J + 1))} :
    p ∈ fullSimplex J ↔
      p.ofLp ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin (J + 1)) ↦
        (t.weights : Fin (J + 1) → ℝ)) := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights]
  simp [mem_fullSimplex_iff, Set.mem_iInter]

/-- The reduced probability simplex `Δ̃_J` in `EuclideanSpace ℝ (Fin J)`: nonnegative vectors
with coordinate sum at most `1` (corresponding to `p_0 = 1 - ∑_{i=1}^J p_i ≥ 0`). -/
def reducedSimplex (J : ℕ) : Set (EuclideanSpace ℝ (Fin J)) :=
  { p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i ≤ 1 }

@[simp]
theorem mem_reducedSimplex_iff {J : ℕ} {p : EuclideanSpace ℝ (Fin J)} :
    p ∈ reducedSimplex J ↔ (∀ i, 0 ≤ p i) ∧ ∑ i, p i ≤ 1 := Iff.rfl

/-- Canonical affine embedding `reducedSimplex J → fullSimplex J` recovering the outside-option
probability `p 0 = 1 - ∑ i, p i`. -/
def reducedToFull (J : ℕ) (p : EuclideanSpace ℝ (Fin J)) : EuclideanSpace ℝ (Fin (J + 1)) :=
  WithLp.toLp 2 (Fin.cons (1 - ∑ i, p i) p)

/-- Definitional unfolding of `reducedToFull`. -/
theorem reducedToFull_def (J : ℕ) (p : EuclideanSpace ℝ (Fin J)) :
    reducedToFull J p = WithLp.toLp 2 (Fin.cons (1 - ∑ i, p i) p) := by rfl

@[simp]
theorem reducedToFull_zero (J : ℕ) (p : EuclideanSpace ℝ (Fin J)) :
    reducedToFull J p 0 = 1 - ∑ i, p i := by
  simp [reducedToFull_def]

@[simp]
theorem reducedToFull_succ (J : ℕ) (p : EuclideanSpace ℝ (Fin J)) (i : Fin J) :
    reducedToFull J p i.succ = p i := by
  simp [reducedToFull_def]

@[simp]
theorem projU_reducedToFull (J : ℕ) (p : EuclideanSpace ℝ (Fin J)) :
    projU J (reducedToFull J p) = p := by
  ext i; simp

theorem reducedToFull_mem_fullSimplex_iff (J : ℕ) (p : EuclideanSpace ℝ (Fin J)) :
    reducedToFull J p ∈ fullSimplex J ↔ p ∈ reducedSimplex J := by
  simp only [mem_fullSimplex_iff, mem_reducedSimplex_iff, Fin.forall_fin_succ,
    reducedToFull_zero, reducedToFull_succ, sub_nonneg, Fin.sum_univ_succ]
  constructor
  · rintro ⟨⟨_, hge⟩, _⟩; exact ⟨hge, by linarith⟩
  · rintro ⟨hge, hle⟩; refine ⟨⟨hle, hge⟩, by ring⟩

theorem fullSimplex_eq_image_reducedToFull (J : ℕ) :
    fullSimplex J = reducedToFull J '' reducedSimplex J := by
  ext p
  constructor
  · intro hp
    refine ⟨projU J p, (reducedToFull_mem_fullSimplex_iff J (projU J p)).1 ?_, ?_⟩
    · refine ⟨fun j ↦ ?_, ?_⟩
      · refine Fin.cases ?_ (fun i ↦ ?_) j
        · simp only [reducedToFull_zero, projU_apply]
          have hsum := hp.2
          rw [Fin.sum_univ_succ] at hsum
          linarith [hp.1 0]
        · simpa using hp.1 i.succ
      · rw [Fin.sum_univ_succ]; simp [projU_apply]
    · ext j; refine Fin.cases ?_ (fun i ↦ ?_) j
      · have hsum := hp.2
        rw [Fin.sum_univ_succ] at hsum
        simp [reducedToFull_zero, projU_apply]; linarith
      · simp
  · rintro ⟨q, hq, rfl⟩
    exact (reducedToFull_mem_fullSimplex_iff J q).2 hq

theorem continuous_reducedToFull (J : ℕ) : Continuous (reducedToFull J) := by
  have hfun : reducedToFull J =
      fun p : EuclideanSpace ℝ (Fin J) ↦
        (PiLp.homeomorph 2 (fun _ : Fin (J + 1) ↦ ℝ)).symm
          (Fin.cons (1 - ∑ i : Fin J, p i) p.ofLp) := by
    funext p; rfl
  rw [hfun]
  refine (PiLp.homeomorph 2 (fun _ : Fin (J + 1) ↦ ℝ)).symm.continuous.comp ?_
  refine continuous_pi fun j ↦ Fin.cases ?_ (fun i ↦ ?_) j
  · exact continuous_const.sub (by fun_prop)
  · exact PiLp.continuous_apply 2 _ i

theorem convex_reducedSimplex (J : ℕ) : Convex ℝ (reducedSimplex J) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)), ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  nlinarith [hp.2, hq.2]

end Spaces

/-! ### Random utility surplus kernel, Assumption 1, and choice probabilities -/

section RumKernel

/-- The realized maximum utility `H(u, ε) = max_{j ∈ Fin (J + 1)} (u_j + ε_j)`. -/
def surplusKernel {J : ℕ} (u ε : EuclideanSpace ℝ (Fin (J + 1))) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j ↦ u j + ε j

theorem surplusKernel_def {J : ℕ} (u ε : EuclideanSpace ℝ (Fin (J + 1))) :
    surplusKernel u ε = Finset.univ.sup' Finset.univ_nonempty fun j ↦ u j + ε j := by rfl

theorem le_surplusKernel {J : ℕ} (u ε : EuclideanSpace ℝ (Fin (J + 1))) (j : Fin (J + 1)) :
    u j + ε j ≤ surplusKernel u ε := by
  rw [surplusKernel_def]
  exact Finset.le_sup' (fun k ↦ u k + ε k) (Finset.mem_univ j)

theorem surplusKernel_le_iff {J : ℕ} {u ε : EuclideanSpace ℝ (Fin (J + 1))} {c : ℝ} :
    surplusKernel u ε ≤ c ↔ ∀ j, u j + ε j ≤ c := by
  simp [surplusKernel_def]

theorem exists_eq_surplusKernel {J : ℕ} (u ε : EuclideanSpace ℝ (Fin (J + 1))) :
    ∃ j : Fin (J + 1), u j + ε j = surplusKernel u ε := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun j ↦ u j + ε j
  exact ⟨j, hj.symm⟩

@[simp]
theorem surplusKernel_add_smul_ones {J : ℕ} (u ε : EuclideanSpace ℝ (Fin (J + 1))) (c : ℝ) :
    surplusKernel (u + c • onesVec J) ε = surplusKernel u ε + c := by
  apply le_antisymm
  · rw [surplusKernel_le_iff]
    intro j
    have hj := le_surplusKernel u ε j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one]
    linarith
  · obtain ⟨j, hj⟩ := exists_eq_surplusKernel u ε
    calc surplusKernel u ε + c = (u j + c) + ε j := by linarith
      _ ≤ surplusKernel (u + c • onesVec J) ε := by
        simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one] using
          le_surplusKernel (u + c • onesVec J) ε j

theorem surplusKernel_mono {J : ℕ} {u v ε : EuclideanSpace ℝ (Fin (J + 1))}
    (huv : ∀ j, v j ≤ u j) : surplusKernel v ε ≤ surplusKernel u ε := by
  rw [surplusKernel_le_iff]
  intro j
  exact (add_le_add_left (huv j) (ε j)).trans (le_surplusKernel u ε j)

theorem surplusKernel_convex_left {J : ℕ} (u v ε : EuclideanSpace ℝ (Fin (J + 1)))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    surplusKernel (a • u + b • v) ε ≤ a * surplusKernel u ε + b * surplusKernel v ε := by
  rw [surplusKernel_le_iff]
  intro j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (le_surplusKernel u ε j) ha
  have h2 := mul_le_mul_of_nonneg_left (le_surplusKernel v ε j) hb
  calc (a * u j + b * v j) + ε j
      = (a * u j + b * v j) + (a + b) * ε j := by rw [hab, one_mul]
    _ = a * (u j + ε j) + b * (v j + ε j) := by ring
    _ ≤ a * surplusKernel u ε + b * surplusKernel v ε := add_le_add h1 h2

theorem abs_surplusKernel_sub_le {J : ℕ} (u v ε : EuclideanSpace ℝ (Fin (J + 1))) :
    |surplusKernel u ε - surplusKernel v ε| ≤ ‖u - v‖ := by
  have hpt : ∀ x y : EuclideanSpace ℝ (Fin (J + 1)),
      surplusKernel x ε - surplusKernel y ε ≤ ‖x - y‖ := by
    intro x y
    obtain ⟨j, hj⟩ := exists_eq_surplusKernel x ε
    have hnorm : |x j - y j| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) j
    have hle := (abs_le.mp hnorm).2
    have hvy := le_surplusKernel y ε j
    linarith
  rw [abs_le]
  refine ⟨?_, hpt u v⟩
  have := hpt v u
  rw [norm_sub_rev] at this
  linarith

@[fun_prop]
theorem continuous_surplusKernel (J : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1)) ↦
      surplusKernel p.1 p.2) := by
  have hsup : ∀ j ∈ (Finset.univ : Finset (Fin (J + 1))), Continuous (fun p :
      EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1)) ↦ p.1 j + p.2 j) :=
    fun j _ ↦ ((PiLp.continuous_apply 2 _ j).comp continuous_fst).add
      ((PiLp.continuous_apply 2 _ j).comp continuous_snd)
  have hfun : (fun p : EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1)) ↦
      surplusKernel p.1 p.2) =
      Finset.univ.sup' Finset.univ_nonempty fun j (q :
        EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1))) ↦ q.1 j + q.2 j := by
    funext p; simp [surplusKernel_def]
  rw [hfun]
  exact Continuous.finset_sup' Finset.univ_nonempty hsup

@[fun_prop]
theorem continuous_surplusKernel_left {J : ℕ} (ε : EuclideanSpace ℝ (Fin (J + 1))) :
    Continuous (fun u ↦ surplusKernel u ε) :=
  (continuous_surplusKernel J).comp (continuous_id.prodMk continuous_const)

@[fun_prop]
theorem continuous_surplusKernel_right {J : ℕ} (u : EuclideanSpace ℝ (Fin (J + 1))) :
    Continuous (fun ε ↦ surplusKernel u ε) :=
  (continuous_surplusKernel J).comp (continuous_const.prodMk continuous_id)

@[fun_prop]
theorem measurable_surplusKernel_right {J : ℕ} (u : EuclideanSpace ℝ (Fin (J + 1))) :
    Measurable (fun ε ↦ surplusKernel u ε) :=
  (continuous_surplusKernel_right u).measurable

theorem integrable_surplusKernel_iff_zero {J : ℕ}
    (G : Measure (EuclideanSpace ℝ (Fin (J + 1)))) [IsFiniteMeasure G]
    (u : EuclideanSpace ℝ (Fin (J + 1))) :
    Integrable (fun ε ↦ surplusKernel u ε) G ↔ Integrable (fun ε ↦ surplusKernel 0 ε) G := by
  have hiff : ∀ x y : EuclideanSpace ℝ (Fin (J + 1)),
      Integrable (fun ε ↦ surplusKernel x ε) G → Integrable (fun ε ↦ surplusKernel y ε) G := by
    intro x y hx
    have hdiff : Integrable (fun ε ↦ surplusKernel y ε - surplusKernel x ε) G := by
      refine (integrable_const ‖y - x‖).mono'
        ((measurable_surplusKernel_right y).sub
          (measurable_surplusKernel_right x)).aestronglyMeasurable ?_
      filter_upwards with ε
      rw [Real.norm_eq_abs]
      exact abs_surplusKernel_sub_le y x ε
    have hsum := hdiff.add hx
    rwa [show ((fun ε ↦ surplusKernel y ε - surplusKernel x ε) + fun ε ↦ surplusKernel x ε) =
      fun ε ↦ surplusKernel y ε from funext fun ε ↦ sub_add_cancel _ _] at hsum
  exact ⟨hiff u 0, hiff 0 u⟩

theorem integrable_surplusKernel_of_coords {J : ℕ}
    (G : Measure (EuclideanSpace ℝ (Fin (J + 1)))) [IsFiniteMeasure G]
    (hcoords : ∀ j, Integrable (fun ε ↦ ε j) G) (u : EuclideanSpace ℝ (Fin (J + 1))) :
    Integrable (fun ε ↦ surplusKernel u ε) G := by
  have hsum : Integrable (fun ε ↦ ∑ j : Fin (J + 1), (|u j| + |ε j|)) G :=
    integrable_finsetSum Finset.univ fun j _ ↦ (integrable_const |u j|).add (hcoords j).abs
  refine hsum.mono' (measurable_surplusKernel_right u).aestronglyMeasurable ?_
  filter_upwards with ε
  rw [Real.norm_eq_abs, abs_le]
  have hge : -(∑ j : Fin (J + 1), (|u j| + |ε j|)) ≤ u 0 + ε 0 := by
    have h0 : |u 0| + |ε 0| ≤ ∑ j : Fin (J + 1), (|u j| + |ε j|) :=
      Finset.single_le_sum (f := fun j : Fin (J + 1) ↦ |u j| + |ε j|)
        (fun j _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ (0 : Fin (J + 1)))
    linarith [neg_abs_le (u 0), neg_abs_le (ε 0)]
  refine ⟨hge.trans (le_surplusKernel u ε 0), ?_⟩
  rw [surplusKernel_le_iff]
  intro j
  have hj : |u j| + |ε j| ≤ ∑ k : Fin (J + 1), (|u k| + |ε k|) :=
    Finset.single_le_sum (f := fun k : Fin (J + 1) ↦ |u k| + |ε k|)
      (fun k _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ j)
  linarith [le_abs_self (u j), le_abs_self (ε j)]

/-- **Assumption 1** (Sec. 2): the nominal shock law `F` on `ℝ^{J+1}` is a
probability measure absolutely continuous with respect to Lebesgue measure `volume`, having finite
coordinate expectations and full support `Set.univ`. -/
structure IsRumNominal {J : ℕ} (F : Measure (EuclideanSpace ℝ (Fin (J + 1)))) : Prop where
  isProb : IsProbabilityMeasure F
  ac_volume : F ≪ volume
  integrable_coord : ∀ j : Fin (J + 1), Integrable (fun ε ↦ ε j) F
  support_eq_univ : F.support = Set.univ

/-- The classical RUM social surplus function `W(u) = E_F[max_j (u_j + ε_j)]`. -/
def rumSurplus {J : ℕ} (F : Measure (EuclideanSpace ℝ (Fin (J + 1))))
    (u : EuclideanSpace ℝ (Fin (J + 1))) : ℝ :=
  ∫ ε, surplusKernel u ε ∂F

theorem rumSurplus_def {J : ℕ} (F : Measure (EuclideanSpace ℝ (Fin (J + 1)))) :
    rumSurplus F = fun u ↦ ∫ ε, surplusKernel u ε ∂F := by rfl

@[simp]
theorem rumSurplus_apply {J : ℕ} (F : Measure (EuclideanSpace ℝ (Fin (J + 1))))
    (u : EuclideanSpace ℝ (Fin (J + 1))) :
    rumSurplus F u = ∫ ε, surplusKernel u ε ∂F := by rfl

/-- The event where alternative `j` attains the maximum random utility at `u`. -/
def choiceEvent {J : ℕ} (u : EuclideanSpace ℝ (Fin (J + 1))) (j : Fin (J + 1)) :
    Set (EuclideanSpace ℝ (Fin (J + 1))) :=
  { ε | u j + ε j = surplusKernel u ε }

@[simp]
theorem mem_choiceEvent_iff {J : ℕ} {u ε : EuclideanSpace ℝ (Fin (J + 1))} {j : Fin (J + 1)} :
    ε ∈ choiceEvent u j ↔ u j + ε j = surplusKernel u ε := Iff.rfl

theorem measurableSet_choiceEvent {J : ℕ} (u : EuclideanSpace ℝ (Fin (J + 1))) (j : Fin (J + 1)) :
    MeasurableSet (choiceEvent u j) :=
  measurableSet_eq_fun
    (measurable_const.add (PiLp.continuous_apply 2 _ j).measurable)
    (measurable_surplusKernel_right u)

/-- The event where alternative `j` strictly beats every other alternative at `u`. -/
def strictChoiceEvent {J : ℕ} (u : EuclideanSpace ℝ (Fin (J + 1))) (j : Fin (J + 1)) :
    Set (EuclideanSpace ℝ (Fin (J + 1))) :=
  { ε | ∀ k, k ≠ j → u k + ε k < u j + ε j }

@[simp]
theorem mem_strictChoiceEvent_iff {J : ℕ} {u ε : EuclideanSpace ℝ (Fin (J + 1))}
    {j : Fin (J + 1)} :
    ε ∈ strictChoiceEvent u j ↔ ∀ k, k ≠ j → u k + ε k < u j + ε j := Iff.rfl

theorem strictChoiceEvent_subset_choiceEvent {J : ℕ} (u : EuclideanSpace ℝ (Fin (J + 1)))
    (j : Fin (J + 1)) : strictChoiceEvent u j ⊆ choiceEvent u j := by
  intro ε hε
  apply le_antisymm (le_surplusKernel u ε j)
  rw [surplusKernel_le_iff]
  intro k
  rcases eq_or_ne k j with rfl | hne
  · exact le_rfl
  · exact (hε k hne).le

/-- Choice probability `p_j(u)` of alternative `j` under distribution `G`. -/
def choiceProb {J : ℕ} (G : Measure (EuclideanSpace ℝ (Fin (J + 1))))
    (u : EuclideanSpace ℝ (Fin (J + 1))) (j : Fin (J + 1)) : ℝ :=
  G.real (choiceEvent u j)

@[simp]
theorem choiceProb_apply {J : ℕ} (G : Measure (EuclideanSpace ℝ (Fin (J + 1))))
    (u : EuclideanSpace ℝ (Fin (J + 1))) (j : Fin (J + 1)) :
    choiceProb G u j = G.real (choiceEvent u j) := by rfl

/-- Vector of choice probabilities `p(u) ∈ ℝ^{J+1}` under distribution `G`. -/
def choiceProbVec {J : ℕ} (G : Measure (EuclideanSpace ℝ (Fin (J + 1))))
    (u : EuclideanSpace ℝ (Fin (J + 1))) : EuclideanSpace ℝ (Fin (J + 1)) :=
  WithLp.toLp 2 (choiceProb G u)

/-- Definitional unfolding of `choiceProbVec`. -/
theorem choiceProbVec_def {J : ℕ} (G : Measure (EuclideanSpace ℝ (Fin (J + 1))))
    (u : EuclideanSpace ℝ (Fin (J + 1))) :
    choiceProbVec G u = WithLp.toLp 2 (choiceProb G u) := by rfl

@[simp]
theorem choiceProbVec_apply {J : ℕ} (G : Measure (EuclideanSpace ℝ (Fin (J + 1))))
    (u : EuclideanSpace ℝ (Fin (J + 1))) (j : Fin (J + 1)) :
    choiceProbVec G u j = choiceProb G u j := by
  simp [choiceProbVec_def]

end RumKernel

/-! ### Extended-real $\phi$-divergence generators, DRO surplus, and dual objectives -/

section PhiDivergenceAndDRO

/-- Auxiliary conversion from nonnegative `EReal` to `ℝ≥0∞`, mapping `⊤ ↦ ⊤` and finite reals
`r ↦ ENNReal.ofReal r`. -/
def erealToENNReal (x : EReal) : ℝ≥0∞ :=
  if x = ⊤ then ⊤ else ENNReal.ofReal x.toReal

theorem erealToENNReal_def (x : EReal) :
    erealToENNReal x = if x = ⊤ then ⊤ else ENNReal.ofReal x.toReal := by rfl

@[simp]
theorem erealToENNReal_top : erealToENNReal ⊤ = ⊤ := by
  simp [erealToENNReal_def]

@[simp]
theorem erealToENNReal_coe (r : ℝ) : erealToENNReal (r : EReal) = ENNReal.ofReal r := by
  simp [erealToENNReal_def]

@[simp]
theorem erealToENNReal_zero : erealToENNReal 0 = 0 := by
  rw [← EReal.coe_zero, erealToENNReal_coe, ENNReal.ofReal_zero]

@[fun_prop]
theorem measurable_erealToENNReal : Measurable erealToENNReal := by
  rw [show erealToENNReal = fun x ↦ if x = ⊤ then ⊤ else ENNReal.ofReal x.toReal from by
    funext x; exact erealToENNReal_def x]
  refine Measurable.ite (measurableSet_singleton ⊤) measurable_const ?_
  exact ENNReal.measurable_ofReal.comp measurable_ereal_toReal

theorem erealToENNReal_mono {x y : EReal} (hx : 0 ≤ x) (hxy : x ≤ y) :
    erealToENNReal x ≤ erealToENNReal y := by
  rcases eq_or_ne y ⊤ with rfl | hy
  · simp
  · have hx_top : x ≠ ⊤ := ne_top_of_le_ne_top hy hxy
    have hx_bot : x ≠ ⊥ := ne_of_gt (EReal.bot_lt_coe 0 |>.trans_le hx)
    rw [erealToENNReal_def, ite_eq_right hx_top, erealToENNReal_def, ite_eq_right hy]
    exact ENNReal.ofReal_le_ofReal (EReal.toReal_le_toReal hxy hx_bot hy)

/-- Class `Φ` of $\phi$-divergence generators (Sec. 3.1 & Eq. (10)): proper closed convex
functions `φ : ℝ → EReal` with `φ ≥ 0`, `φ(1) = 0`, `dom φ ⊆ [0, ∞)`, `1 ∈ int(dom φ)`, and
`φ(0) < ∞`. -/
structure IsPhiDivGen (φ : ℝ → EReal) : Prop where
  convex_epigraph : Convex ℝ { p : ℝ × ℝ | φ p.1 ≤ p.2 }
  closed_lsc : LowerSemicontinuous φ
  nonneg : ∀ t : ℝ, 0 ≤ φ t
  map_one : φ 1 = 0
  dom_nonneg : ∀ t : ℝ, t < 0 → φ t = ⊤
  one_mem_interior_dom : (1 : ℝ) ∈ interior { t : ℝ | φ t ≠ ⊤ }
  finite_at_zero : φ 0 ≠ ⊤

/-- Extended $\phi$-divergence `D_φ(G ‖ F) ∈ [0, ∞]` for possibly infinite-valued `φ : ℝ → EReal`
with `φ ≥ 0` and `φ(t) = ⊤` for `t < 0` (Def. 1, Eq. (9)). -/
def phiDivergence {α : Type*} [MeasurableSpace α] (φ : ℝ → EReal)
    (G F : Measure α) : ℝ≥0∞ :=
  @ite ℝ≥0∞ (G ≪ F) (Classical.propDecidable _)
    (∫⁻ x, erealToENNReal (φ (G.rnDeriv F x).toReal) ∂F) ⊤

theorem phiDivergence_def {α : Type*} [MeasurableSpace α] (φ : ℝ → EReal) (G F : Measure α) :
    phiDivergence φ G F = @ite ℝ≥0∞ (G ≪ F) (Classical.propDecidable _)
      (∫⁻ x, erealToENNReal (φ (G.rnDeriv F x).toReal) ∂F) ⊤ := by rfl

theorem phiDivergence_of_ac {α : Type*} [MeasurableSpace α] (φ : ℝ → EReal) {G F : Measure α}
    (h : G ≪ F) :
    phiDivergence φ G F = ∫⁻ x, erealToENNReal (φ (G.rnDeriv F x).toReal) ∂F := by
  rw [phiDivergence_def, ite_eq_left h]

@[simp]
theorem phiDivergence_of_not_ac {α : Type*} [MeasurableSpace α] (φ : ℝ → EReal) {G F : Measure α}
    (h : ¬ G ≪ F) : phiDivergence φ G F = ⊤ := by
  rw [phiDivergence_def, ite_eq_right h]

/-- Convex conjugate `φ*(s) = sup_t (s * t - φ(t))` defined via `TauCeti.fenchelConjugate`. -/
def phiConj (φ : ℝ → EReal) (s : ℝ) : EReal :=
  TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) φ s

theorem phiConj_def (φ : ℝ → EReal) (s : ℝ) :
    phiConj φ s = TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) φ s := by rfl

theorem phiConj_apply (φ : ℝ → EReal) (s : ℝ) :
    phiConj φ s = ⨆ t : ℝ, ((t * s : ℝ) : EReal) - φ t := by
  rw [phiConj_def, TauCeti.fenchelConjugate_apply (LinearMap.mul ℝ ℝ) φ s]
  rfl

/-- Perspective conjugate `(λ φ)*(y) = sup_{t ∈ dom φ} (t * y - λ * φ(t))` for `λ ≥ 0`,
matching `λ * φ*(y / λ)` for `λ > 0` and the recession conjugate `sup_{t ∈ dom φ} (t * y)` at
`λ = 0` without division-by-zero artifacts. -/
def perspConj (φ : ℝ → EReal) (lam y : ℝ) : EReal :=
  ⨆ t : ℝ, if φ t = ⊤ then ⊥ else ((t * y : ℝ) : EReal) - (lam : EReal) * φ t

theorem perspConj_def (φ : ℝ → EReal) (lam y : ℝ) :
    perspConj φ lam y =
      ⨆ t : ℝ, if φ t = ⊤ then ⊥ else ((t * y : ℝ) : EReal) - (lam : EReal) * φ t := by rfl

theorem le_perspConj (φ : ℝ → EReal) {t : ℝ} (ht : φ t ≠ ⊤) (lam y : ℝ) :
    ((t * y : ℝ) : EReal) - (lam : EReal) * φ t ≤ perspConj φ lam y := by
  rw [perspConj_def]
  refine le_iSup_of_le t ?_
  rw [ite_eq_right ht]

theorem id_le_perspConj {φ : ℝ → EReal} (h1 : φ 1 = 0) (lam y : ℝ) :
    (y : EReal) ≤ perspConj φ lam y := by
  have h := le_perspConj φ (t := 1) (by simp [h1]) lam y
  simpa [h1] using h

/-- Uncertainty set `M_φ(F) = { G prob : G ≪ F, D_φ(G ‖ F) ≤ ρ }` (Sec. 3.2, Eq. (12)). -/
def uncertaintySet {J : ℕ} (φ : ℝ → EReal) (F : Measure (EuclideanSpace ℝ (Fin (J + 1))))
    (ρ : ℝ) : Set (Measure (EuclideanSpace ℝ (Fin (J + 1)))) :=
  { G | IsProbabilityMeasure G ∧ G ≪ F ∧ phiDivergence φ G F ≤ ENNReal.ofReal ρ }

@[simp]
theorem mem_uncertaintySet_iff {J : ℕ} {φ : ℝ → EReal}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} {ρ : ℝ}
    {G : Measure (EuclideanSpace ℝ (Fin (J + 1)))} :
    G ∈ uncertaintySet φ F ρ ↔
      IsProbabilityMeasure G ∧ G ≪ F ∧ phiDivergence φ G F ≤ ENNReal.ofReal ρ := Iff.rfl

/-- The distributionally robust social surplus `W^{DRO}(u)` (Sec. 3.2, Eq. (13)) as an
extended-real supremum over feasible finite-mean distributions in `uncertaintySet φ F ρ`. -/
def droSurplus {J : ℕ} (φ : ℝ → EReal) (F : Measure (EuclideanSpace ℝ (Fin (J + 1))))
    (ρ : ℝ) (u : EuclideanSpace ℝ (Fin (J + 1))) : EReal :=
  ⨆ G ∈ { G ∈ uncertaintySet φ F ρ | Integrable (surplusKernel 0) G },
    ((∫ ε, surplusKernel u ε ∂G : ℝ) : EReal)

theorem droSurplus_def {J : ℕ} (φ : ℝ → EReal) (F : Measure (EuclideanSpace ℝ (Fin (J + 1))))
    (ρ : ℝ) (u : EuclideanSpace ℝ (Fin (J + 1))) :
    droSurplus φ F ρ u =
      ⨆ G ∈ { G ∈ uncertaintySet φ F ρ | Integrable (surplusKernel 0) G },
        ((∫ ε, surplusKernel u ε ∂G : ℝ) : EReal) := by rfl

/-- **Assumption 2** (Sec. 3.3): `φ*` is represented by a globally
finite, differentiable, strictly convex function `φStar : ℝ → ℝ` with nonnegative derivative. -/
structure IsSmoothDualPhiGen (φ : ℝ → EReal) (φStar : ℝ → ℝ) : Prop where
  conj_eq : ∀ s : ℝ, phiConj φ s = (φStar s : EReal)
  strictConvex : StrictConvexOn ℝ Set.univ φStar
  differentiable : Differentiable ℝ φStar
  deriv_nonneg : ∀ s : ℝ, 0 ≤ deriv φStar s

/-- Extended-real dual objective `Ψ_u(λ, μ) = λ ρ + μ + E_F[(λ φ)*(H(u, ε) - μ)]` formulated
without `∞ - ∞` ambiguity using the nonnegative excess `(λ φ)*(H(u, ε) - μ) - (H(u, ε) - μ) ≥ 0`.
-/
def dualObj {J : ℕ} (φ : ℝ → EReal) (F : Measure (EuclideanSpace ℝ (Fin (J + 1)))) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin (J + 1))) (lam mu : ℝ) : EReal :=
  ((lam * ρ + rumSurplus F u : ℝ) : EReal) +
    ((∫⁻ ε, erealToENNReal
      (perspConj φ lam (surplusKernel u ε - mu) -
        ((surplusKernel u ε - mu : ℝ) : EReal)) ∂F : ℝ≥0∞) : EReal)

theorem dualObj_def {J : ℕ} (φ : ℝ → EReal) (F : Measure (EuclideanSpace ℝ (Fin (J + 1)))) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin (J + 1))) (lam mu : ℝ) :
    dualObj φ F ρ u lam mu =
      ((lam * ρ + rumSurplus F u : ℝ) : EReal) +
        ((∫⁻ ε, erealToENNReal
          (perspConj φ lam (surplusKernel u ε - mu) -
            ((surplusKernel u ε - mu : ℝ) : EReal)) ∂F : ℝ≥0∞) : EReal) := by rfl

/-- Real-valued dual objective `Ψ(λ, μ) = λ ρ + μ + λ E_F[φStar((H(u, ε) - μ) / λ)]` for
`λ > 0`. -/
def realDualObj {J : ℕ} (φStar : ℝ → ℝ) (F : Measure (EuclideanSpace ℝ (Fin (J + 1)))) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin (J + 1))) (lam mu : ℝ) : ℝ :=
  lam * ρ + mu + lam * ∫ ε, φStar ((surplusKernel u ε - mu) / lam) ∂F

theorem realDualObj_def {J : ℕ} (φStar : ℝ → ℝ) (F : Measure (EuclideanSpace ℝ (Fin (J + 1))))
    (ρ : ℝ) (u : EuclideanSpace ℝ (Fin (J + 1))) (lam mu : ℝ) :
    realDualObj φStar F ρ u lam mu =
      lam * ρ + mu + lam * ∫ ε, φStar ((surplusKernel u ε - mu) / lam) ∂F := by rfl

end PhiDivergenceAndDRO

attribute [nolint defsWithUnderscore] onesVec utilSubspace embedU projU fullSimplex
  reducedSimplex reducedToFull surplusKernel rumSurplus choiceEvent strictChoiceEvent
  choiceProb choiceProbVec erealToENNReal phiDivergence phiConj perspConj
  uncertaintySet droSurplus dualObj realDualObj

end Papers.arxiv_2303_05888

end

end
