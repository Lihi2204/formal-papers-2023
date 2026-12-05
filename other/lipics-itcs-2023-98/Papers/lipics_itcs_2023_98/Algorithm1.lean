module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prayaag Venkat, "Efficient Algorithms for
   Certifying Lower Bounds on the Discrepancy of Random Matrices", lipics-itcs-2023-98, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.98. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Lattice.ShortestVector
public import Papers.lipics_itcs_2023_98.Defs

import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 1, Lemma 8 (Correctness), and Lattice Reduction Bridge

Formalizes Section 3 (Figure 1, Algorithm 1, and Lemma 8) of `lipics-itcs-2023-98`:

* Integer lattice `ℤ^n` in `EuclideanSpace ℝ (Fin n)`, transformed lattice `L = T(ℤ^n)`, and
  rescaled lattice `L' = (2√n)⁻¹ L`, with proved discreteness (`DiscreteTopology`) and exact
  scaling of `ZLattice.minimum`.
* Abstract `certifyAlg1` parameterized by any approximate John transform `T` satisfying
  Equation (2.1) and any `Cslib.Crypto.GapSVP` oracle answer.
* **Lemma 8 (`certifyAlg1_le_disc`)** and its strict form (`disc_gt_of_certifyAlg1_pos`): whenever
  Algorithm 1 outputs `δ > 0`, `disc(A) > δ` strictly, and in all cases `ALG(A) ≤ disc(A)`.
* **Sufficient geometric condition (`certifyAlg1_eq_delta_of_disjoint`)**: if
  `(2α√n) S_δ ∩ ℤ^n = {0}`, then `λ₁(L') > α`, so Algorithm 1 outputs `δ`.
* **Exact lattice isometry bridge (`minimum_transformedLattice_gramSqrt_eq`)**: equates
  `λ₁(T(ℤ^n))` for `T = gramSqrtTransform A δ` with `λ₁(M(ℤ^n))` for the concrete rational
  stacked matrix `M = [δ⁻¹ A; I_n]`.
-/

public section

namespace Papers.lipics_itcs_2023_98

open scoped BigOperators
open Cslib.Crypto ZLattice

/-! ### Integer, Transformed, and Scaled Lattices -/

/-- Canonical `ℤ`-linear embedding of `ℤ^n` into `EuclideanSpace ℝ (Fin n)`. -/
def intVecToEuclidean (n : ℕ) : (Fin n → ℤ) →ₗ[ℤ] EuclideanSpace ℝ (Fin n) where
  toFun z := WithLp.toLp 2 (fun j ↦ (z j : ℝ))
  map_add' z w := by ext j; simp
  map_smul' c z := by ext j; simp

/-- `intVecToEuclidean n` is injective. -/
theorem intVecToEuclidean_injective (n : ℕ) : Function.Injective (intVecToEuclidean n) := by
  intro z w h
  ext j
  have hj : (z j : ℝ) = (w j : ℝ) := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp j) h
  exact_mod_cast hj

/-- The standard integer lattice `ℤ^n` inside `EuclideanSpace ℝ (Fin n)`. -/
def intLattice (n : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.range (intVecToEuclidean n)

/-- Membership in `intLattice n` means all coordinates are integers. -/
theorem mem_intLattice_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ intLattice n ↔ ∃ z : Fin n → ℤ, intVecToEuclidean n z = x :=
  Iff.rfl

/-- Every nonzero point in `intLattice n` has Euclidean norm at least `1`. -/
theorem one_le_norm_of_mem_intLattice {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ intLattice n) (hx0 : x ≠ 0) : 1 ≤ ‖x‖ := by
  obtain ⟨z, rfl⟩ := hx
  have hz0 : z ≠ 0 := fun hz ↦ hx0 (by rw [hz, map_zero])
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hz0
  have h1 : (1 : ℝ) ≤ |(z j : ℝ)| := by
    have : (1 : ℤ) ≤ |z j| := Int.one_le_abs hj
    exact_mod_cast this
  have hsq : (1 : ℝ) ≤ ‖intVecToEuclidean n z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc (1 : ℝ) = 1 ^ 2 := by ring
      _ ≤ |(z j : ℝ)| ^ 2 := pow_le_pow_left₀ zero_le_one h1 2
      _ = ‖(intVecToEuclidean n z).ofLp j‖ ^ 2 := by simp [intVecToEuclidean]
      _ ≤ ∑ i : Fin n, ‖(intVecToEuclidean n z).ofLp i‖ ^ 2 :=
          Finset.single_le_sum (f := fun i : Fin n ↦ ‖(intVecToEuclidean n z).ofLp i‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  nlinarith [norm_nonneg (intVecToEuclidean n z)]

/-- The standard integer lattice `intLattice n` has the discrete topology. -/
instance instDiscreteTopologyIntLattice (n : ℕ) : DiscreteTopology (intLattice n) := by
  rw [discreteTopology_iff_isOpen_singleton_zero]
  have hball : ({0} : Set (intLattice n)) = Metric.ball 0 1 := by
    ext ⟨x, hx⟩
    simp only [Set.mem_singleton_iff, Metric.mem_ball, dist_zero_right]
    constructor
    · intro h
      rw [h]
      simp
    · intro hlt
      by_contra hne
      have hx0 : x ≠ 0 := fun h0 ↦ hne (Subtype.ext h0)
      have hge : (1 : ℝ) ≤ ‖x‖ := one_le_norm_of_mem_intLattice hx hx0
      exact not_lt_of_ge hge hlt
  rw [hball]
  exact Metric.isOpen_ball

/-- The transformed lattice `L = T(ℤ^n)` (Algorithm 1, Step 4). -/
def transformedLattice {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  (intLattice n).map (T.toLinearMap.restrictScalars ℤ)

/-- Membership characterization for `transformedLattice T`. -/
theorem mem_transformedLattice_iff {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ transformedLattice T ↔ ∃ z : Fin n → ℤ, T (intVecToEuclidean n z) = y := by
  constructor
  · rintro ⟨x, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨intVecToEuclidean n z, ⟨z, rfl⟩, rfl⟩

/-- `transformedLattice T` is discrete for every continuous linear equivalence `T`. -/
instance instDiscreteTopologyTransformedLattice {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    DiscreteTopology (transformedLattice T) := by
  let f : intLattice n → transformedLattice T := fun x ↦ ⟨T x.1, ⟨x.1, x.2, rfl⟩⟩
  let g : transformedLattice T → intLattice n := fun y ↦
    ⟨T.symm y.1, by
      obtain ⟨x, hx, hxy⟩ := y.2
      have : T.symm y.1 = x := by rw [← hxy]; exact T.symm_apply_apply x
      simpa [this] using hx⟩
  have hfg : Function.LeftInverse f g := fun y ↦ Subtype.ext (T.apply_symm_apply y.1)
  have hgf : Function.LeftInverse g f := fun x ↦ Subtype.ext (T.symm_apply_apply x.1)
  have hcont : Continuous g :=
    (T.symm.continuous.comp continuous_subtype_val).subtype_mk _
  exact DiscreteTopology.of_continuous_injective hcont hfg.injective

/-- For `n > 0`, `transformedLattice T` is nontrivial (`≠ ⊥`). -/
theorem transformedLattice_ne_bot {n : ℕ} (hn : 0 < n)
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    transformedLattice T ≠ ⊥ := by
  rw [Submodule.ne_bot_iff]
  let z : Fin n → ℤ := fun _ ↦ 1
  have hz0 : intVecToEuclidean n z ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp ⟨0, hn⟩) h
    simp [intVecToEuclidean, z] at h0
  refine ⟨T (intVecToEuclidean n z), ⟨intVecToEuclidean n z, ⟨z, rfl⟩, rfl⟩, ?_⟩
  intro h0
  exact hz0 (T.injective (by simpa using h0))

/-- Scalar-dilated submodule `c • L` via `v ↦ c • v`. -/
def smulSubmodule {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : ℝ) (L : Submodule ℤ E) : Submodule ℤ E :=
  L.map ((c • LinearMap.id (R := ℝ) (M := E)).restrictScalars ℤ)

/-- Membership in `smulSubmodule c L`. -/
theorem mem_smulSubmodule_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {c : ℝ} {L : Submodule ℤ E} {y : E} :
    y ∈ smulSubmodule c L ↔ ∃ x ∈ L, c • x = y :=
  Iff.rfl

/-- For `c ≠ 0`, `smulSubmodule c L` preserves `DiscreteTopology`. -/
theorem discreteTopology_smulSubmodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : c ≠ 0) (L : Submodule ℤ E) [DiscreteTopology L] :
    DiscreteTopology (smulSubmodule c L) := by
  let g : smulSubmodule c L → L := fun y ↦
    ⟨c⁻¹ • y.1, by
      obtain ⟨x, hx, hxy⟩ := (mem_smulSubmodule_iff (c := c) (L := L)).1 y.2
      have : c⁻¹ • y.1 = x := by rw [← hxy, smul_smul, inv_mul_cancel₀ hc, one_smul]
      simpa [this] using hx⟩
  have hginj : Function.Injective g := by
    intro y₁ y₂ h
    apply Subtype.ext
    have hval : c⁻¹ • y₁.1 = c⁻¹ • y₂.1 := congrArg Subtype.val h
    calc y₁.1 = c • (c⁻¹ • y₁.1) := by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
      _ = c • (c⁻¹ • y₂.1) := by rw [hval]
      _ = y₂.1 := by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hcont : Continuous g :=
    (continuous_const.smul continuous_subtype_val).subtype_mk _
  exact DiscreteTopology.of_continuous_injective hcont hginj

/-- For `c > 0`, `ZLattice.minimum (smulSubmodule c L) = c * ZLattice.minimum L`. -/
theorem minimum_smulSubmodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {c : ℝ} (hc : 0 < c) (L : Submodule ℤ E) [DiscreteTopology L] :
    minimum (smulSubmodule c L) = c * minimum L := by
  by_cases hL : L = ⊥
  · subst hL
    have hbot : smulSubmodule c (⊥ : Submodule ℤ E) = ⊥ := by
      ext y
      simp [smulSubmodule]
    rw [hbot, minimum_bot, mul_zero]
  · have : DiscreteTopology (smulSubmodule c L) := discreteTopology_smulSubmodule hc.ne' L
    have hL' : smulSubmodule c L ≠ ⊥ := by
      obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff L).1 hL
      exact (Submodule.ne_bot_iff _).2 ⟨c • x, ⟨x, hx, rfl⟩, smul_ne_zero hc.ne' hx0⟩
    apply le_antisymm
    · obtain ⟨x, hx, hx0, hxm⟩ := exists_norm_eq_minimum hL
      have hle := minimum_le_norm (L := smulSubmodule c L) (v := c • x)
        ⟨x, hx, rfl⟩ (smul_ne_zero hc.ne' hx0)
      rw [norm_smul, Real.norm_of_nonneg hc.le, hxm] at hle
      exact hle
    · rw [le_minimum_iff hL']
      rintro y hy hy0
      obtain ⟨x, hx, rfl⟩ := (mem_smulSubmodule_iff (c := c) (L := L)).1 hy
      have hx0 : x ≠ 0 := fun h0 ↦ hy0 (by rw [h0, smul_zero])
      rw [norm_smul, Real.norm_of_nonneg hc.le]
      exact mul_le_mul_of_nonneg_left (minimum_le_norm hx hx0) hc.le

/-- The rescaled lattice `L' = (2√n)⁻¹ T(ℤ^n)` (Algorithm 1, Step 4). -/
noncomputable def scaledLattice {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  smulSubmodule (1 / (2 * Real.sqrt n)) (transformedLattice T)

/-- Scaling identity `λ₁(L') = (2√n)⁻¹ λ₁(T(ℤ^n))` for `n > 0`. -/
theorem minimum_scaledLattice {n : ℕ} (hn : 0 < n)
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    minimum (scaledLattice T) = (1 / (2 * Real.sqrt n)) * minimum (transformedLattice T) :=
  minimum_smulSubmodule (by positivity) (transformedLattice T)

/-! ### Algorithm 1 and Lemma 8 (Correctness) -/

/-- Correctness contract for a `GapSVP_α` oracle on `(L, d)` (Section 2.2): returns `true` (YES)
whenever `λ₁(L) ≤ d` and `false` (NO) whenever `λ₁(L) > α · d`. -/
structure IsGapSVPOracle {E : Type*} [NormedAddCommGroup E]
    (α : ℝ) (L : Submodule ℤ E) (d : ℝ) (ans : Bool) : Prop where
  /-- Accepts YES instances (`λ₁(L) ≤ d`). -/
  of_le : minimum L ≤ d → ans = true
  /-- Rejects NO instances (`α · d < λ₁(L)`). -/
  of_gt : α * d < minimum L → ans = false

/-- Any `Cslib.Crypto.SVP.IsSolution α L v` induces a valid `GapSVP_α` oracle answer via
`decide (‖v‖ ≤ α * d)` (matching `Cslib.Crypto.GapSVP.isCorrect_decideOfSVP`). -/
theorem isGapSVPOracle_of_svpSolution {E : Type*} [NormedAddCommGroup E]
    {α : ℝ} (hα : 0 ≤ α) {L : Submodule ℤ E} {v : E} (hv : SVP.IsSolution α L v) (d : ℝ) :
    IsGapSVPOracle α L d (decide (‖v‖ ≤ α * d)) where
  of_le hle := decide_eq_true (hv.norm_le.trans (mul_le_mul_of_nonneg_left hle hα))
  of_gt hgt := decide_eq_false (not_le.2 (hgt.trans_le (minimum_le_norm hv.mem hv.ne_zero)))

/-- Output of Algorithm 1 (Figure 1, Step 5) given threshold `δ` and the Boolean answer `oracleAns`
from a `GapSVP_α` oracle queried on `(L', 1)` (`true` = YES / `λ₁ ≤ 1`, `false` = NO / `λ₁ > α`):
output `δ` when the oracle returns `false`, otherwise `0`. -/
def certifyAlg1 (δ : ℝ) (oracleAns : Bool) : ℝ :=
  if !oracleAns then δ else 0

/-- Algorithm 1 outputs `0` when the `GapSVP` oracle returns `true` (YES). -/
@[simp]
theorem certifyAlg1_true (δ : ℝ) : certifyAlg1 δ true = 0 := by
  rfl

/-- Algorithm 1 outputs `δ` when the `GapSVP` oracle returns `false` (NO). -/
@[simp]
theorem certifyAlg1_false (δ : ℝ) : certifyAlg1 δ false = δ := by
  rfl

/-- Strict form of **Lemma 8**: if Algorithm 1 outputs a positive value (i.e. `oracleAns = false`)
for an approximate John transform `T` of `S_δ` and a valid `GapSVP_α` oracle on `(L', 1)`, then
`disc(A) > δ` strictly. -/
theorem disc_gt_of_certifyAlg1_eq_delta {m n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) {δ α : ℝ}
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hT : IsApproxJohnTransform (discPolytope A δ) T)
    {oracleAns : Bool} (hO : IsGapSVPOracle α (scaledLattice T) 1 oracleAns)
    (hans : oracleAns = false) :
    δ < matrixDiscrepancy A := by
  by_contra hle
  push Not at hle
  obtain ⟨s, hs⟩ := exists_signing_norm_mulVec_eq A
  have hnorm : ‖A.mulVec (signing s)‖ ≤ δ := hs.le.trans hle
  let x : EuclideanSpace ℝ (Fin n) := intVecToEuclidean n (signingInt s)
  have hx_lat : x ∈ intLattice n := ⟨signingInt s, rfl⟩
  have hx0 : x ≠ 0 := by
    intro h0
    have hs0 : signing s = 0 := by
      ext j
      have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp j) h0
      simpa [x, intVecToEuclidean] using this
    exact signing_ne_zero hn s hs0
  have hx_poly : x ∈ discPolytope A δ := by
    rw [mem_discPolytope_iff]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have hi : ‖A.mulVec (signing s) i‖ ≤ δ :=
        (norm_le_pi_norm (A.mulVec (signing s)) i).trans hnorm
      simpa [x, intVecToEuclidean, Matrix.mulVec, Real.norm_eq_abs] using hi
    · simp [x, intVecToEuclidean]
  have hTx_ball : T x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * Real.sqrt n) :=
    hT.image_subset ⟨x, hx_poly, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hTx_ball
  have hTx0 : T x ≠ 0 := fun h0 ↦ hx0 (T.injective (by simpa using h0))
  have h2pos : (0 : ℝ) < 2 * Real.sqrt n := by positivity
  let v : EuclideanSpace ℝ (Fin n) := (1 / (2 * Real.sqrt n)) • T x
  have hv_mem : v ∈ scaledLattice T :=
    ⟨T x, ⟨x, hx_lat, rfl⟩, rfl⟩
  have hv0 : v ≠ 0 := smul_ne_zero (one_div_pos.2 h2pos).ne' hTx0
  have hv_norm : ‖v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (one_div_pos.2 h2pos).le, one_div]
    exact (inv_mul_le_iff₀ h2pos).2 (by simpa using hTx_ball)
  have htrue : oracleAns = true := hO.of_le ((minimum_le_norm hv_mem hv0).trans hv_norm)
  rw [hans] at htrue
  exact Bool.false_ne_true htrue

/-- **Lemma 8 (Correctness)** (`paper.md:152`): on any input `A ∈ ℝ^{m × n}` (`n > 0`) and any `δ`,
Algorithm 1 satisfies `ALG(A) ≤ disc(A)`. -/
theorem certifyAlg1_le_disc {m n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) {δ α : ℝ}
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hT : IsApproxJohnTransform (discPolytope A δ) T)
    {oracleAns : Bool} (hO : IsGapSVPOracle α (scaledLattice T) 1 oracleAns) :
    certifyAlg1 δ oracleAns ≤ matrixDiscrepancy A := by
  unfold certifyAlg1
  cases h : oracleAns
  · simp only [Bool.not_false, ↓reduceIte]
    exact (disc_gt_of_certifyAlg1_eq_delta hn A T hT hO h).le
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact matrixDiscrepancy_nonneg A

/-- Geometric sufficient condition for Algorithm 1 to certify `δ` (used in the proof of Lemma 9,
`paper.md:174`): if no nonzero integer vector `z ∈ ℤ^n \ {0}` lies in `(2α√n) · S_δ`, then
`λ₁(L') > α`, so `oracleAns = false` and `certifyAlg1 δ oracleAns = δ`. -/
theorem certifyAlg1_eq_delta_of_no_short_int {m n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) {δ α : ℝ} (hα : 0 < α)
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hT : IsApproxJohnTransform (discPolytope A δ) T)
    {oracleAns : Bool} (hO : IsGapSVPOracle α (scaledLattice T) 1 oracleAns)
    (hdisj : ∀ z : Fin n → ℤ, z ≠ 0 →
      (∃ i : Fin m, 2 * α * Real.sqrt n * δ < |dotProduct (A i) (fun j ↦ (z j : ℝ))|) ∨
        (∃ j : Fin n, 2 * α * Real.sqrt n < |(z j : ℝ)|)) :
    certifyAlg1 δ oracleAns = δ := by
  have h2pos : (0 : ℝ) < 2 * Real.sqrt n := by positivity
  have hRpos : (0 : ℝ) < 2 * α * Real.sqrt n := by positivity
  have hlam : 2 * α * Real.sqrt n < minimum (transformedLattice T) := by
    obtain ⟨y, hy_mem, hy0, hym⟩ := exists_norm_eq_minimum (transformedLattice_ne_bot hn T)
    rw [← hym]
    obtain ⟨z, rfl⟩ := (mem_transformedLattice_iff T).1 hy_mem
    have hz0 : z ≠ 0 := fun hz ↦ hy0 (by rw [hz, map_zero, map_zero])
    by_contra hle
    push Not at hle
    let u : EuclideanSpace ℝ (Fin n) := (1 / (2 * α * Real.sqrt n)) • T (intVecToEuclidean n z)
    have hu_ball : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (one_div_pos.2 hRpos).le, one_div]
      exact (inv_mul_le_iff₀ hRpos).2 (by simpa using hle)
    obtain ⟨x, hx_poly, hTx⟩ := hT.unitBall_subset hu_ball
    have hx_eq : x = (1 / (2 * α * Real.sqrt n)) • intVecToEuclidean n z := by
      apply T.injective
      rw [hTx, map_smul]
    rw [mem_discPolytope_iff] at hx_poly
    rcases hdisj z hz0 with ⟨i, hi⟩ | ⟨j, hj⟩
    · have hxi : |dotProduct (A i) x.ofLp| ≤ δ := hx_poly.1 i
      have hdot : dotProduct (A i) x.ofLp =
          (1 / (2 * α * Real.sqrt n)) * dotProduct (A i) (fun k ↦ (z k : ℝ)) := by
        rw [hx_eq]
        simp [intVecToEuclidean, dotProduct, Finset.mul_sum, mul_left_comm]
      rw [hdot, abs_mul, abs_of_pos (one_div_pos.2 hRpos), one_div,
        inv_mul_le_iff₀ hRpos] at hxi
      linarith
    · have hxj : |x.ofLp j| ≤ 1 := hx_poly.2 j
      have hcoord : x.ofLp j = (1 / (2 * α * Real.sqrt n)) * (z j : ℝ) := by
        rw [hx_eq]
        simp [intVecToEuclidean]
      rw [hcoord, abs_mul, abs_of_pos (one_div_pos.2 hRpos), one_div,
        inv_mul_le_iff₀ hRpos] at hxj
      linarith
  have hno : α * 1 < minimum (scaledLattice T) := by
    rw [minimum_scaledLattice hn T, mul_one, one_div, lt_inv_mul_iff₀ h2pos]
    linarith
  have hfalse : oracleAns = false := hO.of_gt hno
  simp [certifyAlg1, hfalse]

/-! ### Exact Isometry Bridge to the Concrete Stacked Matrix Lattice -/

/-- `ℤ`-linear map sending `z ∈ ℤ^n` to `(stackedMatrix A δ) *ᵥ z` in
`EuclideanSpace ℝ (Fin m ⊕ Fin n)`. -/
noncomputable def stackedVecMap {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ) :
    (Fin n → ℤ) →ₗ[ℤ] EuclideanSpace ℝ (Fin m ⊕ Fin n) where
  toFun z := WithLp.toLp 2 ((stackedMatrix A δ).mulVec (fun j ↦ (z j : ℝ)))
  map_add' z w := by
    ext r
    have hadd : (fun j : Fin n ↦ (((z + w) j : ℤ) : ℝ)) =
        (fun j ↦ (z j : ℝ)) + (fun j ↦ (w j : ℝ)) := by
      ext j; simp
    change ((stackedMatrix A δ).mulVec (fun j ↦ (((z + w) j : ℤ) : ℝ))) r =
      ((stackedMatrix A δ).mulVec (fun j ↦ (z j : ℝ))) r +
        ((stackedMatrix A δ).mulVec (fun j ↦ (w j : ℝ))) r
    rw [hadd, Matrix.mulVec_add, Pi.add_apply]
  map_smul' c z := by
    ext r
    simp only [RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply, zsmul_eq_mul]
    have hsm : (fun j : Fin n ↦ (((c : ℤ) * z j : ℤ) : ℝ)) =
        (c : ℝ) • (fun j ↦ (z j : ℝ)) := by
      ext j; simp
    change ((stackedMatrix A δ).mulVec (fun j ↦ (((c : ℤ) * z j : ℤ) : ℝ))) r =
      (c : ℝ) * ((stackedMatrix A δ).mulVec (fun j ↦ (z j : ℝ))) r
    rw [hsm, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

/-- The concrete stacked lattice `M(ℤ^n)` inside `EuclideanSpace ℝ (Fin m ⊕ Fin n)`. -/
noncomputable def stackedLattice {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ) :
    Submodule ℤ (EuclideanSpace ℝ (Fin m ⊕ Fin n)) :=
  LinearMap.range (stackedVecMap A δ)

/-- Coordinate evaluation of `stackedVecMap`. -/
theorem stackedVecMap_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ)
    (z : Fin n → ℤ) (r : Fin m ⊕ Fin n) :
    (stackedVecMap A δ z).ofLp r = (stackedMatrix A δ).mulVec (fun j ↦ (z j : ℝ)) r := by
  rfl

/-- Membership characterization for `stackedLattice`. -/
theorem mem_stackedLattice_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ)
    {y : EuclideanSpace ℝ (Fin m ⊕ Fin n)} :
    y ∈ stackedLattice A δ ↔ ∃ z : Fin n → ℤ, stackedVecMap A δ z = y := by
  rfl

/-- Norm isometry between `gramSqrtTransform A δ` on `intVecToEuclidean n z` and
`stackedVecMap A δ z`. -/
theorem norm_gramSqrtTransform_eq_norm_stackedVecMap {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ) (z : Fin n → ℤ) :
    ‖gramSqrtTransform A δ (intVecToEuclidean n z)‖ = ‖stackedVecMap A δ z‖ := by
  have hsq : ‖gramSqrtTransform A δ (intVecToEuclidean n z)‖ ^ 2 =
      ‖stackedVecMap A δ z‖ ^ 2 := by
    rw [norm_sq_gramSqrtTransform, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [stackedVecMap, intVecToEuclidean, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (gramSqrtTransform A δ (intVecToEuclidean n z)),
    norm_nonneg (stackedVecMap A δ z)]

/-- `stackedVecMap A δ` is injective (its bottom `n × n` block is `I_n`). -/
theorem stackedVecMap_injective {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ) :
    Function.Injective (stackedVecMap A δ) := by
  intro z w h
  ext j
  have hj := congrArg (fun v : EuclideanSpace ℝ (Fin m ⊕ Fin n) ↦ v.ofLp (Sum.inr j)) h
  have hval : ∀ u : Fin n → ℤ, (stackedVecMap A δ u).ofLp (Sum.inr j) = (u j : ℝ) := fun u ↦
    stackedMatrix_mulVec_inr A δ (fun k ↦ (u k : ℝ)) j
  rw [hval z, hval w] at hj
  exact_mod_cast hj

/-- Exact equality of first minima: `λ₁(gramSqrtTransform A δ (ℤ^n)) = λ₁(stackedLattice A δ)`. -/
theorem minimum_transformedLattice_gramSqrt_eq {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ) :
    minimum (transformedLattice (gramSqrtTransform A δ)) = minimum (stackedLattice A δ) := by
  by_cases hn : n = 0
  · subst hn
    have h1 : transformedLattice (gramSqrtTransform A δ) = ⊥ := by
      ext y
      constructor
      · rintro ⟨x, ⟨z, rfl⟩, rfl⟩
        have hz : z = 0 := Subsingleton.elim z 0
        rw [hz, map_zero, map_zero]
        exact Submodule.zero_mem _
      · intro hy
        rw [(Submodule.mem_bot ℤ).1 hy]
        exact Submodule.zero_mem _
    have h2 : stackedLattice A δ = ⊥ := by
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        have hz : z = 0 := Subsingleton.elim z 0
        rw [hz, map_zero]
        exact Submodule.zero_mem _
      · intro hy
        rw [(Submodule.mem_bot ℤ).1 hy]
        exact Submodule.zero_mem _
    rw [h1, h2, minimum_bot, minimum_bot]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hL1 : transformedLattice (gramSqrtTransform A δ) ≠ ⊥ :=
      transformedLattice_ne_bot hnpos _
    have hL2 : stackedLattice A δ ≠ ⊥ := by
      rw [Submodule.ne_bot_iff]
      let z : Fin n → ℤ := fun _ ↦ 1
      have hz0 : z ≠ 0 := by
        intro h; have := congrArg (fun f ↦ f ⟨0, hnpos⟩) h; simp [z] at this
      exact ⟨stackedVecMap A δ z, ⟨z, rfl⟩, fun h0 ↦
        hz0 (stackedVecMap_injective A δ (by simpa using h0))⟩
    apply le_antisymm
    · rw [le_minimum_iff hL2]
      rintro _ ⟨z, rfl⟩ hv0
      have hz0 : z ≠ 0 := fun hz ↦ hv0 (by rw [hz, map_zero])
      have hw0 : gramSqrtTransform A δ (intVecToEuclidean n z) ≠ 0 := fun h0 ↦
        hz0 (intVecToEuclidean_injective n ((gramSqrtTransform A δ).injective (by simpa using h0)))
      rw [← norm_gramSqrtTransform_eq_norm_stackedVecMap]
      exact minimum_le_norm ((mem_transformedLattice_iff _).2 ⟨z, rfl⟩) hw0
    · rw [le_minimum_iff hL1]
      rintro y hy hy0
      obtain ⟨z, rfl⟩ := (mem_transformedLattice_iff _).1 hy
      have hz0 : z ≠ 0 := fun hz ↦ hy0 (by rw [hz, map_zero, map_zero])
      have hv0 : stackedVecMap A δ z ≠ 0 := fun h0 ↦
        hz0 (stackedVecMap_injective A δ (by simpa using h0))
      rw [norm_gramSqrtTransform_eq_norm_stackedVecMap]
      exact minimum_le_norm ⟨z, rfl⟩ hv0

end Papers.lipics_itcs_2023_98
