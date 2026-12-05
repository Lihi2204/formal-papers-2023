module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. L. Stachó, "On Hermitian interpolation
   of first order data with locally generated C1-splines over triangular meshes",
   arXiv:2308.15201, https://arxiv.org/abs/2308.15201v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SimplexSpline.MacroElement
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Euclidean Domains and Multivariate $C^1(\Omega)$ Calculus

Foundational Euclidean domains, coordinate constructors, and multivariate $C^1(\Omega)$
calculus infrastructure (with interior Fréchet derivative, convex within-domain derivative,
and finite planar mesh gluing bridges) following Section 2 of Stachó (`arXiv:2308.15201`).
Univariate $C^1(I)$, $C_0^k(\Omega)$, and chain-rule closure laws live in
`Papers.arxiv_2308_15201.CalculusChainRules`.

## Main declarations (`namespace Papers.arxiv_2308_15201`)

- Euclidean domains and coordinate constructors: `nonnegOrthant`, `posOrthant`,
  `nonnegOrthantPunctured`, `unitInterval_subset_closure_interior`, `unitSimplex3`,
  `unitSimplex3Edge`, `unitSimplex3Interior`, `vec2`, `vec3`, `stdBasisVec`, `realToEucl1`,
  `triVertexVec2`, `mkPlanarTriangle`.
- Multivariate regularity on domains with dense interior: `partialDeriv`, `extPartialDeriv`,
  `IsC1On`, `c1FDeriv`, `hasFDerivAt_c1FDeriv_of_isC1On_interior`,
  `hasFDerivWithinAt_c1FDeriv_of_convex`, `isC1On_triDomain_of_pieces`,
  `c1FDeriv_triDomain_of_pieces`.

## Source correspondence & errata

Corresponds to Section 2 of `main.tex` (lines 406–449 and 483–486).
Source discrepancies: None.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2308_15201

/-! ### 1. Coordinate Vectors and Standard Euclidean Sets -/

section CoordinateVectors

/-- Construct a vector in $\mathbb{R}^2$ from two real coordinates. -/
noncomputable def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]
/-- Construct a vector in $\mathbb{R}^3$ from three real coordinates. -/
noncomputable def vec3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, c]

theorem vec2_def (a b : ℝ) : vec2 a b = WithLp.toLp 2 ![a, b] := rfl
theorem vec3_def (a b c : ℝ) : vec3 a b c = WithLp.toLp 2 ![a, b, c] := rfl
@[simp, grind =] theorem vec2_apply_zero (a b : ℝ) : vec2 a b 0 = a := rfl
@[simp, grind =] theorem vec2_apply_one (a b : ℝ) : vec2 a b 1 = b := rfl
@[simp, grind =] theorem vec3_apply_0 (a b c : ℝ) : vec3 a b c 0 = a := rfl
@[simp, grind =] theorem vec3_apply_1 (a b c : ℝ) : vec3 a b c 1 = b := rfl
@[simp, grind =] theorem vec3_apply_2 (a b c : ℝ) : vec3 a b c 2 = c := rfl

theorem vec2_ext {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by ext i; fin_cases i <;> assumption
theorem vec3_ext {x y : EuclideanSpace ℝ (Fin 3)} (h0 : x 0 = y 0) (h1 : x 1 = y 1)
    (h2 : x 2 = y 2) : x = y := by ext i; fin_cases i <;> assumption

@[simp] theorem vec2_zero : vec2 0 0 = 0 := by apply vec2_ext <;> simp
@[simp] theorem vec3_zero : vec3 0 0 0 = 0 := by apply vec3_ext <;> simp
@[simp] theorem vec2_add (a₁ b₁ a₂ b₂ : ℝ) :
    vec2 a₁ b₁ + vec2 a₂ b₂ = vec2 (a₁ + a₂) (b₁ + b₂) := by apply vec2_ext <;> simp
@[simp] theorem vec3_add (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    vec3 a₁ b₁ c₁ + vec3 a₂ b₂ c₂ = vec3 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) := by
  apply vec3_ext <;> simp
@[simp] theorem vec2_sub (a₁ b₁ a₂ b₂ : ℝ) :
    vec2 a₁ b₁ - vec2 a₂ b₂ = vec2 (a₁ - a₂) (b₁ - b₂) := by apply vec2_ext <;> simp
@[simp] theorem vec3_sub (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    vec3 a₁ b₁ c₁ - vec3 a₂ b₂ c₂ = vec3 (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) := by
  apply vec3_ext <;> simp
@[simp] theorem vec2_smul (r a b : ℝ) : r • vec2 a b = vec2 (r * a) (r * b) := by
  apply vec2_ext <;> simp
@[simp] theorem vec3_smul (r a b c : ℝ) :
    r • vec3 a b c = vec3 (r * a) (r * b) (r * c) := by apply vec3_ext <;> simp

/-- The $k$-th standard basis vector $e_k \in \mathbb{R}^N$. -/
noncomputable def stdBasisVec {N : ℕ} (k : Fin N) : EuclideanSpace ℝ (Fin N) :=
  EuclideanSpace.single k 1

theorem stdBasisVec_def {N : ℕ} (k : Fin N) : stdBasisVec k = EuclideanSpace.single k 1 := rfl
@[simp, grind =] theorem stdBasisVec_apply {N : ℕ} (k i : Fin N) :
    stdBasisVec k i = if i = k then 1 else 0 := by
  simp [stdBasisVec, PiLp.single_apply]

private theorem single_eq_smul {N : ℕ} (k : Fin N) (t : ℝ) :
    EuclideanSpace.single k t = t • EuclideanSpace.single k (1 : ℝ) := by
  ext m; simp only [PiLp.single_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hm : m = k <;> simp [hm]

private theorem single_zero_eq {N : ℕ} (k : Fin N) : EuclideanSpace.single k (0 : ℝ) = 0 := by
  ext m; simp [PiLp.single_apply]

/-- Every vector in $\mathbb{R}^N$ expands in the standard basis `stdBasisVec`. -/
theorem sum_smul_stdBasisVec {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) :
    ∑ k : Fin N, u k • stdBasisVec k = u := by ext i; simp [stdBasisVec_apply]

/-- Canonical linear isometry equivalence $\mathbb{R} \simeq \mathbb{R}^1$. -/
noncomputable def realToEucl1 : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr

@[simp] theorem realToEucl1_apply (t : ℝ) (i : Fin 1) : realToEucl1 t i = t :=
  OrthonormalBasis.singleton_repr t i
@[simp] theorem realToEucl1_symm_apply (x : EuclideanSpace ℝ (Fin 1)) :
    realToEucl1.symm x = x 0 := by
  have hx : x = realToEucl1 (x 0) := by ext i; rw [Fin.eq_zero i, realToEucl1_apply]
  nth_rw 1 [hx]; exact realToEucl1.symm_apply_apply (x 0)

/-- Three planar points packaged as a vertex family `Fin 3 → EuclideanSpace ℝ (Fin 2)`. -/
def triVertexVec2 (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    Fin 3 → EuclideanSpace ℝ (Fin 2) := ![p₀, p₁, p₂]

@[simp, grind =] theorem triVertexVec2_zero (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    triVertexVec2 p₀ p₁ p₂ 0 = p₀ := rfl
@[simp, grind =] theorem triVertexVec2_one (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    triVertexVec2 p₀ p₁ p₂ 1 = p₁ := rfl
@[simp, grind =] theorem triVertexVec2_two (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    triVertexVec2 p₀ p₁ p₂ 2 = p₂ := rfl

/-- Construct an affine planar triangle from three vertices with nonzero edge determinant. -/
noncomputable def mkPlanarTriangle (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2))
    (hdet : (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) ≠ 0) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Affine.Simplex.ofLinearIndependentSubZero (triVertexVec2 p₀ p₁ p₂)
    (SimplexSpline.linearIndependent_sub_zero_fin2 (triVertexVec2 p₀ p₁ p₂) hdet)

@[simp] theorem mkPlanarTriangle_points (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2))
    (hdet : (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) ≠ 0) :
    (mkPlanarTriangle p₀ p₁ p₂ hdet).points = triVertexVec2 p₀ p₁ p₂ := by
  simp [mkPlanarTriangle]

end CoordinateVectors

section StandardDomains

/-- The nonnegative orthant
$\mathbb{R}_+^N = \{t \in \mathbb{R}^N \mid \forall k,\, t_k \ge 0\}$. -/
def nonnegOrthant (N : ℕ) : Set (EuclideanSpace ℝ (Fin N)) := {t | ∀ k, 0 ≤ t k}
/-- The positive orthant $\mathbb{R}_{++}^N = \{t \in \mathbb{R}^N \mid \forall k,\, t_k > 0\}$. -/
def posOrthant (N : ℕ) : Set (EuclideanSpace ℝ (Fin N)) := {t | ∀ k, 0 < t k}
/-- The punctured nonnegative orthant $\mathbb{R}_+^N \setminus \{0\}$. -/
def nonnegOrthantPunctured (N : ℕ) : Set (EuclideanSpace ℝ (Fin N)) := nonnegOrthant N \ {0}

@[simp, grind =] theorem mem_nonnegOrthant_iff {N : ℕ} {t : EuclideanSpace ℝ (Fin N)} :
    t ∈ nonnegOrthant N ↔ ∀ k, 0 ≤ t k := Iff.rfl
@[simp, grind =] theorem mem_posOrthant_iff {N : ℕ} {t : EuclideanSpace ℝ (Fin N)} :
    t ∈ posOrthant N ↔ ∀ k, 0 < t k := Iff.rfl
@[simp, grind =] theorem mem_nonnegOrthantPunctured_iff {N : ℕ} {t : EuclideanSpace ℝ (Fin N)} :
    t ∈ nonnegOrthantPunctured N ↔ (∀ k, 0 ≤ t k) ∧ t ≠ 0 := Iff.rfl

theorem posOrthant_subset_nonnegOrthant (N : ℕ) : posOrthant N ⊆ nonnegOrthant N :=
  fun _ ht k ↦ (ht k).le

theorem isClosed_nonnegOrthant (N : ℕ) : IsClosed (nonnegOrthant N) := by
  rw [show nonnegOrthant N = ⋂ k : Fin N, {t : EuclideanSpace ℝ (Fin N) | 0 ≤ t k} by ext; simp]
  exact isClosed_iInter fun k ↦
    isClosed_le continuous_const (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ ℝ) k).continuous

theorem convex_nonnegOrthant (N : ℕ) : Convex ℝ (nonnegOrthant N) := fun _ hx _ hy _ _ ha hb _ k ↦
  add_nonneg (mul_nonneg ha (hx k)) (mul_nonneg hb (hy k))

theorem isOpen_posOrthant (N : ℕ) : IsOpen (posOrthant N) := by
  rw [show posOrthant N = ⋂ k : Fin N, {t : EuclideanSpace ℝ (Fin N) | 0 < t k} by ext; simp]
  exact isOpen_iInter_of_finite fun k ↦
    isOpen_lt continuous_const (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ ℝ) k).continuous

theorem convex_posOrthant (N : ℕ) : Convex ℝ (posOrthant N) := by
  intro x hx y hy a b ha hb hab k
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    rw [hb1]; simpa using hy k
  · simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using add_pos_of_pos_of_nonneg
      (mul_pos ha_pos (hx k)) (mul_nonneg hb (hy k).le)

theorem interior_nonnegOrthant_eq_posOrthant (N : ℕ) :
    interior (nonnegOrthant N) = posOrthant N := by
  refine Subset.antisymm (fun t ht k ↦ ?_)
    (interior_maximal (posOrthant_subset_nonnegOrthant N) (isOpen_posOrthant N))
  obtain ⟨r, hr0, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ht)
  let y : EuclideanSpace ℝ (Fin N) := t - (r / 2) • stdBasisVec k
  have hy_ball : y ∈ Metric.ball t r := by
    rw [Metric.mem_ball, dist_eq_norm, show y - t = -(r / 2) • stdBasisVec k by dsimp [y]; module,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hr0)]
    have h1 : ‖stdBasisVec k‖ ≤ 1 := by
      rw [stdBasisVec, EuclideanSpace.norm_eq,
        show ∑ i : Fin N, ‖(EuclideanSpace.single k (1 : ℝ)) i‖ ^ 2 = 1 by
          simp [PiLp.single_apply], Real.sqrt_one]
    nlinarith
  have hy0 : 0 ≤ y k := hball hy_ball k
  dsimp [y] at hy0
  simp only [stdBasisVec_apply, ↓reduceIte, mul_one] at hy0
  linarith

theorem nonnegOrthant_subset_closure_interior (N : ℕ) :
    nonnegOrthant N ⊆ closure (interior (nonnegOrthant N)) := by
  rw [interior_nonnegOrthant_eq_posOrthant]; intro t ht; rw [Metric.mem_closure_iff]; intro ε hε
  let d : ℝ := ε / (2 * (N : ℝ) + 2)
  have hd_pos : 0 < d := div_pos hε (by positivity)
  let s : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun k ↦ t k + d)
  refine ⟨s, fun k ↦ add_pos_of_nonneg_of_pos (ht k) hd_pos, ?_⟩
  have hsq : ∀ k : Fin N, ‖(s - t) k‖ ^ 2 = d ^ 2 := fun k ↦ by
    simp [s, Real.norm_eq_abs, sq_abs]
  rw [dist_comm, dist_eq_norm, EuclideanSpace.norm_eq]
  simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc Real.sqrt ((N : ℝ) * d ^ 2)
      ≤ Real.sqrt (((N : ℝ) + 1) ^ 2 * d ^ 2) := Real.sqrt_le_sqrt <|
        mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) N]) (sq_nonneg d)
    _ = ((N : ℝ) + 1) * d := by rw [← mul_pow, Real.sqrt_sq (by positivity)]
    _ = ε / 2 := by dsimp [d]; field_simp
    _ < ε := half_lt_self hε

theorem closure_posOrthant_eq_nonnegOrthant (N : ℕ) :
    closure (posOrthant N) = nonnegOrthant N :=
  Subset.antisymm (closure_minimal (posOrthant_subset_nonnegOrthant N) (isClosed_nonnegOrthant N))
    ((interior_nonnegOrthant_eq_posOrthant N) ▸ nonnegOrthant_subset_closure_interior N)

theorem frontier_nonnegOrthant (N : ℕ) :
    frontier (nonnegOrthant N) = {t ∈ nonnegOrthant N | ∃ k, t k = 0} := by
  rw [frontier_eq_closure_inter_closure, (isClosed_nonnegOrthant N).closure_eq, closure_compl,
    interior_nonnegOrthant_eq_posOrthant]
  ext t; simp only [mem_inter_iff, mem_nonnegOrthant_iff, mem_compl_iff, mem_posOrthant_iff,
    not_forall, not_lt, mem_ofPred_eq]
  exact ⟨fun ⟨ht, k, hk⟩ ↦ ⟨ht, k, le_antisymm hk (ht k)⟩, fun ⟨ht, k, hk⟩ ↦ ⟨ht, k, hk.le⟩⟩

/-- `nonnegOrthantPunctured N` is closed in `{x // x ≠ 0}`. -/
theorem isClosed_nonnegOrthantPunctured_within (N : ℕ) :
    IsClosed ((Subtype.val : {x : EuclideanSpace ℝ (Fin N) // x ≠ 0} → _) ⁻¹'
      nonnegOrthantPunctured N) := by
  rw [show (Subtype.val : {x : EuclideanSpace ℝ (Fin N) // x ≠ 0} → _) ⁻¹'
      nonnegOrthantPunctured N =
      (Subtype.val : {x : EuclideanSpace ℝ (Fin N) // x ≠ 0} → _) ⁻¹' nonnegOrthant N by
    ext x; simp [nonnegOrthantPunctured, x.2]]
  exact (isClosed_nonnegOrthant N).preimage continuous_subtype_val

@[simp] theorem nonnegOrthantPunctured_zero : nonnegOrthantPunctured 0 = ∅ := by
  ext t; simp [Subsingleton.elim t 0]

theorem posOrthant_subset_nonnegOrthantPunctured {N : ℕ} [NeZero N] :
    posOrthant N ⊆ nonnegOrthantPunctured N := fun t ht ↦
  ⟨posOrthant_subset_nonnegOrthant N ht,
   fun h0 ↦ by have h := ht 0; rw [h0] at h; exact lt_irrefl 0 h⟩

theorem interior_nonnegOrthantPunctured {N : ℕ} [NeZero N] :
    interior (nonnegOrthantPunctured N) = posOrthant N :=
  Subset.antisymm
    ((interior_mono Set.sdiff_subset).trans_eq (interior_nonnegOrthant_eq_posOrthant N))
    (interior_maximal posOrthant_subset_nonnegOrthantPunctured (isOpen_posOrthant N))

theorem nonnegOrthantPunctured_subset_closure_interior (N : ℕ) :
    nonnegOrthantPunctured N ⊆ closure (interior (nonnegOrthantPunctured N)) := by
  cases N with
  | zero => simp
  | succ n =>
    rw [interior_nonnegOrthantPunctured, closure_posOrthant_eq_nonnegOrthant]
    exact Set.sdiff_subset

theorem nonnegOrthantPunctured_diff_interior {N : ℕ} [NeZero N] :
    nonnegOrthantPunctured N \ interior (nonnegOrthantPunctured N) =
      {t ∈ nonnegOrthantPunctured N | ∃ k, t k = 0} := by
  rw [interior_nonnegOrthantPunctured]; ext t
  simp only [Set.mem_sdiff, mem_nonnegOrthantPunctured_iff, mem_posOrthant_iff, not_forall,
    not_lt, mem_ofPred_eq]
  exact ⟨fun ⟨ht, k, hk⟩ ↦ ⟨ht, k, le_antisymm hk (ht.1 k)⟩, fun ⟨ht, k, hk⟩ ↦ ⟨ht, k, hk.le⟩⟩

theorem interior_unitInterval_eq_Ioo : interior (Set.Icc (0 : ℝ) 1) = Set.Ioo 0 1 := interior_Icc
theorem unitInterval_subset_closure_interior :
    Set.Icc (0 : ℝ) 1 ⊆ closure (interior (Set.Icc (0 : ℝ) 1)) := by
  rw [interior_unitInterval_eq_Ioo, closure_Ioo zero_ne_one]
theorem frontier_unitInterval : frontier (Set.Icc (0 : ℝ) 1) = {0, 1} := frontier_Icc zero_le_one

/-- The 3D standard unit simplex $\Delta_3 = \{t \in \mathbb{R}_+^3 \mid t_0 + t_1 + t_2 = 1\}$. -/
def unitSimplex3 : Set (EuclideanSpace ℝ (Fin 3)) := {t | (∀ k, 0 ≤ t k) ∧ t 0 + t 1 + t 2 = 1}
/-- The $k$-th boundary edge $\Delta_{3,k} = \{t \in \Delta_3 \mid t_k = 0\}$ of $\Delta_3$. -/
def unitSimplex3Edge (k : Fin 3) : Set (EuclideanSpace ℝ (Fin 3)) := {t ∈ unitSimplex3 | t k = 0}
/-- The relative interior $\Delta_3 \cap (0, 1)^3$ of $\Delta_3$. -/
def unitSimplex3Interior : Set (EuclideanSpace ℝ (Fin 3)) := {t ∈ unitSimplex3 | ∀ k, 0 < t k}

@[simp, grind =] theorem mem_unitSimplex3_iff {t : EuclideanSpace ℝ (Fin 3)} :
    t ∈ unitSimplex3 ↔ (∀ k, 0 ≤ t k) ∧ t 0 + t 1 + t 2 = 1 := Iff.rfl
@[simp, grind =] theorem mem_unitSimplex3Edge_iff {k : Fin 3} {t : EuclideanSpace ℝ (Fin 3)} :
    t ∈ unitSimplex3Edge k ↔ t ∈ unitSimplex3 ∧ t k = 0 := Iff.rfl
@[simp, grind =] theorem mem_unitSimplex3Interior_iff {t : EuclideanSpace ℝ (Fin 3)} :
    t ∈ unitSimplex3Interior ↔ t ∈ unitSimplex3 ∧ ∀ k, 0 < t k := Iff.rfl

theorem unitSimplex3Interior_subset_unitSimplex3 : unitSimplex3Interior ⊆ unitSimplex3 :=
  fun _ ht ↦ ht.1
theorem unitSimplex3Edge_subset_unitSimplex3 (k : Fin 3) : unitSimplex3Edge k ⊆ unitSimplex3 :=
  fun _ ht ↦ ht.1
theorem unitSimplex3Interior_subset_posOrthant : unitSimplex3Interior ⊆ posOrthant 3 :=
  fun _ ht ↦ ht.2
theorem unitSimplex3Interior_subset_interior_nonnegOrthant :
    unitSimplex3Interior ⊆ interior (nonnegOrthant 3) :=
  (interior_nonnegOrthant_eq_posOrthant 3).symm ▸ unitSimplex3Interior_subset_posOrthant
theorem unitSimplex3Interior_subset_interior_nonnegOrthantPunctured :
    unitSimplex3Interior ⊆ interior (nonnegOrthantPunctured 3) :=
  (interior_nonnegOrthantPunctured (N := 3)).symm ▸ unitSimplex3Interior_subset_posOrthant
theorem unitSimplex3_subset_nonnegOrthant : unitSimplex3 ⊆ nonnegOrthant 3 := fun _ ht ↦ ht.1
theorem unitSimplex3_subset_nonnegOrthantPunctured : unitSimplex3 ⊆ nonnegOrthantPunctured 3 :=
  fun t ht ↦ ⟨ht.1, fun h0 ↦ by have hsum := ht.2; rw [h0] at hsum; norm_num at hsum⟩

theorem isClosed_unitSimplex3 : IsClosed unitSimplex3 := by
  have hsum : Continuous (fun t : EuclideanSpace ℝ (Fin 3) ↦ t 0 + t 1 + t 2) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0).continuous.add
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1).continuous).add
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2).continuous
  rw [show unitSimplex3 = nonnegOrthant 3 ∩ {t | t 0 + t 1 + t 2 = 1} by ext t; simp]
  exact (isClosed_nonnegOrthant 3).inter (isClosed_eq hsum continuous_const)

theorem convex_unitSimplex3 : Convex ℝ unitSimplex3 := fun _ hx _ hy a b ha hb hab ↦
  ⟨convex_nonnegOrthant 3 hx.1 hy.1 ha hb hab, by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination a * hx.2 + b * hy.2 + hab⟩

theorem isCompact_unitSimplex3 : IsCompact unitSimplex3 := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_unitSimplex3 ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 3))]
  refine ⟨1, fun t ht ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Real.sqrt_le_one,
    Fin.sum_univ_three]
  have hle : ∀ k : Fin 3, t k ≤ 1 := fun k ↦ by
    fin_cases k <;> dsimp <;> linarith [ht.1 0, ht.1 1, ht.1 2, ht.2]
  have hsq : ∀ k : Fin 3, ‖t k‖ ^ 2 ≤ t k := fun k ↦ by
    rw [Real.norm_of_nonneg (ht.1 k), sq]; exact mul_le_of_le_one_right (ht.1 k) (hle k)
  linarith [hsq 0, hsq 1, hsq 2, ht.2]

theorem unitSimplex3_subset_closure_interior : unitSimplex3 ⊆ closure unitSimplex3Interior := by
  let c : EuclideanSpace ℝ (Fin 3) := vec3 (1 / 3) (1 / 3) (1 / 3)
  have hc : c ∈ unitSimplex3Interior := ⟨⟨fun k ↦ by fin_cases k <;> dsimp <;> norm_num [c],
    by norm_num [c]⟩, fun k ↦ by fin_cases k <;> dsimp <;> norm_num [c]⟩
  intro t ht; rw [Metric.mem_closure_iff]; intro ε hε
  have hden : 0 < dist t c + 1 := by linarith [dist_nonneg (x := t) (y := c)]
  let δ : ℝ := min 1 (ε / (dist t c + 1))
  have hδ0 : 0 < δ := lt_min zero_lt_one (div_pos hε hden)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  let s : EuclideanSpace ℝ (Fin 3) := (1 - δ) • t + δ • c
  have hs_pos : ∀ k : Fin 3, 0 < s k := fun k ↦ by
    simpa [s, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hδ1) (ht.1 k)) (mul_pos hδ0 (hc.2 k))
  refine ⟨s, ⟨convex_unitSimplex3 ht hc.1 (sub_nonneg.mpr hδ1) hδ0.le (sub_add_cancel 1 δ),
    hs_pos⟩, ?_⟩
  rw [dist_comm, dist_eq_norm,
    show s - t = δ • (c - t) by dsimp [s]; rw [sub_smul, one_smul]; module,
    norm_smul, Real.norm_of_nonneg hδ0.le, ← dist_eq_norm, dist_comm]
  calc δ * dist t c ≤ (ε / (dist t c + 1)) * dist t c :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg
    _ < (ε / (dist t c + 1)) * (dist t c + 1) := by gcongr; linarith
    _ = ε := div_mul_cancel₀ ε hden.ne'

@[simp] theorem closure_unitSimplex3Interior : closure unitSimplex3Interior = unitSimplex3 :=
  Subset.antisymm (closure_minimal unitSimplex3Interior_subset_unitSimplex3 isClosed_unitSimplex3)
    unitSimplex3_subset_closure_interior

end StandardDomains

/-! ### 2. Multivariate $C^1(\Omega)$ and Fréchet Derivative Bridges -/

section MultivariateC1

/-- The $k$-th partial derivative $D_k f(x) = \left.\frac{d}{dt}\right|_{t=0} f(x + t e_k)$. -/
noncomputable def partialDeriv {N : ℕ} (k : Fin N) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  deriv (fun t : ℝ ↦ f (x + EuclideanSpace.single k t)) 0

theorem partialDeriv_def {N : ℕ} (k : Fin N) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    partialDeriv k f x = deriv (fun t : ℝ ↦ f (x + EuclideanSpace.single k t)) 0 := rfl

/-- The continuous extension of the $k$-th partial derivative $D_k f$ from `interior Ω` to `Ω`. -/
noncomputable def extPartialDeriv {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (k : Fin N) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  limUnder (𝓝[interior Ω] x) (partialDeriv k f)

theorem extPartialDeriv_def {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (k : Fin N) (x : EuclideanSpace ℝ (Fin N)) :
    extPartialDeriv Ω f k x = limUnder (𝓝[interior Ω] x) (partialDeriv k f) := rfl

/-- A function $f \colon \mathbb{R}^N \to \mathbb{R}$ belongs to $C^1(\Omega)$ if
$\Omega \subseteq \overline{\Omega^\circ}$, $f$ is continuous on $\Omega$, and its partial
derivatives on $\Omega^\circ$ admit continuous extensions $g_k$ to $\Omega$. -/
def IsC1On {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  Ω ⊆ closure (interior Ω) ∧ ContinuousOn f Ω ∧
    ∃ g : Fin N → EuclideanSpace ℝ (Fin N) → ℝ,
      (∀ k, ContinuousOn (g k) Ω) ∧
      (∀ x ∈ interior Ω, ∀ k,
        HasDerivAt (fun t : ℝ ↦ f (x + EuclideanSpace.single k t)) (g k x) 0)

theorem isC1On_def {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsC1On Ω f ↔ Ω ⊆ closure (interior Ω) ∧ ContinuousOn f Ω ∧
      ∃ g : Fin N → EuclideanSpace ℝ (Fin N) → ℝ, (∀ k, ContinuousOn (g k) Ω) ∧
        (∀ x ∈ interior Ω, ∀ k,
          HasDerivAt (fun t : ℝ ↦ f (x + EuclideanSpace.single k t)) (g k x) 0) := Iff.rfl

theorem IsC1On.subset_closure_interior {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : IsC1On Ω f) : Ω ⊆ closure (interior Ω) := hf.1
theorem IsC1On.continuousOn {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : IsC1On Ω f) : ContinuousOn f Ω := hf.2.1

/-- Any continuous extension `g` of the partial derivatives coincides on `Ω` with
`extPartialDeriv Ω f`. -/
theorem extPartialDeriv_eq_of_continuousOn {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hdense : Ω ⊆ closure (interior Ω))
    {g : Fin N → EuclideanSpace ℝ (Fin N) → ℝ} (hg_cont : ∀ k, ContinuousOn (g k) Ω)
    (hg_deriv : ∀ x ∈ interior Ω, ∀ k,
      HasDerivAt (fun t : ℝ ↦ f (x + EuclideanSpace.single k t)) (g k x) 0)
    {k : Fin N} {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    extPartialDeriv Ω f k x = g k x := by
  have hne : (𝓝[interior Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hdense hx)
  have htend_g : Tendsto (g k) (𝓝[interior Ω] x) (𝓝 (g k x)) :=
    ((hg_cont k) x hx).mono_left (nhdsWithin_mono x interior_subset)
  have heq : partialDeriv k f =ᶠ[𝓝[interior Ω] x] g k :=
    eventually_nhdsWithin_of_forall fun y hy ↦ (hg_deriv y hy k).deriv
  exact (htend_g.congr' heq.symm).limUnder_eq

theorem IsC1On.continuousOn_extPartialDeriv {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : IsC1On Ω f) (k : Fin N) :
    ContinuousOn (extPartialDeriv Ω f k) Ω := by
  obtain ⟨hdense, _, g, hg_cont, hg_deriv⟩ := hf
  exact (hg_cont k).congr fun _ hx ↦ extPartialDeriv_eq_of_continuousOn hdense hg_cont hg_deriv hx

theorem IsC1On.extPartialDeriv_eq_partialDeriv {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : IsC1On Ω f) (k : Fin N)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ interior Ω) :
    extPartialDeriv Ω f k x = partialDeriv k f x := by
  obtain ⟨hdense, _, g, hg_cont, hg_deriv⟩ := hf
  exact (extPartialDeriv_eq_of_continuousOn hdense hg_cont hg_deriv (interior_subset hx)).trans
    (hg_deriv x hx k).deriv.symm

theorem IsC1On.hasDerivAt_extPartialDeriv {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : IsC1On Ω f) (k : Fin N)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ interior Ω) :
    HasDerivAt (fun t : ℝ ↦ f (x + EuclideanSpace.single k t)) (extPartialDeriv Ω f k x) 0 := by
  obtain ⟨hdense, _, g, hg_cont, hg_deriv⟩ := hf
  rw [extPartialDeriv_eq_of_continuousOn hdense hg_cont hg_deriv (interior_subset hx)]
  exact hg_deriv x hx k

private theorem line_nhds_mem_interior {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (k : Fin N) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ interior Ω) :
    (fun t : ℝ ↦ y + EuclideanSpace.single k t) ⁻¹' interior Ω ∈ 𝓝 (0 : ℝ) := by
  have heq : (fun t : ℝ ↦ y + EuclideanSpace.single k t) =
      (fun t : ℝ ↦ y + t • EuclideanSpace.single k (1 : ℝ)) :=
    funext fun t ↦ by rw [single_eq_smul]
  have hcont : Continuous (fun t : ℝ ↦ y + EuclideanSpace.single k t) := by
    rw [heq]; exact continuous_const.add (continuous_id.smul continuous_const)
  refine hcont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds ?_)
  simpa [single_zero_eq] using hy

theorem extPartialDeriv_congr {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ} (h : EqOn f₁ f₂ Ω) (k : Fin N)
    (x : EuclideanSpace ℝ (Fin N)) :
    extPartialDeriv Ω f₁ k x = extPartialDeriv Ω f₂ k x := by
  have heq : EqOn (partialDeriv k f₁) (partialDeriv k f₂) (interior Ω) := fun y hy ↦
    Filter.EventuallyEq.deriv_eq
      (eventually_of_mem (line_nhds_mem_interior k hy) fun _ ht ↦ h (interior_subset ht))
  exact congrArg Filter.lim (Filter.map_congr (eventually_nhdsWithin_of_forall heq))

theorem IsC1On.congr {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ} (hf₁ : IsC1On Ω f₁) (h : EqOn f₁ f₂ Ω) :
    IsC1On Ω f₂ :=
  ⟨hf₁.subset_closure_interior, hf₁.continuousOn.congr (fun _ hx ↦ (h hx).symm),
    fun k ↦ extPartialDeriv Ω f₁ k, hf₁.continuousOn_extPartialDeriv, fun _ hx k ↦
      (hf₁.hasDerivAt_extPartialDeriv k hx).congr_of_eventuallyEq
        (eventually_of_mem (line_nhds_mem_interior k hx) fun _ ht ↦ (h (interior_subset ht)).symm)⟩

theorem extPartialDeriv_mono {N : ℕ} {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hsub : Ω₁ ⊆ Ω₂) (hf : IsC1On Ω₂ f)
    (hdense : Ω₁ ⊆ closure (interior Ω₁)) (k : Fin N)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω₁) :
    extPartialDeriv Ω₁ f k x = extPartialDeriv Ω₂ f k x :=
  extPartialDeriv_eq_of_continuousOn hdense (fun m ↦ (hf.continuousOn_extPartialDeriv m).mono hsub)
    (fun _ hy m ↦ hf.hasDerivAt_extPartialDeriv m (interior_mono hsub hy)) hx

theorem IsC1On.mono {N : ℕ} {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hsub : Ω₁ ⊆ Ω₂) (hf : IsC1On Ω₂ f)
    (hdense : Ω₁ ⊆ closure (interior Ω₁)) : IsC1On Ω₁ f :=
  ⟨hdense, hf.continuousOn.mono hsub, fun k ↦ extPartialDeriv Ω₂ f k,
    fun k ↦ (hf.continuousOn_extPartialDeriv k).mono hsub,
    fun _ hx k ↦ hf.hasDerivAt_extPartialDeriv k (interior_mono hsub hx)⟩

/-- The extended Fréchet derivative functional $f'(x) u = \sum_k D_k f(x) u_k$ associated to
$f \in C^1(\Omega)$. -/
noncomputable def c1FDeriv {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
  ∑ k : Fin N, extPartialDeriv Ω f k x • (PiLp.proj 2 (fun _ : Fin N ↦ ℝ) k)

theorem c1FDeriv_def {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    c1FDeriv Ω f x =
      ∑ k : Fin N, extPartialDeriv Ω f k x • (PiLp.proj 2 (fun _ : Fin N ↦ ℝ) k) := rfl

@[simp, grind =] theorem c1FDeriv_apply {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (x u : EuclideanSpace ℝ (Fin N)) :
    c1FDeriv Ω f x u = ∑ k : Fin N, extPartialDeriv Ω f k x * u k := by
  simp [c1FDeriv, PiLp.proj_apply]

theorem c1FDeriv_single {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) (k : Fin N) :
    c1FDeriv Ω f x (EuclideanSpace.single k 1) = extPartialDeriv Ω f k x := by
  simp [c1FDeriv_apply, PiLp.single_apply]

theorem IsC1On.continuousOn_c1FDeriv {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : IsC1On Ω f) : ContinuousOn (c1FDeriv Ω f) Ω := by
  change ContinuousOn (fun x ↦ ∑ k : Fin N,
    extPartialDeriv Ω f k x • (PiLp.proj 2 (fun _ : Fin N ↦ ℝ) k)) Ω
  exact continuousOn_finsetSum Finset.univ fun k _ ↦
    (hf.continuousOn_extPartialDeriv k).smul continuousOn_const

theorem c1FDeriv_congr {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ} (h : EqOn f₁ f₂ Ω)
    (x : EuclideanSpace ℝ (Fin N)) : c1FDeriv Ω f₁ x = c1FDeriv Ω f₂ x := by
  ext u; simp [c1FDeriv_apply, extPartialDeriv_congr h]

theorem c1FDeriv_mono {N : ℕ} {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hsub : Ω₁ ⊆ Ω₂) (hf : IsC1On Ω₂ f)
    (hdense : Ω₁ ⊆ closure (interior Ω₁)) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω₁) :
    c1FDeriv Ω₁ f x = c1FDeriv Ω₂ f x := by
  ext u; simp [c1FDeriv_apply, extPartialDeriv_mono hsub hf hdense _ hx]

/-- **Interior Fréchet differentiability bridge**: for any `Ω` and `f ∈ IsC1On Ω`, `f` is
Fréchet differentiable at every interior point `x ∈ interior Ω` with derivative
`c1FDeriv Ω f x`. -/
theorem hasFDerivAt_c1FDeriv_of_isC1On_interior {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : IsC1On Ω f) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ interior Ω) :
    HasFDerivAt f (c1FDeriv Ω f x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r, hr0, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hεN : 0 < ε / ((N : ℝ) + 1) := div_pos hε (by positivity)
  have hcont_at : ∀ k : Fin N, ContinuousAt (extPartialDeriv Ω f k) x := fun k ↦
    (hf.continuousOn_extPartialDeriv k).continuousAt
      (mem_nhds_iff.mpr ⟨interior Ω, interior_subset, isOpen_interior, hx⟩)
  have hr_ex : ∃ ρ > 0, ρ ≤ r ∧ ∀ k : Fin N, ∀ y ∈ Metric.ball x ρ,
      ‖extPartialDeriv Ω f k y - extPartialDeriv Ω f k x‖ ≤ ε / ((N : ℝ) + 1) := by
    choose δ hδ0 hδ using fun k : Fin N ↦
      Metric.continuousAt_iff.mp (hcont_at k) (ε / ((N : ℝ) + 1)) hεN
    by_cases hN : N = 0
    · subst hN; exact ⟨r, hr0, le_rfl, fun k ↦ k.elim0⟩
    · have hfin : (Finset.univ : Finset (Fin N)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hN⟩, Finset.mem_univ _⟩
      let ρ := min r (Finset.univ.inf' hfin δ)
      refine ⟨ρ, lt_min hr0 ((Finset.lt_inf'_iff hfin).mpr fun k _ ↦ hδ0 k), min_le_left _ _,
        fun k y hy ↦ (hδ k (lt_of_lt_of_le (Metric.mem_ball.mp hy)
          ((min_le_right _ _).trans (Finset.inf'_le δ (Finset.mem_univ k))))).le⟩
  obtain ⟨ρ, hρ0, hρr, hbound⟩ := hr_ex
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin N)) hρ0] with h hh
  have hh_norm : ‖h‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hh
  let p : ℕ → EuclideanSpace ℝ (Fin N) := fun j ↦
    x + WithLp.toLp 2 (fun m : Fin N ↦ if m.1 < j then h m else 0)
  have hp0 : p 0 = x := by ext m; simp [p]
  have hpN : p N = x + h := by ext m; simp [p]
  have hstep : ∀ k : Fin N,
      ‖f (p (k.1 + 1)) - f (p k.1) - extPartialDeriv Ω f k x * h k‖ ≤
        (ε / ((N : ℝ) + 1)) * ‖h‖ := fun k ↦ by
    let γ : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ p k.1 + EuclideanSpace.single k t
    have hγ0 : γ 0 = p k.1 := by simp [γ, single_zero_eq]
    have hγhk : γ (h k) = p (k.1 + 1) := by
      ext m; simp only [γ, p, PiLp.add_apply, PiLp.single_apply]
      by_cases hm : m = k
      · subst hm; simp
      · have hne : m.1 ≠ k.1 := fun e ↦ hm (Fin.ext e)
        have hlt : (m.1 < k.1 + 1) ↔ (m.1 < k.1) := by omega
        simp [hm, hlt]
    have hγ_ball : ∀ t ∈ Set.uIcc 0 (h k), γ t ∈ Metric.ball x ρ := fun t ht ↦ by
      rw [Metric.mem_ball, dist_eq_norm]
      have hcoord : ∀ m : Fin N, ‖(γ t - x) m‖ ≤ ‖h m‖ := fun m ↦ by
        simp only [γ, p, PiLp.sub_apply, PiLp.add_apply, PiLp.single_apply, Real.norm_eq_abs]
        by_cases hm : m = k
        · subst hm; simp only [lt_self_iff_false, ↓reduceIte]
          rcases Set.mem_uIcc.mp ht with ⟨ht0, hth⟩ | ⟨hth, ht0⟩ <;> rw [abs_le] <;>
            cases le_total 0 (h m) <;> constructor <;>
            linarith [neg_abs_le (h m), le_abs_self (h m)]
        · simp only [hm, ↓reduceIte]; split_ifs <;> simp
      have hnorm : ‖γ t - x‖ ≤ ‖h‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
          EuclideanSpace.real_norm_sq_eq]
        exact Finset.sum_le_sum fun m _ ↦ sq_le_sq.2 (hcoord m)
      exact hnorm.trans_lt hh_norm
    let φ : ℝ → ℝ := fun t ↦ f (γ t) - extPartialDeriv Ω f k x * t
    have hφ_deriv : ∀ t ∈ Set.uIcc 0 (h k),
        HasDerivWithinAt φ (extPartialDeriv Ω f k (γ t) - extPartialDeriv Ω f k x)
          (Set.uIcc 0 (h k)) t := fun t ht ↦ by
      have hd0 : HasDerivAt (fun u ↦ f (γ t + EuclideanSpace.single k u))
          (extPartialDeriv Ω f k (γ t)) (t - t) := (sub_self t).symm ▸
        hf.hasDerivAt_extPartialDeriv k (hball (Metric.ball_subset_ball hρr (hγ_ball t ht)))
      have hshift : ∀ s : ℝ, γ t + EuclideanSpace.single k (s - t) = γ s := fun s ↦ by
        ext m; simp [γ, PiLp.single_apply]; split_ifs <;> ring
      have hsub : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id' t).sub_const t
      have hd_comp : HasDerivAt (fun s : ℝ ↦ f (γ t + EuclideanSpace.single k (s - t)))
          (extPartialDeriv Ω f k (γ t) * 1) t :=
        hd0.comp (h := fun s : ℝ ↦ s - t) t hsub
      have hd_f : HasDerivAt (fun s ↦ f (γ s)) (extPartialDeriv Ω f k (γ t)) t := by
        simpa [hshift] using hd_comp
      have hmul : HasDerivAt (fun s : ℝ ↦ extPartialDeriv Ω f k x * s)
          (extPartialDeriv Ω f k x) t := by
        simpa using (hasDerivAt_id' t).const_mul (extPartialDeriv Ω f k x)
      exact (hd_f.fun_sub hmul).hasDerivWithinAt
    have hmvt := (convex_uIcc 0 (h k)).norm_image_sub_le_of_norm_hasDerivWithin_le hφ_deriv
      (fun t ht ↦ hbound k (γ t) (hγ_ball t ht)) Set.left_mem_uIcc Set.right_mem_uIcc
    have hdiff_eq : φ (h k) - φ 0 =
        f (p (k.1 + 1)) - f (p k.1) - extPartialDeriv Ω f k x * h k := by
      simp [φ, hγhk, hγ0]; ring
    rw [hdiff_eq, sub_zero, Real.norm_eq_abs] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h k) hεN.le)
  have htele : f (x + h) - f x - c1FDeriv Ω f x h =
      ∑ k : Fin N, (f (p (k.1 + 1)) - f (p k.1) - extPartialDeriv Ω f k x * h k) := by
    rw [Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun j ↦ f (p (j + 1)) - f (p j)) N,
      Finset.sum_range_sub (fun j ↦ f (p j)) N, hpN, hp0, c1FDeriv_apply]
  rw [htele]
  calc ‖∑ k : Fin N, (f (p (k.1 + 1)) - f (p k.1) - extPartialDeriv Ω f k x * h k)‖
      ≤ ∑ k : Fin N, ‖f (p (k.1 + 1)) - f (p k.1) - extPartialDeriv Ω f k x * h k‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k : Fin N, (ε / ((N : ℝ) + 1)) * ‖h‖ := Finset.sum_le_sum fun k _ ↦ hstep k
    _ = ((N : ℝ) / ((N : ℝ) + 1)) * (ε * ‖h‖) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 1 * (ε * ‖h‖) := mul_le_mul_of_nonneg_right
        ((div_le_one (by positivity)).mpr (by linarith)) (mul_nonneg hε.le (norm_nonneg h))
    _ = ε * ‖h‖ := one_mul _

theorem fderiv_eq_c1FDeriv_of_isC1On_interior {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : IsC1On Ω f) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ interior Ω) :
    fderiv ℝ f x = c1FDeriv Ω f x :=
  (hasFDerivAt_c1FDeriv_of_isC1On_interior hf hx).fderiv

/-- Convex combination with an interior point stays in the interior. -/
theorem convex_combo_mem_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hconv : Convex ℝ Ω) {x z₀ : E} (hx : x ∈ Ω) (hz : z₀ ∈ interior Ω)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) : (1 - t) • x + t • z₀ ∈ interior Ω := by
  obtain ⟨r, hr0, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  refine mem_interior_iff_mem_nhds.mpr
    (Metric.mem_nhds_iff.mpr ⟨t * r, mul_pos ht0 hr0, fun w hw ↦ ?_⟩)
  let z' : E := z₀ + t⁻¹ • (w - ((1 - t) • x + t • z₀))
  have hz'_mem : z' ∈ Ω := hball <| by
    rw [Metric.mem_ball, dist_eq_norm,
      show z' - z₀ = t⁻¹ • (w - ((1 - t) • x + t • z₀)) by dsimp [z']; abel,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht0.le), ← dist_eq_norm]
    exact (mul_lt_mul_of_pos_left (Metric.mem_ball.mp hw) (inv_pos.mpr ht0)).trans_eq
      (inv_mul_cancel_left₀ ht0.ne' r)
  have hw_eq : (1 - t) • x + t • z' = w := by
    dsimp [z']; rw [smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]; abel
  exact hw_eq ▸ hconv hx hz'_mem (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)

/-- Convex combination endpoints `(1 - ε) x + ε z₀` and `(1 - ε) y + ε z₀` lie in `ball x δ`. -/
theorem convex_endpoints_in_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y z₀ : E} {δ ε : ℝ} (_hyx : dist y x < δ) (hε0 : 0 < ε)
    (hε : ε < min 1 ((δ - dist y x) / (dist z₀ x + 1))) :
    (1 - ε) • x + ε • z₀ ∈ Metric.ball x δ ∧ (1 - ε) • y + ε • z₀ ∈ Metric.ball x δ := by
  have hε_le1 : ε ≤ 1 := (lt_of_lt_of_le hε (min_le_left _ _)).le
  have hε_d : ε < (δ - dist y x) / (dist z₀ x + 1) := lt_of_lt_of_le hε (min_le_right _ _)
  have hden : 0 < dist z₀ x + 1 := by linarith [dist_nonneg (x := z₀) (y := x)]
  have hεz : ε * dist z₀ x < δ - dist y x := calc
    ε * dist z₀ x ≤ ε * (dist z₀ x + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hε0.le
    _ < ((δ - dist y x) / (dist z₀ x + 1)) * (dist z₀ x + 1) := mul_lt_mul_of_pos_right hε_d hden
    _ = δ - dist y x := div_mul_cancel₀ _ hden.ne'
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm,
      show (1 - ε) • x + ε • z₀ - x = ε • (z₀ - x) by rw [sub_smul, one_smul]; module,
      norm_smul, Real.norm_of_nonneg hε0.le, ← dist_eq_norm]
    exact hεz.trans_le (sub_le_self δ dist_nonneg)
  · rw [Metric.mem_ball, dist_eq_norm,
      show (1 - ε) • y + ε • z₀ - x = (1 - ε) • (y - x) + ε • (z₀ - x) by module]
    calc ‖(1 - ε) • (y - x) + ε • (z₀ - x)‖
        ≤ ‖(1 - ε) • (y - x)‖ + ‖ε • (z₀ - x)‖ := norm_add_le _ _
      _ = (1 - ε) * dist y x + ε * dist z₀ x := by
          simp only [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hε_le1),
            Real.norm_of_nonneg hε0.le, dist_eq_norm]
      _ ≤ 1 * dist y x + ε * dist z₀ x := by gcongr; exact sub_le_self 1 hε0.le
      _ < dist y x + (δ - dist y x) := by rw [one_mul]; exact add_lt_add_of_le_of_lt le_rfl hεz
      _ = δ := add_sub_cancel _ _

/-- Pass an interior `ε → 0⁺` derivative bound along segments toward an interior point `z₀`
to boundary points of a convex domain. -/
theorem convex_eps_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hconv : Convex ℝ Ω) {x y z₀ : E} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hz₀ : z₀ ∈ interior Ω) {f : E → ℝ} (hf : ContinuousOn f Ω) (L : E →L[ℝ] ℝ)
    {c δ : ℝ} (hδ : dist y x < δ)
    (hstep : ∀ ε ∈ Set.Ioo (0 : ℝ) (min 1 ((δ - dist y x) / (dist z₀ x + 1))),
      ‖f ((1 - ε) • y + ε • z₀) - f ((1 - ε) • x + ε • z₀) - (1 - ε) • L (y - x)‖ ≤
        c * ((1 - ε) * ‖y - x‖)) :
    ‖f y - f x - L (y - x)‖ ≤ c * ‖y - x‖ := by
  let ε₀ := min 1 ((δ - dist y x) / (dist z₀ x + 1))
  have hε0 : 0 < ε₀ := lt_min zero_lt_one
    (div_pos (sub_pos.mpr hδ) (by linarith [dist_nonneg (x := z₀) (y := x)]))
  have hIoo_mem : Set.Ioo 0 ε₀ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hε0
  have htend_pt : ∀ w ∈ Ω, Tendsto (fun ε : ℝ ↦ (1 - ε) • w + ε • z₀) (𝓝[>] 0) (𝓝[Ω] w) :=
    fun w hw ↦ tendsto_nhdsWithin_iff.mpr
      ⟨by have hcont : Continuous (fun ε : ℝ ↦ (1 - ε) • w + ε • z₀) := by continuity
          simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds,
       eventually_of_mem hIoo_mem fun ε hε ↦ hconv hw (interior_subset hz₀)
         (sub_nonneg.mpr (hε.2.le.trans (min_le_left _ _))) hε.1.le (sub_add_cancel 1 ε)⟩
  have htend_lhs : Tendsto (fun ε : ℝ ↦ ‖f ((1 - ε) • y + ε • z₀) - f ((1 - ε) • x + ε • z₀) -
      (1 - ε) • L (y - x)‖) (𝓝[>] 0) (𝓝 ‖f y - f x - L (y - x)‖) := by
    have hcont : Continuous (fun ε : ℝ ↦ (1 - ε) • L (y - x)) := by continuity
    refine (((hf y hy).tendsto.comp (htend_pt y hy)).sub
      ((hf x hx).tendsto.comp (htend_pt x hx))).sub ?_ |>.norm
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have htend_rhs : Tendsto (fun ε : ℝ ↦ c * ((1 - ε) * ‖y - x‖)) (𝓝[>] 0) (𝓝 (c * ‖y - x‖)) := by
    have hcont : Continuous (fun ε : ℝ ↦ c * ((1 - ε) * ‖y - x‖)) := by continuity
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs (eventually_of_mem hIoo_mem hstep)

/-- **Convex domain differentiability bridge**: if `Ω` is convex and `IsC1On Ω f`, then `f` has
within-`Ω` Fréchet derivative `c1FDeriv Ω f x` at every point `x ∈ Ω`, including boundary points. -/
theorem hasFDerivWithinAt_c1FDeriv_of_convex {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hconv : Convex ℝ Ω)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : IsC1On Ω f)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    HasFDerivWithinAt f (c1FDeriv Ω f x) Ω x := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨z₀, hz₀⟩ := closure_nonempty_iff.mp ⟨x, hf.subset_closure_interior hx⟩
  obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousWithinAt_iff.mp (hf.continuousOn_c1FDeriv x hx) c hc
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x hδ0), self_mem_nhdsWithin] with
    y hyB hyΩ
  have hyx_dist : dist y x < δ := Metric.mem_ball.mp hyB
  refine convex_eps_limit hconv hx hyΩ hz₀ hf.continuousOn (c1FDeriv Ω f x) hyx_dist fun ε hε ↦ ?_
  have hε_le1 : ε ≤ 1 := (lt_of_lt_of_le hε.2 (min_le_left _ _)).le
  let xε := (1 - ε) • x + ε • z₀; let yε := (1 - ε) • y + ε • z₀
  let γ : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ (1 - t) • xε + t • yε
  obtain ⟨hxε_ball, hyε_ball⟩ := convex_endpoints_in_ball hyx_dist hε.1 hε.2
  have hγ_int : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ interior Ω := fun t ht ↦
    hconv.interior (convex_combo_mem_interior hconv hx hz₀ hε.1 hε_le1)
      (convex_combo_mem_interior hconv hyΩ hz₀ hε.1 hε_le1)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (γ t) x < δ := fun t ht ↦
    Metric.mem_ball.mp <| (convex_ball x δ).segment_subset hxε_ball hyε_ball
      ((segment_eq_image ℝ xε yε).symm ▸ ⟨t, ht, rfl⟩)
  let φ : ℝ → ℝ := fun t ↦ f (γ t) - c1FDeriv Ω f x (γ t - xε)
  have hγ_eq : γ = fun s ↦ xε + s • (yε - xε) := funext fun s ↦ by dsimp [γ]; module
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (yε - xε) t := fun t ↦ by
    rw [hγ_eq]; simpa using ((hasDerivAt_id t).smul_const (yε - xε)).const_add xε
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt φ ((c1FDeriv Ω f (γ t) - c1FDeriv Ω f x) (yε - xε)) (Set.Icc 0 1) t :=
    fun t ht ↦ (((hasFDerivAt_c1FDeriv_of_isC1On_interior hf (hγ_int t ht)).comp_hasDerivAt t
      (hγ_deriv t)).fun_sub ((c1FDeriv Ω f x).hasFDerivAt.comp_hasDerivAt t
        ((hγ_deriv t).sub_const xε))).hasDerivWithinAt
  have hyεxε : yε - xε = (1 - ε) • (y - x) := by dsimp [yε, xε]; module
  have hφ_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(c1FDeriv Ω f (γ t) - c1FDeriv Ω f x) (yε - xε)‖ ≤ c * ((1 - ε) * ‖y - x‖) :=
    fun t ht ↦ by
      have hdiff_op : ‖c1FDeriv Ω f (γ t) - c1FDeriv Ω f x‖ ≤ c := by
        rw [← dist_eq_norm]; exact (hδ (interior_subset (hγ_int t ht)) (hγ_ball t ht)).le
      calc ‖(c1FDeriv Ω f (γ t) - c1FDeriv Ω f x) (yε - xε)‖
          ≤ ‖c1FDeriv Ω f (γ t) - c1FDeriv Ω f x‖ * ‖yε - xε‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖c1FDeriv Ω f (γ t) - c1FDeriv Ω f x‖ * ((1 - ε) * ‖y - x‖) := by
            rw [hyεxε, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hε_le1)]
        _ ≤ c * ((1 - ε) * ‖y - x‖) :=
            mul_le_mul_of_nonneg_right hdiff_op (mul_nonneg (sub_nonneg.mpr hε_le1) (norm_nonneg _))
  have hmvt := (convex_Icc 0 1).norm_image_sub_le_of_norm_hasDerivWithin_le hφ_deriv hφ_bound
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hφ_eq : φ 1 - φ 0 = f yε - f xε - (1 - ε) • c1FDeriv Ω f x (y - x) := by
    have hγ0 : γ 0 = xε := by simp [γ]
    have hγ1 : γ 1 = yε := by simp [γ]
    dsimp [φ]; rw [hγ0, hγ1, sub_self, map_zero, sub_zero, hyεxε, map_smul, smul_eq_mul]; ring
  rw [hφ_eq, show ‖(1 : ℝ) - 0‖ = 1 by norm_num, mul_one] at hmvt
  exact hmvt

/-- **Mesh gluing theorem**: if `f` agrees on each closed triangle `(T m).closedSimplex` of a
finite planar triangle family with a $C^1$ piece `F m`, and `c1FDeriv` agrees on all pairwise
triangle intersections, then `f` belongs to $C^1(\Omega)$ on $\Omega = \bigcup_m \Delta(T_m)$. -/
theorem isC1On_triDomain_of_pieces {ι : Type*} [Finite ι]
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (F : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hF : ∀ m, IsC1On (T m).closedSimplex (F m))
    (hval : ∀ m, ∀ x ∈ (T m).closedSimplex, f x = F m x)
    (hderiv : ∀ m₁ m₂, ∀ x ∈ (T m₁).closedSimplex ∩ (T m₂).closedSimplex,
      c1FDeriv (T m₁).closedSimplex (F m₁) x = c1FDeriv (T m₂).closedSimplex (F m₂) x) :
    IsC1On (SimplexSpline.triDomain T) f := by
  classical
  let D := SimplexSpline.triDomain T
  have hdense : D ⊆ closure (interior D) := fun x hx ↦ by
    obtain ⟨m, hm⟩ := (SimplexSpline.mem_triDomain_iff T).mp hx
    exact closure_mono (interior_mono (Set.subset_iUnion (fun i ↦ (T i).closedSimplex) m))
      ((T m).closure_openSimplex.symm ▸ hm)
  have hcont_f : ContinuousOn f D :=
    (locallyFinite_of_finite _).continuousOn_iUnion (fun m ↦ (T m).isClosed_closedSimplex)
      fun m ↦ (hF m).continuousOn.congr fun x hx ↦ hval m x hx
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun k x ↦
    if hx : x ∈ D then
      extPartialDeriv
        (T (Classical.choose ((SimplexSpline.mem_triDomain_iff T).mp hx))).closedSimplex
        (F (Classical.choose ((SimplexSpline.mem_triDomain_iff T).mp hx))) k x
    else 0
  have hg_piece : ∀ m, ∀ x ∈ (T m).closedSimplex, ∀ k : Fin 2,
      g k x = extPartialDeriv (T m).closedSimplex (F m) k x := fun m x hx k ↦ by
    have hxD : x ∈ D := (SimplexSpline.mem_triDomain_iff T).mpr ⟨m, hx⟩
    simp only [g, hxD, ↓reduceDIte]
    have hm₀ := Classical.choose_spec ((SimplexSpline.mem_triDomain_iff T).mp hxD)
    simpa using congrArg (fun L ↦ L (EuclideanSpace.single k 1)) (hderiv _ m x ⟨hm₀, hx⟩)
  have hcont_g : ∀ k : Fin 2, ContinuousOn (g k) D := fun k ↦
    (locallyFinite_of_finite _).continuousOn_iUnion (fun m ↦ (T m).isClosed_closedSimplex)
      fun m ↦ ((hF m).continuousOn_extPartialDeriv k).congr fun x hx ↦ hg_piece m x hx k
  have hhas_fderiv : ∀ x ∈ interior D,
      HasFDerivAt f (∑ k : Fin 2, g k x • PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) k) x := fun x hx ↦ by
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      ∑ k : Fin 2, g k x • PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) k
    change HasFDerivAt f L x
    have hxD : x ∈ D := interior_subset hx
    have hL_eq : ∀ m, x ∈ (T m).closedSimplex →
        c1FDeriv (T m).closedSimplex (F m) x = L := fun m hm ↦ by
      ext u; simp [L, c1FDeriv_apply, PiLp.proj_apply, hg_piece m x hm]
    let Smiss : Set ι := {m | x ∉ (T m).closedSimplex}
    let Kmiss : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ m ∈ Smiss, (T m).closedSimplex
    have hKmiss_closed : IsClosed Kmiss :=
      (Set.toFinite Smiss).isClosed_biUnion fun m _ ↦ (T m).isClosed_closedSimplex
    have hx_not_Kmiss : x ∉ Kmiss := fun h ↦ by
      rcases mem_iUnion₂.mp h with ⟨m, hm_not, hm⟩; exact hm_not hm
    obtain ⟨r₁, hr₁, hr₁_sub⟩ :=
      Metric.isOpen_iff.mp (isOpen_interior.sdiff hKmiss_closed) x ⟨hx, hx_not_Kmiss⟩
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    let Skeep : Finset ι :=
      (Set.finite_univ (α := ι)).toFinset.filter fun m ↦ x ∈ (T m).closedSimplex
    obtain ⟨m₀, hm₀⟩ := (SimplexSpline.mem_triDomain_iff T).mp hxD
    have hwithin : ∀ m : ι, x ∈ (T m).closedSimplex → ∃ δ > 0, ∀ y ∈ (T m).closedSimplex,
        dist y x < δ → ‖F m y - F m x - L (y - x)‖ ≤ ε * ‖y - x‖ := fun m hm ↦ by
      have hfd := hasFDerivWithinAt_c1FDeriv_of_convex (T m).convex_closedSimplex (hF m) hm
      rw [hL_eq m hm, hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hfd
      obtain ⟨δ, hδ0, hδ⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp (hfd hε)
      exact ⟨δ, hδ0, fun y hy hyb ↦ hδ ⟨hyb, hy⟩⟩
    choose δ_m hδ_pos hδ_bound using fun m : {m : ι // m ∈ Skeep} ↦
      hwithin m.1 (Finset.mem_filter.mp m.2).2
    have hSkeep_ne : (Finset.univ : Finset {m : ι // m ∈ Skeep}).Nonempty :=
      ⟨⟨m₀, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr (Set.mem_univ _), hm₀⟩⟩,
        Finset.mem_univ _⟩
    let δ := min r₁ (Finset.univ.inf' hSkeep_ne δ_m)
    have hδ0 : 0 < δ := lt_min hr₁ ((Finset.lt_inf'_iff hSkeep_ne).mpr fun m _ ↦ hδ_pos m)
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) hδ0] with h hh
    have hh_norm : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hh
    have hxh_good : x + h ∈ interior D \ Kmiss := hr₁_sub <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hh_norm.trans_le (min_le_left _ _)
    obtain ⟨m, hm_xh⟩ := (SimplexSpline.mem_triDomain_iff T).mp (interior_subset hxh_good.1)
    have hm_x : x ∈ (T m).closedSimplex := by
      by_contra hnot; exact hxh_good.2 (mem_iUnion₂.mpr ⟨m, hnot, hm_xh⟩)
    let m' : {m : ι // m ∈ Skeep} :=
      ⟨m, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr (Set.mem_univ _), hm_x⟩⟩
    have hh_dist : dist (x + h) x < δ_m m' := by
      rw [dist_eq_norm, add_sub_cancel_left]
      exact hh_norm.trans_le ((min_le_right _ _).trans (Finset.inf'_le δ_m (Finset.mem_univ m')))
    have hstep : ‖f (x + h) - f x - L ((x + h) - x)‖ ≤ ε * ‖(x + h) - x‖ := by
      simpa only [hval m (x + h) hm_xh, hval m x hm_x] using hδ_bound m' (x + h) hm_xh hh_dist
    simpa [add_sub_cancel_left] using hstep
  refine ⟨hdense, hcont_f, g, hcont_g, fun x hx k ↦ ?_⟩
  have hline : HasDerivAt (fun t : ℝ ↦ x + EuclideanSpace.single k t)
      (EuclideanSpace.single k 1) 0 := by
    have heq : (fun t : ℝ ↦ x + EuclideanSpace.single k t) =
        (fun t : ℝ ↦ x + t • EuclideanSpace.single k (1 : ℝ)) :=
      funext fun t ↦ by rw [single_eq_smul]
    rw [heq]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add x
  have hfd : HasFDerivAt f (∑ m : Fin 2, g m x • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) m)
      (x + EuclideanSpace.single k 0) := by
    simpa [single_zero_eq] using hhas_fderiv x hx
  exact (hfd.comp_hasDerivAt 0 hline).congr_deriv (by fin_cases k <;> simp [PiLp.proj_apply])

theorem c1FDeriv_triDomain_eq_of_isC1On {ι : Type*}
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hfD : IsC1On (SimplexSpline.triDomain T) f)
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (m : ι)
    (hval : ∀ x ∈ (T m).closedSimplex, f x = F x)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (T m).closedSimplex) :
    c1FDeriv (SimplexSpline.triDomain T) f x = c1FDeriv (T m).closedSimplex F x := by
  have hcl : (T m).closedSimplex ⊆ closure (interior (T m).closedSimplex) := by
    rw [← (T m).openSimplex_def, (T m).closure_openSimplex]
  rw [← c1FDeriv_mono (fun y hy ↦ (SimplexSpline.mem_triDomain_iff T).mpr ⟨m, hy⟩) hfD hcl hx]
  exact c1FDeriv_congr (fun y hy ↦ hval y hy) x

/-- On every triangle `(T m).closedSimplex` of a glued family, `c1FDeriv` of the global spline
matches `c1FDeriv` of the local piece `F m`. -/
theorem c1FDeriv_triDomain_of_pieces {ι : Type*} [Finite ι]
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (F : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hF : ∀ m, IsC1On (T m).closedSimplex (F m))
    (hval : ∀ m, ∀ x ∈ (T m).closedSimplex, f x = F m x)
    (hderiv : ∀ m₁ m₂, ∀ x ∈ (T m₁).closedSimplex ∩ (T m₂).closedSimplex,
      c1FDeriv (T m₁).closedSimplex (F m₁) x = c1FDeriv (T m₂).closedSimplex (F m₂) x)
    (m : ι) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (T m).closedSimplex) :
    c1FDeriv (SimplexSpline.triDomain T) f x = c1FDeriv (T m).closedSimplex (F m) x :=
  c1FDeriv_triDomain_eq_of_isC1On T (isC1On_triDomain_of_pieces T f F hF hval hderiv) m
    (hval m) hx

end MultivariateC1

end Papers.arxiv_2308_15201
