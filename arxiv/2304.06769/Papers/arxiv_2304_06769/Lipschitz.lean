module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feras Al Taha, Tyrone Vincent, Eilyan
   Bitar, "A Multi-Battery Model for the Aggregate Flexibility of Heterogeneous Electric
   Vehicles", arXiv:2304.06769 (v1), https://arxiv.org/abs/2304.06769. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06769.Model
public import PaperLib.Analysis.NormedSpace.KadetsRenorming
public import PaperLib.Analysis.NormedSpace.EuclideanDual
public import PaperLib.Topology.MetricSpace.HausdorffLp
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Sharp Lipschitz Continuity of H-Polytopes (Section III-A, Lemma 1)

This module formalizes Li's (1993, Theorem 2.4) sharp Lipschitz continuity bound for H-polytopes
from Section III-A (`Clustering.tex`,
Eq. (8)) using canonical `Mathlib` and `PaperLib` norm, dual-norm, and Hausdorff metric types:

1. **Canonical norms and dual pairings**:
   - Arbitrary norms on `n → ℝ` represented as definite `Seminorm ℝ (n → ℝ)` inducing
     `Seminorm.NormedSpace` and `Metric.hausdorffDist` / `Metric.infDist`.
   - $\ell_p$ norms `lpSeminorm p` (`1 ≤ p ≤ ∞`) via `WithLp.linearEquiv`.
   - Dual coordinate pairing `dualPairing N hN : (n → ℝ) →ₗ[ℝ] StrongDual ℝ (N.NormedSpace hN)`,
     whose operator norm `‖dualPairing N hN z‖` equals the dual norm $\|z\|_*$.
2. **Lemma 1**:
   - Active dual-multiplier set `polytopeLipschitzSet` and Li's Lipschitz constant
     `polytopeLipschitzConst` (Eq. (8)).
   - Boundedness of `polytopeLipschitzConst` (`bddAbove_polytopeLipschitzSet`) via
     `LinearMap.exists_antilipschitzWith` and Carathéodory basic-feasible-solution reduction
     (`exists_linearIndependent_farkas_multiplier`).
   - Full proof of Lemma 1 (`infDist_seminorm_matrixPolyhedron_le`,
     `hausdorffDist_seminorm_matrixPolyhedron_le`, and ambient specialization
     `hausdorffDist_matrixPolyhedron_le`) via `geometric_hahn_banach_compact_closed` and
     `Matrix.forall_mem_matrixPolyhedron_dotProduct_le_iff`.

## Main declarations

- `Papers.arxiv_2304_06769.lpSeminorm`, `Papers.arxiv_2304_06769.isDefinite_lpSeminorm`,
  `Papers.arxiv_2304_06769.lpSeminorm_two_sq`
- `Papers.arxiv_2304_06769.dualPairing`,
  `Papers.arxiv_2304_06769.dotProduct_le_norm_dualPairing_mul`,
  `Papers.arxiv_2304_06769.mul_norm_dualPairing_le_of_forall_le`
- `Papers.arxiv_2304_06769.polytopeLipschitzSet`,
  `Papers.arxiv_2304_06769.polytopeLipschitzConst`,
  `Papers.arxiv_2304_06769.bddAbove_polytopeLipschitzSet`,
  `Papers.arxiv_2304_06769.infDist_seminorm_matrixPolyhedron_le`,
  `Papers.arxiv_2304_06769.hausdorffDist_seminorm_matrixPolyhedron_le`,
  `Papers.arxiv_2304_06769.hausdorffDist_matrixPolyhedron_le`

## Source correspondence

- `Introduction.tex`: Section I-B (Notation, line 31).
- `Clustering.tex`: Section III-A, Lemma 1, Eq. (8) (lines 14–23).

## Formalization Notes

None.
-/

public section

open Matrix Set
open scoped ENNReal

namespace Papers.arxiv_2304_06769

/-! ### 1. Canonical Lp Seminorms and Dual Coordinate Pairing -/

section DualNorms

/-- The $\ell_p$ norm ($1 \le p \le \infty$) on `n → ℝ` (`[Fintype n]`) packaged as a canonical
`Seminorm ℝ (n → ℝ)` via Mathlib's `PiLp` and `WithLp.linearEquiv`. -/
noncomputable def lpSeminorm {n : Type*} [Fintype n] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Seminorm ℝ (n → ℝ) :=
  (normSeminorm ℝ (PiLp p (fun _ : n ↦ ℝ))).comp
    (WithLp.linearEquiv p ℝ (n → ℝ)).symm.toLinearMap

/-- Definitional evaluation formula for `lpSeminorm`. -/
@[simp, grind =]
lemma lpSeminorm_apply {n : Type*} [Fintype n] (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : n → ℝ) :
    lpSeminorm p x = ‖WithLp.toLp p x‖ := by
  rfl

/-- Every $\ell_p$ seminorm ($1 \le p \le \infty$) on `n → ℝ` is definite. -/
theorem isDefinite_lpSeminorm {n : Type*} [Fintype n] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (lpSeminorm (n := n) p).IsDefinite := by
  intro x hx
  rw [lpSeminorm_apply, norm_eq_zero] at hx
  exact congrArg WithLp.ofLp hx

/-- Squared Euclidean norm identity $\|x\|_2^2 = \sum_i x_i^2$ for `lpSeminorm 2`. -/
theorem lpSeminorm_two_sq {n : Type*} [Fintype n] (x : n → ℝ) :
    lpSeminorm (n := n) 2 x ^ 2 = ∑ i : n, x i ^ 2 := by
  simpa [lpSeminorm_apply, Real.norm_eq_abs] using
    (PiLp.norm_sq_eq_of_L2 (fun _ : n ↦ ℝ) (WithLp.toLp 2 x))

/-- Linear identification of a coordinate vector `z : n → ℝ` with a continuous linear functional
`x ↦ z ⬝ᵥ x.ofSeminorm` in `StrongDual ℝ (N.NormedSpace hN)`, whose operator norm
`‖dualPairing N hN z‖` equals the dual norm $\|z\|_*$. -/
noncomputable def dualPairing {n : Type*} [Fintype n]
    (N : Seminorm ℝ (n → ℝ)) (hN : N.IsDefinite) :
    (n → ℝ) →ₗ[ℝ] StrongDual ℝ (N.NormedSpace hN) where
  toFun z :=
    LinearMap.toContinuousLinearMap
      ({ toFun := fun x : N.NormedSpace hN ↦ z ⬝ᵥ x.ofSeminorm
         map_add' := fun x y ↦ by simp [dotProduct_add]
         map_smul' := fun r x ↦ by simp [dotProduct_smul] } :
        N.NormedSpace hN →ₗ[ℝ] ℝ)
  map_add' z₁ z₂ := by
    ext x
    simp [add_dotProduct]
  map_smul' r z := by
    ext x
    simp [smul_dotProduct]

@[simp, grind =]
lemma dualPairing_ofSeminorm {n : Type*} [Fintype n]
    (N : Seminorm ℝ (n → ℝ)) (hN : N.IsDefinite) (z : n → ℝ) (x : N.NormedSpace hN) :
    dualPairing N hN z x = z ⬝ᵥ x.ofSeminorm := by
  rfl

lemma dualPairing_apply {n : Type*} [Fintype n]
    (N : Seminorm ℝ (n → ℝ)) (hN : N.IsDefinite) (z x : n → ℝ) :
    dualPairing N hN z (Seminorm.NormedSpace.toSeminorm N hN x) = z ⬝ᵥ x := by
  rfl

/-- `dualPairing N hN` is injective, hence has trivial kernel. -/
theorem dualPairing_injective {n : Type*} [Fintype n]
    (N : Seminorm ℝ (n → ℝ)) (hN : N.IsDefinite) :
    Function.Injective (dualPairing N hN) := by
  classical
  intro z₁ z₂ h
  ext j
  have hj := congrArg
    (fun φ : StrongDual ℝ (N.NormedSpace hN) ↦
      φ (Seminorm.NormedSpace.toSeminorm N hN (Pi.single j 1))) h
  simpa [dotProduct, Pi.single_apply] using hj

/-- Kernel of `dualPairing N hN` is `⊥`. -/
lemma ker_dualPairing {n : Type*} [Fintype n]
    (N : Seminorm ℝ (n → ℝ)) (hN : N.IsDefinite) :
    LinearMap.ker (dualPairing N hN) = ⊥ :=
  LinearMap.ker_eq_bot.mpr (dualPairing_injective N hN)

/-- Generalized Hölder / Cauchy–Schwarz pairing inequality:
$z \cdot x \le \|z\|_* N(x)$ for all $z, x \in \mathbb{R}^n$. -/
theorem dotProduct_le_norm_dualPairing_mul {n : Type*} [Fintype n]
    (N : Seminorm ℝ (n → ℝ)) (hN : N.IsDefinite) (z x : n → ℝ) :
    z ⬝ᵥ x ≤ ‖dualPairing N hN z‖ * N x := by
  refine (le_abs_self (z ⬝ᵥ x)).trans ?_
  have h := (dualPairing N hN z).le_opNorm (Seminorm.NormedSpace.toSeminorm N hN x)
  simpa [Real.norm_eq_abs, Seminorm.NormedSpace.norm_toSeminorm] using h

/-- If $z \cdot x \le s$ for all $x$ with $N(x) \le r$ (where $r > 0$), then
$r \|z\|_* \le s$. -/
theorem mul_norm_dualPairing_le_of_forall_le {n : Type*} [Fintype n]
    (N : Seminorm ℝ (n → ℝ)) (hN : N.IsDefinite) {z : n → ℝ} {r s : ℝ}
    (hr : 0 < r) (hbound : ∀ x : n → ℝ, N x ≤ r → z ⬝ᵥ x ≤ s) :
    r * ‖dualPairing N hN z‖ ≤ s := by
  rcases isEmpty_or_nonempty n with hEmpty | hNonempty
  · have : Subsingleton (N.NormedSpace hN) := inferInstance
    have h0 : N 0 ≤ r := by simp [hr.le]
    have hs0 : 0 ≤ s := by simpa using hbound 0 h0
    simpa [ContinuousLinearMap.opNorm_subsingleton] using hs0
  · obtain ⟨i₀⟩ := hNonempty
    have : Nontrivial (n → ℝ) := by
      classical
      exact ⟨⟨Pi.single i₀ 1, 0, fun h ↦ by simpa using congrFun h i₀⟩⟩
    have : Nontrivial (N.NormedSpace hN) := inferInstance
    rw [mul_comm, ← le_div_iff₀ hr, NormedSpace.norm_strongDual_le_iff]
    intro w hw
    have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hNx : N ((r / ‖w‖) • w.ofSeminorm) ≤ r := by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (div_pos hr hnw),
        ← Seminorm.NormedSpace.norm_eq_apply w, div_mul_cancel₀ _ hnw.ne']
    have hdot := hbound ((r / ‖w‖) • w.ofSeminorm) hNx
    rw [dotProduct_smul, smul_eq_mul] at hdot
    rw [dualPairing_ofSeminorm, div_le_div_iff₀ hnw hr]
    rw [div_mul_eq_mul_div, div_le_iff₀ hnw] at hdot
    linarith

end DualNorms

/-! ### 2. Lemma 1: Sharp Lipschitz Constant for H-Polytopes -/

section PolytopeContinuity

/-- The active dual-multiplier constraint set in Eq. (8) of `Clustering.tex`:
$\{x \in \mathbb{R}^m \mid \|A^\top x\|_{p*} = 1, \; x \ge 0, \; \text{the rows of } A
\text{ corresponding to nonzero components of } x \text{ are linearly independent}\}$. -/
def polytopeLipschitzSet {m n : Type*} [Fintype m] [Fintype n]
    (NP : Seminorm ℝ (n → ℝ)) (hNP : NP.IsDefinite) (A : Matrix m n ℝ) : Set (m → ℝ) :=
  {x : m → ℝ |
    ‖dualPairing NP hNP (Aᵀ *ᵥ x)‖ = 1 ∧
    0 ≤ x ∧
    LinearIndependent ℝ (fun i : {i : m // x i ≠ 0} ↦ A i.1)}

/-- Li's sharp Lipschitz constant $L(A)$ for H-polytopes (Eq. (8) in Lemma 1):
$$L(A) := \sup \{ \|x\|_{q*} \mid x \in \mathrm{polytopeLipschitzSet}(NP, A) \}.$$ -/
noncomputable def polytopeLipschitzConst {m n : Type*} [Fintype m] [Fintype n]
    (NP : Seminorm ℝ (n → ℝ)) (hNP : NP.IsDefinite)
    (NQ : Seminorm ℝ (m → ℝ)) (hNQ : NQ.IsDefinite) (A : Matrix m n ℝ) : ℝ :=
  sSup ((fun x ↦ ‖dualPairing NQ hNQ x‖) '' polytopeLipschitzSet NP hNP A)

lemma polytopeLipschitzSet_def {m n : Type*} [Fintype m] [Fintype n]
    (NP : Seminorm ℝ (n → ℝ)) (hNP : NP.IsDefinite) (A : Matrix m n ℝ) :
    polytopeLipschitzSet NP hNP A =
      {x : m → ℝ |
        ‖dualPairing NP hNP (Aᵀ *ᵥ x)‖ = 1 ∧
        0 ≤ x ∧
        LinearIndependent ℝ (fun i : {i : m // x i ≠ 0} ↦ A i.1)} := by
  rfl

lemma polytopeLipschitzConst_def {m n : Type*} [Fintype m] [Fintype n]
    (NP : Seminorm ℝ (n → ℝ)) (hNP : NP.IsDefinite)
    (NQ : Seminorm ℝ (m → ℝ)) (hNQ : NQ.IsDefinite) (A : Matrix m n ℝ) :
    polytopeLipschitzConst NP hNP NQ hNQ A =
      sSup ((fun x ↦ ‖dualPairing NQ hNQ x‖) '' polytopeLipschitzSet NP hNP A) := by
  rfl

/-- Nonnegativity of Li's Lipschitz constant $L(A) \ge 0$. -/
theorem polytopeLipschitzConst_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (NP : Seminorm ℝ (n → ℝ)) (hNP : NP.IsDefinite)
    (NQ : Seminorm ℝ (m → ℝ)) (hNQ : NQ.IsDefinite) (A : Matrix m n ℝ) :
    0 ≤ polytopeLipschitzConst NP hNP NQ hNQ A :=
  Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ norm_nonneg _

/-- For any fixed support set `I : Finset m` whose rows in `A` are linearly independent, vectors
supported on `I` with `‖dualPairing NP hNP (Aᵀ *ᵥ x)‖ = 1` have uniformly bounded `‖x‖`,
obtained via `LinearMap.exists_antilipschitzWith`. -/
private lemma exists_norm_bound_of_linearIndependent_support {m n : Type*} [Fintype m] [Fintype n]
    (NP : Seminorm ℝ (n → ℝ)) (hNP : NP.IsDefinite) (A : Matrix m n ℝ) (I : Finset m) :
    ∃ B ≥ 0, ∀ x : m → ℝ,
      (∀ i, x i ≠ 0 ↔ i ∈ I) →
      LinearIndependent ℝ (fun i : {i : m // x i ≠ 0} ↦ A i.1) →
      ‖dualPairing NP hNP (Aᵀ *ᵥ x)‖ = 1 →
      ‖x‖ ≤ B := by
  classical
  by_cases hLI : LinearIndependent ℝ (fun i : I ↦ A i.1)
  · let L : (I → ℝ) →ₗ[ℝ] StrongDual ℝ (NP.NormedSpace hNP) :=
      (dualPairing NP hNP).comp
        ({ toFun := fun y ↦ ∑ i : I, y i • A i.1
           map_add' := fun y₁ y₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
           map_smul' := fun c y ↦ by simp [mul_smul, Finset.smul_sum] } :
          (I → ℝ) →ₗ[ℝ] (n → ℝ))
    have hker : LinearMap.ker L = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      intro y₁ y₂ h
      have hsub : L (y₁ - y₂) = 0 := by rw [map_sub, h, sub_self]
      have hsum : ∑ i : I, (y₁ - y₂) i • A i.1 = 0 :=
        dualPairing_injective NP hNP (by simpa [L] using hsub)
      ext i
      exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hLI (y₁ - y₂) hsum i)
    obtain ⟨K, _, hK⟩ := LinearMap.exists_antilipschitzWith L hker
    refine ⟨(K : ℝ), K.coe_nonneg, fun x hsupp _ hnorm ↦ ?_⟩
    let y : I → ℝ := fun i ↦ x i.1
    have hLy : L y = dualPairing NP hNP (Aᵀ *ᵥ x) := by
      change dualPairing NP hNP (∑ i : I, y i • A i.1) = dualPairing NP hNP (Aᵀ *ᵥ x)
      congr 1
      ext j
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, transpose_apply, y]
      rw [Finset.sum_coe_sort I (fun i ↦ x i * A i j)]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ I)]
      · exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      · intro i _ hiI
        have hxi : x i = 0 := not_imp_comm.mp (hsupp i).mp hiI
        simp [hxi]
    have hyK : ‖y‖ ≤ (K : ℝ) := by
      have hdist := hK.le_mul_dist y 0
      rw [map_zero, dist_zero_right, dist_zero_right, hLy, hnorm, mul_one] at hdist
      exact hdist
    have hxy : ‖x‖ ≤ ‖y‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg y)]
      intro i
      by_cases hi : i ∈ I
      · exact norm_le_pi_norm y ⟨i, hi⟩
      · have hxi : x i = 0 := not_imp_comm.mp (hsupp i).mp hi
        simp [hxi]
    exact le_trans hxy hyK
  · refine ⟨0, le_rfl, fun x hsupp hLIx _ ↦ False.elim (hLI ?_)⟩
    let e : I ≃ {i : m // x i ≠ 0} :=
      { toFun := fun i ↦ ⟨i.1, (hsupp i.1).mpr i.2⟩
        invFun := fun i ↦ ⟨i.1, (hsupp i.1).mp i.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact hLIx.comp e e.injective

/-- The dual-norm image `(fun x ↦ ‖dualPairing NQ hNQ x‖) '' polytopeLipschitzSet NP hNP A` is
bounded above. -/
theorem bddAbove_polytopeLipschitzSet {m n : Type*} [Fintype m] [Fintype n]
    (NP : Seminorm ℝ (n → ℝ)) (hNP : NP.IsDefinite)
    (NQ : Seminorm ℝ (m → ℝ)) (hNQ : NQ.IsDefinite) (A : Matrix m n ℝ) :
    BddAbove ((fun x ↦ ‖dualPairing NQ hNQ x‖) '' polytopeLipschitzSet NP hNP A) := by
  classical
  choose B hB_nonneg hB using
    fun I : Finset m ↦ exists_norm_bound_of_linearIndependent_support NP hNP A I
  let M : ℝ := ∑ I : Finset m, B I
  let φ : (m → ℝ) →L[ℝ] StrongDual ℝ (NQ.NormedSpace hNQ) :=
    (dualPairing NQ hNQ).toContinuousLinearMap
  refine ⟨‖φ‖ * M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [polytopeLipschitzSet_def] at hx
  rcases hx with ⟨hnorm, _, hLI⟩
  let I : Finset m := Finset.univ.filter (fun i ↦ x i ≠ 0)
  have hsupp : ∀ i, x i ≠ 0 ↔ i ∈ I := fun i ↦ by simp [I]
  have hxB : ‖x‖ ≤ B I := hB I x hsupp hLI hnorm
  have hBI_le : B I ≤ M :=
    Finset.single_le_sum (fun J _ ↦ hB_nonneg J) (Finset.mem_univ I)
  calc
    ‖dualPairing NQ hNQ x‖ = ‖φ x‖ := rfl
    _ ≤ ‖φ‖ * ‖x‖ := φ.le_opNorm x
    _ ≤ ‖φ‖ * M := mul_le_mul_of_nonneg_left (le_trans hxB hBI_le) (norm_nonneg φ)

/-- Carathéodory / basic-feasible-solution support reduction for Farkas multipliers:
given a nonempty polyhedron `matrixPolyhedron A d` and a dual multiplier `μ ≥ 0` satisfying
`Aᵀ *ᵥ μ = a` and `μ ⬝ᵥ d ≤ β`, there exists a multiplier `μ' ≥ 0` satisfying the same
conditions whose active rows in `A` are linearly independent. -/
private lemma exists_linearIndependent_farkas_multiplier {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {d : m → ℝ} (hne : (Matrix.matrixPolyhedron A d).Nonempty)
    {a : n → ℝ} {β : ℝ} (μ : m → ℝ) (hμ_nonneg : 0 ≤ μ) (hAμ : Aᵀ *ᵥ μ = a)
    (hμd : μ ⬝ᵥ d ≤ β) :
    ∃ μ' : m → ℝ, 0 ≤ μ' ∧ Aᵀ *ᵥ μ' = a ∧ μ' ⬝ᵥ d ≤ β ∧
      LinearIndependent ℝ (fun i : {i : m // μ' i ≠ 0} ↦ A i.1) := by
  classical
  have hind : ∀ (k : ℕ) (μ : m → ℝ),
      (Finset.univ.filter (fun i : m ↦ μ i ≠ 0)).card ≤ k →
      0 ≤ μ → Aᵀ *ᵥ μ = a → μ ⬝ᵥ d ≤ β →
      ∃ μ' : m → ℝ, 0 ≤ μ' ∧ Aᵀ *ᵥ μ' = a ∧ μ' ⬝ᵥ d ≤ β ∧
        LinearIndependent ℝ (fun i : {i : m // μ' i ≠ 0} ↦ A i.1) := by
    intro k
    induction k with
    | zero =>
      intro μ hcard hnonneg hA hd
      refine ⟨μ, hnonneg, hA, hd, ?_⟩
      have hcard0 : (Finset.univ.filter (fun i : m ↦ μ i ≠ 0)).card = 0 :=
        Nat.le_zero.mp hcard
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard0
      have hemp : IsEmpty {i : m // μ i ≠ 0} :=
        ⟨fun ⟨i, hi⟩ ↦ hi (not_not.mp (hcard0 (Finset.mem_univ i)))⟩
      exact linearIndependent_empty_type
    | succ k ih =>
      intro μ hcard hnonneg hA hd
      by_cases hLI : LinearIndependent ℝ (fun i : {i : m // μ i ≠ 0} ↦ A i.1)
      · exact ⟨μ, hnonneg, hA, hd, hLI⟩
      · rw [Fintype.linearIndependent_iff] at hLI
        push Not at hLI
        rcases hLI with ⟨g, hg_sum, i₀, hgi₀⟩
        let v : m → ℝ := fun i ↦ if h : μ i ≠ 0 then g ⟨i, h⟩ else 0
        have hv_supp : ∀ i, μ i = 0 → v i = 0 := fun i hi ↦ by simp [v, hi]
        have hv_ne : v i₀.1 ≠ 0 := by simpa [v, i₀.2] using hgi₀
        have hAv : Aᵀ *ᵥ v = 0 := by
          ext j
          simp only [mulVec, dotProduct, transpose_apply, Pi.zero_apply, v]
          have hj : ∑ i : {i : m // μ i ≠ 0}, g i * A i.1 j = 0 := by
            have hj0 := congrFun hg_sum j
            simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hj0
          refine Eq.trans ?_ hj
          let S : Finset m := Finset.univ.filter (fun i : m ↦ μ i ≠ 0)
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · symm
            refine Finset.sum_bij (fun (i : {i : m // μ i ≠ 0}) _ ↦ i.1)
              (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i.1, i.2⟩)
              (fun i₁ _ i₂ _ h ↦ Subtype.ext h)
              (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
              (fun i _ ↦ by simp [i.2, mul_comm])
          · intro i _ hiS
            have hμi : ¬ μ i ≠ 0 := fun h ↦ hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
            simp [hμi]
        have hex_w : ∃ w : m → ℝ,
            (∀ i, μ i = 0 → w i = 0) ∧ Aᵀ *ᵥ w = 0 ∧ 0 ≤ w ⬝ᵥ d ∧ ∃ i, 0 < w i := by
          by_cases hvd : 0 ≤ v ⬝ᵥ d
          · by_cases hpos : ∃ i, 0 < v i
            · exact ⟨v, hv_supp, hAv, hvd, hpos⟩
            · push Not at hpos
              have hneg_pos : 0 < (-v) i₀.1 := by
                have hle : v i₀.1 ≤ 0 := hpos i₀.1
                have hlt : v i₀.1 < 0 := lt_of_le_of_ne hle hv_ne
                simp only [Pi.neg_apply]
                linarith
              obtain ⟨z₀, hz₀⟩ := hne
              have hneg_nonneg : 0 ≤ -v := fun i ↦ neg_nonneg.mpr (hpos i)
              have hneg_d : 0 ≤ (-v) ⬝ᵥ d := by
                have hpair : (Aᵀ *ᵥ (-v)) ⬝ᵥ z₀ = (-v) ⬝ᵥ (A *ᵥ z₀) := by
                  rw [← vecMul_transpose, transpose_transpose, dotProduct_mulVec]
                have hAz : (-v) ⬝ᵥ (A *ᵥ z₀) ≤ (-v) ⬝ᵥ d :=
                  Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hz₀ i) (hneg_nonneg i)
                rw [mulVec_neg, hAv, neg_zero, zero_dotProduct] at hpair
                linarith
              exact ⟨-v, fun i hi ↦ by simp [hv_supp i hi],
                by rw [mulVec_neg, hAv, neg_zero], hneg_d, ⟨i₀.1, hneg_pos⟩⟩
          · push Not at hvd
            have hneg_d : 0 ≤ (-v) ⬝ᵥ d := by
              rw [neg_dotProduct]
              linarith
            have hpos : ∃ i, 0 < (-v) i := by
              by_contra hno
              push Not at hno
              have hv_nonneg : 0 ≤ v := fun i ↦ by
                have hi := hno i
                simp only [Pi.neg_apply, Pi.zero_apply] at hi ⊢
                linarith
              obtain ⟨z₀, hz₀⟩ := hne
              have hpair : (Aᵀ *ᵥ v) ⬝ᵥ z₀ = v ⬝ᵥ (A *ᵥ z₀) := by
                rw [← vecMul_transpose, transpose_transpose, dotProduct_mulVec]
              have hAz : v ⬝ᵥ (A *ᵥ z₀) ≤ v ⬝ᵥ d :=
                Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hz₀ i) (hv_nonneg i)
              rw [hAv, zero_dotProduct] at hpair
              linarith
            exact ⟨-v, fun i hi ↦ by simp [hv_supp i hi],
              by rw [mulVec_neg, hAv, neg_zero], hneg_d, hpos⟩
        rcases hex_w with ⟨w, hw_supp, hAw, hwd, i_pos, hi_pos⟩
        let Ipos : Finset m := Finset.univ.filter (fun i : m ↦ 0 < w i)
        have hIpos_ne : Ipos.Nonempty := ⟨i_pos, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_pos⟩⟩
        obtain ⟨i_min, hi_min_mem, hi_min_le⟩ :=
          Ipos.exists_min_image (fun i ↦ μ i / w i) hIpos_ne
        have hwi_min : 0 < w i_min := (Finset.mem_filter.mp hi_min_mem).2
        have hμi_min_ne : μ i_min ≠ 0 := fun h ↦ ne_of_gt hwi_min (hw_supp i_min h)
        let t : ℝ := μ i_min / w i_min
        have ht_nonneg : 0 ≤ t := div_nonneg (hnonneg i_min) (le_of_lt hwi_min)
        let μ₁ : m → ℝ := μ - t • w
        have hμ₁_nonneg : 0 ≤ μ₁ := by
          intro i
          simp only [μ₁, Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_nonneg]
          by_cases hwi : 0 < w i
          · have hi_mem : i ∈ Ipos := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hwi⟩
            have hle : t ≤ μ i / w i := hi_min_le i hi_mem
            exact (le_div_iff₀ hwi).mp hle
          · push Not at hwi
            have hμi : 0 ≤ μ i := hnonneg i
            exact le_trans (mul_nonpos_of_nonneg_of_nonpos ht_nonneg hwi) hμi
        have hAμ₁ : Aᵀ *ᵥ μ₁ = a := by
          simp [μ₁, mulVec_sub, mulVec_smul, hA, hAw]
        have hμ₁d : μ₁ ⬝ᵥ d ≤ β := by
          simp only [μ₁, sub_dotProduct, smul_dotProduct, smul_eq_mul]
          linarith [mul_nonneg ht_nonneg hwd]
        have hcard₁ : (Finset.univ.filter (fun i : m ↦ μ₁ i ≠ 0)).card ≤ k := by
          have hssub :
              Finset.univ.filter (fun i : m ↦ μ₁ i ≠ 0) ⊂
                Finset.univ.filter (fun i : m ↦ μ i ≠ 0) := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨i_min, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hμi_min_ne⟩, ?_⟩
              simp [μ₁, t, div_mul_cancel₀ _ (ne_of_gt hwi_min)]
            · intro i hi
              rw [Finset.mem_filter] at hi ⊢
              refine ⟨Finset.mem_univ i, fun hμi0 ↦ hi.2 ?_⟩
              simp [μ₁, hμi0, hw_supp i hμi0]
          have hlt := Finset.card_lt_card hssub
          omega
        exact ih μ₁ hcard₁ hμ₁_nonneg hAμ₁ hμ₁d
  exact hind (Finset.univ.filter (fun i : m ↦ μ i ≠ 0)).card μ le_rfl hμ_nonneg hAμ hμd

/-- Pointwise distance bound for Lemma 1: for any
$x \in \mathbb{X} = \{x \mid A x \le b_x\}$ and nonempty $\mathbb{Y} = \{y \mid A y \le b_y\}$,
$$\inf_{y \in \mathbb{Y}} NP(x - y) \le L(A) NQ(b_x - b_y).$$ -/
theorem infDist_seminorm_matrixPolyhedron_le {m n : Type*} [Fintype m] [Fintype n]
    {NP : Seminorm ℝ (n → ℝ)} (hNP : NP.IsDefinite)
    {NQ : Seminorm ℝ (m → ℝ)} (hNQ : NQ.IsDefinite)
    (A : Matrix m n ℝ) {bx by_ : m → ℝ}
    {x : n → ℝ} (hx : x ∈ Matrix.matrixPolyhedron A bx)
    (hYne : (Matrix.matrixPolyhedron A by_).Nonempty) :
    Metric.infDist (Seminorm.NormedSpace.toSeminorm NP hNP x)
      (Seminorm.NormedSpace.toSeminorm NP hNP '' Matrix.matrixPolyhedron A by_) ≤
      polytopeLipschitzConst NP hNP NQ hNQ A * NQ (bx - by_) := by
  let toS := Seminorm.NormedSpace.toSeminorm NP hNP
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  by_cases hr_pos : r ≤ 0
  · exact le_trans hr_pos
      (mul_nonneg (polytopeLipschitzConst_nonneg NP hNP NQ hNQ A) (apply_nonneg NQ (bx - by_)))
  · push Not at hr_pos
    let K : Set (NP.NormedSpace hNP) := Metric.closedBall 0 r
    let P_amb : Set (n → ℝ) := Matrix.matrixPolyhedron A (by_ - A *ᵥ x)
    let P : Set (NP.NormedSpace hNP) := Seminorm.NormedSpace.linearEquiv NP hNP ⁻¹' P_amb
    have hK_conv : Convex ℝ K := convex_closedBall 0 r
    have hK_comp : IsCompact K := isCompact_closedBall 0 r
    have hP_conv : Convex ℝ P :=
      (Matrix.convex_matrixPolyhedron A (by_ - A *ᵥ x)).linear_preimage
        (Seminorm.NormedSpace.linearEquiv NP hNP).toLinearMap
    have hP_closed : IsClosed P :=
      (Matrix.isClosed_matrixPolyhedron A (by_ - A *ᵥ x)).preimage
        (Seminorm.NormedSpace.linearEquiv NP hNP).toLinearMap.continuous_of_finiteDimensional
    have hP_ne : P.Nonempty := by
      obtain ⟨y₀, hy₀⟩ := hYne
      refine ⟨toS (y₀ - x), ?_⟩
      change y₀ - x ∈ P_amb
      rw [mem_matrixPolyhedron_iff, mulVec_sub]
      exact sub_le_sub_right hy₀ (A *ᵥ x)
    have hdisj : Disjoint K P := by
      rw [Set.disjoint_left]
      intro z hzK hzP
      have hz_amb : z.ofSeminorm ∈ P_amb := hzP
      have hy_mem : x + z.ofSeminorm ∈ Matrix.matrixPolyhedron A by_ := by
        rw [mem_matrixPolyhedron_iff, mulVec_add]
        intro i
        have hi := hz_amb i
        simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
        linarith
      have hdist : Metric.infDist (toS x) (toS '' Matrix.matrixPolyhedron A by_) ≤ r := by
        have hle : Metric.infDist (toS x) (toS '' Matrix.matrixPolyhedron A by_) ≤
            dist (toS x) (toS (x + z.ofSeminorm)) :=
          Metric.infDist_le_dist_of_mem ⟨x + z.ofSeminorm, hy_mem, rfl⟩
        have hdist_eq : dist (toS x) (toS (x + z.ofSeminorm)) = ‖z‖ := by
          rw [dist_eq_norm]
          have hsub : toS x - toS (x + z.ofSeminorm) = -z := by
            ext i
            simp [toS]
          rw [hsub, norm_neg]
        exact le_trans (hdist_eq ▸ hle)
          (by simpa [K, Metric.mem_closedBall, dist_zero_right] using hzK)
      linarith
    obtain ⟨f, u, v, hfu, huv, hvf⟩ :=
      geometric_hahn_banach_compact_closed hK_conv hK_comp hP_conv hP_closed hdisj
    classical
    let c : n → ℝ := fun j ↦ f (toS (Pi.single j 1))
    have hfc : dualPairing NP hNP c = f := by
      ext z
      have hz_eq : z = ∑ j : n, z.ofSeminorm j • toS (Pi.single j 1) := by
        apply (Seminorm.NormedSpace.linearEquiv NP hNP).injective
        simp only [map_sum, map_smul]
        ext i
        have hlin : ∀ j : n,
            (Seminorm.NormedSpace.linearEquiv NP hNP) (toS (Pi.single j 1)) = Pi.single j 1 :=
          fun _ ↦ rfl
        simp [hlin, Finset.sum_apply, Pi.single_apply]
      rw [dualPairing_ofSeminorm]
      conv_rhs => rw [hz_eq]
      rw [map_sum]
      simp [c, dotProduct, mul_comm]
    have h0K : (0 : NP.NormedSpace hNP) ∈ K :=
      Metric.mem_closedBall_self hr_pos.le
    have hu_pos : 0 < u := by
      simpa using hfu 0 h0K
    have hrc : r * ‖dualPairing NP hNP c‖ ≤ u := by
      refine mul_norm_dualPairing_le_of_forall_le NP hNP hr_pos fun z hz ↦ ?_
      have hzK : toS z ∈ K := by
        dsimp only [K, toS]
        rw [Metric.mem_closedBall, dist_zero_right, Seminorm.NormedSpace.norm_toSeminorm]
        exact hz
      have hfz : f (toS z) < u := hfu (toS z) hzK
      rw [← hfc, dualPairing_apply] at hfz
      exact le_of_lt hfz
    have hP_farkas : ∀ w ∈ P_amb, (-c) ⬝ᵥ w ≤ -u := by
      intro w hw
      have hwP : toS w ∈ P := by simpa [P, toS] using hw
      have hlt : u < f (toS w) := lt_trans huv (hvf (toS w) hwP)
      rw [← hfc, dualPairing_apply] at hlt
      rw [neg_dotProduct]
      linarith
    have hP_amb_ne : P_amb.Nonempty := by
      obtain ⟨z₀, hz₀⟩ := hP_ne
      exact ⟨z₀.ofSeminorm, hz₀⟩
    obtain ⟨μ₀, hμ₀_nonneg, hAμ₀, hμ₀d⟩ :=
      (Matrix.forall_mem_matrixPolyhedron_dotProduct_le_iff hP_amb_ne (-c) (-u)).mp hP_farkas
    obtain ⟨μ, hμ_nonneg, hAμ, hμd, hLI⟩ :=
      exists_linearIndependent_farkas_multiplier hP_amb_ne μ₀ hμ₀_nonneg hAμ₀ hμ₀d
    have hα_eq : ‖dualPairing NP hNP (Aᵀ *ᵥ μ)‖ = ‖dualPairing NP hNP c‖ := by
      rw [hAμ, map_neg, norm_neg]
    have hα_pos : 0 < ‖dualPairing NP hNP (Aᵀ *ᵥ μ)‖ := by
      by_contra hle
      push Not at hle
      have hα0 : ‖dualPairing NP hNP (Aᵀ *ᵥ μ)‖ = 0 :=
        le_antisymm hle (norm_nonneg _)
      have hfc0 : dualPairing NP hNP c = 0 := norm_eq_zero.mp (hα_eq ▸ hα0)
      have hc0 : c = 0 := dualPairing_injective NP hNP (by simpa using hfc0)
      obtain ⟨w₀, hw₀⟩ := hP_amb_ne
      have := hP_farkas w₀ hw₀
      simp [hc0] at this
      linarith
    let α : ℝ := ‖dualPairing NP hNP (Aᵀ *ᵥ μ)‖
    let μHat : m → ℝ := α⁻¹ • μ
    have hμHat_mem : μHat ∈ polytopeLipschitzSet NP hNP A := by
      rw [polytopeLipschitzSet_def]
      refine ⟨?_, fun i ↦ mul_nonneg (inv_nonneg.mpr (le_of_lt hα_pos)) (hμ_nonneg i), ?_⟩
      · rw [mulVec_smul, map_smul, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hα_pos), inv_mul_cancel₀ (ne_of_gt hα_pos)]
      · have hα_ne : α ≠ 0 := ne_of_gt hα_pos
        have hne_iff : ∀ i : m, μHat i ≠ 0 ↔ μ i ≠ 0 := fun i ↦ by simp [μHat, hα_ne]
        let e : {i : m // μHat i ≠ 0} ≃ {i : m // μ i ≠ 0} :=
          { toFun := fun i ↦ ⟨i.1, (hne_iff i.1).mp i.2⟩
            invFun := fun i ↦ ⟨i.1, (hne_iff i.1).mpr i.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        exact hLI.comp e e.injective
    have hμHat_le_L :
        ‖dualPairing NQ hNQ μHat‖ ≤ polytopeLipschitzConst NP hNP NQ hNQ A :=
      le_csSup (bddAbove_polytopeLipschitzSet NP hNP NQ hNQ A) ⟨μHat, hμHat_mem, rfl⟩
    have hr_le_uα : r ≤ u / α := by
      rw [le_div_iff₀ hα_pos]
      simpa [α, hα_eq] using hrc
    have huα_le_dot : u / α ≤ μHat ⬝ᵥ (bx - by_) := by
      rw [div_eq_inv_mul]
      have h1 : α⁻¹ * u ≤ μHat ⬝ᵥ (A *ᵥ x - by_) := by
        simp only [μHat, smul_dotProduct, smul_eq_mul]
        have hd_neg : u ≤ μ ⬝ᵥ (A *ᵥ x - by_) := by
          have : -(μ ⬝ᵥ (by_ - A *ᵥ x)) = μ ⬝ᵥ (A *ᵥ x - by_) := by
            rw [← dotProduct_neg, neg_sub]
          linarith
        exact mul_le_mul_of_nonneg_left hd_neg (inv_nonneg.mpr (le_of_lt hα_pos))
      refine le_trans h1 ?_
      refine Finset.sum_le_sum fun i _ ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (inv_nonneg.mpr (le_of_lt hα_pos)) (hμ_nonneg i))
      exact sub_le_sub_right (hx i) (by_ i)
    calc
      r ≤ u / α := hr_le_uα
      _ ≤ μHat ⬝ᵥ (bx - by_) := huα_le_dot
      _ ≤ ‖dualPairing NQ hNQ μHat‖ * NQ (bx - by_) :=
        dotProduct_le_norm_dualPairing_mul NQ hNQ μHat (bx - by_)
      _ ≤ polytopeLipschitzConst NP hNP NQ hNQ A * NQ (bx - by_) :=
        mul_le_mul_of_nonneg_right hμHat_le_L (apply_nonneg NQ (bx - by_))

/-- **Lemma 1 (`\label{lem:continuity}`, Li 1993 Theorem 2.4).**
Let $\mathbb{X} = \{x \in \mathbb{R}^n \mid A x \le b_x\}$ and
$\mathbb{Y} = \{y \in \mathbb{R}^n \mid A y \le b_y\}$ be nonempty compact H-polytopes. If
`NP` and `NQ` are two arbitrary norms (`Seminorm.IsDefinite`) and `Metric.hausdorffDist` is the
Hausdorff metric on `NP.NormedSpace hNP`, then
$$d_{\mathrm{H}}(\mathbb{X}, \mathbb{Y}) \le L(A)\, NQ(b_x - b_y).$$ -/
theorem hausdorffDist_seminorm_matrixPolyhedron_le {m n : Type*} [Fintype m] [Fintype n]
    {NP : Seminorm ℝ (n → ℝ)} (hNP : NP.IsDefinite)
    {NQ : Seminorm ℝ (m → ℝ)} (hNQ : NQ.IsDefinite)
    (A : Matrix m n ℝ) {bx by_ : m → ℝ}
    (hX : IsCompact (Matrix.matrixPolyhedron A bx))
    (hXne : (Matrix.matrixPolyhedron A bx).Nonempty)
    (hY : IsCompact (Matrix.matrixPolyhedron A by_))
    (hYne : (Matrix.matrixPolyhedron A by_).Nonempty) :
    Metric.hausdorffDist
      (Seminorm.NormedSpace.toSeminorm NP hNP '' Matrix.matrixPolyhedron A bx)
      (Seminorm.NormedSpace.toSeminorm NP hNP '' Matrix.matrixPolyhedron A by_) ≤
      polytopeLipschitzConst NP hNP NQ hNQ A * NQ (bx - by_) := by
  let toS := Seminorm.NormedSpace.toSeminorm NP hNP
  have hcont : Continuous toS :=
    (Seminorm.NormedSpace.linearEquiv NP hNP).symm.toLinearMap.continuous_of_finiteDimensional
  have hSX : IsCompact (toS '' Matrix.matrixPolyhedron A bx) := hX.image hcont
  have hSY : IsCompact (toS '' Matrix.matrixPolyhedron A by_) := hY.image hcont
  have hSXne : (toS '' Matrix.matrixPolyhedron A bx).Nonempty := hXne.image toS
  have hSYne : (toS '' Matrix.matrixPolyhedron A by_).Nonempty := hYne.image toS
  rw [← Metric.max_directedHausdorffDist_eq_hausdorffDist hSX hSXne hSY hSYne, max_le_iff]
  constructor
  · rw [Metric.directedHausdorffDist_le_iff hSX hSXne]
    rintro _ ⟨x, hx, rfl⟩
    exact infDist_seminorm_matrixPolyhedron_le hNP hNQ A hx hYne
  · rw [Metric.directedHausdorffDist_le_iff hSY hSYne]
    have hNQ_symm : NQ (by_ - bx) = NQ (bx - by_) := by
      rw [← neg_sub bx by_, map_neg_eq_map]
    rintro _ ⟨y, hy, rfl⟩
    simpa only [hNQ_symm] using infDist_seminorm_matrixPolyhedron_le hNP hNQ A hy hXne

/-- Specialization of **Lemma 1** to `Metric.hausdorffDist` induced by
the ambient norm `‖·‖` (`normSeminorm ℝ (n → ℝ)`) on `n → ℝ` for nonempty compact H-polytopes. -/
theorem hausdorffDist_matrixPolyhedron_le {m n : Type*} [Fintype m] [Fintype n]
    {NQ : Seminorm ℝ (m → ℝ)} (hNQ : NQ.IsDefinite)
    (A : Matrix m n ℝ) {bx by_ : m → ℝ}
    (hX : IsCompact (Matrix.matrixPolyhedron A bx))
    (hXne : (Matrix.matrixPolyhedron A bx).Nonempty)
    (hY : IsCompact (Matrix.matrixPolyhedron A by_))
    (hYne : (Matrix.matrixPolyhedron A by_).Nonempty) :
    Metric.hausdorffDist (Matrix.matrixPolyhedron A bx) (Matrix.matrixPolyhedron A by_) ≤
      polytopeLipschitzConst (normSeminorm ℝ (n → ℝ))
        (Seminorm.isDefinite_normSeminorm ℝ (n → ℝ)) NQ hNQ A * NQ (bx - by_) := by
  have hisom :=
    (Seminorm.NormedSpace.linearIsometryEquivNormSeminorm (n → ℝ)).isometry
  rw [← Metric.hausdorffDist_image hisom]
  exact hausdorffDist_seminorm_matrixPolyhedron_le
    (Seminorm.isDefinite_normSeminorm ℝ (n → ℝ)) hNQ A hX hXne hY hYne

end PolytopeContinuity

end Papers.arxiv_2304_06769
