module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruiwen Dong, "Termination of linear loops under commutative updates", arXiv:2302.01003 (v1),
https://arxiv.org/abs/2302.01003v1. Original paper copyright (c) 2023 Ruiwen Dong, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Computability.EffectiveAlgebra.Linear.RationalQuotient
public import Papers.arxiv_2302_01003.Defs
public import Papers.arxiv_2302_01003.Duality

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.Computability.RE

/-!
# Dimension-1 Base Case, Orbit Subspace Stabilization, and Computable Quotient Reduction

This module formalizes the dimension-$1$ base case, the invariant orbit subspace $W$ and its
$d$-step iterative stabilization, the abstract quotient dimension-reduction equivalence, and a
computable rational quotient reduction backed by `Matrix.computeQuotientAction` under standard Lean
axioms, corresponding to Section 3 (, lines 334–405) of Ruiwen Dong,
*Termination of linear loops under commutative updates* (`arXiv:2302.01003v1`).

## Main declarations

* `Papers.arxiv_2302_01003.HaveSameSign1D`, `Papers.arxiv_2302_01003.ArePositiveScalars1D`,
  `Papers.arxiv_2302_01003.containedInClosedHalfspace_setOrbit_dualCone_dim_one_iff`: base case
  $d = 1$ equivalence between dual orbit halfspace containment and same-sign constraints with
  positive scalar updates.
* `Papers.arxiv_2302_01003.orbitSubspace`, `Papers.arxiv_2302_01003.stepSubspace`,
  `Papers.arxiv_2302_01003.iterOrbitSubspace`,
  `Papers.arxiv_2302_01003.AreCommuting.iterOrbitSubspace_dim_eq_orbitSubspace`,
  `Papers.arxiv_2302_01003.AreCommuting.orbitSubspace_subset_coneHull_setOrbit_dualCone`: the
  invariant orbit subspace $W$, its $d$-step stabilization, and its containment in the dual orbit
  conical hull.
* `Papers.arxiv_2302_01003.intertwine_matrixProd`, `Papers.arxiv_2302_01003.image_dualCone_eq`,
  `Papers.arxiv_2302_01003.image_setOrbit_dualCone_eq`,
  `Papers.arxiv_2302_01003.image_coneHull_eq_coneHull_image`,
  `Papers.arxiv_2302_01003.coneHull_eq_top_iff_of_ker_subset`,
  `Papers.arxiv_2302_01003.containedInClosedHalfspace_iff_of_ker_subset`,
  `Papers.arxiv_2302_01003.containedInClosedHalfspace_setOrbit_dualCone_iff_quotient`: abstract
  quotient dimension-reduction equivalence on $\mathbb{R}^d / W \cong \mathbb{R}^{d'}$.
* `Papers.arxiv_2302_01003.ratVectorOrbit`, `Papers.arxiv_2302_01003.ratOrbitSubspace`,
  `Papers.arxiv_2302_01003.ratOrbitSpanningLists`,
  `Papers.arxiv_2302_01003.computable_ratOrbitSpanningLists`,
  `Papers.arxiv_2302_01003.span_ratOrbitSpanningLists_eq_ratOrbitSubspace`,
  `Papers.arxiv_2302_01003.computeQuotientReductionData`,
  `Papers.arxiv_2302_01003.computable_computeQuotientReductionData`,
  `Papers.arxiv_2302_01003.quotientDim`, `Papers.arxiv_2302_01003.ratQuotientProjMat`,
  `Papers.arxiv_2302_01003.ratQuotientProj`, `Papers.arxiv_2302_01003.realQuotientProj`,
  `Papers.arxiv_2302_01003.ratQuotientMatrices`,
  `Papers.arxiv_2302_01003.exists_rational_quotient_reduction`: computable rational quotient
  realization reducing dimension strictly ($d' < d$) via Cayley--Hamilton spanning lists and
  `Matrix.computeQuotientAction`.

## Source correspondence

Read against `main.tex` (`arXiv:2302.01003v1`):
* Section 3 (, lines 336–340): `HaveSameSign1D`, `ArePositiveScalars1D`,
  `containedInClosedHalfspace_setOrbit_dualCone_dim_one_iff`.
* Section 3 (, lines 354–378): `orbitSubspace`, `stepSubspace`,
  `iterOrbitSubspace`, `AreCommuting.iterOrbitSubspace_dim_eq_orbitSubspace`,
  `AreCommuting.orbitSubspace_subset_coneHull_setOrbit_dualCone`.
* Section 3 (, lines 379–405): `intertwine_matrixProd`,
  `image_setOrbit_dualCone_eq`, `coneHull_eq_top_iff_of_ker_subset`,
  `containedInClosedHalfspace_setOrbit_dualCone_iff_quotient`, `ratOrbitSpanningLists`,
  `computeQuotientReductionData`, `quotientDim`, `ratQuotientProj`, `realQuotientProj`,
  `ratQuotientMatrices`, `exists_rational_quotient_reduction`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_01003

open BigOperators PointedCone
open Matrix hiding ratToRealVec ratToRealVec_def ratToRealVec_apply

/-! ### Section 1: Dimension $d = 1$ Base Case -/

/-- In dimension $d = 1$, a family of rational vectors $c_1, \dots, c_n \in \mathbb{Q}^1$ all have
the same strict sign if either $c_i(0) > 0$ for all $i$ or $c_i(0) < 0$ for all $i$. -/
def HaveSameSign1D {n : ℕ} (c : Fin n → Fin 1 → ℚ) : Prop :=
  (∀ i : Fin n, 0 < c i 0) ∨ (∀ i : Fin n, c i 0 < 0)

theorem haveSameSign1D_def {n : ℕ} (c : Fin n → Fin 1 → ℚ) :
    HaveSameSign1D c ↔ (∀ i : Fin n, 0 < c i 0) ∨ (∀ i : Fin n, c i 0 < 0) := by rfl

/-- In dimension $d = 1$, a tuple of $1 \times 1$ rational matrices $A_1, \dots, A_k$ consists of
positive rationals if $A_j(0, 0) > 0$ for every $j$. -/
def ArePositiveScalars1D {k : ℕ} (A : Fin k → Matrix (Fin 1) (Fin 1) ℚ) : Prop :=
  ∀ j : Fin k, 0 < A j 0 0

theorem arePositiveScalars1D_def {k : ℕ} (A : Fin k → Matrix (Fin 1) (Fin 1) ℚ) :
    ArePositiveScalars1D A ↔ ∀ j : Fin k, 0 < A j 0 0 := by rfl

private theorem fin1_vec_ne_zero_iff {R : Type*} [Zero R] {v : Fin 1 → R} : v ≠ 0 ↔ v 0 ≠ 0 :=
  ⟨fun hv h0 ↦ hv (funext fun i ↦ by rw [Fin.eq_zero i, h0, Pi.zero_apply]),
   fun h0 hv ↦ h0 (congr_fun hv 0)⟩

private theorem fin1_dotProduct {R : Type*} [Semiring R] (u v : Fin 1 → R) :
    u ⬝ᵥ v = u 0 * v 0 := by simp [dotProduct]

private theorem fin1_mulVec_apply {R : Type*} [Semiring R]
    (M : Matrix (Fin 1) (Fin 1) R) (v : Fin 1 → R) : M.mulVec v 0 = M 0 0 * v 0 := by
  simp [mulVec, dotProduct]

private theorem fin1_mul_apply {R : Type*} [Semiring R] (M N : Matrix (Fin 1) (Fin 1) R) :
    (M * N) 0 0 = M 0 0 * N 0 0 := by simp [Matrix.mul_apply]

private theorem fin1_pow_apply {R : Type*} [Semiring R] (M : Matrix (Fin 1) (Fin 1) R) (e : ℕ) :
    (M ^ e) 0 0 = (M 0 0) ^ e := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ, fin1_mul_apply, ih, pow_succ]

private theorem fin1_list_prod_map_nonneg {α : Type*} (l : List α)
    (f : α → Matrix (Fin 1) (Fin 1) ℝ) (hf : ∀ a ∈ l, 0 ≤ f a 0 0) : 0 ≤ (l.map f).prod 0 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, fin1_mul_apply]
    exact mul_nonneg (hf a List.mem_cons_self) (ih fun b hb ↦ hf b (List.mem_cons_of_mem a hb))

private theorem fin1_matrixProd_nonneg {k : ℕ}
    (B : Fin k → Matrix (Fin 1) (Fin 1) ℝ) (hB : ∀ j, 0 ≤ B j 0 0) (m : Fin k → ℕ) :
    0 ≤ matrixProd B m 0 0 := by
  rw [matrixProd_def]
  refine fin1_list_prod_map_nonneg (List.finRange k) (fun j ↦ B j ^ m j) fun j _ ↦ ?_
  rw [fin1_pow_apply]; exact pow_nonneg (hB j) (m j)

private theorem fin1_isUnit_entry_ne_zero {M : Matrix (Fin 1) (Fin 1) ℚ} (hM : IsUnit M) :
    M 0 0 ≠ 0 := by
  intro h0
  have hM0 : M = 0 := Matrix.ext fun i j ↦ by
    rw [Fin.eq_zero i, Fin.eq_zero j, h0, Matrix.zero_apply]
  exact not_isUnit_zero (hM0 ▸ hM)

/-- **Dimension $d = 1$ Base Case**: for $n > 0$, invertible $1 \times 1$ rational matrices
$A_1, \dots, A_k \in \mathbb{Q}^{1 \times 1}$, and non-zero rational vectors
$c_1, \dots, c_n \in \mathbb{Q}^1 \setminus \{0\}$, the dual orbit
$\langle A_1^\top, \dots, A_k^\top \rangle \cdot \mathcal{C}^*$ is contained in a closed halfspace
if and only if $c_1, \dots, c_n$ all have the same sign and $A_1, \dots, A_k$ are all positive
rationals. -/
theorem containedInClosedHalfspace_setOrbit_dualCone_dim_one_iff {k n : ℕ} (hn : 0 < n)
    {A : Fin k → Matrix (Fin 1) (Fin 1) ℚ} (hInv : AreInvertible A)
    {c : Fin n → Fin 1 → ℚ} (hc : ∀ i, c i ≠ 0) :
    ContainedInClosedHalfspace
      (setOrbit (fun j ↦ (ratToRealMat (A j)).transpose)
        (dualCone (fun i ↦ ratToRealVec (c i)) : Set (Fin 1 → ℝ))) ↔
      HaveSameSign1D c ∧ ArePositiveScalars1D A := by
  let B : Fin k → Matrix (Fin 1) (Fin 1) ℝ := fun j ↦ (ratToRealMat (A j)).transpose
  let c_R : Fin n → Fin 1 → ℝ := fun i ↦ ratToRealVec (c i)
  have hc0_real : ∀ i : Fin n, (c i 0 : ℝ) ≠ 0 :=
    fun i ↦ Rat.cast_ne_zero.mpr (fin1_vec_ne_zero_iff.mp (hc i))
  rw [containedInClosedHalfspace_def]
  constructor
  · rintro ⟨v, hv_ne, hv_sub⟩
    have hv0 : v 0 ≠ 0 := fin1_vec_ne_zero_iff.mp hv_ne
    have hci_nonneg : ∀ i : Fin n, 0 ≤ v 0 * (c i 0 : ℝ) := fun i ↦ by
      have hdot := hv_sub (subset_setOrbit B _ (generator_mem_dualCone c_R i))
      rw [mem_closedHalfspace, fin1_dotProduct] at hdot
      simpa [c_R, ratToRealVec_apply] using hdot
    have hci_pos : ∀ i : Fin n, 0 < v 0 * (c i 0 : ℝ) := fun i ↦
      lt_of_le_of_ne (hci_nonneg i) (mul_ne_zero hv0 (hc0_real i)).symm
    have hsign : HaveSameSign1D c := by
      rcases lt_or_gt_of_ne hv0 with hv_neg | hv_pos
      · exact Or.inr fun i ↦
          Rat.cast_lt_zero.mp (neg_of_mul_pos_right (hci_pos i) (le_of_lt hv_neg))
      · exact Or.inl fun i ↦
          Rat.cast_pos.mp (pos_of_mul_pos_right (hci_pos i) (le_of_lt hv_pos))
    have hA_pos : ArePositiveScalars1D A := fun j ↦ by
      classical
      let i₀ : Fin n := ⟨0, hn⟩
      let w : Fin 1 → ℝ := (matrixProd B (Pi.single j 1)).mulVec (c_R i₀)
      have hdot : 0 ≤ v ⬝ᵥ w := (mem_closedHalfspace (v := v) (x := w)).mp
        (hv_sub (matrixProd_mulVec_mem_setOrbit B (generator_mem_dualCone c_R i₀) (Pi.single j 1)))
      have hw0 : w 0 = (A j 0 0 : ℝ) * (c i₀ 0 : ℝ) := by
        simp [w, B, c_R, matrixProd_single, fin1_mulVec_apply]
      rw [fin1_dotProduct, hw0] at hdot
      have hAj_nn : 0 ≤ (A j 0 0 : ℝ) := nonneg_of_mul_nonneg_left (by linarith) (hci_pos i₀)
      have hInv_j : IsUnit (A j) := (by rwa [areInvertible_def] at hInv : ∀ j, IsUnit (A j)) j
      exact lt_of_le_of_ne (Rat.cast_nonneg.mp hAj_nn) (fin1_isUnit_entry_ne_zero hInv_j).symm
    exact ⟨hsign, hA_pos⟩
  · rintro ⟨hsign, hA_pos⟩
    have hB_nonneg : ∀ j : Fin k, 0 ≤ B j 0 0 := fun j ↦ by
      simp only [B, Matrix.transpose_apply, ratToRealMat_apply]
      exact Rat.cast_nonneg.mpr (le_of_lt (hA_pos j))
    rcases hsign with hpos | hneg
    · refine ⟨fun _ ↦ 1, fin1_vec_ne_zero_iff.mpr one_ne_zero, ?_⟩
      intro w hw
      rw [mem_setOrbit] at hw
      obtain ⟨m, x, hx, rfl⟩ := hw
      rw [mem_closedHalfspace, fin1_dotProduct, one_mul, fin1_mulVec_apply]
      refine mul_nonneg (fin1_matrixProd_nonneg B hB_nonneg m) ?_
      obtain ⟨r, hr, rfl⟩ := mem_dualCone_iff.mp hx; rw [Finset.sum_apply]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, ratToRealVec_apply]
      exact mul_nonneg (hr i) (Rat.cast_nonneg.mpr (le_of_lt (hpos i)))
    · refine ⟨fun _ ↦ -1, fin1_vec_ne_zero_iff.mpr (neg_ne_zero.mpr one_ne_zero), ?_⟩
      intro w hw
      rw [mem_setOrbit] at hw
      obtain ⟨m, x, hx, rfl⟩ := hw
      rw [mem_closedHalfspace, fin1_dotProduct, neg_one_mul, Left.nonneg_neg_iff,
        fin1_mulVec_apply]
      refine mul_nonpos_of_nonneg_of_nonpos (fin1_matrixProd_nonneg B hB_nonneg m) ?_
      obtain ⟨r, hr, rfl⟩ := mem_dualCone_iff.mp hx; rw [Finset.sum_apply]
      refine Finset.sum_nonpos fun i _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, ratToRealVec_apply]
      exact mul_nonpos_of_nonneg_of_nonpos (hr i) (Rat.cast_nonpos.mpr (le_of_lt (hneg i)))

/-! ### Section 2: Invariant Subspace $W$ and Iterative Stabilization -/

/-- The linear subspace
$W = \mathbf{lin}(\langle A_1^\top, \dots, A_k^\top \rangle \cdot w) \le \mathbb{R}^d$ spanned by
the transposed orbit of $w \in \mathbb{R}^d$. -/
def orbitSubspace {d k : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ) :
    Submodule ℝ (Fin d → ℝ) := linSpan (vectorOrbit (fun j ↦ (A j).transpose) w)

theorem orbitSubspace_def {d k : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ) :
    orbitSubspace A w = linSpan (vectorOrbit (fun j ↦ (A j).transpose) w) := by rfl

/-- The generating vector $w$ belongs to `orbitSubspace A w`. -/
theorem self_mem_orbitSubspace {d k : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ) :
    w ∈ orbitSubspace A w := subset_linSpan _ (self_mem_vectorOrbit (fun j ↦ (A j).transpose) w)

/-- For any exponent tuple $m \in \mathbb{N}^k$,
$((A_1^\top)^{m_1} \cdots (A_k^\top)^{m_k}) w$ belongs to `orbitSubspace A w`. -/
theorem matrixProd_transpose_mulVec_mem_orbitSubspace {d k : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ) (m : Fin k → ℕ) :
    (matrixProd (fun j ↦ (A j).transpose) m).mulVec w ∈ orbitSubspace A w :=
  subset_linSpan _ (matrixProd_mulVec_mem_vectorOrbit (fun j ↦ (A j).transpose) w m)

/-- One step of the invariant subspace enlargement
$U \mapsto U + A_1^\top U + \dots + A_k^\top U$. -/
def stepSubspace {d k : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℝ)
    (U : Submodule ℝ (Fin d → ℝ)) : Submodule ℝ (Fin d → ℝ) :=
  U ⊔ ⨆ j : Fin k, U.map (Matrix.toLin' (A j).transpose)

theorem stepSubspace_def {d k : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℝ)
    (U : Submodule ℝ (Fin d → ℝ)) :
    stepSubspace A U = U ⊔ ⨆ j : Fin k, U.map (Matrix.toLin' (A j).transpose) := by rfl

/-- Every subspace $U$ is contained in `stepSubspace A U`. -/
theorem le_stepSubspace {d k : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℝ)
    (U : Submodule ℝ (Fin d → ℝ)) : U ≤ stepSubspace A U := le_sup_left

/-- For every $j$, the image $A_j^\top U$ is contained in `stepSubspace A U`. -/
theorem map_transpose_le_stepSubspace {d k : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℝ)
    (U : Submodule ℝ (Fin d → ℝ)) (j : Fin k) :
    U.map (Matrix.toLin' (A j).transpose) ≤ stepSubspace A U :=
  le_sup_of_le_right (le_iSup (fun i : Fin k ↦ U.map (Matrix.toLin' (A i).transpose)) j)

/-- `stepSubspace A` is monotone with respect to subspace inclusion. -/
theorem stepSubspace_mono {d k : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℝ)
    {U₁ U₂ : Submodule ℝ (Fin d → ℝ)} (h : U₁ ≤ U₂) : stepSubspace A U₁ ≤ stepSubspace A U₂ :=
  sup_le_sup h (iSup_mono fun _ ↦ Submodule.map_mono h)

/-- The iterative sequence of subspaces $W_0 = \mathbb{R} w$,
$W_{t+1} = W_t + A_1^\top W_t + \dots + A_k^\top W_t$ converging to `orbitSubspace A w`. -/
def iterOrbitSubspace {d k : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ) :
    ℕ → Submodule ℝ (Fin d → ℝ)
  | 0 => Submodule.span ℝ {w}
  | t + 1 => stepSubspace A (iterOrbitSubspace A w t)

@[simp]
theorem iterOrbitSubspace_zero {d k : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ) :
    iterOrbitSubspace A w 0 = Submodule.span ℝ {w} := by rfl

@[simp]
theorem iterOrbitSubspace_succ {d k : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ)
    (t : ℕ) : iterOrbitSubspace A w (t + 1) = stepSubspace A (iterOrbitSubspace A w t) := by rfl

/-- The iterative subspace sequence `iterOrbitSubspace A w` is monotone increasing. -/
theorem iterOrbitSubspace_mono {d k : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ) :
    Monotone (iterOrbitSubspace A w) :=
  monotone_nat_of_le_succ fun t ↦ le_stepSubspace A (iterOrbitSubspace A w t)

/-- The generating vector $w$ belongs to `iterOrbitSubspace A w t` for every step $t$. -/
theorem self_mem_iterOrbitSubspace {d k : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℝ)
    (w : Fin d → ℝ) (t : ℕ) : w ∈ iterOrbitSubspace A w t :=
  iterOrbitSubspace_mono A w (Nat.zero_le t) (Submodule.subset_span (Set.mem_singleton w))

/-- Under mutual commutativity of $A_1, \dots, A_k$, the orbit subspace
$W = \mathbf{lin}(\langle A_1^\top, \dots, A_k^\top \rangle \cdot w)$ is invariant under each
$A_j^\top$. -/
theorem AreCommuting.orbitSubspace_invariant {d k : ℕ}
    {A : Fin k → Matrix (Fin d) (Fin d) ℝ} (hA : AreCommuting A)
    (w : Fin d → ℝ) (j : Fin k) :
    (orbitSubspace A w).map (Matrix.toLin' (A j).transpose) ≤ orbitSubspace A w := by
  classical
  rw [orbitSubspace_def, linSpan_def, Submodule.map_span_le]
  intro u hu
  rw [mem_vectorOrbit] at hu
  obtain ⟨m, rfl⟩ := hu
  rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec]
  let B : Fin k → Matrix (Fin d) (Fin d) ℝ := fun l ↦ (A l).transpose
  have hcomm : B j * matrixProd B m = matrixProd B (m + Pi.single j 1) := by
    rw [hA.transpose.matrixProd_add, matrixProd_single, pow_one,
      (hA.transpose.commute_matrixProd m j).eq]
  rw [← linSpan_def, ← orbitSubspace_def]
  change (B j * matrixProd B m).mulVec w ∈ orbitSubspace A w
  rw [hcomm]; exact matrixProd_transpose_mulVec_mem_orbitSubspace A w (m + Pi.single j 1)

/-- Under mutual commutativity of $A_1, \dots, A_k$, `orbitSubspace A w` is a fixed point of
`stepSubspace A`. -/
theorem AreCommuting.stepSubspace_orbitSubspace_eq {d k : ℕ}
    {A : Fin k → Matrix (Fin d) (Fin d) ℝ} (hA : AreCommuting A) (w : Fin d → ℝ) :
    stepSubspace A (orbitSubspace A w) = orbitSubspace A w :=
  le_antisymm (sup_le le_rfl (iSup_le fun j ↦ hA.orbitSubspace_invariant w j))
    (le_stepSubspace A (orbitSubspace A w))

/-- Under mutual commutativity of $A_1, \dots, A_k$, every iterate `iterOrbitSubspace A w t` is
contained in `orbitSubspace A w`. -/
theorem AreCommuting.iterOrbitSubspace_le_orbitSubspace {d k : ℕ}
    {A : Fin k → Matrix (Fin d) (Fin d) ℝ} (hA : AreCommuting A) (w : Fin d → ℝ) (t : ℕ) :
    iterOrbitSubspace A w t ≤ orbitSubspace A w := by
  induction t with
  | zero =>
    rw [iterOrbitSubspace_zero, Submodule.span_singleton_le_iff_mem]
    exact self_mem_orbitSubspace A w
  | succ t ih =>
    exact (stepSubspace_mono A ih).trans (le_of_eq (hA.stepSubspace_orbitSubspace_eq w))

private theorem pow_mulVec_mem_of_invariant {d : ℕ} {R : Type*} [CommSemiring R]
    {M : Matrix (Fin d) (Fin d) R} {U : Submodule R (Fin d → R)}
    (hM : ∀ u ∈ U, M.mulVec u ∈ U) (e : ℕ) {u : Fin d → R} (hu : u ∈ U) :
    (M ^ e).mulVec u ∈ U := by
  induction e with
  | zero => simpa using hu
  | succ e ih => rw [pow_succ', ← Matrix.mulVec_mulVec]; exact hM _ ih

private theorem list_prod_map_mulVec_mem_of_invariant {α : Type*} {d : ℕ} {R : Type*}
    [CommSemiring R] (l : List α) (f : α → Matrix (Fin d) (Fin d) R)
    {U : Submodule R (Fin d → R)} (hf : ∀ a ∈ l, ∀ u ∈ U, (f a).mulVec u ∈ U)
    {u : Fin d → R} (hu : u ∈ U) : (l.map f).prod.mulVec u ∈ U := by
  induction l with
  | nil => simpa using hu
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
    exact hf a List.mem_cons_self _ (ih fun b hb ↦ hf b (List.mem_cons_of_mem a hb))

private theorem orbitSubspace_le_of_mem_of_invariant {d k : ℕ}
    {A : Fin k → Matrix (Fin d) (Fin d) ℝ} {w : Fin d → ℝ} {U : Submodule ℝ (Fin d → ℝ)}
    (hw : w ∈ U) (hinv : ∀ j : Fin k, U.map (Matrix.toLin' (A j).transpose) ≤ U) :
    orbitSubspace A w ≤ U := by
  rw [orbitSubspace_def, linSpan_def, Submodule.span_le]
  intro u hu
  rw [mem_vectorOrbit] at hu
  obtain ⟨m, rfl⟩ := hu
  rw [SetLike.mem_coe, matrixProd_def]
  refine list_prod_map_mulVec_mem_of_invariant (List.finRange k)
    (fun j ↦ (A j).transpose ^ m j) (fun j _ u hu ↦ ?_) hw
  exact pow_mulVec_mem_of_invariant (fun v hv ↦ hinv j ⟨v, hv, rfl⟩) (m j) hu

/-- When `stepSubspace A (iterOrbitSubspace A w t) = iterOrbitSubspace A w t`, the iterative
process has stabilized at `orbitSubspace A w`. -/
theorem AreCommuting.iterOrbitSubspace_eq_orbitSubspace_of_stepSubspace_eq {d k : ℕ}
    {A : Fin k → Matrix (Fin d) (Fin d) ℝ} (hA : AreCommuting A) {w : Fin d → ℝ} {t : ℕ}
    (hfix : stepSubspace A (iterOrbitSubspace A w t) = iterOrbitSubspace A w t) :
    iterOrbitSubspace A w t = orbitSubspace A w :=
  le_antisymm (hA.iterOrbitSubspace_le_orbitSubspace w t)
    (orbitSubspace_le_of_mem_of_invariant (self_mem_iterOrbitSubspace A w t) fun j ↦
      (map_transpose_le_stepSubspace A (iterOrbitSubspace A w t) j).trans (le_of_eq hfix))

/-- If `iterOrbitSubspace A w s = orbitSubspace A w`, then `iterOrbitSubspace A w t =
orbitSubspace A w` for all $t \ge s$. -/
theorem AreCommuting.iterOrbitSubspace_eq_orbitSubspace_of_le {d k : ℕ}
    {A : Fin k → Matrix (Fin d) (Fin d) ℝ} (hA : AreCommuting A)
    {w : Fin d → ℝ} {s t : ℕ} (hst : s ≤ t) (hs : iterOrbitSubspace A w s = orbitSubspace A w) :
    iterOrbitSubspace A w t = orbitSubspace A w :=
  le_antisymm (hA.iterOrbitSubspace_le_orbitSubspace w t) (hs ▸ iterOrbitSubspace_mono A w hst)

/-- In $\mathbb{R}^d$, the iterative subspace sequence `iterOrbitSubspace A w` stabilizes at
`orbitSubspace A w` in at most $d$ steps. -/
theorem AreCommuting.iterOrbitSubspace_dim_eq_orbitSubspace {d k : ℕ}
    {A : Fin k → Matrix (Fin d) (Fin d) ℝ} (hA : AreCommuting A) (w : Fin d → ℝ) :
    iterOrbitSubspace A w d = orbitSubspace A w := by
  by_cases hw : w = 0
  · subst hw
    have h0 : iterOrbitSubspace A 0 0 = ⊥ := by simp
    have hfix0 : stepSubspace A (iterOrbitSubspace A 0 0) = iterOrbitSubspace A 0 0 := by
      rw [h0, stepSubspace_def, bot_sup_eq, iSup_eq_bot]; exact fun _ ↦ Submodule.map_bot _
    exact hA.iterOrbitSubspace_eq_orbitSubspace_of_le (Nat.zero_le d)
      (hA.iterOrbitSubspace_eq_orbitSubspace_of_stepSubspace_eq hfix0)
  · by_cases hex : ∃ s ≤ d, stepSubspace A (iterOrbitSubspace A w s) = iterOrbitSubspace A w s
    · obtain ⟨s, hsd, hfix⟩ := hex
      exact hA.iterOrbitSubspace_eq_orbitSubspace_of_le hsd
        (hA.iterOrbitSubspace_eq_orbitSubspace_of_stepSubspace_eq hfix)
    · push Not at hex
      have hfinrank : ∀ s ≤ d, s + 1 ≤ Module.finrank ℝ (iterOrbitSubspace A w s) := by
        intro s; induction s with
        | zero =>
          intro _
          have hne_bot : iterOrbitSubspace A w 0 ≠ ⊥ := fun hbot ↦
            hw ((Submodule.mem_bot ℝ).mp (hbot ▸ self_mem_iterOrbitSubspace A w 0))
          exact Nat.succ_le_of_lt
            (Nat.pos_of_ne_zero fun h0 ↦ hne_bot (Submodule.finrank_eq_zero.mp h0))
        | succ s ih =>
          intro hsd
          have hs_le : s ≤ d := Nat.le_of_succ_le hsd
          have hlt : iterOrbitSubspace A w s < iterOrbitSubspace A w (s + 1) :=
            lt_of_le_of_ne (le_stepSubspace A (iterOrbitSubspace A w s)) (hex s hs_le).symm
          exact Nat.succ_le_of_lt
            (lt_of_le_of_lt (ih hs_le) (Submodule.finrank_lt_finrank_of_lt hlt))
      have hd_le := hfinrank d le_rfl
      have hle_ambient := Submodule.finrank_le (iterOrbitSubspace A w d)
      rw [Module.finrank_fin_fun] at hle_ambient; omega

/-- If $w \ne 0$, then the orbit subspace `orbitSubspace A w` has dimension at least $1$. -/
theorem one_le_finrank_orbitSubspace {d k : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℝ) {w : Fin d → ℝ} (hw : w ≠ 0) :
    1 ≤ Module.finrank ℝ (orbitSubspace A w) := by
  have hne_bot : orbitSubspace A w ≠ ⊥ := fun hbot ↦
    hw ((Submodule.mem_bot ℝ).mp (hbot ▸ self_mem_orbitSubspace A w))
  exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦ hne_bot (Submodule.finrank_eq_zero.mp h0))

private theorem matrixProd_transpose_mulVec_mem_coneHull_setOrbit_dualCone {d k n : ℕ}
    {A : Fin k → Matrix (Fin d) (Fin d) ℝ} (hA : AreCommuting A)
    {c : Fin n → Fin d → ℝ} {u : Fin d → ℝ}
    (hu : u ∈ coneHull (setOrbit (fun j ↦ (A j).transpose) (dualCone c : Set (Fin d → ℝ))))
    (m : Fin k → ℕ) :
    (matrixProd (fun j ↦ (A j).transpose) m).mulVec u ∈
      coneHull (setOrbit (fun j ↦ (A j).transpose) (dualCone c : Set (Fin d → ℝ))) := by
  let B : Fin k → Matrix (Fin d) (Fin d) ℝ := fun j ↦ (A j).transpose
  let K : PointedCone ℝ (Fin d → ℝ) := coneHull (setOrbit B (dualCone c : Set (Fin d → ℝ)))
  let L : (Fin d → ℝ) →ₗ[Nonneg ℝ] (Fin d → ℝ) :=
    (Matrix.toLin' (matrixProd B m)).restrictScalars (Nonneg ℝ)
  rw [coneHull_def] at hu
  change u ∈ Submodule.comap L K
  refine Submodule.span_le.mpr ?_ hu
  intro v hv
  rw [mem_setOrbit] at hv
  obtain ⟨m', x, hx, rfl⟩ := hv
  rw [SetLike.mem_coe, Submodule.mem_comap]
  change (matrixProd B m).mulVec ((matrixProd B m').mulVec x) ∈ K
  rw [Matrix.mulVec_mulVec, ← hA.transpose.matrixProd_add]
  exact subset_coneHull _ (matrixProd_mulVec_mem_setOrbit B hx (m + m'))

/-- Under mutual commutativity of $A_1, \dots, A_k$, if both $w$ and $-w$ lie in
$\mathbf{cone}(\langle A_1^\top, \dots, A_k^\top \rangle \cdot \mathcal{C}^*)$, then the entire
invariant subspace $W = \mathbf{lin}(\langle A_1^\top, \dots, A_k^\top \rangle \cdot w)$ is
contained in $\mathbf{cone}(\langle A_1^\top, \dots, A_k^\top \rangle \cdot \mathcal{C}^*)$. -/
theorem AreCommuting.orbitSubspace_subset_coneHull_setOrbit_dualCone {d k n : ℕ}
    {A : Fin k → Matrix (Fin d) (Fin d) ℝ} (hA : AreCommuting A)
    {c : Fin n → Fin d → ℝ} {w : Fin d → ℝ}
    (hw_pos : w ∈ coneHull (setOrbit (fun j ↦ (A j).transpose) (dualCone c : Set (Fin d → ℝ))))
    (hw_neg : -w ∈ coneHull (setOrbit (fun j ↦ (A j).transpose) (dualCone c : Set (Fin d → ℝ)))) :
    (orbitSubspace A w : Set (Fin d → ℝ)) ⊆
      (coneHull (setOrbit (fun j ↦ (A j).transpose) (dualCone c : Set (Fin d → ℝ))) :
        Set (Fin d → ℝ)) := by
  let K : PointedCone ℝ (Fin d → ℝ) :=
    coneHull (setOrbit (fun j ↦ (A j).transpose) (dualCone c : Set (Fin d → ℝ)))
  let V_K : Submodule ℝ (Fin d → ℝ) :=
    { carrier := {u : Fin d → ℝ | u ∈ K ∧ -u ∈ K}
      add_mem' := fun ⟨hu₁, hu₂⟩ ⟨hv₁, hv₂⟩ ↦
        ⟨K.add_mem hu₁ hv₁, by rw [neg_add]; exact K.add_mem hu₂ hv₂⟩
      zero_mem' := ⟨K.zero_mem, by simp⟩
      smul_mem' := by
        rintro r u ⟨hu₁, hu₂⟩
        rcases le_or_gt 0 r with hr | hr
        · exact ⟨PointedCone.smul_mem K hr hu₁,
            by rw [← smul_neg]; exact PointedCone.smul_mem K hr hu₂⟩
        · have hnr : 0 ≤ -r := neg_nonneg.mpr (le_of_lt hr)
          have h1 : r • u = (-r) • (-u) := by rw [smul_neg, neg_smul, neg_neg]
          have h2 : -(r • u) = (-r) • u := by rw [neg_smul]
          exact ⟨h1 ▸ PointedCone.smul_mem K hnr hu₂, h2 ▸ PointedCone.smul_mem K hnr hu₁⟩ }
  have hle : orbitSubspace A w ≤ V_K := by
    rw [orbitSubspace_def, linSpan_def, Submodule.span_le]
    intro u hu
    rw [mem_vectorOrbit] at hu
    obtain ⟨m, rfl⟩ := hu
    refine ⟨matrixProd_transpose_mulVec_mem_coneHull_setOrbit_dualCone hA hw_pos m, ?_⟩
    rw [← Matrix.mulVec_neg]
    exact matrixProd_transpose_mulVec_mem_coneHull_setOrbit_dualCone hA hw_neg m
  exact fun u hu ↦ (hle hu).1

/-! ### Section 3: Abstract Quotient Dimension-Reduction Equivalence -/

private theorem intertwine_pow {d d' : ℕ} {R : Type*} [CommSemiring R]
    {M : Matrix (Fin d) (Fin d) R} {N : Matrix (Fin d') (Fin d') R}
    {π : (Fin d → R) →ₗ[R] (Fin d' → R)}
    (hMN : ∀ x : Fin d → R, π (M.mulVec x) = N.mulVec (π x))
    (e : ℕ) (x : Fin d → R) : π ((M ^ e).mulVec x) = (N ^ e).mulVec (π x) := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, hMN, ih, Matrix.mulVec_mulVec]

private theorem intertwine_list_prod_map {α : Type*} {d d' : ℕ} {R : Type*} [CommSemiring R]
    (l : List α) (f : α → Matrix (Fin d) (Fin d) R) (g : α → Matrix (Fin d') (Fin d') R)
    {π : (Fin d → R) →ₗ[R] (Fin d' → R)}
    (hfg : ∀ a ∈ l, ∀ x : Fin d → R, π ((f a).mulVec x) = (g a).mulVec (π x))
    (x : Fin d → R) : π ((l.map f).prod.mulVec x) = (l.map g).prod.mulVec (π x) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
    rw [hfg a List.mem_cons_self, ih fun b hb ↦ hfg b (List.mem_cons_of_mem a hb)]

/-- If a linear map $\pi : R^d \to R^{d'}$ intertwines $(A_j^\top)_{j=1}^k$ with
$(B_j)_{j=1}^k$, then $\pi$ intertwines every matrix power product
`matrixProd (fun j ↦ (A j).transpose) m` with `matrixProd B m`. -/
theorem intertwine_matrixProd {d d' k : ℕ} {R : Type*} [CommSemiring R]
    {A : Fin k → Matrix (Fin d) (Fin d) R} {B : Fin k → Matrix (Fin d') (Fin d') R}
    {π : (Fin d → R) →ₗ[R] (Fin d' → R)}
    (hπB : ∀ (j : Fin k) (x : Fin d → R), π (((A j).transpose).mulVec x) = (B j).mulVec (π x))
    (m : Fin k → ℕ) (x : Fin d → R) :
    π ((matrixProd (fun j ↦ (A j).transpose) m).mulVec x) = (matrixProd B m).mulVec (π x) := by
  rw [matrixProd_def, matrixProd_def]
  exact intertwine_list_prod_map (List.finRange k)
    (fun j ↦ (A j).transpose ^ m j) (fun j ↦ B j ^ m j)
    (fun j _ ↦ intertwine_pow (hπB j) (m j)) x

/-- The image of the dual cone $\mathcal{C}^* = \mathbf{cone}(c_1, \dots, c_n)$ under an
$\mathbb{R}$-linear map $\pi : \mathbb{R}^d \to \mathbb{R}^{d'}$ is the dual cone generated by
$\pi(c_1), \dots, \pi(c_n)$. -/
theorem image_dualCone_eq {d d' n : ℕ}
    (π : (Fin d → ℝ) →ₗ[ℝ] (Fin d' → ℝ)) (c : Fin n → Fin d → ℝ) :
    π '' (dualCone c : Set (Fin d → ℝ)) = (dualCone (fun i ↦ π (c i)) : Set (Fin d' → ℝ)) := by
  ext y; simp only [Set.mem_image, SetLike.mem_coe, mem_dualCone_iff]
  constructor
  · rintro ⟨x, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨r, hr, by rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ LinearMap.map_smul π _ _⟩
  · rintro ⟨r, hr, rfl⟩
    refine ⟨∑ i, r i • c i, ⟨r, hr, rfl⟩, ?_⟩
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ LinearMap.map_smul π _ _

/-- If $\pi : \mathbb{R}^d \to \mathbb{R}^{d'}$ intertwines $(A_j^\top)_{j=1}^k$ with
$(B_j)_{j=1}^k$, then
$\pi(\langle A_1^\top, \dots, A_k^\top \rangle \cdot \mathcal{C}^*) =
\langle B_1, \dots, B_k \rangle \cdot \pi(\mathcal{C}^*)$. -/
theorem image_setOrbit_dualCone_eq {d d' k n : ℕ}
    {A : Fin k → Matrix (Fin d) (Fin d) ℝ} {B : Fin k → Matrix (Fin d') (Fin d') ℝ}
    {π : (Fin d → ℝ) →ₗ[ℝ] (Fin d' → ℝ)}
    (hπB : ∀ (j : Fin k) (x : Fin d → ℝ), π (((A j).transpose).mulVec x) = (B j).mulVec (π x))
    (c : Fin n → Fin d → ℝ) :
    π '' setOrbit (fun j ↦ (A j).transpose) (dualCone c : Set (Fin d → ℝ)) =
      setOrbit B (dualCone (fun i ↦ π (c i)) : Set (Fin d' → ℝ)) := by
  rw [← image_dualCone_eq π c]; ext y; simp only [Set.mem_image, mem_setOrbit]
  constructor
  · rintro ⟨w, ⟨m, x, hx, rfl⟩, rfl⟩
    exact ⟨m, π x, ⟨x, hx, rfl⟩, intertwine_matrixProd hπB m x⟩
  · rintro ⟨m, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨(matrixProd (fun j ↦ (A j).transpose) m).mulVec x, ⟨m, x, hx, rfl⟩,
      intertwine_matrixProd hπB m x⟩

/-- Any $\mathbb{R}$-linear map $\pi : \mathbb{R}^d \to \mathbb{R}^{d'}$ commutes with taking the
conical hull: $\pi(\mathbf{cone}(S)) = \mathbf{cone}(\pi(S))$. -/
theorem image_coneHull_eq_coneHull_image {d d' : ℕ}
    (π : (Fin d → ℝ) →ₗ[ℝ] (Fin d' → ℝ)) (S : Set (Fin d → ℝ)) :
    π '' (coneHull S : Set (Fin d → ℝ)) = (coneHull (π '' S) : Set (Fin d' → ℝ)) := by
  rw [coneHull_def, coneHull_def]
  let π_nn : (Fin d → ℝ) →ₗ[Nonneg ℝ] (Fin d' → ℝ) := π.restrictScalars (Nonneg ℝ)
  exact congrArg (SetLike.coe : PointedCone ℝ (Fin d' → ℝ) → Set (Fin d' → ℝ))
    (Submodule.map_span π_nn S)

/-- If $\pi : \mathbb{R}^d \to \mathbb{R}^{d'}$ is a surjective linear map whose kernel is
contained in $\mathbf{cone}(S)$, then $\mathbf{cone}(S) = \mathbb{R}^d$ if and only if
$\mathbf{cone}(\pi(S)) = \mathbb{R}^{d'}$. -/
theorem coneHull_eq_top_iff_of_ker_subset {d d' : ℕ}
    {π : (Fin d → ℝ) →ₗ[ℝ] (Fin d' → ℝ)} (hπ_surj : Function.Surjective π) {S : Set (Fin d → ℝ)}
    (hker : (LinearMap.ker π : Set (Fin d → ℝ)) ⊆ (coneHull S : Set (Fin d → ℝ))) :
    coneHull S = ⊤ ↔ coneHull (π '' S) = ⊤ := by
  constructor
  · intro htop; ext y; simp only [Submodule.mem_top, iff_true]
    obtain ⟨x, rfl⟩ := hπ_surj y
    have hmem : π x ∈ π '' (coneHull S : Set (Fin d → ℝ)) := ⟨x, by rw [htop]; trivial, rfl⟩
    rwa [image_coneHull_eq_coneHull_image] at hmem
  · intro htop; ext v; simp only [Submodule.mem_top, iff_true]
    have hπv : π v ∈ (coneHull (π '' S) : Set (Fin d' → ℝ)) := by rw [htop]; trivial
    rw [← image_coneHull_eq_coneHull_image] at hπv
    obtain ⟨v', hv', hπv'⟩ := hπv
    have hv''_ker : v - v' ∈ LinearMap.ker π := by rw [LinearMap.mem_ker, map_sub, hπv', sub_self]
    rw [(add_sub_cancel v' v).symm]; exact (coneHull S).add_mem hv' (hker hv''_ker)

/-- For $d > 0$, if $\pi : \mathbb{R}^d \to \mathbb{R}^{d'}$ is a surjective linear map whose
kernel is contained in $\mathbf{cone}(S)$, then $S$ is contained in a closed halfspace of
$\mathbb{R}^d$ if and only if $\pi(S)$ is contained in a closed halfspace of
$\mathbb{R}^{d'}$. -/
theorem containedInClosedHalfspace_iff_of_ker_subset {d d' : ℕ} (hd : 0 < d)
    {π : (Fin d → ℝ) →ₗ[ℝ] (Fin d' → ℝ)} (hπ_surj : Function.Surjective π)
    {S : Set (Fin d → ℝ)}
    (hker : (LinearMap.ker π : Set (Fin d → ℝ)) ⊆ (coneHull S : Set (Fin d → ℝ))) :
    ContainedInClosedHalfspace S ↔ ContainedInClosedHalfspace (π '' S) := by
  by_cases hd' : 0 < d'
  · rw [containedInClosedHalfspace_iff_coneHull_ne_top hd S,
      containedInClosedHalfspace_iff_coneHull_ne_top hd' (π '' S), not_iff_not]
    exact coneHull_eq_top_iff_of_ker_subset hπ_surj hker
  · have hd'0 : d' = 0 := Nat.eq_zero_of_not_pos hd'
    subst hd'0
    have htop' : coneHull (π '' S) = ⊤ := by
      ext y; simp only [Submodule.mem_top, iff_true]
      rw [Subsingleton.elim y 0]; exact (coneHull (π '' S)).zero_mem
    have htop : coneHull S = ⊤ := (coneHull_eq_top_iff_of_ker_subset hπ_surj hker).mpr htop'
    have hnotS : ¬ ContainedInClosedHalfspace S := by
      rw [containedInClosedHalfspace_iff_coneHull_ne_top hd S]; exact not_not.mpr htop
    have hnotπS : ¬ ContainedInClosedHalfspace (π '' S) := by
      rw [containedInClosedHalfspace_def]
      exact fun ⟨v, hv_ne, _⟩ ↦ hv_ne (Subsingleton.elim v 0)
    exact iff_of_false hnotS hnotπS

/-- For $d > 0$, if $\pi : \mathbb{R}^d \to \mathbb{R}^{d'}$ is a surjective linear map with
$\ker(\pi) \subseteq \mathbf{cone}(\langle A_1^\top, \dots, A_k^\top \rangle \cdot \mathcal{C}^*)$
that intertwines $(A_j^\top)_{j=1}^k$ with $(B_j)_{j=1}^k$, then
$\langle A_1^\top, \dots, A_k^\top \rangle \cdot \mathcal{C}^*$ is contained in a closed halfspace
of $\mathbb{R}^d$ if and only if $\langle B_1, \dots, B_k \rangle \cdot \pi(\mathcal{C}^*)$ is
contained in a closed halfspace of $\mathbb{R}^{d'}$. -/
theorem containedInClosedHalfspace_setOrbit_dualCone_iff_quotient {d d' k n : ℕ} (hd : 0 < d)
    {A : Fin k → Matrix (Fin d) (Fin d) ℝ} {B : Fin k → Matrix (Fin d') (Fin d') ℝ}
    {π : (Fin d → ℝ) →ₗ[ℝ] (Fin d' → ℝ)} (hπ_surj : Function.Surjective π)
    (hπB : ∀ (j : Fin k) (x : Fin d → ℝ), π (((A j).transpose).mulVec x) = (B j).mulVec (π x))
    {c : Fin n → Fin d → ℝ}
    (hker : (LinearMap.ker π : Set (Fin d → ℝ)) ⊆
      (coneHull (setOrbit (fun j ↦ (A j).transpose) (dualCone c : Set (Fin d → ℝ))) :
        Set (Fin d → ℝ))) :
    ContainedInClosedHalfspace
      (setOrbit (fun j ↦ (A j).transpose) (dualCone c : Set (Fin d → ℝ))) ↔
    ContainedInClosedHalfspace
      (setOrbit B (dualCone (fun i ↦ π (c i)) : Set (Fin d' → ℝ))) := by
  rw [containedInClosedHalfspace_iff_of_ker_subset hd hπ_surj hker,
    image_setOrbit_dualCone_eq hπB c]

/-! ### Section 4: Computable Rational Quotient Realization -/

/-- The rational orbit
$\langle A_1, \dots, A_k \rangle \cdot w =
\{A_1^{m_1} \cdots A_k^{m_k} w \mid m \in \mathbb{N}^k\} \subseteq \mathbb{Q}^d$
of a rational vector $w \in \mathbb{Q}^d$. -/
def ratVectorOrbit {d k : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℚ) (w : Fin d → ℚ) :
    Set (Fin d → ℚ) := {u | ∃ m : Fin k → ℕ, u = (matrixProd A m).mulVec w}

theorem ratVectorOrbit_def {d k : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℚ) (w : Fin d → ℚ) :
    ratVectorOrbit A w = {u | ∃ m : Fin k → ℕ, u = (matrixProd A m).mulVec w} := by rfl

@[simp, grind =]
theorem mem_ratVectorOrbit {d k : ℕ} {A : Fin k → Matrix (Fin d) (Fin d) ℚ} {w u : Fin d → ℚ} :
    u ∈ ratVectorOrbit A w ↔ ∃ m : Fin k → ℕ, u = (matrixProd A m).mulVec w := by rfl

/-- The rational invariant subspace
$W_{\mathbb{Q}} = \mathbf{lin}_{\mathbb{Q}}(\langle A_1^\top, \dots, A_k^\top \rangle \cdot w)
\le \mathbb{Q}^d$ spanned by the transposed orbit of $w \in \mathbb{Q}^d$. -/
def ratOrbitSubspace {d k : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℚ) (w : Fin d → ℚ) :
    Submodule ℚ (Fin d → ℚ) := Submodule.span ℚ (ratVectorOrbit (fun j ↦ (A j).transpose) w)

theorem ratOrbitSubspace_def {d k : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℚ) (w : Fin d → ℚ) :
    ratOrbitSubspace A w = Submodule.span ℚ (ratVectorOrbit (fun j ↦ (A j).transpose) w) := by rfl

/-- The generating rational vector $w$ belongs to `ratOrbitSubspace A w`. -/
theorem self_mem_ratOrbitSubspace {d k : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℚ) (w : Fin d → ℚ) :
    w ∈ ratOrbitSubspace A w := Submodule.subset_span ⟨0, by simp⟩

/-- Under mutual commutativity of $A_1, \dots, A_k \in \mathbb{Q}^{d \times d}$, the rational orbit
subspace `ratOrbitSubspace A w` is invariant under each $A_j^\top$. -/
theorem AreCommuting.ratOrbitSubspace_invariant {d k : ℕ}
    {A : Fin k → Matrix (Fin d) (Fin d) ℚ} (hA : AreCommuting A)
    (w : Fin d → ℚ) (j : Fin k) :
    (ratOrbitSubspace A w).map (Matrix.toLin' (A j).transpose) ≤ ratOrbitSubspace A w := by
  classical
  rw [ratOrbitSubspace_def, Submodule.map_span_le]
  rintro _ ⟨m, rfl⟩
  rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec]
  let B : Fin k → Matrix (Fin d) (Fin d) ℚ := fun l ↦ (A l).transpose
  have hcomm : B j * matrixProd B m = matrixProd B (m + Pi.single j 1) := by
    rw [hA.transpose.matrixProd_add, matrixProd_single, pow_one,
      (hA.transpose.commute_matrixProd m j).eq]
  change (B j * matrixProd B m).mulVec w ∈ ratOrbitSubspace A w
  rw [hcomm]; exact Submodule.subset_span ⟨m + Pi.single j 1, rfl⟩

/-- When $w \ne 0$, the rational orbit subspace `ratOrbitSubspace A w` has dimension at
least $1$. -/
theorem one_le_finrank_ratOrbitSubspace {d k : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℚ) {w : Fin d → ℚ} (hw : w ≠ 0) :
    1 ≤ Module.finrank ℚ (ratOrbitSubspace A w) := by
  have hne_bot : ratOrbitSubspace A w ≠ ⊥ := fun hbot ↦
    hw ((Submodule.mem_bot ℚ).mp (hbot ▸ self_mem_ratOrbitSubspace A w))
  exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦ hne_bot (Submodule.finrank_eq_zero.mp h0))

/-! #### Private computable list-matrix primitives and Cayley--Hamilton spanning -/

private abbrev RatMat := List (List ℚ)

private def listMatEntry (M : RatMat) (i j : ℕ) : ℚ := (M.getD i []).getD j 0

private def listMatTranspose (m n : ℕ) (A : RatMat) : RatMat :=
  (List.range n).map fun j ↦ (List.range m).map fun i ↦ listMatEntry A i j

private def listMatMulVec (d : ℕ) (M : RatMat) (v : List ℚ) : List ℚ :=
  (List.range d).map fun i ↦
    ((List.range d).map fun j ↦ listMatEntry M i j * v.getD j 0).sum

private def listMatPowMulVec (d : ℕ) (M : RatMat) : ℕ → List ℚ → List ℚ
  | 0, v => v
  | e + 1, v => listMatMulVec d M (listMatPowMulVec d M e v)

private def stepMatVecs (d : ℕ) (M : RatMat) (vs : List (List ℚ)) : List (List ℚ) :=
  (vs.map fun v ↦ (List.range d).map fun e ↦ listMatPowMulVec d M e v).flatten

private theorem list_sum_map_range {A : Type*} [AddCommMonoid A] (n : ℕ) (f : ℕ → A) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
    simp

private theorem matOfLists_listMatTranspose (m n : ℕ) (A : RatMat) :
    Matrix.matOfLists n m (listMatTranspose m n A) = (Matrix.matOfLists m n A)ᵀ := by
  ext j i
  simp [listMatTranspose, List.getD_eq_getElem?_getD, listMatEntry]

private theorem vecOfList_listMatMulVec (d : ℕ) (M : RatMat) (v : List ℚ) :
    Matrix.vecOfList d (listMatMulVec d M v) =
      (Matrix.matOfLists d d M).mulVec (Matrix.vecOfList d v) := by
  ext i
  simp [listMatMulVec, Matrix.mulVec, dotProduct, list_sum_map_range, listMatEntry,
    List.getD_eq_getElem?_getD]

private theorem vecOfList_listMatPowMulVec (d : ℕ) (M : RatMat) (e : ℕ) (v : List ℚ) :
    Matrix.vecOfList d (listMatPowMulVec d M e v) =
      (Matrix.matOfLists d d M ^ e).mulVec (Matrix.vecOfList d v) := by
  induction e with
  | zero => simp [listMatPowMulVec]
  | succ e ih =>
    rw [listMatPowMulVec, vecOfList_listMatMulVec, ih, pow_succ', Matrix.mulVec_mulVec]

private theorem mem_stepMatVecs_iff (d : ℕ) (M : RatMat) (vs : List (List ℚ)) (u : List ℚ) :
    u ∈ stepMatVecs d M vs ↔ ∃ v ∈ vs, ∃ e < d, u = listMatPowMulVec d M e v := by
  simp only [stepMatVecs, List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, hu⟩
    rw [List.mem_map] at hu
    obtain ⟨e, he, rfl⟩ := hu
    exact ⟨v, hv, e, List.mem_range.mp he, rfl⟩
  · rintro ⟨v, hv, e, he, rfl⟩
    exact ⟨(List.range d).map fun r ↦ listMatPowMulVec d M r v, ⟨v, hv, rfl⟩,
      List.mem_map.mpr ⟨e, List.mem_range.mpr he, rfl⟩⟩

private theorem computable_list_foldl {α β σ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → σ} {h : α → σ × β → σ}
    (hf : Computable f) (hg : Computable g) (hh : Computable₂ h) :
    Computable fun a ↦ (f a).foldl (fun s b ↦ h a (s, b)) (g a) := by
  have hstep := Computable.option_casesOn (α := α × (ℕ × σ))
    (Computable.list_getElem?.comp (hf.comp Computable.fst) (Computable.fst.comp Computable.snd))
    (Computable.snd.comp Computable.snd)
    (hh.comp (Computable.fst.comp Computable.fst)
      ((Computable.snd.comp (Computable.snd.comp Computable.fst)).pair Computable.snd)).to₂
  have hrec := Computable.nat_rec (α := α × ℕ) Computable.snd (hg.comp Computable.fst)
    (hstep.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂
  refine (hrec.comp (Computable.id.pair (Computable.list_length.comp hf))).of_eq fun a ↦ ?_
  suffices ∀ k : ℕ,
      Nat.rec (g a) (fun k acc ↦ Option.casesOn (f a)[k]? acc fun b ↦ h a (acc, b)) k =
      ((f a).take k).foldl (fun s b ↦ h a (s, b)) (g a) by simpa using this (f a).length
  intro k; induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only; rw [ih]
    by_cases hk : k < (f a).length
    · rw [List.getElem?_eq_getElem hk, List.take_succ_eq_append_getElem hk, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
    · have hle : (f a).length ≤ k := not_lt.mp hk
      rw [List.getElem?_eq_none hle, List.take_of_length_le hle,
        List.take_of_length_le (hle.trans (Nat.le_succ k))]

private theorem computable_listMatEntry {α : Type*} [Primcodable α] {M : α → RatMat}
    {i j : α → ℕ} (hM : Computable M) (hi : Computable i) (hj : Computable j) :
    Computable fun a ↦ listMatEntry (M a) (i a) (j a) :=
  (Primrec.list_getD (0 : ℚ)).to_comp.comp
    ((Primrec.list_getD ([] : List ℚ)).to_comp.comp hM hi) hj

private theorem computable_listMatTranspose_aux :
    Computable fun q : (ℕ × ℕ) × RatMat ↦ listMatTranspose q.1.1 q.1.2 q.2 := by
  have hentry : Computable₂ fun (s : ((ℕ × ℕ) × RatMat) × ℕ) (i : ℕ) ↦
      listMatEntry s.1.2 i s.2 :=
    Computable₂.mk <| computable_listMatEntry
      (Computable.snd.comp (Computable.fst.comp Computable.fst))
      Computable.snd (Computable.snd.comp Computable.fst)
  have hrow : Computable₂ fun (q : (ℕ × ℕ) × RatMat) (j : ℕ) ↦
      (List.range q.1.1).map fun i ↦ listMatEntry q.2 i j :=
    Computable₂.mk <| Computable.list_map
      (Primrec.list_range.to_comp.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
      hentry
  exact (Computable.list_map
    (Primrec.list_range.to_comp.comp (Computable.snd.comp Computable.fst)) hrow).of_eq fun _ ↦ rfl

private theorem computable_listMatTranspose {α : Type*} [Primcodable α] {m n : α → ℕ}
    {A : α → RatMat} (hm : Computable m) (hn : Computable n) (hA : Computable A) :
    Computable fun a ↦ listMatTranspose (m a) (n a) (A a) :=
  (computable_listMatTranspose_aux.comp ((hm.pair hn).pair hA)).of_eq fun _ ↦ rfl

private abbrev MulVecArgs := ℕ × RatMat × List ℚ

private theorem computable_listMatMulVec_aux :
    Computable fun q : MulVecArgs ↦ listMatMulVec q.1 q.2.1 q.2.2 := by
  have hd : Computable fun q : MulVecArgs ↦ q.1 := Computable.fst
  have hM : Computable fun q : MulVecArgs ↦ q.2.1 := Computable.fst.comp Computable.snd
  have hv : Computable fun q : MulVecArgs ↦ q.2.2 := Computable.snd.comp Computable.snd
  have hterm : Computable₂ fun (s : MulVecArgs × ℕ) (j : ℕ) ↦
      listMatEntry s.1.2.1 s.2 j * s.1.2.2.getD j 0 :=
    Computable₂.mk <|
      (computable_listMatEntry (hM.comp (Computable.fst.comp Computable.fst))
        (Computable.snd.comp Computable.fst) Computable.snd).mul
      ((Primrec.list_getD (0 : ℚ)).to_comp.comp
        (hv.comp (Computable.fst.comp Computable.fst)) Computable.snd)
  have hentry : Computable₂ fun (q : MulVecArgs) (i : ℕ) ↦
      ((List.range q.1).map fun j ↦ listMatEntry q.2.1 i j * q.2.2.getD j 0).sum :=
    Computable₂.mk <| Computable.list_sum <| Computable.list_map
      (Primrec.list_range.to_comp.comp (hd.comp Computable.fst)) hterm
  exact (Computable.list_map (Primrec.list_range.to_comp.comp hd) hentry).of_eq fun _ ↦ rfl

private theorem computable_listMatMulVec {α : Type*} [Primcodable α]
    {d : α → ℕ} {M : α → RatMat} {v : α → List ℚ}
    (hd : Computable d) (hM : Computable M) (hv : Computable v) :
    Computable fun a ↦ listMatMulVec (d a) (M a) (v a) :=
  (computable_listMatMulVec_aux.comp (hd.pair (hM.pair hv))).of_eq fun _ ↦ rfl

private abbrev PowArgs := MulVecArgs × ℕ

private theorem computable_listMatPowMulVec_aux :
    Computable fun q : PowArgs ↦ listMatPowMulVec q.1.1 q.1.2.1 q.2 q.1.2.2 := by
  have he : Computable fun q : PowArgs ↦ q.2 := Computable.snd
  have hv : Computable fun q : PowArgs ↦ q.1.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hstep : Computable₂ fun (q : PowArgs) (p : ℕ × List ℚ) ↦
      listMatMulVec q.1.1 q.1.2.1 p.2 :=
    Computable₂.mk <| computable_listMatMulVec
      (Computable.fst.comp (Computable.fst.comp Computable.fst))
      (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
      (Computable.snd.comp Computable.snd)
  refine (Computable.nat_rec he hv hstep).of_eq ?_
  rintro ⟨⟨d, M, v⟩, e⟩
  induction e with
  | zero => rfl
  | succ e ih => exact congrArg (listMatMulVec d M) ih

private theorem computable_listMatPowMulVec {α : Type*} [Primcodable α]
    {d : α → ℕ} {M : α → RatMat} {e : α → ℕ} {v : α → List ℚ}
    (hd : Computable d) (hM : Computable M) (he : Computable e) (hv : Computable v) :
    Computable fun a ↦ listMatPowMulVec (d a) (M a) (e a) (v a) :=
  (computable_listMatPowMulVec_aux.comp ((hd.pair (hM.pair hv)).pair he)).of_eq fun _ ↦ rfl

private abbrev StepArgs := ℕ × RatMat × List (List ℚ)

private theorem computable_stepMatVecs_aux :
    Computable fun q : StepArgs ↦ stepMatVecs q.1 q.2.1 q.2.2 := by
  have hd : Computable fun q : StepArgs ↦ q.1 := Computable.fst
  have hM : Computable fun q : StepArgs ↦ q.2.1 := Computable.fst.comp Computable.snd
  have hvs : Computable fun q : StepArgs ↦ q.2.2 := Computable.snd.comp Computable.snd
  have hpow : Computable₂ fun (s : StepArgs × List ℚ) (e : ℕ) ↦
      listMatPowMulVec s.1.1 s.1.2.1 e s.2 :=
    Computable₂.mk <| computable_listMatPowMulVec
      (hd.comp (Computable.fst.comp Computable.fst))
      (hM.comp (Computable.fst.comp Computable.fst))
      Computable.snd
      (Computable.snd.comp Computable.fst)
  have hrow : Computable₂ fun (q : StepArgs) (v : List ℚ) ↦
      (List.range q.1).map fun e ↦ listMatPowMulVec q.1 q.2.1 e v :=
    Computable₂.mk <| Computable.list_map
      (Primrec.list_range.to_comp.comp (hd.comp Computable.fst)) hpow
  exact (Primrec.list_flatten.to_comp.comp (Computable.list_map hvs hrow)).of_eq fun _ ↦ rfl

private theorem computable_stepMatVecs {α : Type*} [Primcodable α]
    {d : α → ℕ} {M : α → RatMat} {vs : α → List (List ℚ)}
    (hd : Computable d) (hM : Computable M) (hvs : Computable vs) :
    Computable fun a ↦ stepMatVecs (d a) (M a) (vs a) :=
  (computable_stepMatVecs_aux.comp (hd.pair (hM.pair hvs))).of_eq fun _ ↦ rfl

/-- Computably enumerate a finite list of rational vectors spanning `ratOrbitSubspace A w` via
bounded powers $0 \le e < d$ of each transposed matrix $A_j^\top$. -/
def ratOrbitSpanningLists (d : ℕ) (As : List (List (List ℚ))) (w : List ℚ) : List (List ℚ) :=
  As.reverse.foldl (fun vs M ↦ stepMatVecs d (listMatTranspose d d M) vs) [w]

private abbrev OrbitArgs := ℕ × List RatMat × List ℚ

/-- `ratOrbitSpanningLists` is a total computable function of `(d, As, w)`. -/
theorem computable_ratOrbitSpanningLists :
    Computable fun q : ℕ × List (List (List ℚ)) × List ℚ ↦
      ratOrbitSpanningLists q.1 q.2.1 q.2.2 := by
  have hd : Computable fun q : OrbitArgs ↦ q.1 := Computable.fst
  have hAs : Computable fun q : OrbitArgs ↦ q.2.1 := Computable.fst.comp Computable.snd
  have hw : Computable fun q : OrbitArgs ↦ q.2.2 := Computable.snd.comp Computable.snd
  have hstep : Computable₂ fun (q : OrbitArgs) (p : List (List ℚ) × RatMat) ↦
      stepMatVecs q.1 (listMatTranspose q.1 q.1 p.2) p.1 :=
    Computable₂.mk <| computable_stepMatVecs
      (hd.comp Computable.fst)
      (computable_listMatTranspose (hd.comp Computable.fst) (hd.comp Computable.fst)
        (Computable.snd.comp Computable.snd))
      (Computable.fst.comp Computable.snd)
  have hinit : Computable fun q : OrbitArgs ↦ [q.2.2] :=
    Computable.list_cons.comp hw (Computable.const ([] : List (List ℚ)))
  exact (computable_list_foldl (Computable.list_reverse.comp hAs) hinit hstep).of_eq fun _ ↦ rfl

/-- Encode a finite family $A : \mathrm{Fin}\,k \to \mathbb{Q}^{d \times d}$ of rational matrices as
a list of list-encoded matrices. -/
def matListOfFin {d k : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℚ) : List (List (List ℚ)) :=
  List.ofFn fun j ↦ Matrix.listsOfMat (A j)

theorem matListOfFin_def {d k : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℚ) :
    matListOfFin A = List.ofFn fun j ↦ Matrix.listsOfMat (A j) := by rfl

@[simp]
theorem length_matListOfFin {d k : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℚ) :
    (matListOfFin A).length = k := List.length_ofFn

private theorem matrix_pow_mem_span_lt_dim {d : ℕ} (hd : 0 < d)
    (M : Matrix (Fin d) (Fin d) ℚ) (N : ℕ) :
    ∃ c : Fin d → ℚ, M ^ N = ∑ r : Fin d, c r • M ^ (r : ℕ) := by
  let p : Polynomial ℚ := M.charpoly
  have hp_monic : p.Monic := Matrix.charpoly_monic M
  have hp_deg : p.natDegree = d := by simp [p, Matrix.charpoly_natDegree_eq_dim]
  have hp_ne_one : p ≠ 1 := fun h1 ↦ by rw [h1, Polynomial.natDegree_one] at hp_deg; omega
  let rem : Polynomial ℚ := (Polynomial.X : Polynomial ℚ) ^ N %ₘ p
  have hrem_deg : rem.natDegree < d :=
    hp_deg ▸ Polynomial.natDegree_modByMonic_lt _ hp_monic hp_ne_one
  have hdiv := Polynomial.modByMonic_add_div ((Polynomial.X : Polynomial ℚ) ^ N) p
  have haeval : M ^ N = Polynomial.aeval M rem := by
    have h := congrArg (Polynomial.aeval M) hdiv.symm
    simp only [map_add, map_mul, map_pow, Polynomial.aeval_X] at h
    have hp0 : Polynomial.aeval M p = 0 := Matrix.aeval_self_charpoly M
    rw [hp0, zero_mul, add_zero] at h
    exact h
  refine ⟨fun r ↦ rem.coeff r.1, ?_⟩
  conv_lhs => rw [haeval, Polynomial.as_sum_range_C_mul_X_pow' rem hrem_deg]
  dsimp only
  rw [map_sum, Fin.sum_univ_eq_sum_range (fun i ↦ rem.coeff i • M ^ i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Polynomial.aeval_C, Algebra.smul_def]

private theorem mul_mem_span_cons {d k : ℕ} (B : Fin k → Matrix (Fin d) (Fin d) ℚ)
    (a : Fin k) (l' : List (Fin k)) (ha : a ∉ l') (r : Fin d)
    {Q : Matrix (Fin d) (Fin d) ℚ}
    (hQ : Q ∈ Submodule.span ℚ
      (Set.range fun e : Fin k → Fin d ↦ (l'.map fun j ↦ B j ^ (e j : ℕ)).prod)) :
    B a ^ (r : ℕ) * Q ∈ Submodule.span ℚ
      (Set.range fun e : Fin k → Fin d ↦ ((a :: l').map fun j ↦ B j ^ (e j : ℕ)).prod) := by
  induction hQ using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨e, rfl⟩ := hX
    classical
    let e' : Fin k → Fin d := Function.update e a r
    have hl'_eq : (l'.map fun j ↦ B j ^ (e' j : ℕ)) = (l'.map fun j ↦ B j ^ (e j : ℕ)) :=
      List.map_congr_left fun j hj ↦ by
        have hne : j ≠ a := fun hja ↦ ha (hja ▸ hj)
        simp [e', Function.update_of_ne hne]
    refine Submodule.subset_span ⟨e', ?_⟩
    simp only [List.map_cons, List.prod_cons, hl'_eq]
    simp [e']
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add X Y _ _ hX hY => rw [mul_add]; exact Submodule.add_mem _ hX hY
  | smul q X _ hX => rw [mul_smul_comm]; exact Submodule.smul_mem _ q hX

private theorem list_prod_pow_mem_span_bounded {d k : ℕ} (hd : 0 < d)
    (B : Fin k → Matrix (Fin d) (Fin d) ℚ) (l : List (Fin k)) (hl : l.Nodup) (m : Fin k → ℕ) :
    (l.map fun j ↦ B j ^ m j).prod ∈
      Submodule.span ℚ
        (Set.range fun e : Fin k → Fin d ↦ (l.map fun j ↦ B j ^ (e j : ℕ)).prod) := by
  induction l with
  | nil =>
    refine Submodule.subset_span ⟨fun _ ↦ ⟨0, hd⟩, by simp⟩
  | cons a l' ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨ha, hl'⟩ := hl
    obtain ⟨c, hc⟩ := matrix_pow_mem_span_lt_dim hd (B a) (m a)
    simp only [List.map_cons, List.prod_cons]
    rw [hc, Finset.sum_mul]
    refine Submodule.sum_mem _ fun r _ ↦ ?_
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ (c r) (mul_mem_span_cons B a l' ha r (ih hl'))

private theorem mulVec_mem_span_range_of_mem_span {d k : ℕ}
    (B : Fin k → Matrix (Fin d) (Fin d) ℚ) (w : Fin d → ℚ) {M : Matrix (Fin d) (Fin d) ℚ}
    (hM : M ∈ Submodule.span ℚ
      (Set.range fun e : Fin k → Fin d ↦
        ((List.finRange k).map fun j ↦ B j ^ (e j : ℕ)).prod)) :
    M.mulVec w ∈ Submodule.span ℚ
      (Set.range fun e : Fin k → Fin d ↦
        (((List.finRange k).map fun j ↦ B j ^ (e j : ℕ)).prod).mulVec w) := by
  induction hM using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨e, rfl⟩ := hX
    exact Submodule.subset_span ⟨e, rfl⟩
  | zero => rw [Matrix.zero_mulVec]; exact Submodule.zero_mem _
  | add M₁ M₂ _ _ h₁ h₂ => rw [Matrix.add_mulVec]; exact Submodule.add_mem _ h₁ h₂
  | smul q X _ hX => rw [Matrix.smul_mulVec]; exact Submodule.smul_mem _ q hX

private theorem image_foldr_stepMatVecs_eq {d k : ℕ} (hd : 0 < d)
    (A : Fin k → Matrix (Fin d) (Fin d) ℚ) (w : Fin d → ℚ)
    (l : List (Fin k)) (hl : l.Nodup) :
    Matrix.vecOfList d ''
        {v | v ∈ (l.map fun j ↦ Matrix.listsOfMat (A j)).foldr
          (fun M vs ↦ stepMatVecs d (listMatTranspose d d M) vs) [Matrix.listOfVec w]} =
      Set.range fun e : Fin k → Fin d ↦
        ((l.map fun j ↦ (A j).transpose ^ (e j : ℕ)).prod).mulVec w := by
  induction l with
  | nil =>
    ext x
    simp only [List.map_nil, List.foldr_nil, List.mem_singleton, Set.mem_image,
      Set.mem_ofPred_eq, Set.mem_range, List.prod_nil, Matrix.one_mulVec]
    constructor
    · rintro ⟨_, rfl, rfl⟩
      exact ⟨fun _ ↦ ⟨0, hd⟩, by simp⟩
    · rintro ⟨_, rfl⟩
      exact ⟨Matrix.listOfVec w, rfl, Matrix.vecOfList_listOfVec w⟩
  | cons a l' ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨ha, hl'⟩ := hl
    specialize ih hl'
    let rest := (l'.map fun j ↦ Matrix.listsOfMat (A j)).foldr
      (fun M vs ↦ stepMatVecs d (listMatTranspose d d M) vs) [Matrix.listOfVec w]
    ext x
    simp only [List.map_cons, List.foldr_cons, Set.mem_image, Set.mem_ofPred_eq, Set.mem_range,
      List.prod_cons, mem_stepMatVecs_iff]
    constructor
    · rintro ⟨_, ⟨v, hv, r, hr, rfl⟩, rfl⟩
      rw [vecOfList_listMatPowMulVec, matOfLists_listMatTranspose, Matrix.matOfLists_listsOfMat]
      have hv_img : Matrix.vecOfList d v ∈
          Set.range fun e : Fin k → Fin d ↦
            ((l'.map fun j ↦ (A j).transpose ^ (e j : ℕ)).prod).mulVec w := by
        rw [← ih]; exact ⟨v, hv, rfl⟩
      obtain ⟨e, he⟩ := hv_img
      classical
      let e' : Fin k → Fin d := Function.update e a ⟨r, hr⟩
      have hl'_eq : (l'.map fun j ↦ (A j).transpose ^ (e' j : ℕ)) =
          (l'.map fun j ↦ (A j).transpose ^ (e j : ℕ)) :=
        List.map_congr_left fun j hj ↦ by
          have hne : j ≠ a := fun hja ↦ ha (hja ▸ hj)
          simp [e', Function.update_of_ne hne]
      refine ⟨e', ?_⟩
      dsimp only at he
      rw [hl'_eq, ← Matrix.mulVec_mulVec, he]
      simp [e']
    · rintro ⟨e, rfl⟩
      have hv_img : ((l'.map fun j ↦ (A j).transpose ^ (e j : ℕ)).prod).mulVec w ∈
          Matrix.vecOfList d '' {v | v ∈ rest} := by
        rw [ih]; exact ⟨e, rfl⟩
      obtain ⟨v, hv, hv_eq⟩ := hv_img
      refine ⟨listMatPowMulVec d (listMatTranspose d d (Matrix.listsOfMat (A a))) (e a).1 v,
        ⟨v, hv, (e a).1, (e a).2, rfl⟩, ?_⟩
      rw [vecOfList_listMatPowMulVec, matOfLists_listMatTranspose, Matrix.matOfLists_listsOfMat,
        hv_eq, Matrix.mulVec_mulVec]

/-- The rational span of the decoded vectors in
`ratOrbitSpanningLists d (matListOfFin A) (Matrix.listOfVec w)` equals `ratOrbitSubspace A w`. -/
theorem span_ratOrbitSpanningLists_eq_ratOrbitSubspace {d k : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℚ) (w : Fin d → ℚ) :
    Submodule.span ℚ
        (Matrix.vecOfList d ''
          {v | v ∈ ratOrbitSpanningLists d (matListOfFin A) (Matrix.listOfVec w)}) =
      ratOrbitSubspace A w := by
  by_cases hd : 0 < d
  · have hfold : ratOrbitSpanningLists d (matListOfFin A) (Matrix.listOfVec w) =
        ((List.finRange k).map fun j ↦ Matrix.listsOfMat (A j)).foldr
          (fun M vs ↦ stepMatVecs d (listMatTranspose d d M) vs) [Matrix.listOfVec w] := by
      rw [ratOrbitSpanningLists, matListOfFin_def, List.ofFn_eq_map, List.foldl_reverse]
    rw [hfold, image_foldr_stepMatVecs_eq hd A w (List.finRange k) (List.nodup_finRange k)]
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨e, rfl⟩
      exact Submodule.subset_span ⟨fun j ↦ (e j : ℕ), by rw [matrixProd_def]⟩
    · rw [ratOrbitSubspace_def, Submodule.span_le]
      rintro _ ⟨m, rfl⟩
      rw [SetLike.mem_coe, matrixProd_def]
      exact mulVec_mem_span_range_of_mem_span (fun j ↦ (A j).transpose) w
        (list_prod_pow_mem_span_bounded hd (fun j ↦ (A j).transpose)
          (List.finRange k) (List.nodup_finRange k) m)
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hd0
    ext x
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ ↦ Submodule.zero_mem _, fun _ ↦ Submodule.zero_mem _⟩

/-! #### Computable quotient reduction via `Matrix.computeQuotientAction` -/

/-- Computable rational quotient reduction on list-encoded inputs `(d, As, w)`: computes the
Cayley--Hamilton spanning list `L = ratOrbitSpanningLists d As w` and applies
`Matrix.computeQuotientAction` to `(d, L, As.map transpose)` to obtain `(d', P, Bs)`. -/
noncomputable def computeQuotientReductionData
    (q : ℕ × List (List (List ℚ)) × List ℚ) :
    ℕ × List (List ℚ) × List (List (List ℚ)) :=
  let (d, As, w) := q
  Matrix.computeQuotientAction
    (d, ratOrbitSpanningLists d As w, As.map (listMatTranspose d d))

/-- `computeQuotientReductionData` is a total computable function. -/
theorem computable_computeQuotientReductionData : Computable computeQuotientReductionData := by
  have hd : Computable fun q : OrbitArgs ↦ q.1 := Computable.fst
  have hAs : Computable fun q : OrbitArgs ↦ q.2.1 := Computable.fst.comp Computable.snd
  have hL : Computable fun q : OrbitArgs ↦ ratOrbitSpanningLists q.1 q.2.1 q.2.2 :=
    computable_ratOrbitSpanningLists
  have hAt : Computable fun q : OrbitArgs ↦ q.2.1.map (listMatTranspose q.1 q.1) :=
    Computable.list_map hAs
      (Computable₂.mk <| computable_listMatTranspose (hd.comp Computable.fst)
        (hd.comp Computable.fst) Computable.snd)
  exact (Matrix.computable_computeQuotientAction.comp (hd.pair (hL.pair hAt))).of_eq fun _ ↦ rfl

/-- The quotient dimension $d' = \dim_{\mathbb{Q}}(\mathbb{Q}^d / W_{\mathbb{Q}}) =
d - \dim_{\mathbb{Q}}(W_{\mathbb{Q}})$, computed via `computeQuotientReductionData`. -/
noncomputable def quotientDim {d k : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℚ) (w : Fin d → ℚ) : ℕ :=
  (computeQuotientReductionData (d, matListOfFin A, Matrix.listOfVec w)).1

theorem quotientDim_def {d k : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℚ) (w : Fin d → ℚ) :
    quotientDim A w = (computeQuotientReductionData (d, matListOfFin A, Matrix.listOfVec w)).1 := by
  rfl

/-- The rational quotient projection matrix $P \in \mathbb{Q}^{d' \times d}$ computed via
`computeQuotientReductionData`. -/
noncomputable def ratQuotientProjMat {d k : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℚ) (w : Fin d → ℚ) :
    Matrix (Fin (quotientDim A w)) (Fin d) ℚ :=
  Matrix.matOfLists (quotientDim A w) d
    (computeQuotientReductionData (d, matListOfFin A, Matrix.listOfVec w)).2.1

theorem ratQuotientProjMat_def {d k : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℚ) (w : Fin d → ℚ) :
    ratQuotientProjMat A w =
      Matrix.matOfLists (quotientDim A w) d
        (computeQuotientReductionData (d, matListOfFin A, Matrix.listOfVec w)).2.1 := by rfl

/-- The computable rational quotient projection
$\pi_{\mathbb{Q}} : \mathbb{Q}^d \to \mathbb{Q}^{d'}$ defined by multiplication by
`ratQuotientProjMat A w`. -/
noncomputable def ratQuotientProj {d k : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℚ) (w : Fin d → ℚ) :
    (Fin d → ℚ) →ₗ[ℚ] (Fin (quotientDim A w) → ℚ) :=
  (ratQuotientProjMat A w).mulVecLin

theorem ratQuotientProj_def {d k : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℚ) (w : Fin d → ℚ) :
    ratQuotientProj A w = (ratQuotientProjMat A w).mulVecLin := by rfl

/-- The real scalar extension $\pi_{\mathbb{R}} : \mathbb{R}^d \to \mathbb{R}^{d'}$ of
`ratQuotientProj A w`, defined via the real cast of `ratQuotientProjMat A w`. -/
noncomputable def realQuotientProj {d k : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℚ) (w : Fin d → ℚ) :
    (Fin d → ℝ) →ₗ[ℝ] (Fin (quotientDim A w) → ℝ) :=
  ((ratQuotientProjMat A w).map (algebraMap ℚ ℝ)).mulVecLin

theorem realQuotientProj_def {d k : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℚ) (w : Fin d → ℚ) :
    realQuotientProj A w = ((ratQuotientProjMat A w).map (algebraMap ℚ ℝ)).mulVecLin := by rfl

/-- The induced rational quotient matrices $B_1, \dots, B_k \in \mathbb{Q}^{d' \times d'}$
representing the actions of $A_1^\top, \dots, A_k^\top$ on $\mathbb{Q}^d / W_{\mathbb{Q}} \cong
\mathbb{Q}^{d'}$, computed via `computeQuotientReductionData`. -/
noncomputable def ratQuotientMatrices {d k : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℚ) (w : Fin d → ℚ) :
    Fin k → Matrix (Fin (quotientDim A w)) (Fin (quotientDim A w)) ℚ :=
  fun j ↦ Matrix.matOfLists (quotientDim A w) (quotientDim A w)
    ((computeQuotientReductionData (d, matListOfFin A, Matrix.listOfVec w)).2.2.getD j.1 [])

theorem ratQuotientMatrices_def {d k : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℚ) (w : Fin d → ℚ) (j : Fin k) :
    ratQuotientMatrices A w j =
      Matrix.matOfLists (quotientDim A w) (quotientDim A w)
        ((computeQuotientReductionData
          (d, matListOfFin A, Matrix.listOfVec w)).2.2.getD j.1 []) := by rfl

private theorem matrix_ratToRealVec_eq {d : ℕ} (v : Fin d → ℚ) :
    Matrix.ratToRealVec v = ratToRealVec v := by
  ext i; simp [Matrix.ratToRealVec_apply, ratToRealVec_apply]

/-- Rank-nullity for the rational orbit subspace:
`quotientDim A w + finrank ℚ (ratOrbitSubspace A w) = d`. -/
theorem quotientDim_add_finrank_ratOrbitSubspace {d k : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℚ) (w : Fin d → ℚ) :
    quotientDim A w + Module.finrank ℚ (ratOrbitSubspace A w) = d := by
  have hspec := Matrix.computeQuotientAction_spec d
    (ratOrbitSpanningLists d (matListOfFin A) (Matrix.listOfVec w))
    ((matListOfFin A).map (listMatTranspose d d))
  rw [span_ratOrbitSpanningLists_eq_ratOrbitSubspace] at hspec
  exact hspec.2.2.2.2.2.1

/-- `quotientDim A w` equals $\dim_{\mathbb{Q}}(\mathbb{Q}^d / W_{\mathbb{Q}})$. -/
theorem quotientDim_eq_finrank {d k : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℚ) (w : Fin d → ℚ) :
    quotientDim A w = Module.finrank ℚ ((Fin d → ℚ) ⧸ ratOrbitSubspace A w) := by
  have h1 := quotientDim_add_finrank_ratOrbitSubspace A w
  have h2 := Submodule.finrank_quotient_add_finrank (ratOrbitSubspace A w)
  rw [Module.finrank_fin_fun] at h2
  omega

/-- When $w \ne 0$, the quotient dimension `quotientDim A w` is strictly smaller than $d$. -/
theorem quotientDim_lt_of_ne_zero {d k : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℚ) {w : Fin d → ℚ} (hw : w ≠ 0) :
    quotientDim A w < d := by
  have hsum := quotientDim_add_finrank_ratOrbitSubspace A w
  have hpos := one_le_finrank_ratOrbitSubspace A hw
  omega

/-- The rational quotient projection `ratQuotientProj A w` is surjective. -/
theorem ratQuotientProj_surjective {d k : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℚ) (w : Fin d → ℚ) :
    Function.Surjective (ratQuotientProj A w) := by
  have hspec := Matrix.computeQuotientAction_spec d
    (ratOrbitSpanningLists d (matListOfFin A) (Matrix.listOfVec w))
    ((matListOfFin A).map (listMatTranspose d d))
  exact hspec.2.2.2.1

/-- The kernel of `ratQuotientProj A w` is `ratOrbitSubspace A w`. -/
@[simp]
theorem ker_ratQuotientProj {d k : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℚ) (w : Fin d → ℚ) :
    LinearMap.ker (ratQuotientProj A w) = ratOrbitSubspace A w := by
  have hspec := Matrix.computeQuotientAction_spec d
    (ratOrbitSpanningLists d (matListOfFin A) (Matrix.listOfVec w))
    ((matListOfFin A).map (listMatTranspose d d))
  rw [span_ratOrbitSpanningLists_eq_ratOrbitSubspace] at hspec
  exact hspec.2.2.2.2.1

/-- `realQuotientProj A w` extends `ratQuotientProj A w` along `ratToRealVec`. -/
@[simp]
theorem realQuotientProj_ratToRealVec {d k : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℚ) (w : Fin d → ℚ) (x : Fin d → ℚ) :
    realQuotientProj A w (ratToRealVec x) = ratToRealVec (ratQuotientProj A w x) := by
  rw [realQuotientProj_def, ratQuotientProj_def, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
    ← matrix_ratToRealVec_eq, ← matrix_ratToRealVec_eq]
  exact Matrix.ratToRealVec_mulVec (ratQuotientProjMat A w) x

/-- The real quotient projection `realQuotientProj A w` is surjective. -/
theorem realQuotientProj_surjective {d k : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℚ) (w : Fin d → ℚ) :
    Function.Surjective (realQuotientProj A w) := by
  have hspec := Matrix.computeQuotientAction_real_spec d
    (ratOrbitSpanningLists d (matListOfFin A) (Matrix.listOfVec w))
    ((matListOfFin A).map (listMatTranspose d d))
  exact hspec.2.1

private theorem ratToRealVec_mem_orbitSubspace {d k : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℚ) (w : Fin d → ℚ)
    {x : Fin d → ℚ} (hx : x ∈ ratOrbitSubspace A w) :
    ratToRealVec x ∈ orbitSubspace (fun j ↦ ratToRealMat (A j)) (ratToRealVec w) := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨m, rfl⟩ := hu
    have hcast : ratToRealVec ((matrixProd (fun j ↦ (A j).transpose) m).mulVec w) =
        (matrixProd (fun j ↦ (ratToRealMat (A j)).transpose) m).mulVec (ratToRealVec w) := by
      rw [← ratToRealMat_mulVec, ratToRealMat_matrixProd]; simp only [ratToRealMat_transpose]
    rw [hcast]
    exact matrixProd_transpose_mulVec_mem_orbitSubspace
      (fun j ↦ ratToRealMat (A j)) (ratToRealVec w) m
  | zero => rw [ratToRealVec_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [ratToRealVec_add]; exact Submodule.add_mem _ hu hv
  | smul r u _ hu => rw [ratToRealVec_smul]; exact Submodule.smul_mem _ (r : ℝ) hu

private theorem ratToRealVec_mem_span_image {d : ℕ} {S_Q : Set (Fin d → ℚ)} {x : Fin d → ℚ}
    (hx : x ∈ Submodule.span ℚ S_Q) :
    ratToRealVec x ∈ Submodule.span ℝ (Matrix.ratToRealVec '' S_Q) := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    rw [← matrix_ratToRealVec_eq]
    exact Submodule.subset_span ⟨u, hu, rfl⟩
  | zero => rw [ratToRealVec_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [ratToRealVec_add]; exact Submodule.add_mem _ hu hv
  | smul r u _ hu => rw [ratToRealVec_smul]; exact Submodule.smul_mem _ (r : ℝ) hu

private theorem span_ratToRealVec_ratOrbitSpanningLists_eq_orbitSubspace {d k : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℚ) (w : Fin d → ℚ) :
    Submodule.span ℝ
        (Matrix.ratToRealVec ''
          (Matrix.vecOfList d ''
            {v | v ∈ ratOrbitSpanningLists d (matListOfFin A) (Matrix.listOfVec w)})) =
      orbitSubspace (fun j ↦ ratToRealMat (A j)) (ratToRealVec w) := by
  let S_Q : Set (Fin d → ℚ) :=
    Matrix.vecOfList d '' {v | v ∈ ratOrbitSpanningLists d (matListOfFin A) (Matrix.listOfVec w)}
  have hS_Q : Submodule.span ℚ S_Q = ratOrbitSubspace A w :=
    span_ratOrbitSpanningLists_eq_ratOrbitSubspace A w
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, matrix_ratToRealVec_eq]
    exact ratToRealVec_mem_orbitSubspace A w (hS_Q ▸ Submodule.subset_span hu)
  · rw [orbitSubspace_def, linSpan_def, Submodule.span_le]
    intro v hv
    rw [mem_vectorOrbit] at hv
    obtain ⟨m, rfl⟩ := hv
    have hcast : (matrixProd (fun j ↦ (ratToRealMat (A j)).transpose) m).mulVec (ratToRealVec w) =
        ratToRealVec ((matrixProd (fun j ↦ (A j).transpose) m).mulVec w) := by
      rw [← ratToRealMat_mulVec, ratToRealMat_matrixProd]; simp only [ratToRealMat_transpose]
    rw [SetLike.mem_coe, hcast]
    have hmem : (matrixProd (fun j ↦ (A j).transpose) m).mulVec w ∈ Submodule.span ℚ S_Q := by
      rw [hS_Q]; exact Submodule.subset_span ⟨m, rfl⟩
    exact ratToRealVec_mem_span_image hmem

/-- The kernel of the real quotient projection `realQuotientProj A w` is the real orbit subspace
`orbitSubspace (fun j ↦ ratToRealMat (A j)) (ratToRealVec w)`. -/
theorem ker_realQuotientProj {d k : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℚ) (w : Fin d → ℚ) :
    LinearMap.ker (realQuotientProj A w) =
      orbitSubspace (fun j ↦ ratToRealMat (A j)) (ratToRealVec w) := by
  have hspec := Matrix.computeQuotientAction_real_spec d
    (ratOrbitSpanningLists d (matListOfFin A) (Matrix.listOfVec w))
    ((matListOfFin A).map (listMatTranspose d d))
  rw [span_ratToRealVec_ratOrbitSpanningLists_eq_orbitSubspace] at hspec
  exact hspec.2.2.1

/-- Matrix intertwining equation `ratQuotientProjMat A w * (A j)ᵀ = ratQuotientMatrices A w j *
ratQuotientProjMat A w` for commuting rational matrices $A_1, \dots, A_k$. -/
theorem ratQuotientProjMat_intertwine {d k : ℕ}
    {A : Fin k → Matrix (Fin d) (Fin d) ℚ} (hA : AreCommuting A) (w : Fin d → ℚ) (j : Fin k) :
    ratQuotientProjMat A w * (A j).transpose =
      ratQuotientMatrices A w j * ratQuotientProjMat A w := by
  have hspec := Matrix.computeQuotientAction_spec d
    (ratOrbitSpanningLists d (matListOfFin A) (Matrix.listOfVec w))
    ((matListOfFin A).map (listMatTranspose d d))
  rw [span_ratOrbitSpanningLists_eq_ratOrbitSubspace] at hspec
  have hlt : j.1 < ((matListOfFin A).map (listMatTranspose d d)).length := by simp
  have hinter := hspec.2.2.2.2.2.2.2 ⟨j.1, hlt⟩
  have hAm : Matrix.matOfLists d d
      (((matListOfFin A).map (listMatTranspose d d))[j.1]'hlt) = (A j).transpose := by
    simp [matOfLists_listMatTranspose, matListOfFin_def]
  rw [hAm] at hinter
  exact hinter fun u hu ↦ hA.ratOrbitSubspace_invariant w j ⟨u, hu, rfl⟩

/-- `ratQuotientProj A w` intertwines $(A_j^\top)_{j=1}^k$ with `ratQuotientMatrices A w`. -/
theorem ratQuotientProj_intertwine {d k : ℕ}
    {A : Fin k → Matrix (Fin d) (Fin d) ℚ} (hA : AreCommuting A) (w : Fin d → ℚ)
    (j : Fin k) (x : Fin d → ℚ) :
    ratQuotientProj A w (((A j).transpose).mulVec x) =
      (ratQuotientMatrices A w j).mulVec (ratQuotientProj A w x) := by
  rw [ratQuotientProj_def, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
    ratQuotientProjMat_intertwine hA w j, ← Matrix.mulVec_mulVec]

/-- `realQuotientProj A w` intertwines $(\mathrm{ratToRealMat}(A_j)^\top)_{j=1}^k$ with
$(\mathrm{ratToRealMat}(B_j))_{j=1}^k$. -/
theorem realQuotientProj_intertwine {d k : ℕ}
    {A : Fin k → Matrix (Fin d) (Fin d) ℚ} (hA : AreCommuting A) (w : Fin d → ℚ)
    (j : Fin k) (x : Fin d → ℝ) :
    realQuotientProj A w (((ratToRealMat (A j)).transpose).mulVec x) =
      (ratToRealMat (ratQuotientMatrices A w j)).mulVec (realQuotientProj A w x) := by
  have hmat_R : (ratQuotientProjMat A w).map (algebraMap ℚ ℝ) * (ratToRealMat (A j)).transpose =
      ratToRealMat (ratQuotientMatrices A w j) * (ratQuotientProjMat A w).map (algebraMap ℚ ℝ) := by
    rw [← ratToRealMat_transpose, ratToRealMat_def, ratToRealMat_def, ← Matrix.map_mul,
      ← Matrix.map_mul, ratQuotientProjMat_intertwine hA w j]
  rw [realQuotientProj_def, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
    hmat_R, ← Matrix.mulVec_mulVec]

/-- The induced rational quotient matrices `ratQuotientMatrices A w` commute with one another. -/
theorem areCommuting_ratQuotientMatrices {d k : ℕ}
    {A : Fin k → Matrix (Fin d) (Fin d) ℚ} (hA : AreCommuting A) (w : Fin d → ℚ) :
    AreCommuting (ratQuotientMatrices A w) := by
  have hAt : ∀ i j : Fin k, (A i).transpose * (A j).transpose = (A j).transpose * (A i).transpose :=
    by have h := hA.transpose; rwa [areCommuting_def] at h
  rw [areCommuting_def]
  intro i j; apply Matrix.toLin'.injective; apply LinearMap.ext; intro y
  obtain ⟨x, rfl⟩ := ratQuotientProj_surjective A w y
  simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
  rw [← ratQuotientProj_intertwine hA w j x, ← ratQuotientProj_intertwine hA w i,
    ← ratQuotientProj_intertwine hA w i x, ← ratQuotientProj_intertwine hA w j,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hAt i j]

/-- When $A_1, \dots, A_k$ are commuting and invertible, the induced rational quotient matrices
`ratQuotientMatrices A w` are invertible. -/
theorem areInvertible_ratQuotientMatrices {d k : ℕ}
    {A : Fin k → Matrix (Fin d) (Fin d) ℚ} (hA : AreCommuting A) (hInv : AreInvertible A)
    (w : Fin d → ℚ) : AreInvertible (ratQuotientMatrices A w) := by
  have hInvT : ∀ j : Fin k, IsUnit (A j).transpose := by
    have h := hInv.transpose; rwa [areInvertible_def] at h
  rw [areInvertible_def]
  intro j
  let d' := quotientDim A w
  let B_j := ratQuotientMatrices A w j
  obtain ⟨u, hu⟩ := hInvT j
  have hsurj : Function.Surjective B_j.mulVecLin := fun y ↦ by
    obtain ⟨z, hz⟩ := ratQuotientProj_surjective A w y
    refine ⟨ratQuotientProj A w (u⁻¹.val.mulVec z), ?_⟩
    rw [Matrix.mulVecLin_apply, ← ratQuotientProj_intertwine hA w j, ← hu, Matrix.mulVec_mulVec,
      Units.mul_inv, Matrix.one_mulVec, hz]
  have hbij : Function.Bijective B_j.mulVecLin :=
    ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
  have hinv_lin : B_j.mulVecLin.comp
      (LinearEquiv.ofBijective B_j.mulVecLin hbij).symm.toLinearMap = LinearMap.id :=
    LinearMap.ext fun y ↦ (LinearEquiv.ofBijective B_j.mulVecLin hbij).apply_symm_apply y
  let N : Matrix (Fin d') (Fin d') ℚ :=
    LinearMap.toMatrix' (LinearEquiv.ofBijective B_j.mulVecLin hbij).symm.toLinearMap
  have hBN : B_j * N = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
    exact hinv_lin
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : B_j.det * N.det = 1 := by rw [← Matrix.det_mul, hBN, Matrix.det_one]
  exact IsUnit.of_mul_eq_one N.det hdet

/-- **Rational Quotient Realization**: given commuting invertible rational matrices
$A_1, \dots, A_k \in \mathbb{Q}^{d \times d}$ and a non-zero rational vector
$w \in \mathbb{Q}^d \setminus \{0\}$, the rational orbit subspace
$W_{\mathbb{Q}} = \mathrm{ratOrbitSubspace}\,A\,w$ has quotient dimension
$d' = \dim_{\mathbb{Q}}(\mathbb{Q}^d / W_{\mathbb{Q}}) < d$ satisfying
$d' + \dim_{\mathbb{Q}}(W_{\mathbb{Q}}) = d$, and there exist a surjective $\mathbb{Q}$-linear
projection $\pi_{\mathbb{Q}} : \mathbb{Q}^d \to \mathbb{Q}^{d'}$ with
$\ker(\pi_{\mathbb{Q}}) = W_{\mathbb{Q}}$, its surjective $\mathbb{R}$-linear extension
$\pi_{\mathbb{R}} : \mathbb{R}^d \to \mathbb{R}^{d'}$ with
$\ker(\pi_{\mathbb{R}}) = \mathrm{orbitSubspace}\,(A)\,(w)$, and commuting invertible rational
matrices $B_1, \dots, B_k \in \mathbb{Q}^{d' \times d'}$ intertwined with $A_1^\top, \dots,
A_k^\top$ by $\pi_{\mathbb{Q}}$ and $\pi_{\mathbb{R}}$. -/
theorem exists_rational_quotient_reduction {d k : ℕ}
    {A : Fin k → Matrix (Fin d) (Fin d) ℚ} (hA : AreCommuting A) (hInv : AreInvertible A)
    {w : Fin d → ℚ} (hw : w ≠ 0) :
    quotientDim A w < d ∧ quotientDim A w + Module.finrank ℚ (ratOrbitSubspace A w) = d ∧
    ∃ (π_Q : (Fin d → ℚ) →ₗ[ℚ] (Fin (quotientDim A w) → ℚ))
      (π_R : (Fin d → ℝ) →ₗ[ℝ] (Fin (quotientDim A w) → ℝ))
      (B : Fin k → Matrix (Fin (quotientDim A w)) (Fin (quotientDim A w)) ℚ),
      Function.Surjective π_Q ∧ LinearMap.ker π_Q = ratOrbitSubspace A w ∧
      AreCommuting B ∧ AreInvertible B ∧
      (∀ (j : Fin k) (x : Fin d → ℚ), π_Q (((A j).transpose).mulVec x) = (B j).mulVec (π_Q x)) ∧
      (∀ x : Fin d → ℚ, π_R (ratToRealVec x) = ratToRealVec (π_Q x)) ∧
      Function.Surjective π_R ∧
      LinearMap.ker π_R = orbitSubspace (fun j ↦ ratToRealMat (A j)) (ratToRealVec w) ∧
      (∀ (j : Fin k) (x : Fin d → ℝ),
        π_R (((ratToRealMat (A j)).transpose).mulVec x) = (ratToRealMat (B j)).mulVec (π_R x)) :=
  ⟨quotientDim_lt_of_ne_zero A hw, quotientDim_add_finrank_ratOrbitSubspace A w,
   ratQuotientProj A w, realQuotientProj A w, ratQuotientMatrices A w,
   ratQuotientProj_surjective A w, ker_ratQuotientProj A w,
   areCommuting_ratQuotientMatrices hA w, areInvertible_ratQuotientMatrices hA hInv w,
   ratQuotientProj_intertwine hA w, realQuotientProj_ratToRealVec A w,
   realQuotientProj_surjective A w, ker_realQuotientProj A w, realQuotientProj_intertwine hA w⟩

end Papers.arxiv_2302_01003
