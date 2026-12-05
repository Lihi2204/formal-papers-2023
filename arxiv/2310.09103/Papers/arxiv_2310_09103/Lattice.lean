module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Wu, Guangwu Xu, "Qin's Algorithm,
   Continued Fractions and 2-dimensional Lattices", arXiv:2310.09103,
   https://arxiv.org/abs/2310.09103v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.ArithmeticLattice.EuclideanLattice
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2310_09103.Algorithm

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Dimensional Lattices from Qin's Algorithm

Formalization of Section 4 (through Theorem 4.1, the duality basis remark, and Proposition 4.1)
of Han Wu and Guangwu Xu, *Qin's Algorithm, Continued Fractions and 2-dimensional Lattices*
(`arXiv:2310.09103v3`), under standard Lean axioms.

## Main declarations

- **Integer vectors and lattice $\Lambda(a, m)$**: `intVec2`, `qinLattice`, `mem_qinLattice_iff`,
  `intVec2_mem_qinLattice_iff`, `qinLattice_le_stdIntLattice`, `sStateVec1`, `sStateVec2`.
- **Lattice structure, bases, and covolume (Theorem 4.1 & duality remark)**:
  `instDiscreteTopologyQinLattice`, `isZLattice_qinLattice`, `qinInitBasis`,
  `unimodularRowBasis`, `qinSStateBasis`, `covolume_qinLattice`, `qinDualBasis`.
- **Shortest vectors and small-parameter criteria (Proposition 4.1)**: `IsShortestVector`,
  `isShortestVector_iff_forall_le`, `isShortestVector_neg_iff`, `exists_isShortestVector`,
  `mem_qinLattice_swap_iff`, `isShortestVector_initial_of_sq_lt`,
  `isShortestVector_dual_of_sq_lt`, `isShortestVector_sStateVec1_zero_of_sq_lt`,
  `isShortestVector_sStateVec1_final_of_sq_lt`.

## Source correspondence

From `QinAlgoirthmAndConsequences.tex` (`arXiv:2310.09103v3`),
Section 4:
- **Lattice definition**: `qinLattice`, `mem_qinLattice_iff`.
- **Theorem 4.1**: `qinInitBasis`, `qinSStateBasis`, `covolume_qinLattice`.
- **Duality basis remark**: `qinDualBasis`, `coe_qinDualBasis_zero`, `coe_qinDualBasis_one`.
- **Proposition 4.1**: `IsShortestVector`,
  `isShortestVector_initial_of_sq_lt`, `isShortestVector_dual_of_sq_lt`.

## Formalization notes

None for Section 4 (through Proposition 4.1).
-/

public section

namespace Papers.arxiv_2310_09103

open PaperLib

/-! ### 1. Integer vectors and the two-dimensional lattice $\Lambda(a, m)$ -/

/-- Embed an integer pair `(x, y)` into `EuclideanSpace ℝ (Fin 2)`. -/
def intVec2 (x y : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(x : ℝ), (y : ℝ)]

/-- Definitional unfolding of `intVec2`. -/
theorem intVec2_def (x y : ℤ) : intVec2 x y = WithLp.toLp 2 ![(x : ℝ), (y : ℝ)] := by rfl

@[simp]
theorem intVec2_zero (x y : ℤ) : intVec2 x y 0 = (x : ℝ) := by rfl

@[simp]
theorem intVec2_one (x y : ℤ) : intVec2 x y 1 = (y : ℝ) := by rfl

@[simp]
theorem intVec2_zero_zero : intVec2 0 0 = 0 := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem intVec2_add (x₁ y₁ x₂ y₂ : ℤ) :
    intVec2 x₁ y₁ + intVec2 x₂ y₂ = intVec2 (x₁ + x₂) (y₁ + y₂) := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem intVec2_sub (x₁ y₁ x₂ y₂ : ℤ) :
    intVec2 x₁ y₁ - intVec2 x₂ y₂ = intVec2 (x₁ - x₂) (y₁ - y₂) := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem intVec2_neg (x y : ℤ) : -intVec2 x y = intVec2 (-x) (-y) := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem intVec2_smul (c x y : ℤ) : c • intVec2 x y = intVec2 (c * x) (c * y) := by
  ext i
  fin_cases i <;> simp

/-- `intVec2` is injective on integer coordinates. -/
theorem intVec2_inj {x₁ y₁ x₂ y₂ : ℤ} :
    intVec2 x₁ y₁ = intVec2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    have h0 : (x₁ : ℝ) = (x₂ : ℝ) := by simpa using congrArg (fun v ↦ v 0) h
    have h1 : (y₁ : ℝ) = (y₂ : ℝ) := by simpa using congrArg (fun v ↦ v 1) h
    exact ⟨Int.cast_injective h0, Int.cast_injective h1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Characterization of when `intVec2 x y` is nonzero. -/
theorem intVec2_ne_zero_iff {x y : ℤ} : intVec2 x y ≠ 0 ↔ x ≠ 0 ∨ y ≠ 0 := by
  rw [← intVec2_zero_zero, ne_eq, intVec2_inj, not_and_or]

/-- Squared Euclidean norm of `intVec2 x y`. -/
theorem norm_intVec2_sq (x y : ℤ) : ‖intVec2 x y‖ ^ 2 = (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Euclidean inner product of two integer vectors in `ℝ²`. -/
theorem inner_intVec2 (x₁ y₁ x₂ y₂ : ℤ) :
    @inner ℝ _ _ (intVec2 x₁ y₁) (intVec2 x₂ y₂) = (x₁ : ℝ) * x₂ + (y₁ : ℝ) * y₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- The two-dimensional lattice
$\Lambda(a, m) = \{ (x, y) \in \mathbb{Z}^2 \mid a x + y \equiv 0 \pmod{m} \} \subset \mathbb{R}^2$.
-/
def qinLattice (a m : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) where
  carrier := {v | ∃ x y : ℤ, v = intVec2 x y ∧ (m : ℤ) ∣ (a : ℤ) * x + y}
  zero_mem' := ⟨0, 0, intVec2_zero_zero.symm, by simp⟩
  add_mem' := by
    rintro _ _ ⟨x₁, y₁, rfl, h₁⟩ ⟨x₂, y₂, rfl, h₂⟩
    refine ⟨x₁ + x₂, y₁ + y₂, intVec2_add x₁ y₁ x₂ y₂, ?_⟩
    have hsum : (a : ℤ) * (x₁ + x₂) + (y₁ + y₂) =
        ((a : ℤ) * x₁ + y₁) + ((a : ℤ) * x₂ + y₂) := by ring
    rw [hsum]
    exact dvd_add h₁ h₂
  smul_mem' := by
    rintro c _ ⟨x, y, rfl, h⟩
    refine ⟨c * x, c * y, intVec2_smul c x y, ?_⟩
    have hmul : (a : ℤ) * (c * x) + c * y = c * ((a : ℤ) * x + y) := by ring
    rw [hmul]
    exact dvd_mul_of_dvd_right h c

/-- Membership characterization for `qinLattice a m`. -/
theorem mem_qinLattice_iff {a m : ℕ} {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ qinLattice a m ↔ ∃ x y : ℤ, v = intVec2 x y ∧ (m : ℤ) ∣ (a : ℤ) * x + y := by rfl

/-- Membership of an integer vector `intVec2 x y` in `qinLattice a m`. -/
@[simp]
theorem intVec2_mem_qinLattice_iff {a m : ℕ} {x y : ℤ} :
    intVec2 x y ∈ qinLattice a m ↔ (m : ℤ) ∣ (a : ℤ) * x + y := by
  constructor
  · rintro ⟨x', y', hxy, hdvd⟩
    obtain ⟨rfl, rfl⟩ := intVec2_inj.mp hxy
    exact hdvd
  · intro hdvd
    exact ⟨x, y, rfl, hdvd⟩

/-- Every lattice $\Lambda(a, m)$ is a sublattice of the standard integer lattice $\mathbb{Z}^2$. -/
theorem qinLattice_le_stdIntLattice (a m : ℕ) :
    qinLattice a m ≤ EuclideanLattice.stdIntLattice 2 := by
  rintro v ⟨x, y, rfl, _⟩
  rw [EuclideanLattice.mem_stdIntLattice_iff]
  intro i
  fin_cases i
  · exact ⟨x, by simp⟩
  · exact ⟨y, by simp⟩

/-- First row vector $\widehat{v_1}^{(k)} = (x_{11}^{(k)}, -x_{12}^{(k)})$ of the `k`-th s-state
embedded in `EuclideanSpace ℝ (Fin 2)`. -/
def sStateVec1 (a m k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  intVec2 (qinState a m k 0 0 : ℤ) (-(qinState a m k 0 1 : ℤ))

/-- Definitional unfolding of `sStateVec1`. -/
theorem sStateVec1_def (a m k : ℕ) :
    sStateVec1 a m k = intVec2 (qinState a m k 0 0 : ℤ) (-(qinState a m k 0 1 : ℤ)) := by rfl

@[simp]
theorem sStateVec1_zero (a m k : ℕ) : sStateVec1 a m k 0 = (qinState a m k 0 0 : ℝ) := by
  simp [sStateVec1_def]

@[simp]
theorem sStateVec1_one (a m k : ℕ) : sStateVec1 a m k 1 = -(qinState a m k 0 1 : ℝ) := by
  simp [sStateVec1_def]

/-- Initial first s-state vector $\widehat{v_1}^{(0)} = (1, -a)$. -/
theorem sStateVec1_init (a m : ℕ) : sStateVec1 a m 0 = intVec2 1 (-(a : ℤ)) := by
  simp [sStateVec1_def]

/-- Final first s-state vector $\widehat{v_1}^{(N)} = (a^{-1} \bmod m, -1)$. -/
theorem sStateVec1_final {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) :
    sStateVec1 a m (qinSteps a m ha hm hcop) =
      intVec2 (qinInverse a m ha hm hcop : ℤ) (-1) := by
  rw [sStateVec1_def, qinInverse_def, qinState_final_x12 ha hm hcop]
  simp

/-- Squared Euclidean norm of `sStateVec1 a m k`. -/
theorem norm_sStateVec1_sq (a m k : ℕ) :
    ‖sStateVec1 a m k‖ ^ 2 =
      (qinState a m k 0 0 : ℝ) ^ 2 + (qinState a m k 0 1 : ℝ) ^ 2 := by
  rw [sStateVec1_def, norm_intVec2_sq]
  simp

/-- For every `k ≤ N`, `sStateVec1 a m k` belongs to $\Lambda(a, m)$. -/
theorem sStateVec1_mem_qinLattice {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {k : ℕ} (hk : k ≤ qinSteps a m ha hm hcop) :
    sStateVec1 a m k ∈ qinLattice a m := by
  rw [sStateVec1_def, intVec2_mem_qinLattice_iff, ← sub_eq_add_neg]
  exact qinState_mod_row1 ha hm hcop hk

/-- For every `k ≤ N`, `sStateVec1 a m k` is nonzero. -/
theorem sStateVec1_ne_zero {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {k : ℕ} (hk : k ≤ qinSteps a m ha hm hcop) :
    sStateVec1 a m k ≠ 0 := by
  have hx := (qinState_pos_entries ha hm hcop hk).1
  rw [sStateVec1_def, intVec2_ne_zero_iff]
  exact Or.inl (by omega)

/-- Second row vector $\widehat{v_2}^{(k)} = (x_{21}^{(k)}, x_{22}^{(k)})$ of the `k`-th s-state
embedded in `EuclideanSpace ℝ (Fin 2)`. -/
def sStateVec2 (a m k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  intVec2 (qinState a m k 1 0 : ℤ) (qinState a m k 1 1 : ℤ)

/-- Definitional unfolding of `sStateVec2`. -/
theorem sStateVec2_def (a m k : ℕ) :
    sStateVec2 a m k = intVec2 (qinState a m k 1 0 : ℤ) (qinState a m k 1 1 : ℤ) := by rfl

@[simp]
theorem sStateVec2_zero (a m k : ℕ) : sStateVec2 a m k 0 = (qinState a m k 1 0 : ℝ) := by
  simp [sStateVec2_def]

@[simp]
theorem sStateVec2_one (a m k : ℕ) : sStateVec2 a m k 1 = (qinState a m k 1 1 : ℝ) := by
  simp [sStateVec2_def]

/-- Initial second s-state vector $\widehat{v_2}^{(0)} = (0, m)$. -/
theorem sStateVec2_init (a m : ℕ) : sStateVec2 a m 0 = intVec2 0 (m : ℤ) := by
  simp [sStateVec2_def]

/-- Squared Euclidean norm of `sStateVec2 a m k`. -/
theorem norm_sStateVec2_sq (a m k : ℕ) :
    ‖sStateVec2 a m k‖ ^ 2 =
      (qinState a m k 1 0 : ℝ) ^ 2 + (qinState a m k 1 1 : ℝ) ^ 2 := by
  rw [sStateVec2_def, norm_intVec2_sq]
  simp

/-- For every `k ≤ N`, `sStateVec2 a m k` belongs to $\Lambda(a, m)$. -/
theorem sStateVec2_mem_qinLattice {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {k : ℕ} (hk : k ≤ qinSteps a m ha hm hcop) :
    sStateVec2 a m k ∈ qinLattice a m := by
  rw [sStateVec2_def, intVec2_mem_qinLattice_iff]
  exact qinState_mod_row2 ha hm hcop hk

/-- For every `k ≤ N`, `sStateVec2 a m k` is nonzero. -/
theorem sStateVec2_ne_zero {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {k : ℕ} (hk : k ≤ qinSteps a m ha hm hcop) :
    sStateVec2 a m k ≠ 0 := by
  have hx := (qinState_pos_entries ha hm hcop hk).2.2.1
  rw [sStateVec2_def, intVec2_ne_zero_iff]
  exact Or.inr (by omega)

/-! ### 2. Lattice structure, bases, covolume (Theorem 4.1), and duality basis -/

/-- `qinLattice a m` inherits the discrete subspace topology from `stdIntLattice 2`. -/
instance instDiscreteTopologyQinLattice (a m : ℕ) : DiscreteTopology (qinLattice a m) :=
  DiscreteTopology.of_continuous_injective
    (f := Submodule.inclusion (qinLattice_le_stdIntLattice a m))
    (continuous_subtype_val.subtype_mk _)
    (Submodule.inclusion_injective (qinLattice_le_stdIntLattice a m))

/-- For `0 < m`, `qinLattice a m` spans `EuclideanSpace ℝ (Fin 2)` over `ℝ`, hence is a
full-rank `ℤ`-lattice. -/
theorem isZLattice_qinLattice {a m : ℕ} (hm : 0 < m) : IsZLattice ℝ (qinLattice a m) where
  span_top := by
    rw [eq_top_iff]
    intro v _
    have h1 : intVec2 1 (-(a : ℤ)) ∈ qinLattice a m := by
      rw [intVec2_mem_qinLattice_iff]; simp
    have h2 : intVec2 0 (m : ℤ) ∈ qinLattice a m := by
      rw [intVec2_mem_qinLattice_iff]; simp
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hv : v = (v 0) • intVec2 1 (-(a : ℤ)) +
        ((v 1 + (a : ℝ) * v 0) / (m : ℝ)) • intVec2 0 (m : ℤ) := by
      ext i
      fin_cases i
      · simp
      · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intVec2_one,
          Int.cast_neg, Int.cast_natCast]
        field_simp [hm_ne]
        ring
    rw [hv]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span h1))
      (Submodule.smul_mem _ _ (Submodule.subset_span h2))

private def qinInitCoordMap (a m : ℕ) : (Fin 2 → ℤ) →ₗ[ℤ] qinLattice a m where
  toFun c := ⟨intVec2 (c 0) (c 1 * (m : ℤ) - c 0 * (a : ℤ)), by
    rw [intVec2_mem_qinLattice_iff]
    exact ⟨c 1, by ring⟩⟩
  map_add' c₁ c₂ := by
    apply Subtype.ext
    simp only [Pi.add_apply, Submodule.coe_add, intVec2_add]
    congr 1
    ring
  map_smul' r c := by
    apply Subtype.ext
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, SetLike.val_smul, intVec2_smul]
    congr 1
    ring

private theorem qinInitCoordMap_bijective (a m : ℕ) (hm : 0 < m) :
    Function.Bijective (qinInitCoordMap a m) := by
  constructor
  · intro c₁ c₂ h
    have hval : intVec2 (c₁ 0) (c₁ 1 * (m : ℤ) - c₁ 0 * (a : ℤ)) =
        intVec2 (c₂ 0) (c₂ 1 * (m : ℤ) - c₂ 0 * (a : ℤ)) := congrArg Subtype.val h
    obtain ⟨h0, h1⟩ := intVec2_inj.mp hval
    have hm_ne : (m : ℤ) ≠ 0 := by omega
    have h1' : c₁ 1 = c₂ 1 := by
      rw [h0] at h1
      have : (c₁ 1 - c₂ 1) * (m : ℤ) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hm_ne)
    ext i
    fin_cases i
    · exact h0
    · exact h1'
  · rintro ⟨v, x, y, rfl, t, ht⟩
    refine ⟨![x, t], ?_⟩
    apply Subtype.ext
    simp only [qinInitCoordMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    congr 1
    linarith

/-- Initial `ℤ`-basis `((1, -a), (0, m))` of `qinLattice a m` for `0 < m` (Theorem 4.1, base
case). -/
noncomputable def qinInitBasis (a m : ℕ) (hm : 0 < m) :
    Module.Basis (Fin 2) ℤ (qinLattice a m) :=
  Module.Basis.ofEquivFun (LinearEquiv.ofBijective (qinInitCoordMap a m)
    (qinInitCoordMap_bijective a m hm)).symm

private theorem qinInitBasis_apply (a m : ℕ) (hm : 0 < m) (i : Fin 2) :
    qinInitBasis a m hm i = qinInitCoordMap a m (Pi.single i 1) := by
  apply (qinInitBasis a m hm).equivFun.injective
  ext j
  rw [Module.Basis.equivFun_self]
  have h : (qinInitBasis a m hm).equivFun (qinInitCoordMap a m (Pi.single i 1)) =
      Pi.single i 1 := by
    change (LinearEquiv.ofBijective (qinInitCoordMap a m)
      (qinInitCoordMap_bijective a m hm)).symm (qinInitCoordMap a m (Pi.single i 1)) =
      Pi.single i 1
    exact (LinearEquiv.ofBijective (qinInitCoordMap a m)
      (qinInitCoordMap_bijective a m hm)).symm_apply_apply (Pi.single i 1)
  rw [h, Pi.single_apply]
  by_cases hij : i = j <;> simp [hij, eq_comm]

@[simp]
theorem coe_qinInitBasis_zero (a m : ℕ) (hm : 0 < m) :
    (qinInitBasis a m hm 0 : EuclideanSpace ℝ (Fin 2)) = intVec2 1 (-(a : ℤ)) := by
  rw [qinInitBasis_apply]
  simp [qinInitCoordMap]

@[simp]
theorem coe_qinInitBasis_one (a m : ℕ) (hm : 0 < m) :
    (qinInitBasis a m hm 1 : EuclideanSpace ℝ (Fin 2)) = intVec2 0 (m : ℤ) := by
  rw [qinInitBasis_apply]
  simp [qinInitCoordMap]

private def rowLinearMap (U : Matrix (Fin 2) (Fin 2) ℤ) : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) where
  toFun c := ![U 0 0 * c 0 + U 1 0 * c 1, U 0 1 * c 0 + U 1 1 * c 1]
  map_add' c₁ c₂ := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' r c := by
    ext i
    fin_cases i <;> simp <;> ring

private def rowLinearEquiv (U : Matrix (Fin 2) (Fin 2) ℤ) (hU : U.det = 1) :
    (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
  let V : Matrix (Fin 2) (Fin 2) ℤ := mat2 (U 1 1) (-U 0 1) (-U 1 0) (U 0 0)
  have hdet : U 0 0 * U 1 1 - U 0 1 * U 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hU
  LinearEquiv.ofLinearMap (rowLinearMap U) (rowLinearMap V)
    (LinearMap.ext fun c ↦ by
      ext i
      fin_cases i
      · simp only [LinearMap.comp_apply, LinearMap.id_apply, rowLinearMap, LinearMap.coe_mk,
          AddHom.coe_mk, V, mat2_00, mat2_01, mat2_10, mat2_11, Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.zero_eta]
        calc U 0 0 * (U 1 1 * c 0 + -U 1 0 * c 1) + U 1 0 * (-U 0 1 * c 0 + U 0 0 * c 1)
            = (U 0 0 * U 1 1 - U 0 1 * U 1 0) * c 0 := by ring
          _ = c 0 := by rw [hdet, one_mul]
      · simp only [LinearMap.comp_apply, LinearMap.id_apply, rowLinearMap, LinearMap.coe_mk,
          AddHom.coe_mk, V, mat2_00, mat2_01, mat2_10, mat2_11, Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.mk_one]
        calc U 0 1 * (U 1 1 * c 0 + -U 1 0 * c 1) + U 1 1 * (-U 0 1 * c 0 + U 0 0 * c 1)
            = (U 0 0 * U 1 1 - U 0 1 * U 1 0) * c 1 := by ring
          _ = c 1 := by rw [hdet, one_mul])
    (LinearMap.ext fun c ↦ by
      ext i
      fin_cases i
      · simp only [LinearMap.comp_apply, LinearMap.id_apply, rowLinearMap, LinearMap.coe_mk,
          AddHom.coe_mk, V, mat2_00, mat2_01, mat2_10, mat2_11, Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.zero_eta]
        calc U 1 1 * (U 0 0 * c 0 + U 1 0 * c 1) + -U 1 0 * (U 0 1 * c 0 + U 1 1 * c 1)
            = (U 0 0 * U 1 1 - U 0 1 * U 1 0) * c 0 := by ring
          _ = c 0 := by rw [hdet, one_mul]
      · simp only [LinearMap.comp_apply, LinearMap.id_apply, rowLinearMap, LinearMap.coe_mk,
          AddHom.coe_mk, V, mat2_00, mat2_01, mat2_10, mat2_11, Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.mk_one]
        calc -U 0 1 * (U 0 0 * c 0 + U 1 0 * c 1) + U 0 0 * (U 0 1 * c 0 + U 1 1 * c 1)
            = (U 0 0 * U 1 1 - U 0 1 * U 1 0) * c 1 := by ring
          _ = c 1 := by rw [hdet, one_mul])

/-- Transform a `ℤ`-basis `(b 0, b 1)` of an abelian group `M` by left-multiplying the row-vector
matrix by a unimodular matrix `U : Matrix (Fin 2) (Fin 2) ℤ` with `U.det = 1`. -/
noncomputable def unimodularRowBasis {M : Type*} [AddCommGroup M]
    (b : Module.Basis (Fin 2) ℤ M) (U : Matrix (Fin 2) (Fin 2) ℤ) (hU : U.det = 1) :
    Module.Basis (Fin 2) ℤ M :=
  Module.Basis.ofEquivFun (b.equivFun.trans (rowLinearEquiv U hU).symm)

private theorem unimodularRowBasis_apply {M : Type*} [AddCommGroup M]
    (b : Module.Basis (Fin 2) ℤ M) (U : Matrix (Fin 2) (Fin 2) ℤ) (hU : U.det = 1) (i : Fin 2) :
    unimodularRowBasis b U hU i = b.equivFun.symm (rowLinearMap U (Pi.single i 1)) := by
  apply (unimodularRowBasis b U hU).equivFun.injective
  ext j
  rw [Module.Basis.equivFun_self]
  have h : (unimodularRowBasis b U hU).equivFun
      (b.equivFun.symm (rowLinearMap U (Pi.single i 1))) = Pi.single i 1 := by
    change (rowLinearEquiv U hU).symm
      (b.equivFun (b.equivFun.symm (rowLinearMap U (Pi.single i 1)))) = Pi.single i 1
    rw [LinearEquiv.apply_symm_apply]
    exact (rowLinearEquiv U hU).symm_apply_apply (Pi.single i 1)
  rw [h, Pi.single_apply]
  by_cases hij : i = j <;> simp [hij, eq_comm]

@[simp]
theorem unimodularRowBasis_zero {M : Type*} [AddCommGroup M]
    (b : Module.Basis (Fin 2) ℤ M) (U : Matrix (Fin 2) (Fin 2) ℤ) (hU : U.det = 1) :
    unimodularRowBasis b U hU 0 = U 0 0 • b 0 + U 0 1 • b 1 := by
  rw [unimodularRowBasis_apply, Module.Basis.equivFun_symm_apply, Fin.sum_univ_two]
  simp [rowLinearMap]

@[simp]
theorem unimodularRowBasis_one {M : Type*} [AddCommGroup M]
    (b : Module.Basis (Fin 2) ℤ M) (U : Matrix (Fin 2) (Fin 2) ℤ) (hU : U.det = 1) :
    unimodularRowBasis b U hU 1 = U 1 0 • b 0 + U 1 1 • b 1 := by
  rw [unimodularRowBasis_apply, Module.Basis.equivFun_symm_apply, Fin.sum_univ_two]
  simp [rowLinearMap]

/-- Theorem 4.1 (basis part): for every `k ≤ N`, the rows of the `k`-th s-state
$\widehat{\mathcal{X}_k}$ form a `ℤ`-basis of $\Lambda(a, m)$, obtained from the initial basis
by unimodular step transformations. -/
noncomputable def qinSStateBasis {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) :
    (k : ℕ) → k ≤ qinSteps a m ha hm hcop → Module.Basis (Fin 2) ℤ (qinLattice a m)
  | 0, _ => qinInitBasis a m (by omega)
  | k + 1, hk =>
    unimodularRowBasis (qinSStateBasis ha hm hcop k (Nat.le_of_succ_le hk))
      (stepMatrix (k + 1) (qinQuot a m (k + 1))) (det_stepMatrix _ _)

private theorem sStateVec_eq_qinSState_row (a m k : ℕ) :
    sStateVec1 a m k = intVec2 (qinSState a m k 0 0) (qinSState a m k 0 1) ∧
      sStateVec2 a m k = intVec2 (qinSState a m k 1 0) (qinSState a m k 1 1) := by
  simp [sStateVec1_def, sStateVec2_def]

private theorem coe_qinSStateBasis_pair {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) (k : ℕ) (hk : k ≤ qinSteps a m ha hm hcop) :
    (qinSStateBasis ha hm hcop k hk 0 : EuclideanSpace ℝ (Fin 2)) = sStateVec1 a m k ∧
      (qinSStateBasis ha hm hcop k hk 1 : EuclideanSpace ℝ (Fin 2)) = sStateVec2 a m k := by
  induction k with
  | zero =>
    simp [qinSStateBasis, sStateVec1_init, sStateVec2_init]
  | succ k ih =>
    obtain ⟨ih0, ih1⟩ := ih (Nat.le_of_succ_le hk)
    set U := stepMatrix (k + 1) (qinQuot a m (k + 1))
    have hstep : qinSState a m (k + 1) = U * qinSState a m k := by
      simpa [U] using qinSState_step_eq ha hm hcop (Nat.succ_pos k) hk
    obtain ⟨hr0, hr1⟩ := sStateVec_eq_qinSState_row a m k
    obtain ⟨hr0', hr1'⟩ := sStateVec_eq_qinSState_row a m (k + 1)
    constructor
    · simp only [qinSStateBasis, unimodularRowBasis_zero, Submodule.coe_add, SetLike.val_smul,
        ih0, ih1, hr0, hr1, intVec2_smul, intVec2_add, hr0', hstep, Matrix.mul_apply,
        Fin.sum_univ_two, U]
    · simp only [qinSStateBasis, unimodularRowBasis_one, Submodule.coe_add, SetLike.val_smul,
        ih0, ih1, hr0, hr1, intVec2_smul, intVec2_add, hr1', hstep, Matrix.mul_apply,
        Fin.sum_univ_two, U]

/-- The first vector of `qinSStateBasis` is $\widehat{v_1}^{(k)}$. -/
@[simp]
theorem coe_qinSStateBasis_zero {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    (k : ℕ) (hk : k ≤ qinSteps a m ha hm hcop) :
    (qinSStateBasis ha hm hcop k hk 0 : EuclideanSpace ℝ (Fin 2)) = sStateVec1 a m k :=
  (coe_qinSStateBasis_pair ha hm hcop k hk).1

/-- The second vector of `qinSStateBasis` is $\widehat{v_2}^{(k)}$. -/
@[simp]
theorem coe_qinSStateBasis_one {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    (k : ℕ) (hk : k ≤ qinSteps a m ha hm hcop) :
    (qinSStateBasis ha hm hcop k hk 1 : EuclideanSpace ℝ (Fin 2)) = sStateVec2 a m k :=
  (coe_qinSStateBasis_pair ha hm hcop k hk).2

/-- Theorem 4.1 (volume/covolume part): the covolume of $\Lambda(a, m)$ is `m`. -/
theorem covolume_qinLattice {a m : ℕ} (hm : 0 < m) :
    ZLattice.covolume (qinLattice a m) = (m : ℝ) := by
  have : IsZLattice ℝ (qinLattice a m) := isZLattice_qinLattice hm
  let e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) ℝ
  let b₀ : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := e.toBasis
  rw [ZLattice.covolume_eq_det_mul_measureReal (qinLattice a m) MeasureTheory.volume
    (qinInitBasis a m hm) b₀]
  have hvol : MeasureTheory.volume.real (ZSpan.fundamentalDomain b₀) = 1 := by
    rw [MeasureTheory.measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped b₀ _)]
    have hpar : MeasureTheory.volume (parallelepiped b₀) = 1 := by
      simpa [b₀] using e.volume_parallelepiped
    simp [MeasureTheory.measureReal_def, hpar]
  have hdet : b₀.det ((↑) ∘ ⇑(qinInitBasis a m hm)) = (m : ℝ) := by
    rw [Module.Basis.det_apply, Matrix.det_fin_two]
    simp [b₀, e, Module.Basis.toMatrix_apply]
  rw [hvol, hdet, mul_one, abs_of_nonneg (Nat.cast_nonneg m)]

/-- Duality basis remark: $\begin{pmatrix} a^{-1} \bmod m & -1 \\ m & 0 \end{pmatrix}$ forms a
`ℤ`-basis of $\Lambda(a, m)$, obtained from the final s-state basis by unimodular multiplication
with $\begin{pmatrix} 1 & 0 \\ x_{22}^{(N)} & 1 \end{pmatrix}$. -/
noncomputable def qinDualBasis {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) :
    Module.Basis (Fin 2) ℤ (qinLattice a m) :=
  unimodularRowBasis (qinSStateBasis ha hm hcop (qinSteps a m ha hm hcop) le_rfl)
    (mat2 1 0 (qinState a m (qinSteps a m ha hm hcop) 1 1 : ℤ) 1) (by simp)

/-- First vector of `qinDualBasis` is $(a^{-1} \bmod m, -1)$. -/
@[simp]
theorem coe_qinDualBasis_zero {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) :
    (qinDualBasis ha hm hcop 0 : EuclideanSpace ℝ (Fin 2)) =
      intVec2 (qinInverse a m ha hm hcop : ℤ) (-1) := by
  let N := qinSteps a m ha hm hcop
  let U := mat2 1 0 (qinState a m N 1 1 : ℤ) 1
  have hdual : U * qinSState a m N =
      mat2 (qinInverse a m ha hm hcop : ℤ) (-1) (m : ℤ) 0 :=
    duality_mul_qinSState_final ha hm hcop
  obtain ⟨hr0, hr1⟩ := sStateVec_eq_qinSState_row a m N
  have h00 : (U * qinSState a m N) 0 0 = (qinInverse a m ha hm hcop : ℤ) := by
    rw [hdual, mat2_00]
  have h01 : (U * qinSState a m N) 0 1 = -1 := by
    rw [hdual, mat2_01]
  rw [qinDualBasis, unimodularRowBasis_zero, Submodule.coe_add, SetLike.val_smul, SetLike.val_smul,
    coe_qinSStateBasis_zero, coe_qinSStateBasis_one]
  change U 0 0 • sStateVec1 a m N + U 0 1 • sStateVec2 a m N = _
  rw [hr0, hr1, intVec2_smul, intVec2_smul, intVec2_add, ← h00, ← h01]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Second vector of `qinDualBasis` is $(m, 0)$. -/
@[simp]
theorem coe_qinDualBasis_one {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) :
    (qinDualBasis ha hm hcop 1 : EuclideanSpace ℝ (Fin 2)) = intVec2 (m : ℤ) 0 := by
  let N := qinSteps a m ha hm hcop
  let U := mat2 1 0 (qinState a m N 1 1 : ℤ) 1
  have hdual : U * qinSState a m N =
      mat2 (qinInverse a m ha hm hcop : ℤ) (-1) (m : ℤ) 0 :=
    duality_mul_qinSState_final ha hm hcop
  obtain ⟨hr0, hr1⟩ := sStateVec_eq_qinSState_row a m N
  have h10 : (U * qinSState a m N) 1 0 = (m : ℤ) := by
    rw [hdual, mat2_10]
  have h11 : (U * qinSState a m N) 1 1 = 0 := by
    rw [hdual, mat2_11]
  rw [qinDualBasis, unimodularRowBasis_one, Submodule.coe_add, SetLike.val_smul, SetLike.val_smul,
    coe_qinSStateBasis_zero, coe_qinSStateBasis_one]
  change U 1 0 • sStateVec1 a m N + U 1 1 • sStateVec2 a m N = _
  rw [hr0, hr1, intVec2_smul, intVec2_smul, intVec2_add, ← h10, ← h11]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-! ### 3. Shortest vectors and Proposition 4.1 -/

/-- A vector `v` is a shortest nonzero vector of $\Lambda(a, m)$ if `v ∈ qinLattice a m`, `v ≠ 0`,
and its Euclidean norm attains `EuclideanLattice.shortestVector (qinLattice a m)`. -/
def IsShortestVector (a m : ℕ) (v : EuclideanSpace ℝ (Fin 2)) : Prop :=
  v ∈ qinLattice a m ∧ v ≠ 0 ∧ ‖v‖ = EuclideanLattice.shortestVector (qinLattice a m)

/-- Definitional unfolding of `IsShortestVector`. -/
theorem isShortestVector_def (a m : ℕ) (v : EuclideanSpace ℝ (Fin 2)) :
    IsShortestVector a m v ↔
      v ∈ qinLattice a m ∧ v ≠ 0 ∧ ‖v‖ = EuclideanLattice.shortestVector (qinLattice a m) := by
  rfl

/-- For `0 < m`, `v` is a shortest vector of $\Lambda(a, m)$ iff `v ∈ qinLattice a m`, `v ≠ 0`,
and `‖v‖ ≤ ‖w‖` for every nonzero `w ∈ qinLattice a m`. -/
theorem isShortestVector_iff_forall_le {a m : ℕ} (hm : 0 < m) {v : EuclideanSpace ℝ (Fin 2)} :
    IsShortestVector a m v ↔
      v ∈ qinLattice a m ∧ v ≠ 0 ∧ ∀ w ∈ qinLattice a m, w ≠ 0 → ‖v‖ ≤ ‖w‖ := by
  have : IsZLattice ℝ (qinLattice a m) := isZLattice_qinLattice hm
  rw [isShortestVector_def]
  constructor
  · rintro ⟨hvL, hv0, hnorm⟩
    exact ⟨hvL, hv0, fun w hwL hw0 ↦ hnorm ▸ EuclideanLattice.shortestVector_le_norm hwL hw0⟩
  · rintro ⟨hvL, hv0, hle⟩
    refine ⟨hvL, hv0, le_antisymm ?_ (EuclideanLattice.shortestVector_le_norm hvL hv0)⟩
    exact (EuclideanLattice.le_shortestVector_iff (L := qinLattice a m) (by decide)).mpr hle

/-- Negation preserves the shortest-vector property. -/
theorem isShortestVector_neg_iff {a m : ℕ} {v : EuclideanSpace ℝ (Fin 2)} :
    IsShortestVector a m (-v) ↔ IsShortestVector a m v := by
  simp [isShortestVector_def]

/-- For `0 < m`, $\Lambda(a, m)$ admits a shortest nonzero vector. -/
theorem exists_isShortestVector {a m : ℕ} (hm : 0 < m) :
    ∃ v, IsShortestVector a m v := by
  have : IsZLattice ℝ (qinLattice a m) := isZLattice_qinLattice hm
  exact EuclideanLattice.exists_mem_ne_zero_norm_eq_shortestVector (qinLattice a m) (by decide)

/-- Coordinate-swap duality between $\Lambda(a, m)$ and $\Lambda(a^{-1} \bmod m, m)$:
`(x, y) ∈ Λ(a, m) ↔ (y, x) ∈ Λ(a⁻¹ mod m, m)`. -/
theorem mem_qinLattice_swap_iff {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {x y : ℤ} :
    intVec2 x y ∈ qinLattice a m ↔
      intVec2 y x ∈ qinLattice (qinInverse a m ha hm hcop) m := by
  set b := qinInverse a m ha hm hcop
  have hmod : ((b * a : ℕ) : ℤ) ≡ (1 : ℤ) [ZMOD (m : ℤ)] :=
    Int.natCast_modEq_iff.mpr (qinInverse_mul_modEq ha hm hcop)
  have hba : (m : ℤ) ∣ (b : ℤ) * (a : ℤ) - 1 := by
    have h1 := Int.modEq_iff_dvd.mp hmod.symm
    simpa [Nat.cast_mul] using h1
  rw [intVec2_mem_qinLattice_iff, intVec2_mem_qinLattice_iff]
  constructor
  · intro h
    have hmul : (m : ℤ) ∣ (b : ℤ) * ((a : ℤ) * x + y) := dvd_mul_of_dvd_right h (b : ℤ)
    have hsub : (m : ℤ) ∣ ((b : ℤ) * (a : ℤ) - 1) * x := dvd_mul_of_dvd_left hba x
    have heq : (b : ℤ) * y + x =
        (b : ℤ) * ((a : ℤ) * x + y) - ((b : ℤ) * (a : ℤ) - 1) * x := by ring
    rw [heq]
    exact dvd_sub hmul hsub
  · intro h
    have hmul : (m : ℤ) ∣ (a : ℤ) * ((b : ℤ) * y + x) := dvd_mul_of_dvd_right h (a : ℤ)
    have hsub : (m : ℤ) ∣ ((b : ℤ) * (a : ℤ) - 1) * y := dvd_mul_of_dvd_left hba y
    have heq : (a : ℤ) * x + y =
        (a : ℤ) * ((b : ℤ) * y + x) - ((b : ℤ) * (a : ℤ) - 1) * y := by ring
    rw [heq]
    exact dvd_sub hmul hsub

private theorem initial_sq_le_of_sq_lt {a m : ℕ} (hsq : a ^ 2 < m)
    {k₁ k₂ : ℤ} (hne : k₁ ≠ 0 ∨ k₂ * (m : ℤ) - k₁ * (a : ℤ) ≠ 0) :
    (a : ℤ) ^ 2 + 1 ≤ k₁ ^ 2 + (k₂ * (m : ℤ) - k₁ * (a : ℤ)) ^ 2 := by
  by_contra hlt
  have hle : k₁ ^ 2 + (k₂ * (m : ℤ) - k₁ * (a : ℤ)) ^ 2 ≤ (a : ℤ) ^ 2 := by linarith
  have hsqZ : (a : ℤ) ^ 2 < (m : ℤ) := by exact_mod_cast hsq
  have ha0 : (0 : ℤ) ≤ (a : ℤ) := Nat.cast_nonneg a
  have ha_le_sq : (a : ℤ) ≤ (a : ℤ) ^ 2 := by
    have : a ≤ a ^ 2 := by
      rcases a with _ | a
      · simp
      · rw [sq]; exact Nat.le_mul_self _
    exact_mod_cast this
  -- First rule out `k₁ = 0`.
  have hk1_ne : k₁ ≠ 0 := by
    intro hk0
    subst hk0
    simp only [zero_mul, sub_zero, ne_eq, not_true_eq_false, false_or] at hne
    have hk2_ne : k₂ ≠ 0 := fun h0 ↦ hne (by simp [h0])
    have hk2_sq : (1 : ℤ) ≤ k₂ ^ 2 := by
      rcases lt_or_gt_of_ne hk2_ne with hneg | hpos <;> nlinarith
    have hm_sq : (a : ℤ) ^ 2 < (m : ℤ) ^ 2 := by nlinarith
    nlinarith
  -- Replace `(k₁, k₂)` by `(-k₁, -k₂)` if `k₁ < 0` so that `1 ≤ k₁`.
  suffices hpos : ∀ p q : ℤ, 1 ≤ p →
      p ^ 2 + (q * (m : ℤ) - p * (a : ℤ)) ^ 2 ≤ (a : ℤ) ^ 2 → False by
    rcases lt_or_gt_of_ne hk1_ne with hneg | hgt
    · refine hpos (-k₁) (-k₂) (by omega) ?_
      have heq : (-k₁) ^ 2 + ((-k₂) * (m : ℤ) - (-k₁) * (a : ℤ)) ^ 2 =
          k₁ ^ 2 + (k₂ * (m : ℤ) - k₁ * (a : ℤ)) ^ 2 := by ring
      linarith
    · exact hpos k₁ k₂ (by omega) hle
  intro p q hp hbound
  -- Since `p^2 ≤ a^2` and `p ≥ 1`, we have `p ≤ a`.
  have hp_le : p ≤ (a : ℤ) := by nlinarith
  -- If `q ≤ 0`, then `q * m - p * a ≤ -a`, so `p^2 + (q*m - p*a)^2 ≥ 1 + a^2`.
  have hq_pos : 1 ≤ q := by
    by_contra hq_le
    push Not at hq_le
    have hneg : q * (m : ℤ) - p * (a : ℤ) ≤ -(a : ℤ) := by nlinarith
    nlinarith
  -- Since `q * m - p * a ≥ (q - 1) * m + (m - a^2)`, we must have `q = 1`.
  have hq_eq : q = 1 := by
    by_contra hq_ne
    have hq2 : 2 ≤ q := by omega
    have hbig : (a : ℤ) < q * (m : ℤ) - p * (a : ℤ) := by nlinarith
    nlinarith
  subst hq_eq
  rw [one_mul] at hbound
  -- Now `p^2 + (m - p * a)^2 ≤ a^2`: split on `p = a` vs `p < a`.
  rcases eq_or_lt_of_le hp_le with rfl | hp_lt
  · have hdiff : (m : ℤ) - (a : ℤ) * (a : ℤ) ≠ 0 := by nlinarith
    have hdiff_sq : (1 : ℤ) ≤ ((m : ℤ) - (a : ℤ) * (a : ℤ)) ^ 2 := by
      rcases lt_or_gt_of_ne hdiff with h1 | h1 <;> nlinarith
    nlinarith
  · have hbig : (a : ℤ) < (m : ℤ) - p * (a : ℤ) := by nlinarith
    nlinarith

/-- Proposition 4.1(1): if $a^2 < m$, then $(1, -a)$ is a shortest vector of $\Lambda(a, m)$. -/
theorem isShortestVector_initial_of_sq_lt {a m : ℕ} (hsq : a ^ 2 < m) :
    IsShortestVector a m (intVec2 1 (-(a : ℤ))) := by
  have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hsq
  rw [isShortestVector_iff_forall_le hm0]
  refine ⟨by rw [intVec2_mem_qinLattice_iff]; simp,
    intVec2_ne_zero_iff.mpr (Or.inl one_ne_zero), ?_⟩
  rintro w ⟨x, y, rfl, t, ht⟩ hw0
  have hy : y = t * (m : ℤ) - x * (a : ℤ) := by linarith
  have hne : x ≠ 0 ∨ t * (m : ℤ) - x * (a : ℤ) ≠ 0 := by
    rw [← hy]
    exact intVec2_ne_zero_iff.mp hw0
  have hint := initial_sq_le_of_sq_lt hsq hne
  have hsq_le : ‖intVec2 1 (-(a : ℤ))‖ ^ 2 ≤ ‖intVec2 x y‖ ^ 2 := by
    rw [norm_intVec2_sq, norm_intVec2_sq, hy]
    have hreal : ((a : ℝ) ^ 2 + 1) ≤
        ((x : ℝ) ^ 2 + ((t : ℝ) * (m : ℝ) - (x : ℝ) * (a : ℝ)) ^ 2) := by
      exact_mod_cast hint
    push_cast
    nlinarith
  nlinarith [norm_nonneg (intVec2 1 (-(a : ℤ))), norm_nonneg (intVec2 x y)]

/-- Proposition 4.1(2): if $(a^{-1} \bmod m)^2 < m$, then $(a^{-1} \bmod m, -1)$ is a shortest
vector of $\Lambda(a, m)$. -/
theorem isShortestVector_dual_of_sq_lt {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) (hsq : (qinInverse a m ha hm hcop) ^ 2 < m) :
    IsShortestVector a m (intVec2 (qinInverse a m ha hm hcop : ℤ) (-1)) := by
  set b := qinInverse a m ha hm hcop
  have hinit : IsShortestVector b m (intVec2 (-1) (b : ℤ)) := by
    have h := isShortestVector_initial_of_sq_lt hsq
    have hneg : -intVec2 1 (-(b : ℤ)) = intVec2 (-1) (b : ℤ) := by simp
    exact hneg ▸ isShortestVector_neg_iff.mpr h
  obtain ⟨hmem_b, _, hmin_b⟩ := (isShortestVector_iff_forall_le (by omega)).mp hinit
  rw [isShortestVector_iff_forall_le (by omega)]
  refine ⟨(mem_qinLattice_swap_iff ha hm hcop).mpr hmem_b,
    intVec2_ne_zero_iff.mpr (Or.inr (by omega)), ?_⟩
  rintro w ⟨x, y, rfl, hdvd⟩ hw0
  have hw_b : intVec2 y x ∈ qinLattice b m :=
    (mem_qinLattice_swap_iff ha hm hcop).mp (intVec2_mem_qinLattice_iff.mpr hdvd)
  have hw_b0 : intVec2 y x ≠ 0 := by
    rw [intVec2_ne_zero_iff] at hw0 ⊢
    exact hw0.symm
  have hle := hmin_b (intVec2 y x) hw_b hw_b0
  have hnorm_v : ‖intVec2 (b : ℤ) (-1)‖ = ‖intVec2 (-1) (b : ℤ)‖ := by
    have hsq1 : ‖intVec2 (b : ℤ) (-1)‖ ^ 2 = ‖intVec2 (-1) (b : ℤ)‖ ^ 2 := by
      rw [norm_intVec2_sq, norm_intVec2_sq]; ring
    nlinarith [norm_nonneg (intVec2 (b : ℤ) (-1)), norm_nonneg (intVec2 (-1) (b : ℤ))]
  have hnorm_w : ‖intVec2 x y‖ = ‖intVec2 y x‖ := by
    have hsq2 : ‖intVec2 x y‖ ^ 2 = ‖intVec2 y x‖ ^ 2 := by
      rw [norm_intVec2_sq, norm_intVec2_sq]; ring
    nlinarith [norm_nonneg (intVec2 x y), norm_nonneg (intVec2 y x)]
  linarith

/-- Proposition 4.1(1) stated directly for the initial s-state vector `sStateVec1 a m 0`. -/
theorem isShortestVector_sStateVec1_zero_of_sq_lt {a m : ℕ} (hsq : a ^ 2 < m) :
    IsShortestVector a m (sStateVec1 a m 0) := by
  rw [sStateVec1_init]
  exact isShortestVector_initial_of_sq_lt hsq

/-- Proposition 4.1(2) stated directly for the final s-state vector `sStateVec1 a m N`. -/
theorem isShortestVector_sStateVec1_final_of_sq_lt {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) (hsq : (qinInverse a m ha hm hcop) ^ 2 < m) :
    IsShortestVector a m (sStateVec1 a m (qinSteps a m ha hm hcop)) := by
  rw [sStateVec1_final ha hm hcop]
  exact isShortestVector_dual_of_sq_lt ha hm hcop hsq

end Papers.arxiv_2310_09103
