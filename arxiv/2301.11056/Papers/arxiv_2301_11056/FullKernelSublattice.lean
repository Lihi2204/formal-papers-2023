module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis Bright, "A New Lower Bound in the
   $abc$ Conjecture", arXiv:2301.11056 (v2), https://arxiv.org/abs/2301.11056v2, DOI:
   https://doi.org/10.4153/S0008439523000784. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2301_11056.OddPrimeLattice

import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.PrimeCounting
import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.NumberTheory.PrimeCounting

/-!
# The Full-Rank Extended Odd Prime and Kernel Sublattices

This module formalizes Subsection 2.4 of Curtis Bright,
*A new lower bound in the $abc$ conjecture* (`arXiv:2301.11056`):

1. **Full-rank basis and lattices (`extraBasisVec`, `fullOddPrimeBasisVec`, `fullOddPrimeBasis`,
   `fullOddPrimeLattice`, `fullKernelSublattice`)**: adjoining $\mathbf{b}_{n+1} =
   (0, \dots, 0, n^3)$ to $L_n$ and $L_{n,m}$ to obtain full-rank discrete $\mathbb{Z}$-lattices
   $\overline{L}_n$ and $\overline{L}_{n,m}$ in $\mathbb{R}^{n+1}$.
2. **Covolume formula (`covolume_fullKernelSublattice`, Lemma 2.5 / )**:
   $\mathrm{covol}(\overline{L}_{n,m}) = 2^{m-1} n^3 \prod_{i=1}^n \log p_i$ for $n \ge 2$ and
   $m \ge 1$.
3. **Asymptotic root-covolume bound (`covolume_fullKernelSublattice_rpow_isBigO`,
   Lemma 2.6 / )**:
   $\mathrm{covol}(\overline{L}_{n,m(n)})^{1/(n+1)} = O(n^{1+\varepsilon})$ whenever
   $m(n) \sim n \log_2 n$.
4. **Last-coordinate $\ell_1$ lower bound (`n_cube_mul_abs_last_le_l1Norm`,
   Lemma 2.7 / )**:
   $n^3 |e_{n+1}| \le \|\mathbf{x}\|_1$ for $\mathbf{x} = \sum_{i=1}^{n+1} e_i \mathbf{b}_i$.

## Main declarations

- `extraBasisVec`, `extraBasisVec_def`
- `fullOddPrimeBasisVec`, `fullOddPrimeBasisVec_def`, `linearIndependent_real_fullOddPrimeBasisVec`,
  `fullOddPrimeBasis`
- `fullOddPrimeLattice`, `fullOddPrimeLattice_def`, `fullKernelSublattice`,
  `fullKernelSublattice_def`, `discreteTopology_fullKernelSublattice`,
  `isZLattice_fullKernelSublattice`
- `covolume_fullKernelSublattice`, `covolume_fullKernelSublattice_rpow_isBigO`,
  `n_cube_mul_abs_last_le_l1Norm`

## Source correspondence

- `abc-lower-clean.tex`, Subsection 2.4:
  `extraBasisVec`, `fullOddPrimeBasisVec`, `fullOddPrimeBasis`, `fullOddPrimeLattice`,
  `fullKernelSublattice`, `discreteTopology_fullKernelSublattice`,
  `isZLattice_fullKernelSublattice`, `covolume_fullKernelSublattice`.
- `abc-lower-clean.tex`, Subsection 2.4:
  `covolume_fullKernelSublattice_rpow_isBigO`.
- `abc-lower-clean.tex`, Subsection 2.4:
  `n_cube_mul_abs_last_le_l1Norm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_11056

open Asymptotics Filter Finset MeasureTheory Module Submodule
open scoped Topology

/-! ### Full-Rank Extended Lattices and Covolume Estimates -/

/-- The `(n + 1)`-st basis vector `b_{n+1} = (0, ..., 0, n^3)` used to extend `L_n` and `L_{n,m}`
to full-rank lattices in `ℝ^{n+1}`. -/
noncomputable def extraBasisVec (n : ℕ) : Fin (n + 1) → ℝ :=
  Pi.single (Fin.last n) ((n : ℝ) ^ 3)

/-- Definitional equation for `extraBasisVec`. -/
theorem extraBasisVec_def (n : ℕ) :
    extraBasisVec n = Pi.single (Fin.last n) ((n : ℝ) ^ 3) :=
  rfl

@[simp]
private theorem extraBasisVec_last (n : ℕ) :
    extraBasisVec n (Fin.last n) = (n : ℝ) ^ 3 := by
  simp [extraBasisVec]

@[simp]
private theorem extraBasisVec_castSucc (n : ℕ) (k : Fin n) :
    extraBasisVec n k.castSucc = 0 := by
  simp [extraBasisVec, Fin.castSucc_ne_last k]

/-- The family of `n + 1` vectors `b_1, ..., b_n, b_{n+1}` in `ℝ^{n+1}`. -/
noncomputable def fullOddPrimeBasisVec (n : ℕ) (j : Fin (n + 1)) : Fin (n + 1) → ℝ :=
  Fin.lastCases (extraBasisVec n) (oddPrimeBasisVec n) j

/-- Definitional equation for `fullOddPrimeBasisVec`. -/
theorem fullOddPrimeBasisVec_def (n : ℕ) (j : Fin (n + 1)) :
    fullOddPrimeBasisVec n j = Fin.lastCases (extraBasisVec n) (oddPrimeBasisVec n) j :=
  rfl

@[simp]
private theorem fullOddPrimeBasisVec_castSucc (n : ℕ) (i : Fin n) :
    fullOddPrimeBasisVec n i.castSucc = oddPrimeBasisVec n i :=
  Fin.lastCases_castSucc i

@[simp]
private theorem fullOddPrimeBasisVec_last (n : ℕ) :
    fullOddPrimeBasisVec n (Fin.last n) = extraBasisVec n :=
  Fin.lastCases_last

private theorem fullOddPrimeBasisVec_upperTriangular (n : ℕ) {i j : Fin (n + 1)} (h : j < i) :
    fullOddPrimeBasisVec n i j = 0 := by
  obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr
    (Fin.ne_of_lt (lt_of_lt_of_le h (Fin.is_le i)))
  induction i using Fin.lastCases with
  | last =>
    rw [fullOddPrimeBasisVec_last, extraBasisVec_castSucc]
  | cast l =>
    rw [fullOddPrimeBasisVec_castSucc]
    exact oddPrimeBasisVec_castSucc_of_ne n (Fin.ne_of_lt (Fin.castSucc_lt_castSucc_iff.mp h))

private theorem fullOddPrimeBasisVec_diag (n : ℕ) (j : Fin (n + 1)) :
    fullOddPrimeBasisVec n j j =
      Fin.lastCases ((n : ℝ) ^ 3) (fun i : Fin n ↦ Real.log (oddPrime i)) j := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp
  · simp

private theorem det_fullOddPrimeBasisVec (n : ℕ) :
    (Matrix.of (fullOddPrimeBasisVec n)).det =
      (n : ℝ) ^ 3 * ∏ i : Fin n, Real.log (oddPrime i) := by
  rw [Matrix.det_of_isUpperTriangular (M := Matrix.of (fullOddPrimeBasisVec n))
    fun _ _ h ↦ fullOddPrimeBasisVec_upperTriangular n h, Fin.prod_univ_castSucc]
  simp only [Matrix.of_apply, fullOddPrimeBasisVec_diag, Fin.lastCases_castSucc,
    Fin.lastCases_last, mul_comm]

/-- Linear independence over `ℝ` of `fullOddPrimeBasisVec n` for `1 ≤ n`. -/
theorem linearIndependent_real_fullOddPrimeBasisVec {n : ℕ} (hn : 1 ≤ n) :
    LinearIndependent ℝ (fullOddPrimeBasisVec n) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hfront : ∀ i : Fin n, c i.castSucc = 0 := by
    intro i
    have hi := congrFun hc i.castSucc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fin.sum_univ_castSucc, fullOddPrimeBasisVec_castSucc, fullOddPrimeBasisVec_last,
      extraBasisVec_castSucc, mul_zero, add_zero] at hi
    rw [Finset.sum_eq_single i] at hi
    · rw [oddPrimeBasisVec_castSucc_self, mul_eq_zero] at hi
      exact hi.resolve_right (log_oddPrime_pos i).ne'
    · intro k _ hki
      rw [oddPrimeBasisVec_castSucc_of_ne n hki.symm, mul_zero]
    · intro him
      exact absurd (Finset.mem_univ i) him
  have hlast : c (Fin.last n) = 0 := by
    have h0 := congrFun hc (Fin.last n)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fin.sum_univ_castSucc, fullOddPrimeBasisVec_castSucc, oddPrimeBasisVec_last,
      fullOddPrimeBasisVec_last, extraBasisVec_last] at h0
    simp only [hfront, zero_mul, Finset.sum_const_zero, zero_add, mul_eq_zero] at h0
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 3 := pow_pos (by exact_mod_cast hn) 3
    exact h0.resolve_right hn_pos.ne'
  intro j
  exact Fin.lastCases hlast hfront j

/-- Upper-triangular `ℝ`-basis of `ℝ^{n+1}` with diagonal `log p_1, ..., log p_n, n^3` for
`1 ≤ n`. -/
noncomputable def fullOddPrimeBasis {n : ℕ} (hn : 1 ≤ n) :
    Basis (Fin (n + 1)) ℝ (Fin (n + 1) → ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_real_fullOddPrimeBasisVec hn)
    (by simp)

/-- The extended full-rank odd prime lattice `\overline{L}_n ⊆ ℝ^{n+1}`. -/
noncomputable def fullOddPrimeLattice (n : ℕ) : Submodule ℤ (Fin (n + 1) → ℝ) :=
  Submodule.span ℤ (Set.range (fullOddPrimeBasisVec n))

/-- Definitional equation for `fullOddPrimeLattice`. -/
theorem fullOddPrimeLattice_def (n : ℕ) :
    fullOddPrimeLattice n = Submodule.span ℤ (Set.range (fullOddPrimeBasisVec n)) :=
  rfl

private theorem fullOddPrimeLattice_eq_sup (n : ℕ) :
    fullOddPrimeLattice n = oddPrimeLattice n ⊔ Submodule.span ℤ {extraBasisVec n} := by
  have hrange : Set.range (fullOddPrimeBasisVec n) =
      Set.range (oddPrimeBasisVec n) ∪ {extraBasisVec n} := by
    ext x
    simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · right; simp
      · left; exact ⟨i, by simp⟩
    · rintro (⟨i, rfl⟩ | rfl)
      · exact ⟨i.castSucc, by simp⟩
      · exact ⟨Fin.last n, by simp⟩
  rw [fullOddPrimeLattice_def, hrange, Submodule.span_union, oddPrimeLattice_def]

/-- The extended full-rank kernel sublattice `\overline{L}_{n,m} ⊆ ℝ^{n+1}`. -/
noncomputable def fullKernelSublattice (n m : ℕ) : Submodule ℤ (Fin (n + 1) → ℝ) :=
  kernelSublattice n m ⊔ Submodule.span ℤ {extraBasisVec n}

/-- Definitional equation for `fullKernelSublattice`. -/
theorem fullKernelSublattice_def (n m : ℕ) :
    fullKernelSublattice n m = kernelSublattice n m ⊔ Submodule.span ℤ {extraBasisVec n} :=
  rfl

private theorem fullKernelSublattice_le_fullOddPrimeLattice (n m : ℕ) :
    fullKernelSublattice n m ≤ fullOddPrimeLattice n := by
  rw [fullKernelSublattice_def, fullOddPrimeLattice_eq_sup]
  exact sup_le_sup_right (kernelSublattice_le_oddPrimeLattice n m) _

private theorem fullOddPrimeLattice_eq_span_basis {n : ℕ} (hn : 1 ≤ n) :
    fullOddPrimeLattice n = Submodule.span ℤ (Set.range (fullOddPrimeBasis hn)) := by
  have hcoe : (fullOddPrimeBasis hn : Fin (n + 1) → (Fin (n + 1) → ℝ)) =
      fullOddPrimeBasisVec n := by
    ext j k
    simp [fullOddPrimeBasis]
  rw [fullOddPrimeLattice_def, hcoe]

private theorem discreteTopology_fullOddPrimeLattice {n : ℕ} (hn : 1 ≤ n) :
    DiscreteTopology (fullOddPrimeLattice n) := by
  rw [fullOddPrimeLattice_eq_span_basis hn]
  infer_instance

private theorem isZLattice_fullOddPrimeLattice {n : ℕ} (hn : 1 ≤ n) :
    have := discreteTopology_fullOddPrimeLattice hn
    IsZLattice ℝ (fullOddPrimeLattice n) := by
  have := discreteTopology_fullOddPrimeLattice hn
  refine ⟨eq_top_iff.2 ?_⟩
  have hspan : Submodule.span ℝ (fullOddPrimeLattice n : Set (Fin (n + 1) → ℝ)) = ⊤ := by
    rw [fullOddPrimeLattice_eq_span_basis hn]
    exact ZSpan.span_top (fullOddPrimeBasis hn)
  exact hspan.ge

/-- `fullKernelSublattice n m` is a discrete subgroup of `ℝ^{n+1}` for every `1 ≤ n`. -/
theorem discreteTopology_fullKernelSublattice {n m : ℕ} (hn : 1 ≤ n) :
    DiscreteTopology (fullKernelSublattice n m) := by
  have _ := discreteTopology_fullOddPrimeLattice hn
  exact DiscreteTopology.of_continuous_injective
    (continuous_subtype_val.subtype_mk
      fun x : fullKernelSublattice n m ↦ fullKernelSublattice_le_fullOddPrimeLattice n m x.2)
    (Submodule.inclusion_injective (fullKernelSublattice_le_fullOddPrimeLattice n m))

/-- `fullKernelSublattice n m` is a full `ℤ`-lattice in `ℝ^{n+1}` for every `1 ≤ n`. -/
theorem isZLattice_fullKernelSublattice {n m : ℕ} (hn : 1 ≤ n) :
    have := discreteTopology_fullKernelSublattice (m := m) hn
    IsZLattice ℝ (fullKernelSublattice n m) := by
  have := discreteTopology_fullKernelSublattice (m := m) hn
  refine ⟨eq_top_iff.2 ?_⟩
  rw [← (fullOddPrimeBasis hn).span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  rw [fullOddPrimeBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · rw [fullOddPrimeBasisVec_last]
    exact Submodule.subset_span (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  · rw [fullOddPrimeBasisVec_castSucc]
    let u := ZMod.unitOfCoprime (oddPrime i) (oddPrime_coprime_two_pow i m)
    let d : ℕ := orderOf u
    have hd_pos : 0 < d := orderOf_pos u
    have hmem_ker : (d : ℤ) • oddPrimeBasisVec n i ∈ kernelSublattice n m := by
      refine ⟨(d : ℤ) • oddPrimeCoordEquiv n (Pi.single i 1), ?_, ?_⟩
      · rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_zsmul, oddPrimeModHom_oddPrimeCoordEquiv]
        simp only [← ofMul_zpow, zpow_natCast]
        rw [Finset.prod_eq_single i]
        · simp only [Pi.single_eq_same, zpow_one]
          have hpow : u ^ d = 1 := pow_orderOf_eq_one u
          rw [show ZMod.unitOfCoprime (oddPrime i) (oddPrime_coprime_two_pow i m) = u from rfl,
            hpow, ofMul_one]
        · intro k _ hki
          simp [Pi.single_eq_of_ne hki]
        · intro him
          exact absurd (Finset.mem_univ i) him
      · simp only [map_zsmul, LinearMap.toAddMonoidHom_coe, Submodule.coe_subtype,
          coe_oddPrimeCoordEquiv_apply]
        rw [Finset.sum_eq_single i]
        · simp only [Pi.single_eq_same, one_zsmul]
        · intro k _ hki
          simp [Pi.single_eq_of_ne hki]
        · intro him
          exact absurd (Finset.mem_univ i) him
    have hmem_full : (d : ℤ) • oddPrimeBasisVec n i ∈ fullKernelSublattice n m :=
      Submodule.mem_sup_left hmem_ker
    have hspan := Submodule.subset_span (R := ℝ) hmem_full
    have hsmul := Submodule.smul_mem _ ((d : ℝ)⁻¹) hspan
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    rwa [← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast, smul_smul,
      inv_mul_cancel₀ hd_ne, one_smul] at hsmul

/-- Typeclass instance providing `DiscreteTopology (fullKernelSublattice n m)` when `NeZero n`. -/
instance instDiscreteTopologyFullKernelSublattice (n m : ℕ) [NeZero n] :
    DiscreteTopology (fullKernelSublattice n m) :=
  discreteTopology_fullKernelSublattice (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))

/-- Typeclass instance providing `IsZLattice ℝ (fullKernelSublattice n m)` when `NeZero n`. -/
instance instIsZLatticeFullKernelSublattice (n m : ℕ) [NeZero n] :
    IsZLattice ℝ (fullKernelSublattice n m) :=
  isZLattice_fullKernelSublattice (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))

private noncomputable def fullOddPrimeBasisInt {n : ℕ} (hn : 1 ≤ n) :
    Basis (Fin (n + 1)) ℤ (fullOddPrimeLattice n) :=
  ((fullOddPrimeBasis hn).restrictScalars ℤ).map
    (LinearEquiv.ofEq _ _ (fullOddPrimeLattice_eq_span_basis hn).symm)

private lemma fullOddPrimeBasisInt_castSucc {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (fullOddPrimeBasisInt hn i.castSucc : Fin (n + 1) → ℝ) = oddPrimeBasisVec n i := by
  simp only [fullOddPrimeBasisInt, Basis.map_apply, Basis.restrictScalars_apply,
    LinearEquiv.coe_ofEq_apply]
  rw [fullOddPrimeBasis, coe_basisOfLinearIndependentOfCardEqFinrank,
    fullOddPrimeBasisVec_castSucc]

private lemma fullOddPrimeBasisInt_last {n : ℕ} (hn : 1 ≤ n) :
    (fullOddPrimeBasisInt hn (Fin.last n) : Fin (n + 1) → ℝ) = extraBasisVec n := by
  simp only [fullOddPrimeBasisInt, Basis.map_apply, Basis.restrictScalars_apply,
    LinearEquiv.coe_ofEq_apply]
  rw [fullOddPrimeBasis, coe_basisOfLinearIndependentOfCardEqFinrank,
    fullOddPrimeBasisVec_last]

private noncomputable def fullOddPrimeModHom {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    fullOddPrimeLattice n →+ Additive (ZMod (2 ^ m))ˣ :=
  ((fullOddPrimeBasisInt hn).constr ℤ fun j : Fin (n + 1) ↦
    Fin.lastCases (0 : Additive (ZMod (2 ^ m))ˣ)
      (fun i : Fin n ↦
        Additive.ofMul (ZMod.unitOfCoprime (oddPrime i) (oddPrime_coprime_two_pow i m)))
      j).toAddMonoidHom

private lemma fullOddPrimeModHom_apply_oddPrimeCoordEquiv {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    (e : Fin n → ℤ) :
    fullOddPrimeModHom hn m
      ⟨(oddPrimeCoordEquiv n e : Fin (n + 1) → ℝ),
        fullOddPrimeLattice_eq_sup n ▸ Submodule.mem_sup_left (oddPrimeCoordEquiv n e).2⟩ =
      oddPrimeModHom n m (oddPrimeCoordEquiv n e) := by
  have hvec :
      (⟨(oddPrimeCoordEquiv n e : Fin (n + 1) → ℝ),
        fullOddPrimeLattice_eq_sup n ▸ Submodule.mem_sup_left (oddPrimeCoordEquiv n e).2⟩ :
          fullOddPrimeLattice n) = ∑ i : Fin n, e i • fullOddPrimeBasisInt hn i.castSucc := by
    ext j
    simp [fullOddPrimeBasisInt_castSucc]
  rw [hvec, fullOddPrimeModHom, LinearMap.toAddMonoidHom_coe, map_sum]
  simp only [map_zsmul, Basis.constr_basis, Fin.lastCases_castSucc,
    oddPrimeModHom_oddPrimeCoordEquiv, ← ofMul_zpow, ofMul_prod]

private lemma fullOddPrimeModHom_apply_extra {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    fullOddPrimeModHom hn m
      ⟨extraBasisVec n,
        fullOddPrimeLattice_eq_sup n ▸
          Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)⟩ = 0 := by
  have hvec :
      (⟨extraBasisVec n,
        fullOddPrimeLattice_eq_sup n ▸
          Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)⟩ :
          fullOddPrimeLattice n) = fullOddPrimeBasisInt hn (Fin.last n) := by
    ext j
    simp [fullOddPrimeBasisInt_last]
  rw [hvec, fullOddPrimeModHom, LinearMap.toAddMonoidHom_coe, Basis.constr_basis,
    Fin.lastCases_last]

private lemma fullOddPrimeModHom_ker_map {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ((fullOddPrimeModHom hn m).ker.map
      (fullOddPrimeLattice n).subtype.toAddMonoidHom).toIntSubmodule =
      fullKernelSublattice n m := by
  ext x
  rw [← Submodule.mem_toAddSubgroup, AddSubgroup.toIntSubmodule_toAddSubgroup,
    AddSubgroup.mem_map, fullKernelSublattice_def, Submodule.mem_sup]
  constructor
  · rintro ⟨⟨y, hy⟩, hker, rfl⟩
    rw [AddMonoidHom.mem_ker] at hker
    rw [fullOddPrimeLattice_eq_sup, Submodule.mem_sup] at hy
    rcases hy with ⟨u, hu, z, hz, rfl⟩
    rw [Submodule.mem_span_singleton] at hz
    rcases hz with ⟨c, rfl⟩
    obtain ⟨e, he⟩ := (oddPrimeCoordEquiv n).surjective ⟨u, hu⟩
    have hu_eq : u = (oddPrimeCoordEquiv n e : Fin (n + 1) → ℝ) := congrArg Subtype.val he.symm
    subst hu_eq
    have hsplit : (⟨(oddPrimeCoordEquiv n e : Fin (n + 1) → ℝ) + c • extraBasisVec n,
        fullOddPrimeLattice_eq_sup n ▸
          Submodule.add_mem_sup (oddPrimeCoordEquiv n e).2
            (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)⟩ : fullOddPrimeLattice n) =
        ⟨(oddPrimeCoordEquiv n e : Fin (n + 1) → ℝ),
          fullOddPrimeLattice_eq_sup n ▸ Submodule.mem_sup_left (oddPrimeCoordEquiv n e).2⟩ +
        c • ⟨extraBasisVec n,
          fullOddPrimeLattice_eq_sup n ▸
            Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)⟩ := by
      ext j; simp
    rw [hsplit, map_add, map_zsmul, fullOddPrimeModHom_apply_oddPrimeCoordEquiv,
      fullOddPrimeModHom_apply_extra, smul_zero, add_zero] at hker
    refine ⟨(oddPrimeCoordEquiv n e : Fin (n + 1) → ℝ), ?_, c • extraBasisVec n,
      Submodule.mem_span_singleton.mpr ⟨c, rfl⟩, rfl⟩
    exact ⟨oddPrimeCoordEquiv n e, hker, rfl⟩
  · rintro ⟨u, ⟨w, hw, rfl⟩, v, hv, rfl⟩
    rw [Submodule.mem_span_singleton] at hv
    rcases hv with ⟨c, rfl⟩
    obtain ⟨e, rfl⟩ := (oddPrimeCoordEquiv n).surjective w
    refine ⟨⟨(oddPrimeCoordEquiv n e : Fin (n + 1) → ℝ) + c • extraBasisVec n,
      fullOddPrimeLattice_eq_sup n ▸
        Submodule.add_mem_sup (oddPrimeCoordEquiv n e).2
          (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)⟩, ?_, rfl⟩
    rw [AddMonoidHom.mem_ker]
    have hsplit : (⟨(oddPrimeCoordEquiv n e : Fin (n + 1) → ℝ) + c • extraBasisVec n,
        fullOddPrimeLattice_eq_sup n ▸
          Submodule.add_mem_sup (oddPrimeCoordEquiv n e).2
            (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)⟩ : fullOddPrimeLattice n) =
        ⟨(oddPrimeCoordEquiv n e : Fin (n + 1) → ℝ),
          fullOddPrimeLattice_eq_sup n ▸ Submodule.mem_sup_left (oddPrimeCoordEquiv n e).2⟩ +
        c • ⟨extraBasisVec n,
          fullOddPrimeLattice_eq_sup n ▸
            Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)⟩ := by
      ext j; simp
    rw [hsplit, map_add, map_zsmul, fullOddPrimeModHom_apply_oddPrimeCoordEquiv,
      fullOddPrimeModHom_apply_extra, smul_zero, add_zero]
    exact hw

private lemma fullOddPrimeModHom_surjective {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    Function.Surjective (fullOddPrimeModHom (by omega : 1 ≤ n) m) := by
  intro y
  obtain ⟨w, hw⟩ := oddPrimeModHom_surjective hn hm y
  obtain ⟨e, rfl⟩ := (oddPrimeCoordEquiv n).surjective w
  refine ⟨⟨(oddPrimeCoordEquiv n e : Fin (n + 1) → ℝ),
    fullOddPrimeLattice_eq_sup n ▸ Submodule.mem_sup_left (oddPrimeCoordEquiv n e).2⟩, ?_⟩
  rw [fullOddPrimeModHom_apply_oddPrimeCoordEquiv, hw]

/-- Covolume formula for the full-rank kernel sublattice `\overline{L}_{n,m}`:
`\mathrm{covol}(\overline{L}_{n,m}) = 2^{m-1} n^3 \prod_{i=1}^n \log p_i` for `2 ≤ n` and
`1 ≤ m`. -/
theorem covolume_fullKernelSublattice {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    ZLattice.covolume (fullKernelSublattice n m) volume =
      (2 : ℝ) ^ (m - 1) * (n : ℝ) ^ 3 * ∏ i : Fin n, Real.log (oddPrime i) := by
  have hn1 : 1 ≤ n := by omega
  have hdisc_full : DiscreteTopology (fullOddPrimeLattice n) :=
    discreteTopology_fullOddPrimeLattice hn1
  have hlat_full : IsZLattice ℝ (fullOddPrimeLattice n) :=
    isZLattice_fullOddPrimeLattice hn1
  have hdisc_ker : DiscreteTopology (fullKernelSublattice n m) :=
    discreteTopology_fullKernelSublattice hn1
  have hlat_ker : IsZLattice ℝ (fullKernelSublattice n m) :=
    isZLattice_fullKernelSublattice hn1
  have hcov_full : ZLattice.covolume (fullOddPrimeLattice n) volume =
      (n : ℝ) ^ 3 * ∏ i : Fin n, Real.log (oddPrime i) := by
    rw [ZLattice.covolume_eq_det (fullOddPrimeLattice n) (fullOddPrimeBasisInt hn1)]
    have hmat : ((↑) ∘ ⇑(fullOddPrimeBasisInt hn1) : Fin (n + 1) → (Fin (n + 1) → ℝ)) =
        fullOddPrimeBasisVec n := by
      ext j k
      simp only [Function.comp_apply, fullOddPrimeBasisInt, Basis.map_apply,
        Basis.restrictScalars_apply, LinearEquiv.coe_ofEq_apply]
      rw [fullOddPrimeBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
    rw [hmat, det_fullOddPrimeBasisVec]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpos : 0 < (n : ℝ) ^ 3 * ∏ i : Fin n, Real.log (oddPrime i) :=
      mul_pos (pow_pos hn_pos 3) (Finset.prod_pos fun i _ ↦ log_oddPrime_pos i)
    exact abs_of_pos hpos
  have hrel :
      ((fullKernelSublattice n m).toAddSubgroup.relIndex
        (fullOddPrimeLattice n).toAddSubgroup : ℝ) = (2 : ℝ) ^ (m - 1) := by
    rw [← fullOddPrimeModHom_ker_map hn1 m, AddSubgroup.toIntSubmodule_toAddSubgroup]
    have hmap : (fullOddPrimeLattice n).toAddSubgroup =
        (⊤ : AddSubgroup (fullOddPrimeLattice n)).map
          (fullOddPrimeLattice n).subtype.toAddMonoidHom := by
      ext x; simp
    rw [hmap, AddSubgroup.relIndex_map_map_of_injective _ _ Subtype.val_injective,
      AddSubgroup.relIndex_top_right]
    have hquot := QuotientAddGroup.quotientKerEquivOfSurjective
      (fullOddPrimeModHom hn1 m) (fullOddPrimeModHom_surjective hn hm)
    rw [AddSubgroup.index_eq_card, Nat.card_congr hquot.toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_additive, ZMod.card_units_eq_totient, Nat.totient_prime_pow Nat.prime_two hm]
    simp
  have hdiv := ZLattice.covolume_div_covolume_eq_relIndex
    (fullKernelSublattice n m) (fullOddPrimeLattice n)
    (fullKernelSublattice_le_fullOddPrimeLattice n m)
  rw [hcov_full, hrel] at hdiv
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_ne : ((n : ℝ) ^ 3 * ∏ i : Fin n, Real.log (oddPrime i)) ≠ 0 :=
    (mul_pos (pow_pos hn_pos 3)
      (Finset.prod_pos (s := (Finset.univ : Finset (Fin n))) fun i _ ↦
        log_oddPrime_pos i)).ne'
  have hmul := (div_eq_iff hden_ne).mp hdiv
  calc ZLattice.covolume (fullKernelSublattice n m) volume
      = (2 : ℝ) ^ (m - 1) * ((n : ℝ) ^ 3 * ∏ i : Fin n, Real.log (oddPrime i)) := hmul
    _ = (2 : ℝ) ^ (m - 1) * (n : ℝ) ^ 3 * ∏ i : Fin n, Real.log (oddPrime i) := by ring

private lemma log_oddPrime_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → Real.log (oddPrime n) ≤ C * (n : ℝ) ^ (ε / 4) := by
  let α : ℝ := ε / 8
  have hα : 0 < α := by positivity
  let C₀ : ℝ := 2 / Real.log 2
  have hC₀ : 0 < C₀ := div_pos zero_lt_two (Real.log_pos one_lt_two)
  let C : ℝ := α⁻¹ * (9 * C₀ ^ 2) ^ α
  refine ⟨C, by positivity, fun n hn ↦ ?_⟩
  have hp_ge5 : 5 ≤ oddPrime n := by
    have hlt : 3 < oddPrime n := oddPrime_zero ▸ oddPrime_strictMono (by omega : 0 < n)
    obtain ⟨k, hk⟩ := oddPrime_odd n
    omega
  have hpi := Chebyshev.pi_ge_of_four_le (by omega : 4 ≤ oddPrime n)
  rw [oddPrime_def, Nat.primeCounting_nth_prime] at hpi
  set p : ℝ := (oddPrime n : ℝ)
  have hp_pos : 0 < p := by positivity
  have hp_gt1 : (1 : ℝ) < p := by dsimp only [p]; exact_mod_cast (by omega : 1 < oddPrime n)
  have hlogp_pos : 0 < Real.log p := Real.log_pos hp_gt1
  have h1 : p * Real.log 2 ≤ (n + 2 : ℝ) * Real.log p := by
    have h := (div_le_iff₀ hlogp_pos).mp hpi
    exact_mod_cast h
  have hlogp_le_sqrt : Real.log p ≤ 2 * Real.sqrt p := by
    have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
    have hsq : p = Real.sqrt p ^ 2 := (Real.sq_sqrt hp_pos.le).symm
    have hlog_sq : Real.log p = 2 * Real.log (Real.sqrt p) := by
      conv_lhs => rw [hsq, Real.log_pow]
      ring
    linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
  have hp_le_sq : p ≤ (C₀ * (n + 2 : ℝ)) ^ 2 := by
    have h2 : Real.sqrt p * Real.sqrt p * Real.log 2 ≤
        2 * (n + 2 : ℝ) * Real.sqrt p := by
      calc Real.sqrt p * Real.sqrt p * Real.log 2
          = p * Real.log 2 := by rw [Real.mul_self_sqrt hp_pos.le]
        _ ≤ (n + 2 : ℝ) * Real.log p := h1
        _ ≤ (n + 2 : ℝ) * (2 * Real.sqrt p) :=
          mul_le_mul_of_nonneg_left hlogp_le_sqrt (by positivity)
        _ = 2 * (n + 2 : ℝ) * Real.sqrt p := by ring
    have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
    have h3 : Real.sqrt p * Real.log 2 ≤ 2 * (n + 2 : ℝ) :=
      le_of_mul_le_mul_right (by linarith) hsqrt_pos
    have h4 : Real.sqrt p ≤ C₀ * (n + 2 : ℝ) := by
      dsimp only [C₀]
      rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos one_lt_two)]
      exact h3
    calc p = Real.sqrt p ^ 2 := (Real.sq_sqrt hp_pos.le).symm
      _ ≤ (C₀ * (n + 2 : ℝ)) ^ 2 := pow_le_pow_left₀ hsqrt_pos.le h4 2
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp_le_9 : p ≤ (9 * C₀ ^ 2) * (n : ℝ) ^ 2 := by
    calc p ≤ (C₀ * (n + 2 : ℝ)) ^ 2 := hp_le_sq
      _ ≤ (C₀ * (3 * (n : ℝ))) ^ 2 := by gcongr; linarith
      _ = (9 * C₀ ^ 2) * (n : ℝ) ^ 2 := by ring
  have hlog_rpow : Real.log p ≤ α⁻¹ * p ^ α := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp_pos α)
    rw [Real.log_rpow hp_pos] at h
    rw [inv_mul_eq_div, le_div_iff₀ hα]
    linarith
  calc Real.log p ≤ α⁻¹ * p ^ α := hlog_rpow
    _ ≤ α⁻¹ * ((9 * C₀ ^ 2) * (n : ℝ) ^ 2) ^ α := by gcongr
    _ = α⁻¹ * ((9 * C₀ ^ 2) ^ α * ((n : ℝ) ^ 2) ^ α) := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
    _ = C * (n : ℝ) ^ (ε / 4) := by
      dsimp only [C, α]
      rw [← Real.rpow_natCast (n : ℝ), ← Real.rpow_mul (by positivity)]
      have hexp : (2 : ℕ) * (ε / 8) = ε / 4 := by norm_num; ring
      rw [hexp]
      ring

/-- Asymptotic root-covolume bound: if `m(n) ~ n log₂ n`, then
`\mathrm{covol}(\overline{L}_{n,m(n)})^{1/(n+1)} = O(n^{1+\varepsilon})` for every `ε > 0`. -/
theorem covolume_fullKernelSublattice_rpow_isBigO {m : ℕ → ℕ}
    (hm_asymp : (fun n : ℕ ↦ (m n : ℝ)) ~[Filter.atTop] fun n : ℕ ↦ (n : ℝ) * Real.logb 2 n)
    {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ ↦
      (ZLattice.covolume (fullKernelSublattice n (m n)) volume) ^ (1 / ((n : ℝ) + 1)))
      =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 + ε) := by
  obtain ⟨C, hC, hlog_bound⟩ := log_oddPrime_le_rpow hε
  have hm_pos : ∀ᶠ n : ℕ in atTop, 1 ≤ m n := by
    have hdiff := hm_asymp.isLittleO.def (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [hdiff, eventually_ge_atTop 2] with n hn_diff hn2
    dsimp only [Pi.sub_apply] at hn_diff
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hlogb_ge1 : 1 ≤ Real.logb 2 (n : ℝ) :=
      (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).mpr (by simpa using hn_ge2)
    have h1 : -((m n : ℝ) - (n : ℝ) * Real.logb 2 (n : ℝ)) ≤
        |(m n : ℝ) - (n : ℝ) * Real.logb 2 (n : ℝ)| := neg_le_abs _
    have h2 : ‖(n : ℝ) * Real.logb 2 (n : ℝ)‖ = (n : ℝ) * Real.logb 2 (n : ℝ) :=
      Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (zero_le_one.trans hlogb_ge1))
    rw [Real.norm_eq_abs, h2] at hn_diff
    have hprod_ge2 : 2 ≤ (n : ℝ) * Real.logb 2 (n : ℝ) := by nlinarith
    have hm_real : (1 : ℝ) ≤ (m n : ℝ) := by linarith
    exact_mod_cast hm_real
  have hm_ev : ∀ᶠ n : ℕ in atTop,
      (m n : ℝ) ≤ (1 + ε / 2) * ((n : ℝ) * Real.logb 2 n) := by
    have hdiff := hm_asymp.isLittleO.def (by positivity : 0 < ε / 2)
    filter_upwards [hdiff, eventually_ge_atTop 2] with n hn_diff hn2
    dsimp only [Pi.sub_apply] at hn_diff
    have hlogb_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ n))
    have h1 : (m n : ℝ) - (n : ℝ) * Real.logb 2 (n : ℝ) ≤
        |(m n : ℝ) - (n : ℝ) * Real.logb 2 (n : ℝ)| := le_abs_self _
    have h2 : ‖(n : ℝ) * Real.logb 2 (n : ℝ)‖ = (n : ℝ) * Real.logb 2 (n : ℝ) :=
      Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hlogb_nn)
    rw [Real.norm_eq_abs, h2] at hn_diff
    linarith
  have h3_ev : ∀ᶠ n : ℕ in atTop, 3 / (n : ℝ) ≤ ε / 4 := by
    obtain ⟨N, hN⟩ := exists_nat_ge (12 / ε)
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_ge : 12 / ε ≤ (n : ℝ) := hN.trans (by exact_mod_cast le_of_max_le_left hn)
    rw [div_le_iff₀ hn_pos]
    have := (div_le_iff₀ hε).mp hn_ge
    linarith
  refine IsBigO.of_bound C ?_
  filter_upwards [hm_pos, hm_ev, h3_ev, eventually_ge_atTop 3] with n hm1 hm_le h3_le hn3
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  set V := ZLattice.covolume (fullKernelSublattice n (m n)) volume
  have hV_eq : V = (2 : ℝ) ^ (m n - 1) * (n : ℝ) ^ 3 * ∏ i : Fin n, Real.log (oddPrime i) :=
    covolume_fullKernelSublattice hn2 hm1
  have hprod_ge1 : 1 ≤ ∏ i : Fin n, Real.log (oddPrime i) := by
    have haux : ∀ s : Finset (Fin n), 1 ≤ ∏ i ∈ s, Real.log (oddPrime i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have ha1 : 1 ≤ Real.log (oddPrime a) := one_le_log_oddPrime a
        calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
          _ ≤ Real.log (oddPrime a) * ∏ i ∈ s, Real.log (oddPrime i) :=
              mul_le_mul ha1 ih zero_le_one (zero_le_one.trans ha1)
    exact haux Finset.univ
  have hprod_pos : 0 < ∏ i : Fin n, Real.log (oddPrime i) := by linarith
  have hV_ge1 : 1 ≤ V := by
    rw [hV_eq]
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (m n - 1) := one_le_pow₀ one_le_two
    have hn3' : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn_ge1
    have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ (m n - 1) * (n : ℝ) ^ 3 :=
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ (2 : ℝ) ^ (m n - 1) * (n : ℝ) ^ 3 :=
            mul_le_mul h2 hn3' zero_le_one (zero_le_one.trans h2)
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ (2 : ℝ) ^ (m n - 1) * (n : ℝ) ^ 3 * ∏ i : Fin n, Real.log (oddPrime i) :=
          mul_le_mul h2n hprod_ge1 zero_le_one (zero_le_one.trans h2n)
  have hV_pos : 0 < V := by linarith
  have hexp_le : 1 / ((n : ℝ) + 1) ≤ 1 / (n : ℝ) :=
    one_div_le_one_div_of_le hn_pos (by linarith)
  have hV_step1 : V ^ (1 / ((n : ℝ) + 1)) ≤ V ^ (1 / (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hV_ge1 hexp_le
  have hV_split : V ^ (1 / (n : ℝ)) =
      ((2 : ℝ) ^ (m n - 1)) ^ (1 / (n : ℝ)) * ((n : ℝ) ^ 3) ^ (1 / (n : ℝ)) *
        (∏ i : Fin n, Real.log (oddPrime i)) ^ (1 / (n : ℝ)) := by
    rw [hV_eq, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
  have hfac1 : ((2 : ℝ) ^ (m n - 1)) ^ (1 / (n : ℝ)) ≤ (n : ℝ) ^ (1 + ε / 2) := by
    have hpow_le : (2 : ℝ) ^ (m n - 1) ≤ (2 : ℝ) ^ (m n) :=
      pow_le_pow_right₀ one_le_two (Nat.sub_le (m n) 1)
    calc ((2 : ℝ) ^ (m n - 1)) ^ (1 / (n : ℝ))
        ≤ ((2 : ℝ) ^ (m n)) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hpow_le (by positivity)
      _ = (2 : ℝ) ^ ((m n : ℝ) / (n : ℝ)) := by
          rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul zero_le_two, mul_one_div]
      _ ≤ (2 : ℝ) ^ ((1 + ε / 2) * Real.logb 2 (n : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          rw [div_le_iff₀ hn_pos]
          linarith
      _ = ((2 : ℝ) ^ Real.logb 2 (n : ℝ)) ^ (1 + ε / 2) := by
          rw [mul_comm, Real.rpow_mul zero_le_two]
      _ = (n : ℝ) ^ (1 + ε / 2) := by
          rw [Real.rpow_logb zero_lt_two (by norm_num) hn_pos]
  have hfac2 : ((n : ℝ) ^ 3) ^ (1 / (n : ℝ)) ≤ (n : ℝ) ^ (ε / 4) := by
    rw [← Real.rpow_natCast (n : ℝ), ← Real.rpow_mul hn_pos.le, Nat.cast_ofNat, mul_one_div]
    exact Real.rpow_le_rpow_of_exponent_le hn_ge1 h3_le
  have hfac3 : (∏ i : Fin n, Real.log (oddPrime i)) ^ (1 / (n : ℝ)) ≤
      C * (n : ℝ) ^ (ε / 4) := by
    have hprod_le : ∏ i : Fin n, Real.log (oddPrime i) ≤ (Real.log (oddPrime n)) ^ n := by
      calc ∏ i : Fin n, Real.log (oddPrime i)
          ≤ ∏ _i : Fin n, Real.log (oddPrime n) := by
            gcongr with i _
            · exact Nat.cast_pos.mpr (oddPrime_prime i).pos
            · exact Nat.cast_le.mpr (oddPrime_strictMono.monotone (by omega : (i : ℕ) ≤ n))
        _ = (Real.log (oddPrime n)) ^ n := by simp
    calc (∏ i : Fin n, Real.log (oddPrime i)) ^ (1 / (n : ℝ))
        ≤ ((Real.log (oddPrime n)) ^ n) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow hprod_pos.le hprod_le (by positivity)
      _ = Real.log (oddPrime n) := by
          rw [← Real.rpow_natCast (Real.log (oddPrime n)),
            ← Real.rpow_mul (log_oddPrime_pos n).le, mul_one_div_cancel hn_pos.ne', Real.rpow_one]
      _ ≤ C * (n : ℝ) ^ (ε / 4) := hlog_bound n hn1
  have hnorm_lhs : ‖V ^ (1 / ((n : ℝ) + 1))‖ = V ^ (1 / ((n : ℝ) + 1)) :=
    Real.norm_of_nonneg (Real.rpow_nonneg hV_pos.le _)
  have hnorm_rhs : ‖(n : ℝ) ^ (1 + ε)‖ = (n : ℝ) ^ (1 + ε) :=
    Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)
  rw [hnorm_lhs, hnorm_rhs]
  have h12 : (n : ℝ) ^ (1 + ε / 2) * (n : ℝ) ^ (ε / 4) * (C * (n : ℝ) ^ (ε / 4)) =
      C * ((n : ℝ) ^ (1 + ε / 2) * (n : ℝ) ^ (ε / 4) * (n : ℝ) ^ (ε / 4)) := by ring
  calc V ^ (1 / ((n : ℝ) + 1))
      ≤ V ^ (1 / (n : ℝ)) := hV_step1
    _ = ((2 : ℝ) ^ (m n - 1)) ^ (1 / (n : ℝ)) * ((n : ℝ) ^ 3) ^ (1 / (n : ℝ)) *
          (∏ i : Fin n, Real.log (oddPrime i)) ^ (1 / (n : ℝ)) := hV_split
    _ ≤ (n : ℝ) ^ (1 + ε / 2) * (n : ℝ) ^ (ε / 4) * (C * (n : ℝ) ^ (ε / 4)) :=
        mul_le_mul
          (mul_le_mul hfac1 hfac2 (Real.rpow_nonneg (pow_nonneg hn_pos.le 3) _)
            (Real.rpow_nonneg hn_pos.le _))
          hfac3 (Real.rpow_nonneg hprod_pos.le _)
          (mul_nonneg (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hn_pos.le _))
    _ = C * ((n : ℝ) ^ (1 + ε / 2) * (n : ℝ) ^ (ε / 4) * (n : ℝ) ^ (ε / 4)) := h12
    _ = C * (n : ℝ) ^ (1 + ε) := by
        congr 1
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        congr 1
        ring

/-- Any vector in `\overline{L}_n` with nonzero `(n + 1)`-st coordinate `e_{n+1}` has $\ell_1$
norm at least `n ^ 3 * |e_{n+1}|`. -/
theorem n_cube_mul_abs_last_le_l1Norm (n : ℕ) (e : Fin (n + 1) → ℤ) :
    (n : ℝ) ^ 3 * |(e (Fin.last n) : ℝ)| ≤
      ZLattice.l1Norm ((∑ i : Fin n, (e (Fin.castSucc i) : ℝ) • oddPrimeBasisVec n i) +
        (e (Fin.last n) : ℝ) • extraBasisVec n) := by
  set x := (∑ i : Fin n, (e (Fin.castSucc i) : ℝ) • oddPrimeBasisVec n i) +
    (e (Fin.last n) : ℝ) • extraBasisVec n
  have hx_cast (k : Fin n) : x k.castSucc = (e k.castSucc : ℝ) * Real.log (oddPrime k) := by
    simp only [x, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      extraBasisVec_castSucc, mul_zero, add_zero]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      simp [oddPrimeBasisVec_castSucc_of_ne n hik.symm]
    · intro hkm
      exact absurd (Finset.mem_univ k) hkm
  have hx_last : x (Fin.last n) =
      (∑ i : Fin n, (e i.castSucc : ℝ) * Real.log (oddPrime i)) +
        (e (Fin.last n) : ℝ) * (n : ℝ) ^ 3 := by
    simp only [x, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      oddPrimeBasisVec_last, extraBasisVec_last]
  rw [ZLattice.l1Norm_def, Fin.sum_univ_castSucc]
  simp_rw [hx_cast]
  rw [hx_last]
  set S := ∑ i : Fin n, (e i.castSucc : ℝ) * Real.log (oddPrime i)
  set A := ∑ k : Fin n, |(e k.castSucc : ℝ) * Real.log (oddPrime k)|
  have hSA : |S| ≤ A := Finset.abs_sum_le_sum_abs _ _
  have htri : |(e (Fin.last n) : ℝ) * (n : ℝ) ^ 3| ≤
      |S + (e (Fin.last n) : ℝ) * (n : ℝ) ^ 3| + |S| := by
    have h := abs_add_le (S + (e (Fin.last n) : ℝ) * (n : ℝ) ^ 3) (-S)
    simpa [abs_neg] using h
  have habs_last : |(e (Fin.last n) : ℝ) * (n : ℝ) ^ 3| =
      (n : ℝ) ^ 3 * |(e (Fin.last n) : ℝ)| := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 3), mul_comm]
  linarith

end Papers.arxiv_2301_11056
