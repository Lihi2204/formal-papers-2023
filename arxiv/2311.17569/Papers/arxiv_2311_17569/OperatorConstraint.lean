module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcheng Li, "Characterizing the ambiguity
   in topological entanglement entropy", arXiv:2311.17569 (v1),
   https://arxiv.org/abs/2311.17569. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.BlockDiagonal
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2311_17569.Defs

import Mathlib.Topology.Algebra.Order.Floor

/-!
# Subsystem Half-Loop Operator Constraints and Inhomogeneous Entanglement Boundaries

This module formalizes Section 3.3 (subsystem half-loop operators, the irrational-shift
generating set $\mathcal{K}_\theta$, and the global operator constraint), Section 4.1's open
entanglement-boundary operator product $\prod_k O^{x_k, x_k + \theta} = O^{z_1, z_2}$, and
Section 3.4 / Appendix D (local subleading terms from an inhomogeneous two-site coherence on a
closed `D(ℤ₂)` sphere entanglement boundary).

## Main declarations

- `flipAnyon`, `halfLoopOp`, `halfLoopOp_self`, `halfLoopOp_comp`, `halfLoopOp_comm`,
  `halfLoopOp_sq`.
- `cyclicShift`, `irrationalCircleStep`, `irrationalCircleStep_orbit_injective`,
  `irrationalSegmentStep_eq_fract`.
- `halfLoopCircleGen`, `prod_halfLoopCircleGen_eq_one`, `closedCircleGenAction`,
  `closedCircleGenAction_apply`, `sum_closedCircleGenAction`,
  `closedCircleConstraint_card_configs`.
- `OpenSite`, `openSegmentGenEndpoint`, `halfLoopOpenGen`, `junctionFlipOp`,
  `prod_halfLoopOpenGen_eq_junctionFlipOp`.
- `inhomogeneousBlock`, `inhomogeneousSphereDensityMatrix`,
  `inhomogeneousSphereDensityMatrix_isDensityMatrix`,
  `inhomogeneousSphereDensityMatrix_vonNeumannEntropy`,
  `inhomogeneousSphere_localTerm_zero`, `inhomogeneousSphere_localTerm_one`.

## Source correspondence

Corresponds to `draft006.tex` (`arXiv:2311.17569v1`):
- Section 3.3 (`The operators of the subsystem`, Eqs. (3.20)–(3.25)): `halfLoopOp`,
  `halfLoopOp_comp`, `irrationalCircleStep_orbit_injective`, `halfLoopCircleGen`,
  `prod_halfLoopCircleGen_eq_one`, `closedCircleConstraint_card_configs`.
- Section 4.1 (`\label{subSec:disk}`, Eqs. (4.7)–(4.9)): `irrationalSegmentStep_eq_fract`,
  `halfLoopOpenGen`, `junctionFlipOp`, `prod_halfLoopOpenGen_eq_junctionFlipOp`.
- Section 3.4 & Appendix D:
  `inhomogeneousBlock`, `inhomogeneousSphereDensityMatrix`,
  `inhomogeneousSphereDensityMatrix_vonNeumannEntropy`.

## Formalization Notes

In `draft006.tex` Appendix D line 839, the entanglement entropy of the inhomogeneous two-site
coherence decomposition is `(n - 1) ln 2 - ((1 + λ)/2) ln((1 + λ)/2) - ((1 - λ)/2) ln((1 - λ)/2)`.
Because the `2^{n - 1}` blocks of Eq. (D.1) sum to unit trace when `Ψ = 2^n`, the diagonal entries
of each block are `2^{-n}` and the eigenvalues of each `2 × 2` block are `(1 ± λ) / 2^n`. In
line 826, the global tensor-product decomposition prints `e^{iφ/2}` in both tensor factors, which
would cancel unless the bra/ket relative phases carry opposite signs; Eq. (D.1) itself writes
`λ e^{iφ}` and `λ e^{-iφ}` as a Hermitian block.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2311_17569

/-! ### Half-Loop Defect-Flipping Operators on Boundary Configurations (Section 3.3) -/

section HalfLoopAlgebra

/-- Ordered product `(List.finRange n).map f |>.prod` of `n` permutations acting by additive
shifts `x k ↦ x k + g a k`. -/
private lemma list_prod_perm_add {ι : Type*} {n : ℕ}
    (f : Fin n → Equiv.Perm (ι → ZMod 2)) (g : Fin n → ι → ZMod 2)
    (hf_apply : ∀ a x k, f a x k = x k + g a k) :
    ∀ x k, ((List.finRange n).map f).prod x k = x k + ∑ a : Fin n, g a k := by
  intro x k
  have hgen : ∀ (l : List (Fin n)) (y : ι → ZMod 2),
      (l.map f).prod y k = y k + (l.map fun a ↦ g a k).sum := by
    intro l
    induction l with
    | nil => intro y; simp
    | cons a l ih =>
      intro y
      simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, hf_apply, ih, List.sum_cons]
      ring
  rw [hgen (List.finRange n) x, ← Fin.sum_univ_def]

variable {ι : Type*} [DecidableEq ι]

/-- Flipping a `ZMod 2` boundary anyon at a single boundary site: `x ↦ x + 1` (Eq. (3.20)). -/
def flipAnyon (a : ZMod 2) : ZMod 2 := a + 1

@[simp] lemma flipAnyon_apply (a : ZMod 2) : flipAnyon a = a + 1 := by simp [flipAnyon]

theorem flipAnyon_flipAnyon (a : ZMod 2) : flipAnyon (flipAnyon a) = a := by
  rw [flipAnyon_apply, flipAnyon_apply, add_assoc]
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h2, add_zero]

/-- Half-loop operator `O_1^{i, j}` on `ZMod 2` boundary configurations, acting as `Equiv.Perm`
by flipping the anyon types at endpoints `i` and `j` when `i ≠ j` and as the identity when
`i = j` (Eqs. (3.20)–(3.21)). -/
def halfLoopOp (i j : ι) : Equiv.Perm (ι → ZMod 2) where
  toFun x k := x k + (if k = i then 1 else 0) + (if k = j then 1 else 0)
  invFun x k := x k + (if k = i then 1 else 0) + (if k = j then 1 else 0)
  left_inv x := by
    ext k
    dsimp
    have h2 : (2 : ZMod 2) = 0 := by decide
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj] <;> ring_nf <;> simp [h2]
  right_inv x := by
    ext k
    dsimp
    have h2 : (2 : ZMod 2) = 0 := by decide
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj] <;> ring_nf <;> simp [h2]

@[simp] theorem halfLoopOp_apply (i j : ι) (x : ι → ZMod 2) (k : ι) :
    halfLoopOp i j x k = x k + (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
  simp [halfLoopOp]

@[simp] theorem halfLoopOp_self (i : ι) : halfLoopOp i i = 1 := by
  ext x k
  simp only [halfLoopOp_apply, Equiv.Perm.one_apply]
  split_ifs with h
  · have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [add_assoc, h2, add_zero]
  · simp

theorem halfLoopOp_symm (i j : ι) : halfLoopOp i j = halfLoopOp j i := by
  ext x k
  simp only [halfLoopOp_apply]
  ring

/-- Fusion law of half-loop operators `O_1^{i, j} O_1^{j, k} = O_1^{i, k}` (Eq. (3.21)). -/
@[simp] theorem halfLoopOp_comp (i j k : ι) :
    halfLoopOp i j * halfLoopOp j k = halfLoopOp i k := by
  ext x m
  simp only [Equiv.Perm.mul_apply, halfLoopOp_apply]
  have h2 : (2 : ZMod 2) = 0 := by decide
  by_cases hi : m = i <;> by_cases hj : m = j <;> by_cases hk : m = k <;>
    simp [hi, hj, hk] <;> ring_nf <;> simp [h2]

/-- All half-loop operators commute (`O_1^{i, j} O_1^{k, l} = O_1^{k, l} O_1^{i, j}`). -/
theorem halfLoopOp_comm (i j k l : ι) :
    halfLoopOp i j * halfLoopOp k l = halfLoopOp k l * halfLoopOp i j := by
  ext x m
  simp only [Equiv.Perm.mul_apply, halfLoopOp_apply]
  ring

/-- Every half-loop operator is an involution (`(O_1^{i, j})^2 = 1`). -/
@[simp] theorem halfLoopOp_sq (i j : ι) : halfLoopOp i j * halfLoopOp i j = 1 := by
  calc halfLoopOp i j * halfLoopOp i j
      = halfLoopOp i j * halfLoopOp j i := by rw [halfLoopOp_symm i j]
    _ = halfLoopOp i i := halfLoopOp_comp i j i
    _ = 1 := halfLoopOp_self i

end HalfLoopAlgebra

/-! ### Generating Set `K_θ` on a Closed Circular EB and the Operator Constraint (Section 3.3) -/

section ClosedCircleConstraint

/-- Cyclic successor `i ↦ i + 1 mod n` on a finite `n`-point circle. -/
def cyclicShift (n : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩
  invFun i := ⟨(i.1 + n - 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩
  left_inv i := by
    rcases i with ⟨k, hk⟩
    ext
    dsimp
    have hn : 0 < n := Nat.zero_lt_of_lt hk
    by_cases hk1 : k + 1 < n
    · rw [Nat.mod_eq_of_lt hk1]
      have h1 : k + 1 + n - 1 = k + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    · have hk_eq : k + 1 = n := by omega
      rw [hk_eq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hn zero_lt_one)]
      omega
  right_inv i := by
    rcases i with ⟨k, hk⟩
    ext
    dsimp
    have hn : 0 < n := Nat.zero_lt_of_lt hk
    by_cases hk0 : k = 0
    · subst hk0
      have h1 : (0 + n - 1) % n = n - 1 := by
        rw [zero_add]
        exact Nat.mod_eq_of_lt (Nat.sub_lt hn zero_lt_one)
      rw [h1]
      have h2 : n - 1 + 1 = n := by omega
      rw [h2, Nat.mod_self]
    · have hlt : k - 1 < n := by omega
      have h1 : k + n - 1 = (k - 1) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      have h2 : k - 1 + 1 = k := by omega
      rw [h2, Nat.mod_eq_of_lt hk]

/-- Irrational rotation map `x ↦ Int.fract (x + θ)` on `[0, 1)` (Eqs. (3.22) and (4.7)). -/
def irrationalCircleStep (θ x : ℝ) : ℝ := Int.fract (x + θ)

lemma irrationalCircleStep_mem_Ico (θ x : ℝ) :
    irrationalCircleStep θ x ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- Every orbit point `Int.fract (x₀ + k * θ)` under an irrational shift `θ` is distinct for
`k₁ ≠ k₂ : ℕ`, ensuring every finite sample has well-defined distinct circle coordinates. -/
theorem irrationalCircleStep_orbit_injective {θ : ℝ} (hθ : Irrational θ) (x₀ : ℝ) :
    Function.Injective fun k : ℕ ↦ Int.fract (x₀ + (k : ℝ) * θ) := by
  intro k₁ k₂ h
  by_contra hne
  have hdiff : Int.fract (x₀ + (k₁ : ℝ) * θ) - Int.fract (x₀ + (k₂ : ℝ) * θ) = 0 := by linarith
  set m : ℤ := ⌊x₀ + (k₁ : ℝ) * θ⌋ - ⌊x₀ + (k₂ : ℝ) * θ⌋
  have hsub : ((k₁ : ℝ) - (k₂ : ℝ)) * θ = (m : ℝ) := by
    simp only [Int.fract, m] at hdiff ⊢
    push_cast
    linarith
  have hk_ne : ((k₁ : ℤ) - (k₂ : ℤ) : ℚ) ≠ 0 := by
    intro hz
    have : (k₁ : ℤ) = (k₂ : ℤ) := by exact_mod_cast (sub_eq_zero.mp hz)
    exact hne (Int.ofNat.inj this)
  have hkR : ((k₁ : ℝ) - (k₂ : ℝ)) ≠ 0 := by exact_mod_cast hk_ne
  have hq : θ = (((m : ℚ) / ((k₁ : ℤ) - (k₂ : ℤ) : ℚ) : ℚ) : ℝ) := by
    push_cast
    exact eq_div_of_mul_eq hkR (by linarith [hsub])
  exact hθ ⟨(m : ℚ) / ((k₁ : ℤ) - (k₂ : ℤ) : ℚ), hq.symm⟩

/-- Open-segment step formula matching Eq. (4.7): `(x + θ) L` if `(x + θ) < 1`, or `(x + θ - 1) L`
if `(x + θ) > 1`, equals `L * Int.fract (x + θ)` for `x, θ ∈ [0, 1)`. -/
theorem irrationalSegmentStep_eq_fract {x θ L : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    (if x + θ < 1 then (x + θ) * L else (x + θ - 1) * L) = L * Int.fract (x + θ) := by
  split_ifs with h
  · have hf : Int.fract (x + θ) = x + θ := Int.fract_eq_self.mpr ⟨by linarith, h⟩
    rw [hf, mul_comm]
  · have hfl : ⌊x + θ⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    have hf : Int.fract (x + θ) = x + θ - 1 := by simp [Int.fract, hfl]
    rw [hf, mul_comm]

/-- Generator `O_1^{i, i + 1}` in the closed-EB generating set `K` connecting each site `i` to its
cyclic shift successor (Eq. (3.22)). -/
def halfLoopCircleGen (n : ℕ) (i : Fin n) : Equiv.Perm (Fin n → ZMod 2) :=
  halfLoopOp i (cyclicShift n i)

/-- The closed-EB operator product over all generators in `K` equals the identity `1`
(Eq. (3.24)). -/
theorem prod_halfLoopCircleGen_eq_one (n : ℕ) :
    ((List.finRange n).map (halfLoopCircleGen n)).prod = 1 := by
  ext x k
  have hprod :=
    list_prod_perm_add (halfLoopCircleGen n)
      (fun i m ↦ (if m = i then (1 : ZMod 2) else 0) + (if m = cyclicShift n i then 1 else 0))
      (fun a y m ↦ by simp only [halfLoopCircleGen, halfLoopOp_apply, add_assoc])
      x k
  rw [hprod, Equiv.Perm.one_apply, Finset.sum_add_distrib]
  have hs1 : (∑ i : Fin n, if k = i then (1 : ZMod 2) else 0) = 1 := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hi; simp [Ne.symm hi]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hs2 : (∑ i : Fin n, if k = cyclicShift n i then (1 : ZMod 2) else 0) = 1 := by
    rw [Finset.sum_eq_single ((cyclicShift n).symm k)]
    · simp
    · intro i _ hi
      have hne : k ≠ cyclicShift n i := by
        intro h
        apply hi
        rw [h, (cyclicShift n).symm_apply_apply]
      simp [hne]
    · intro hk; exact (hk (Finset.mem_univ _)).elim
  rw [hs1, hs2]
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h2, add_zero]

/-- Applying a bitmask `k : Fin n → ZMod 2` of generators `∏ i, (halfLoopCircleGen n i)^{k_i}`
to the vacuum configuration `0` (Eq. (3.23)). -/
def closedCircleGenAction (n : ℕ) (k : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  (((List.finRange n).map fun i ↦ if k i = 1 then halfLoopCircleGen n i else 1).prod) 0

@[simp] theorem closedCircleGenAction_apply (n : ℕ) (k : Fin n → ZMod 2) (m : Fin n) :
    closedCircleGenAction n k m = k m + k ((cyclicShift n).symm m) := by
  have hprod :=
    list_prod_perm_add
      (fun i ↦ if k i = 1 then halfLoopCircleGen n i else 1)
      (fun i j ↦ if k i = 1 then
        (if j = i then (1 : ZMod 2) else 0) + (if j = cyclicShift n i then 1 else 0) else 0)
      (fun a y j ↦ by
        by_cases ha : k a = 1
        · simp only [ha, ↓reduceIte, halfLoopCircleGen, halfLoopOp_apply, add_assoc]
        · simp [ha])
      0 m
  dsimp [closedCircleGenAction]
  rw [hprod, Pi.zero_apply, zero_add]
  have hsplit :
      ∀ i : Fin n,
        (if k i = 1 then (if m = i then (1 : ZMod 2) else 0) +
          (if m = cyclicShift n i then 1 else 0) else 0) =
        (if m = i then k i else 0) + (if m = cyclicShift n i then k i else 0) := by
    intro i
    have hv : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide
    rcases hv (k i) with h0 | h1
    · simp [h0]
    · simp [h1]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hs1 : (∑ i : Fin n, if m = i then k i else 0) = k m := by
    rw [Finset.sum_eq_single m]
    · simp
    · intro i _ hi; simp [Ne.symm hi]
    · intro hm; exact (hm (Finset.mem_univ m)).elim
  have hs2 :
      (∑ i : Fin n, if m = cyclicShift n i then k i else 0) = k ((cyclicShift n).symm m) := by
    rw [Finset.sum_eq_single ((cyclicShift n).symm m)]
    · simp
    · intro i _ hi
      have hne : m ≠ cyclicShift n i := by
        intro h
        apply hi
        rw [h, (cyclicShift n).symm_apply_apply]
      simp [hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hs1, hs2]

/-- The total charge `∑ m, closedCircleGenAction n k m` generated by any combination in `K` is
automatically `0`, yielding the operator constraint `2^{n - 1}` (Section 3.3, Eq. (3.24)). -/
theorem sum_closedCircleGenAction (n : ℕ) (k : Fin n → ZMod 2) :
    ∑ m : Fin n, closedCircleGenAction n k m = 0 := by
  simp_rw [closedCircleGenAction_apply, Finset.sum_add_distrib]
  have hsum :
      (∑ m : Fin n, k ((cyclicShift n).symm m)) = ∑ m : Fin n, k m :=
    Fintype.sum_equiv (cyclicShift n).symm _ _ (fun _ ↦ rfl)
  rw [hsum]
  have h2 : (2 : ZMod 2) = 0 := by decide
  calc (∑ m : Fin n, k m) + ∑ m : Fin n, k m
      = 2 * ∑ m : Fin n, k m := by ring
    _ = 0 := by rw [h2, zero_mul]

/-- The constrained configuration space `{x : Fin n → ZMod 2 // ∑ m, x m = 0}` has cardinality
`2^{n - 1}` when `1 ≤ n`, half of the unconstrained `2^n` configurations (Eq. (3.24)). -/
theorem closedCircleConstraint_card_configs {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card {x : Fin n → ZMod 2 // ∑ m, x m = 0} = 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  simp only [Nat.add_sub_cancel]
  let e : {x : Fin (m + 1) → ZMod 2 // ∑ k, x k = 0} ≃ (Fin m → ZMod 2) :=
    { toFun := fun x i ↦ x.1 i.castSucc
      invFun := fun y ↦
        ⟨Fin.snoc y (-∑ i : Fin m, y i), by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, add_neg_cancel]⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        ext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp only [Fin.snoc_last]
          rw [Fin.sum_univ_castSucc] at hx
          exact eq_neg_of_add_eq_zero_right hx |>.symm
        · simp only [Fin.snoc_castSucc]
      right_inv := fun y ↦ by
        ext i
        simp }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, ZMod.card]

end ClosedCircleConstraint

/-! ### Open-Segment Operator Constraint `∏ O^{x_k, x_k + θ} = O^{z_1, z_2}` (Section 4.1) -/

section OpenSegmentConstraint

/-- Sites of an open entanglement boundary with `n` interior boundary sites and two endpoint
junctions `z₁` and `z₂` (Section 4.1, Fig. 8). -/
inductive OpenSite (n : ℕ) : Type
  | juncL : OpenSite n
  | interior : Fin n → OpenSite n
  | juncR : OpenSite n
deriving DecidableEq

/-- Cyclic successor along the open segment `z₁ → x₁ → x₂ → ⋯ → xₙ → z₂`. -/
def openSegmentGenEndpoint (n : ℕ) (i : Fin n) : OpenSite n × OpenSite n :=
  if h : i.1 + 1 < n then
    (OpenSite.interior i, OpenSite.interior ⟨i.1 + 1, h⟩)
  else
    (OpenSite.interior i, OpenSite.juncR)

/-- Each open-segment generator `O^{x_i, x_{i+1}}` connecting adjacent sites along the open
segment from `juncL` to `interior (n - 1)` (Eqs. (4.7)–(4.8)). -/
def halfLoopOpenGen (n : ℕ) (hn : 0 < n) : Fin n → Equiv.Perm (OpenSite n → ZMod 2) :=
  fun i ↦
    if i.1 = 0 then
      halfLoopOp OpenSite.juncL (OpenSite.interior ⟨0, hn⟩)
    else
      halfLoopOp (OpenSite.interior ⟨i.1 - 1, by omega⟩) (OpenSite.interior i)

/-- The junction-pair flip operator `O^{z₁, z₂}` exchanging `(z₁, z₂) ↔ (z̃₁, z̃₂)` (Eq. (4.9)). -/
def junctionFlipOp (n : ℕ) : Equiv.Perm (OpenSite n → ZMod 2) :=
  halfLoopOp OpenSite.juncL OpenSite.juncR

/-- Totalized helper mapping `i : ℕ` to `halfLoopOpenGen n hn ⟨i, _⟩` when `i < n` and `1`
otherwise, avoiding dependent list-attachment motives. -/
private def halfLoopOpenGenNat (n : ℕ) (hn : 0 < n) (i : ℕ) : Equiv.Perm (OpenSite n → ZMod 2) :=
  if hi : i < n then halfLoopOpenGen n hn ⟨i, hi⟩ else 1

/-- Multiplying the first `k + 1` open-segment generators telescopes to `O^{z₁, x_k}`. -/
private lemma prod_take_halfLoopOpenGen (n : ℕ) (hn : 0 < n) :
    ∀ (k : ℕ) (hk : k < n),
      ((List.range (k + 1)).map (halfLoopOpenGenNat n hn)).prod =
      halfLoopOp OpenSite.juncL (OpenSite.interior ⟨k, hk⟩)
  | 0, hk => by
    simp [halfLoopOpenGenNat, halfLoopOpenGen, hn]
  | k + 1, hk => by
    have hk_lt : k < n := by omega
    rw [List.range_succ, List.map_append, List.prod_append,
      prod_take_halfLoopOpenGen n hn k hk_lt]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      halfLoopOpenGenNat, hk, ↓reduceDIte, halfLoopOpenGen, Nat.succ_ne_zero, ↓reduceIte,
      Nat.add_sub_cancel]
    exact halfLoopOp_comp _ _ _

/-- Multiplying all interior open-segment generators from `z₁ → x₀ → ⋯ → x_{n-1} → z₂` yields the
junction-pair operator `O^{z₁, z₂}` (Eq. (4.8)). -/
theorem prod_halfLoopOpenGen_eq_junctionFlipOp (n : ℕ) (hn : 0 < n) :
    (((List.finRange n).map (halfLoopOpenGen n hn)).prod) *
        halfLoopOp (OpenSite.interior ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) OpenSite.juncR =
      junctionFlipOp n := by
  have hfin :
      (List.finRange n).map (halfLoopOpenGen n hn) =
        (List.range (n - 1 + 1)).map (halfLoopOpenGenNat n hn) := by
    have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
    apply List.ext_getElem
    · simp [hn1]
    · intro i h1 h2
      have hi : i < n := by
        simp only [List.length_map, List.length_finRange] at h1
        exact h1
      simp [halfLoopOpenGenNat, hi]
  rw [hfin, prod_take_halfLoopOpenGen n hn (n - 1) (Nat.sub_lt hn zero_lt_one),
    halfLoopOp_comp, junctionFlipOp]

end OpenSegmentConstraint

/-! ### Inhomogeneous Closed EB and Local Subleading Entropy (Section 3.4 & Appendix D) -/

section InhomogeneousLocalTerm

/-- Single `2 × 2` Hermitian block `(1 / 2^n) * [[1, λ e^{iφ}], [λ e^{-iφ}, 1]]` for an
inhomogeneous two-site coherence on a `D(ℤ₂)` sphere EB (Appendix D, Eq. (D.1) normalized to
`Tr(ρ) = 1` across all `2^{n - 1}` blocks). -/
def inhomogeneousBlock (n : ℕ) (lam φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.twoByTwoHermitian ((2 : ℝ) ^ n)⁻¹ ((2 : ℝ) ^ n)⁻¹
    ((((lam / (2 : ℝ) ^ n : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ))))

lemma inhomogeneousBlock_isHermitian (n : ℕ) (lam φ : ℝ) :
    (inhomogeneousBlock n lam φ).IsHermitian :=
  Matrix.isHermitian_twoByTwoHermitian _ _ _

/-- Full block-diagonal reduced density matrix on the `2^{n - 1}` closed-EB pairs
`{x_{pq}, \tilde{x}_{pq}}` for an inhomogeneous two-site coherence (Appendix D, Eq. (D.1)). -/
def inhomogeneousSphereDensityMatrix (n : ℕ) (lam φ : ℝ) :
    Matrix (Fin 2 × Fin (2 ^ (n - 1))) (Fin 2 × Fin (2 ^ (n - 1))) ℂ :=
  Matrix.blockDiagonal fun _ : Fin (2 ^ (n - 1)) ↦ inhomogeneousBlock n lam φ

private lemma twoByTwoHermitian_posSemidef_of_norm_le {a : ℝ} {c : ℂ}
    (hc : ‖c‖ ≤ a) : (Matrix.twoByTwoHermitian a a c).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_twoByTwoHermitian a a c, fun v ↦ ?_⟩
  rw [RCLike.nonneg_iff]
  have hexp :
      star v ⬝ᵥ (Matrix.twoByTwoHermitian a a c).mulVec v =
        star (v 0) * ((a : ℂ) * v 0 + c * v 1) +
          star (v 1) * (star c * v 0 + (a : ℂ) * v 1) := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have him :
      RCLike.im (star v ⬝ᵥ (Matrix.twoByTwoHermitian a a c).mulVec v) = 0 := by
    rw [RCLike.im_eq_complex_im, hexp]
    simp only [Complex.star_def, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  refine ⟨?_, him⟩
  rw [RCLike.re_eq_complex_re]
  have hre :
      (star v ⬝ᵥ (Matrix.twoByTwoHermitian a a c).mulVec v).re =
        a * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) + 2 * (v 0 * star (v 1) * star c).re := by
    rw [hexp]
    simp only [Complex.star_def, Complex.sq_norm, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hre]
  have hcs :
      |(v 0 * star (v 1) * star c).re| ≤ ‖c‖ * (‖v 0‖ * ‖v 1‖) := by
    calc |(v 0 * star (v 1) * star c).re|
        ≤ ‖v 0 * star (v 1) * star c‖ := Complex.abs_re_le_norm _
      _ = ‖v 0‖ * ‖v 1‖ * ‖c‖ := by simp
      _ = ‖c‖ * (‖v 0‖ * ‖v 1‖) := by ring
  have habs := neg_abs_le (v 0 * star (v 1) * star c).re
  have hamgm : 2 * ‖v 0‖ * ‖v 1‖ ≤ ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := two_mul_le_add_sq ‖v 0‖ ‖v 1‖
  nlinarith [norm_nonneg (v 0), norm_nonneg (v 1), norm_nonneg c]

private lemma norm_inhomogeneousOffDiag (n : ℕ) (lam φ : ℝ) :
    ‖((lam / (2 : ℝ) ^ n : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ))‖ =
      |lam| / (2 : ℝ) ^ n := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    show Complex.I * (φ : ℂ) = ((φ : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, abs_div, abs_of_pos hpos]

/-- For `1 ≤ n` and `-1 ≤ λ ≤ 1`, `inhomogeneousSphereDensityMatrix n lam φ` is a density
matrix (`PosSemidef` and `trace = 1`). -/
theorem inhomogeneousSphereDensityMatrix_isDensityMatrix {n : ℕ} (hn : 1 ≤ n)
    {lam : ℝ} (h1 : -1 ≤ lam) (h2 : lam ≤ 1) (φ : ℝ) :
    (inhomogeneousSphereDensityMatrix n lam φ).IsDensityMatrix := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  rw [inhomogeneousSphereDensityMatrix, Matrix.isDensityMatrix_blockDiagonal_iff]
  refine ⟨fun _ ↦ twoByTwoHermitian_posSemidef_of_norm_le ?_, ?_⟩
  · have habs : |lam| ≤ 1 := abs_le.mpr ⟨h1, h2⟩
    have hnorm := norm_inhomogeneousOffDiag n lam φ
    rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat] at hnorm ⊢
    rw [hnorm, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hpos.le) habs
  · simp only [inhomogeneousBlock, Matrix.trace_twoByTwoHermitian, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (2 : ℂ) ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) (by norm_num)
    have h2n : (2 : ℂ) ^ n = 2 * (2 : ℂ) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    push_cast
    rw [h2n]
    field_simp [hpow]
    norm_num

/-- Exact von Neumann entropy of the inhomogeneous two-site coherence density matrix on a `D(ℤ₂)`
sphere EB (Appendix D, Eq. (D.2)):
`S = (n - 1) ln 2 - ((1 + λ)/2) ln((1 + λ)/2) - ((1 - λ)/2) ln((1 - λ)/2)`. -/
theorem inhomogeneousSphereDensityMatrix_vonNeumannEntropy {n : ℕ} (hn : 1 ≤ n)
    {lam : ℝ} (h1 : -1 ≤ lam) (h2 : lam ≤ 1) (φ : ℝ) :
    (inhomogeneousSphereDensityMatrix n lam φ).vonNeumannEntropy =
      ((n - 1 : ℕ) : ℝ) * Real.log 2 -
        ((1 + lam) / 2) * Real.log ((1 + lam) / 2) -
        ((1 - lam) / 2) * Real.log ((1 - lam) / 2) := by
  have hB : ∀ _ : Fin (2 ^ (n - 1)), (inhomogeneousBlock n lam φ).IsHermitian :=
    fun _ ↦ inhomogeneousBlock_isHermitian n lam φ
  rw [inhomogeneousSphereDensityMatrix, Matrix.IsHermitian.vonNeumannEntropy_blockDiagonal hB]
  have hblk :
      (inhomogeneousBlock n lam φ).vonNeumannEntropy =
        Real.negMulLog ((1 + lam) / (2 : ℝ) ^ n) + Real.negMulLog ((1 - lam) / (2 : ℝ) ^ n) := by
    have hnorm := norm_inhomogeneousOffDiag n lam φ
    rw [inhomogeneousBlock, Matrix.vonNeumannEntropy_twoByTwoHermitian_eq_diag]
    rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat] at hnorm ⊢
    rw [hnorm]
    rcases le_or_gt 0 lam with hlam | hlam
    · rw [abs_of_nonneg hlam]
      have hplus : ((2 : ℝ) ^ n)⁻¹ + lam / (2 : ℝ) ^ n = (1 + lam) / (2 : ℝ) ^ n := by ring
      have hminus : ((2 : ℝ) ^ n)⁻¹ - lam / (2 : ℝ) ^ n = (1 - lam) / (2 : ℝ) ^ n := by ring
      rw [hplus, hminus]
    · rw [abs_of_neg hlam]
      have hplus : ((2 : ℝ) ^ n)⁻¹ + -lam / (2 : ℝ) ^ n = (1 - lam) / (2 : ℝ) ^ n := by ring
      have hminus : ((2 : ℝ) ^ n)⁻¹ - -lam / (2 : ℝ) ^ n = (1 + lam) / (2 : ℝ) ^ n := by ring
      rw [hplus, hminus, add_comm]
  have hpow_ne : (2 : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) (by norm_num)
  have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have hexpand : ∀ u : ℝ, 0 ≤ u →
      Real.negMulLog (u / (2 : ℝ) ^ n) =
        ((2 : ℝ) ^ (n - 1))⁻¹ * (Real.negMulLog (u / 2) +
          (u / 2) * ((n - 1 : ℕ) : ℝ) * Real.log 2) := by
    intro u hu
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · simp
    · have hu2 : (u / 2) ≠ 0 := by linarith
      have hdiv : u / (2 : ℝ) ^ n = (u / 2) * ((2 : ℝ) ^ (n - 1))⁻¹ := by
        rw [h2n]; field_simp [hpow_ne]
      rw [hdiv]
      simp only [Real.negMulLog]
      rw [Real.log_mul hu2 (inv_ne_zero hpow_ne), Real.log_inv, Real.log_pow]
      ring
  rw [hblk, hexpand (1 + lam) (by linarith), hexpand (1 - lam) (by linarith)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  calc (2 : ℝ) ^ (n - 1) *
        (((2 : ℝ) ^ (n - 1))⁻¹ * (Real.negMulLog ((1 + lam) / 2) +
            (1 + lam) / 2 * ↑(n - 1) * Real.log 2) +
          ((2 : ℝ) ^ (n - 1))⁻¹ * (Real.negMulLog ((1 - lam) / 2) +
            (1 - lam) / 2 * ↑(n - 1) * Real.log 2))
      = Real.negMulLog ((1 + lam) / 2) + Real.negMulLog ((1 - lam) / 2) +
          ((1 + lam) / 2 + (1 - lam) / 2) * ↑(n - 1) * Real.log 2 := by
        field_simp [hpow_ne]; ring
    _ = ((n - 1 : ℕ) : ℝ) * Real.log 2 -
          ((1 + lam) / 2) * Real.log ((1 + lam) / 2) -
          ((1 - lam) / 2) * Real.log ((1 - lam) / 2) := by
        simp only [Real.negMulLog]; ring

/-- At `λ = 0` (homogeneous EB with zero extra coherence), the inhomogeneous local term vanishes
and the sphere entanglement entropy reduces to `n ln 2` (unconstrained across `2^{n - 1}` pairs
of `2` states, i.e. `(n - 1) ln 2 + ln 2 = n ln 2`, matching Appendix D Eq. (D.2) at `λ = 0`). -/
theorem inhomogeneousSphere_localTerm_zero {n : ℕ} (hn : 1 ≤ n) (φ : ℝ) :
    (inhomogeneousSphereDensityMatrix n 0 φ).vonNeumannEntropy =
      (n : ℝ) * Real.log 2 := by
  rw [inhomogeneousSphereDensityMatrix_vonNeumannEntropy hn (by norm_num) (by norm_num) φ,
    Nat.cast_sub hn, Nat.cast_one]
  have hlog : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  simp only [add_zero, sub_zero]
  rw [hlog]
  ring

/-- At `λ = 1` (maximally coherent inhomogeneous pair), the extra entropy vanishes and the
sphere entanglement entropy drops by `ln 2` to `(n - 1) ln 2` (Appendix D). -/
theorem inhomogeneousSphere_localTerm_one {n : ℕ} (hn : 1 ≤ n) (φ : ℝ) :
    (inhomogeneousSphereDensityMatrix n 1 φ).vonNeumannEntropy =
      ((n - 1 : ℕ) : ℝ) * Real.log 2 := by
  rw [inhomogeneousSphereDensityMatrix_vonNeumannEntropy hn (by norm_num) (by norm_num) φ]
  simp [sub_self]

end InhomogeneousLocalTerm

end Papers.arxiv_2311_17569

end

end
