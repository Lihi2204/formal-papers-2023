/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted from: Shikui Shang, "The unimodular equivalence of sublattices in an n-dimensional
   lattice", arXiv:2310.12519 (2023-10-19), https://arxiv.org/abs/2310.12519. Copyright (c)
   2023 Shikui Shang (retained under CC BY 4.0), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied.
-/

public import Papers.arxiv_2310_12519.Recurrence

/-!
# Uniform Integral Polynomiality of $f_\alpha(p)$ and Admissibility `(4.3)` Counterexample

Formalizes Corollary 4.1 of `arXiv:2310.12519v1` (lines 407–413) together with the boundary-case
counterexample for the four-branch display `(4.3)` (lines 387–395):
1. **Integral polynomiality of $f_\alpha(p)$**: constructs the prime-independent integer
   polynomials `ZLattice.tauPoly` and `ZLattice.primePowerClassPoly` ($g_\alpha \in \mathbb{Z}[T]$)
   and proves `(primePowerClassPoly α).eval (p : ℤ) = (primePowerClassCount Λ p α : ℤ)` for every
   prime $p$ (`ZLattice.exists_int_poly_primePowerClassCount`, Corollary 4.1).
2. **Admissibility `(4.3)` boundary counterexample**: defines `ZLattice.literalAdmissibleAlpha`
   and `ZLattice.literalDeltaSet` where the $k = 1$ branch $\alpha_1 = \eta_1$ overrides
   $k = k_0$ when $k_0 = 1$, proves equivalence whenever $2 \le k_0$, and verifies on
   $\mathbb{Z}^2 \subset \mathbb{R}^2$ at $\alpha = (0, 2)$ that the literal formula evaluates to
   $p^2 \ne p^2 + p = f_{(0, 2)}(p)$ for every prime $p$.

## Main declarations

* `ZLattice.tauPoly`, `ZLattice.eval_tauPoly`.
* `ZLattice.primePowerClassPoly`, `ZLattice.eval_primePowerClassPoly`,
  `ZLattice.primePowerClassCount_cast_eq_eval_primePowerClassPoly`,
  `ZLattice.exists_int_poly_intPrimePowerClassCount`,
  `ZLattice.exists_int_poly_primePowerClassCount`.
* `ZLattice.literalAdmissibleAlpha`,
  `ZLattice.admissibleAlpha_iff_literalAdmissibleAlpha_of_two_le`, `ZLattice.literalDeltaSet`,
  `ZLattice.primePowerClassCount_fin_two_ne_literal_four_three`.

## Source correspondence

Corresponds to `main.tex`, Section 4 (lines 387–413):
* Corollary `\label{cor:4.1}` (lines 408–413): `ZLattice.tauPoly`, `ZLattice.primePowerClassPoly`,
  `ZLattice.eval_primePowerClassPoly`, `ZLattice.exists_int_poly_primePowerClassCount`.
* Display `(4.3)` and `(4.5)` boundary check (lines 387–400): `ZLattice.literalAdmissibleAlpha`,
  `ZLattice.literalDeltaSet`, `ZLattice.primePowerClassCount_fin_two_ne_literal_four_three`.

## Formalization notes

* In Section 4 (lines 387–392), at $k_0 = 1$ ($r_1 < \eta_1$) the $k = 1$ ($\alpha_1 = \eta_1$) and
  $k = k_0$ ($\alpha_1 = r_1$) branches of `(4.3)` overlap.
  `ZLattice.primePowerClassCount_fin_two_ne_literal_four_three` proves on
  $\mathbb{Z}^2 \subset \mathbb{R}^2$ at $\alpha = (0, 2)$ that giving precedence to
  $\alpha_1 = \eta_1$ at $k_0 = 1$ yields $p^2 \ne p^2 + p = f_{(0, 2)}(p)$ for every prime $p$.
-/

@[expose] public section

namespace Papers.arxiv_2310_12519

open Finset

namespace ZLattice
open _root_.ZLattice

section Polynomiality

/-- Integral polynomial `τ(β, δ)(X) = ∏_{i : δ_i < β_i} (X^{β_i - δ_i} - X^{β_i - δ_i - 1})`
whose value at any positive integer `p` equals `tauCount p β δ`. -/
noncomputable def tauPoly {n : ℕ} (β δ : Fin n → ℕ) : Polynomial ℤ :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ δ i < β i),
    (Polynomial.X ^ (β i - δ i) - Polynomial.X ^ (β i - δ i - 1))
theorem tauPoly_def {n : ℕ} (β δ : Fin n → ℕ) :
    tauPoly β δ = ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ δ i < β i),
      (Polynomial.X ^ (β i - δ i) - Polynomial.X ^ (β i - δ i - 1)) := rfl

/-- Evaluating `tauPoly β δ` at `(p : ℤ)` for `1 ≤ p` yields `(tauCount p β δ : ℤ)`. -/
theorem eval_tauPoly {n : ℕ} (β δ : Fin n → ℕ) {p : ℕ} (hp : 1 ≤ p) :
    (tauPoly β δ).eval (p : ℤ) = (tauCount p β δ : ℤ) := by
  rw [tauPoly_def, tauCount_def, Polynomial.eval_prod]; push_cast
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hlt : δ i < β i := (Finset.mem_filter.mp hi).2
  have hpow_le : p ^ (β i - δ i - 1) ≤ p ^ (β i - δ i) := Nat.pow_le_pow_right hp (by omega)
  simp [Int.ofNat_sub hpow_le]

/-- Prime-independent integral polynomial `g_α(T) ∈ ℤ[T]` computing `f_α(p)` for every prime `p`.
-/
noncomputable def primePowerClassPoly : ∀ {n k : ℕ}, PartitionTuple n k → Polynomial ℤ
  | 0, _, _ => 1
  | _ + 1, k, α => ∑ r₁ ∈ Finset.Iic k, ∑ β : PartitionTuple _ (k - r₁),
      primePowerClassPoly β * ∑ δ ∈ deltaSet r₁ α β, tauPoly β δ
@[simp] theorem primePowerClassPoly_zero {k : ℕ} (α : PartitionTuple 0 k) :
    primePowerClassPoly α = 1 := rfl
theorem primePowerClassPoly_succ {n k : ℕ} (α : PartitionTuple (n + 1) k) :
    primePowerClassPoly α = ∑ r₁ ∈ Finset.Iic k, ∑ β : PartitionTuple n (k - r₁),
      primePowerClassPoly β * ∑ δ ∈ deltaSet r₁ α β, tauPoly β δ := rfl

/-- For every `α : PartitionTuple n k` and every prime `p`,
`(primePowerClassPoly α).eval (p : ℤ) = (intPrimePowerClassCount p α : ℤ)`. -/
theorem eval_primePowerClassPoly {n k : ℕ} (α : PartitionTuple n k) {p : ℕ} (hp : p.Prime) :
    (primePowerClassPoly α).eval (p : ℤ) = (intPrimePowerClassCount p α : ℤ) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [primePowerClassPoly_succ, intPrimePowerClassCount_succ hp α]
    simp only [Polynomial.eval, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Nat.cast_sum,
      Nat.cast_mul]
    refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    congr 1
    · exact ih β
    · exact Finset.sum_congr rfl fun δ _ ↦ eval_tauPoly β δ hp.pos

section LatticePolynomiality
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On any full Euclidean lattice `Λ`, `(primePowerClassCount Λ p α : ℤ)` equals
`(primePowerClassPoly α).eval (p : ℤ)` for every prime `p`. -/
theorem primePowerClassCount_cast_eq_eval_primePowerClassPoly (Λ : Submodule ℤ E)
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] {k : ℕ}
    (α : PartitionTuple (Module.finrank ℝ E) k) {p : ℕ} (hp : p.Prime) :
    (primePowerClassCount Λ p α : ℤ) = (primePowerClassPoly α).eval (p : ℤ) := by
  rw [primePowerClassCount_eq_intPrimePowerClassCount, eval_primePowerClassPoly α hp]

/-- Existential form of integral polynomiality on integer row-HNF matrices: for every partition
`α : PartitionTuple n k`, there exists `g ∈ ℤ[T]` independent of `p` such that
`(intPrimePowerClassCount p α : ℤ) = g.eval (p : ℤ)` for every prime `p`. -/
theorem exists_int_poly_intPrimePowerClassCount {n k : ℕ} (α : PartitionTuple n k) :
    ∃ g : Polynomial ℤ, ∀ p : ℕ, p.Prime →
      (intPrimePowerClassCount p α : ℤ) = g.eval (p : ℤ) :=
  ⟨primePowerClassPoly α, fun _ hp ↦ (eval_primePowerClassPoly α hp).symm⟩

/-- Existential form of integral polynomiality on any full Euclidean lattice `Λ`: for every
partition `α : PartitionTuple (Module.finrank ℝ E) k`, there exists `g ∈ ℤ[T]` independent of `p`
such that `(primePowerClassCount Λ p α : ℤ) = g.eval (p : ℤ)` for every prime `p`. -/
theorem exists_int_poly_primePowerClassCount (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {k : ℕ} (α : PartitionTuple (Module.finrank ℝ E) k) :
    ∃ g : Polynomial ℤ, ∀ p : ℕ, p.Prime →
      (primePowerClassCount Λ p α : ℤ) = g.eval (p : ℤ) :=
  ⟨primePowerClassPoly α, fun _ hp ↦ primePowerClassCount_cast_eq_eval_primePowerClassPoly Λ α hp⟩

end LatticePolynomiality
end Polynomiality

section ErrataCounterexample

/-- Literal four-branch admissibility condition from display `(4.3)` giving precedence to the
`k = 1` (`j.1 = 0`) branch `α 0 = η₁` even when `etaCutoff r₁ β δ = 1`. -/
def literalAdmissibleAlpha {n : ℕ} (r₁ : ℕ) (α : Fin (n + 1) → ℕ)
    (β δ : Fin n → ℕ) : Prop :=
  ∀ j : Fin (n + 1), α j =
    if h : 0 < j.1 then
      if j.1 + 1 < etaCutoff r₁ β δ then
        β ⟨j.1 - 1, by omega⟩ + etaVal β δ (j.1 + 1) - etaVal β δ j.1
      else if j.1 + 1 = etaCutoff r₁ β δ then
        β ⟨j.1 - 1, by omega⟩ + r₁ - etaVal β δ j.1
      else β ⟨j.1 - 1, by omega⟩
    else etaVal β δ 1
theorem literalAdmissibleAlpha_def {n : ℕ} (r₁ : ℕ) (α : Fin (n + 1) → ℕ)
    (β δ : Fin n → ℕ) :
    literalAdmissibleAlpha r₁ α β δ = ∀ j : Fin (n + 1), α j =
      if h : 0 < j.1 then
        if j.1 + 1 < etaCutoff r₁ β δ then
          β ⟨j.1 - 1, by omega⟩ + etaVal β δ (j.1 + 1) - etaVal β δ j.1
        else if j.1 + 1 = etaCutoff r₁ β δ then
          β ⟨j.1 - 1, by omega⟩ + r₁ - etaVal β δ j.1
        else β ⟨j.1 - 1, by omega⟩
      else etaVal β δ 1 := rfl
/-- Decidability of `ZLattice.literalAdmissibleAlpha`. -/
instance instDecidableLiteralAdmissibleAlpha {n : ℕ} (r₁ : ℕ) (α : Fin (n + 1) → ℕ)
    (β δ : Fin n → ℕ) : Decidable (literalAdmissibleAlpha r₁ α β δ) :=
  inferInstanceAs (Decidable (∀ _ : Fin (n + 1), _))

/-- Whenever `2 ≤ etaCutoff r₁ β δ`, `admissibleAlpha` and `literalAdmissibleAlpha` coincide. -/
theorem admissibleAlpha_iff_literalAdmissibleAlpha_of_two_le {n r₁ : ℕ}
    {α : Fin (n + 1) → ℕ} {β δ : Fin n → ℕ} (hk₀ : 2 ≤ etaCutoff r₁ β δ) :
    admissibleAlpha r₁ α β δ ↔ literalAdmissibleAlpha r₁ α β δ := by
  rw [admissibleAlpha_def, literalAdmissibleAlpha_def]; refine forall_congr' fun j ↦ ?_
  rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
  · have hlt1 : j.1 + 1 < etaCutoff r₁ β δ := by omega
    have hnot : ¬ 0 < j.1 := by omega
    rw [dite_eq_right hnot, ite_eq_left hlt1, dite_eq_right hnot, hj0]; simp
  · rw [dite_eq_left hj_pos]; simp [hj_pos]

/-- Counterpart of `ZLattice.deltaSet` using `ZLattice.literalAdmissibleAlpha`. -/
def literalDeltaSet {n : ℕ} (r₁ : ℕ) (α : Fin (n + 1) → ℕ) (β : Fin n → ℕ) :
    Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun i : Fin n ↦ Finset.Iic (β i)).filter fun δ ↦
    literalAdmissibleAlpha r₁ α β δ
theorem literalDeltaSet_def {n : ℕ} (r₁ : ℕ) (α : Fin (n + 1) → ℕ) (β : Fin n → ℕ) :
    literalDeltaSet r₁ α β = (Fintype.piFinset fun i : Fin n ↦ Finset.Iic (β i)).filter fun δ ↦
      literalAdmissibleAlpha r₁ α β δ := rfl
@[simp] theorem mem_literalDeltaSet {n r₁ : ℕ} {α : Fin (n + 1) → ℕ} {β δ : Fin n → ℕ} :
    δ ∈ literalDeltaSet r₁ α β ↔ (∀ i, δ i ≤ β i) ∧ literalAdmissibleAlpha r₁ α β δ := by
  simp [literalDeltaSet_def, Fintype.mem_piFinset]

/-- Concrete `2`-dimensional counterexample on `ℤ² ⊂ ℝ²` for `α = (0, 2)` and every prime `p`:
`f_{(0, 2)}(p) = p ^ 2 + p`, whereas evaluating the right-hand side of `(4.5)` with
`ZLattice.literalDeltaSet` (where `k = 1` overrides `k = k₀` at `k₀ = 1`) yields `p ^ 2`. -/
theorem primePowerClassCount_fin_two_ne_literal_four_three {p : ℕ} (hp : p.Prime) :
    let Λ₀ : Submodule ℤ (Fin 2 → ℝ) := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))
    let hdim : Module.finrank ℝ (Fin 2 → ℝ) = 2 := Module.finrank_fin_fun ℝ
    let α : PartitionTuple 2 2 := partitionTupleFinTwo 0 2 (by decide)
    let literalSum : ℕ := ∑ r₁ ∈ Finset.Iic 2, ∑ β : PartitionTuple 1 (2 - r₁),
      intPrimePowerClassCount p β * ∑ δ ∈ literalDeltaSet r₁ α β, tauCount p β δ
    primePowerClassCount Λ₀ p (α.castDim hdim.symm) = p ^ 2 + p ∧
      literalSum = p ^ 2 ∧ primePowerClassCount Λ₀ p (α.castDim hdim.symm) ≠ literalSum := by
  intro Λ₀ hdim α literalSum
  have htrue : primePowerClassCount Λ₀ p (α.castDim hdim.symm) = p ^ 2 + p := by
    simpa [α] using
      primePowerClassCount_partitionTupleFinTwo_of_lt Λ₀ hdim hp (by decide : 2 * 0 < 2)
  have heta1 : ∀ (β δ : Fin 1 → ℕ), etaVal β δ 1 = δ 0 := fun β δ ↦ by
    rw [etaVal_of_mem_Icc β δ le_rfl le_rfl]; simp
  have hdelta : ∀ r₁ ∈ Finset.Iic 2, ∀ β : PartitionTuple 1 (2 - r₁),
      literalDeltaSet r₁ α β = {![0]} := fun r₁ hr₁ β ↦ by
    have hr₁_le : r₁ ≤ 2 := Finset.mem_Iic.mp hr₁
    have hβ0 : β 0 = 2 - r₁ := by simpa using β.sum_eq
    ext δ; rw [mem_literalDeltaSet, Finset.mem_singleton]; constructor
    · rintro ⟨_, hlit⟩; have h0 := hlit 0
      simp only [α, partitionTupleFinTwo_zero, Fin.val_zero, lt_self_iff_false, ↓reduceDIte,
        heta1] at h0
      ext i; fin_cases i; exact h0.symm
    · rintro rfl; refine ⟨fun i ↦ by fin_cases i; exact Nat.zero_le _, fun j ↦ ?_⟩
      have hk₀ : etaCutoff r₁ β ![0] = 2 := by
        have hemp : ¬ ((Finset.Icc 1 1).filter fun k ↦ r₁ < etaVal β ![0] k).Nonempty := by
          rintro ⟨k, hk⟩; obtain ⟨hk_mem, hlt⟩ := Finset.mem_filter.mp hk
          have hk1 : k = 1 := le_antisymm (Finset.mem_Icc.mp hk_mem).2 (Finset.mem_Icc.mp hk_mem).1
          rw [hk1, heta1] at hlt; simp at hlt
        rw [etaCutoff_def]; dsimp only; rw [dite_eq_right hemp]
      fin_cases j
      · simp [α, heta1]
      · simp [α, hk₀, hβ0, heta1]; omega
  have hterm : ∀ r₁ ∈ Finset.Iic 2,
      (∑ β : PartitionTuple 1 (2 - r₁),
        intPrimePowerClassCount p β * ∑ δ ∈ literalDeltaSet r₁ α β, tauCount p β δ) =
      tauCount p ![2 - r₁] ![0] := fun r₁ hr₁ ↦ by
    let β₀ : PartitionTuple 1 (2 - r₁) :=
      ⟨![2 - r₁], ⟨fun i j _ ↦ by fin_cases i; fin_cases j; exact le_rfl, by simp⟩⟩
    rw [Finset.sum_eq_single β₀
      (fun β _ hne ↦ absurd (PartitionTuple.ext fun i ↦ by
        fin_cases i; simpa [β₀] using β.sum_eq) hne)
      (fun h ↦ absurd (Finset.mem_univ β₀) h),
      intPrimePowerClassCount_one hp β₀, one_mul, hdelta r₁ hr₁ β₀, Finset.sum_singleton]
  have htau : ∀ m : ℕ, tauCount p ![m] ![0] =
      if 0 < m then p ^ m - p ^ (m - 1) else 1 := fun m ↦ by
    rw [tauCount_def]; by_cases hm : 0 < m
    · have hf : Finset.univ.filter (fun i : Fin 1 ↦ (![0] : Fin 1 → ℕ) i < (![m] : Fin 1 → ℕ) i) =
          {0} := by ext i; fin_cases i; simp [hm]
      rw [ite_eq_left hm, hf, Finset.prod_singleton]; simp
    · have hf : Finset.univ.filter (fun i : Fin 1 ↦ (![0] : Fin 1 → ℕ) i < (![m] : Fin 1 → ℕ) i) =
          ∅ := by ext i; fin_cases i; simp [hm]
      rw [ite_eq_right hm, hf, Finset.prod_empty]
  have hlit_eq : literalSum = p ^ 2 := by
    change (∑ r₁ ∈ Finset.Iic 2, _) = p ^ 2
    rw [Finset.sum_congr rfl hterm, show Finset.Iic 2 = Finset.range 3 by decide,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      show 2 - 0 = 2 from rfl, show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl,
      htau 2, htau 1, htau 0]
    simp only [Nat.ofNat_pos, zero_lt_one, lt_self_iff_false, ↓reduceIte,
      show 2 - 1 = 1 from rfl, Nat.sub_self, pow_one, pow_zero]
    have hp1 : 1 ≤ p := hp.pos
    have hp2 : p ≤ p ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left p hp.pos
    omega
  exact ⟨htrue, hlit_eq, by rw [htrue, hlit_eq]; have := hp.pos; omega⟩

end ErrataCounterexample
end ZLattice
end Papers.arxiv_2310_12519
