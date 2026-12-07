/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hatim Labrigui, Mohamed Rossafi, Abdeslam Touri, and Nadia Assila,
"Controlled *-K-operator frame for End_A^*(H)", arXiv:2302.07847,
https://arxiv.org/abs/2302.07847. Original paper copyright (c) 2023 Hatim Labrigui, Mohamed
Rossafi, Abdeslam Touri, and Nadia Assila, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2302_07847.Defs
public import PaperLib.Analysis.HilbertCStarModule.L2
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Papers.arxiv_2302_07847.FrameOperators

/-!
# Repaired Section 2 Example of a Tight Controlled `⋆-K`-Operator Frame (`arXiv:2302.07847`)

This module formalizes the repaired Section 2 Example of Hatim Labrigui, Mohamed Rossafi,
Abdeslam Touri, and Nadia Assila, *Controlled $\ast$-K-operator frame for
$End_\mathcal{A}^\ast(\mathcal{H})$* (`arXiv:2302.07847`,
`main.tex`).

Over `A = ℕ →ᵇ ℂ` ($\ell^\infty(\mathbb{N})$) and the complete Hilbert `C*`-module
`H = L2 ℕ A A`, the odd-coordinate family `repairedExampleOp k` is a tight
`((α : ℂ) • 1, (β : ℂ) • 1)`-controlled `⋆-repairedExampleK`-operator frame (Parseval when
`α = β = 1`), yet is not a `((α : ℂ) • 1, (β : ℂ) • 1)`-controlled `⋆`-operator frame.

## Main declarations

* `Papers.arxiv_2302_07847.BoundedComplexOrder`: scoped pointwise `PartialOrder` and
  `StarOrderedRing` structure on bounded discrete complex-valued sequences `α →ᵇ ℂ`.
* `Papers.arxiv_2302_07847.repairedExampleOp`, `Papers.arxiv_2302_07847.repairedExampleK`:
  repaired operator family $\{\Lambda_k\}_{k \in \mathbb{N}}$ and operator $K$ on
  `L2 ℕ (ℕ →ᵇ ℂ) (ℕ →ᵇ ℂ)`.
* `Papers.arxiv_2302_07847.repairedExample_isTightControlledStarKOperatorFrame`,
  `Papers.arxiv_2302_07847.repairedExample_isParsevalControlledStarKOperatorFrame`,
  `Papers.arxiv_2302_07847.repairedExample_not_isControlledStarOperatorFrame`: Section 2,
  Example (repaired).

## Source correspondence

* Section 2, Example (repaired) — `repairedExampleOp`, `repairedExampleK`,
  `repairedExample_isTightControlledStarKOperatorFrame`,
  `repairedExample_isParsevalControlledStarKOperatorFrame`,
  `repairedExample_not_isControlledStarOperatorFrame`.

## Formalization Notes

See `README.md#formalization-notes` for why Section 2 Example requires replacing
$\ell^2(\mathbb{C})$ with `L2 ℕ (ℕ →ᵇ ℂ) (ℕ →ᵇ ℂ)` and modifying $K$ and $A$.
-/

public section

open scoped ComplexOrder CStarAlgebra InnerProductSpace
open BoundedContinuousFunction Filter Topology

namespace Papers.arxiv_2302_07847

open CStarModule

namespace BoundedComplexOrder

section OrderInstances

variable {α : Type*} [TopologicalSpace α]

/-- Pointwise partial order on `α →ᵇ ℂ` induced by `ComplexOrder`. -/
scoped instance instPartialOrder : PartialOrder (α →ᵇ ℂ) :=
  PartialOrder.lift (fun f : α →ᵇ ℂ ↦ (f : α → ℂ)) DFunLike.coe_injective

private lemma nonneg_iff_apply {f : α →ᵇ ℂ} : 0 ≤ f ↔ ∀ x : α, 0 ≤ f x := Iff.rfl

/-- Pointwise `StarOrderedRing` on `α →ᵇ ℂ` for discrete `α`. -/
scoped instance instStarOrderedRing [DiscreteTopology α] : StarOrderedRing (α →ᵇ ℂ) := by
  refine StarOrderedRing.of_le_iff fun f g ↦ ⟨fun h ↦ ?_, ?_⟩
  · let sfun : α → ℂ := fun x ↦ (Real.sqrt (g x - f x).re : ℂ)
    have hs_bd : ∀ x : α, ‖sfun x‖ ≤ Real.sqrt ‖g - f‖ := by
      intro x
      have hre : 0 ≤ (g x - f x).re := (Complex.nonneg_iff.mp (sub_nonneg.mpr (h x))).1
      have hle_norm : (g x - f x).re ≤ ‖g - f‖ := by
        calc (g x - f x).re ≤ |(g x - f x).re| := le_abs_self _
          _ ≤ ‖g x - f x‖ := Complex.abs_re_le_norm _
          _ = ‖(g - f) x‖ := rfl
          _ ≤ ‖g - f‖ := BoundedContinuousFunction.norm_coe_le_norm (g - f) x
      calc ‖sfun x‖ = ‖Real.sqrt (g x - f x).re‖ := Complex.norm_real _
        _ = Real.sqrt (g x - f x).re := Real.norm_of_nonneg (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt ‖g - f‖ := Real.sqrt_le_sqrt hle_norm
    let s : α →ᵇ ℂ :=
      BoundedContinuousFunction.ofNormedAddCommGroupDiscrete sfun (Real.sqrt ‖g - f‖) hs_bd
    refine ⟨s, ?_⟩
    ext x
    have hsub := Complex.nonneg_iff.mp (sub_nonneg.mpr (h x))
    have hss : star (s x) * s x = g x - f x := by
      have hsx : s x = (Real.sqrt (g x - f x).re : ℂ) := rfl
      rw [hsx, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt hsub.1]
      apply Complex.ext
      · simp
      · simp [hsub.2]
    calc g x = f x + (g x - f x) := (add_sub_cancel (f x) (g x)).symm
      _ = f x + star (s x) * s x := by rw [hss]
      _ = (f + star s * s) x := rfl
  · rintro ⟨s, rfl⟩ x
    exact le_add_of_nonneg_right (star_mul_self_nonneg (s x))

end OrderInstances

end BoundedComplexOrder

section RepairedSection2Example

open scoped BoundedComplexOrder

private abbrev ExAlg := ℕ →ᵇ ℂ
private abbrev ExMod := L2 ℕ ExAlg ExAlg
private abbrev ExEnd := AdjointableEnd ExAlg ExMod

private lemma summable_scaled_nat_of_summable {u : ℕ → ExAlg}
    (hu_nn : ∀ n : ℕ, 0 ≤ u n) (hu : Summable u) {c : ℕ → ℝ}
    (hc0 : ∀ n : ℕ, 0 ≤ c n) (hc1 : ∀ n : ℕ, c n ≤ 1) :
    Summable fun n : ℕ ↦ c n • u n := by
  rw [summable_iff_vanishing_norm] at hu ⊢
  intro ε hε
  obtain ⟨s₀, hs₀⟩ := hu ε hε
  refine ⟨s₀, fun t ht ↦ ?_⟩
  have hsum_le : ‖∑ n ∈ t, c n • u n‖ ≤ ‖∑ n ∈ t, u n‖ := by
    rw [BoundedContinuousFunction.norm_le (norm_nonneg _)]
    intro m
    have hum_nn : ∀ n : ℕ, 0 ≤ (u n m).re := fun n ↦
      (Complex.nonneg_iff.mp ((BoundedComplexOrder.nonneg_iff_apply.mp (hu_nn n)) m)).1
    have hum_im : ∀ n : ℕ, (u n m).im = 0 := fun n ↦
      (Complex.nonneg_iff.mp ((BoundedComplexOrder.nonneg_iff_apply.mp (hu_nn n)) m)).2.symm
    have hval1 : (∑ n ∈ t, c n • u n) m =
        ((∑ n ∈ t, c n * (u n m).re : ℝ) : ℂ) := by
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        Complex.real_smul, Complex.ofReal_sum, Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hun : (u n m).re = (u n m) := by
        apply Complex.ext
        · rfl
        · exact (hum_im n).symm
      rw [hun]
    have hval2 : (∑ n ∈ t, u n) m = ((∑ n ∈ t, (u n m).re : ℝ) : ℂ) := by
      simp only [FunLike.coe_sum, Finset.sum_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun n _ ↦ Complex.ext rfl (hum_im n)
    rw [hval1, Complex.norm_real, Real.norm_of_nonneg
      (Finset.sum_nonneg fun n _ ↦ mul_nonneg (hc0 n) (hum_nn n))]
    calc ∑ n ∈ t, c n * (u n m).re
        ≤ ∑ n ∈ t, 1 * (u n m).re := Finset.sum_le_sum fun n _ ↦
          mul_le_mul_of_nonneg_right (hc1 n) (hum_nn n)
      _ = ∑ n ∈ t, (u n m).re := by simp
      _ = ‖((∑ n ∈ t, (u n m).re : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun n _ ↦ hum_nn n)]
      _ = ‖(∑ n ∈ t, u n) m‖ := by rw [← hval2]
      _ ≤ ‖∑ n ∈ t, u n‖ := BoundedContinuousFunction.norm_coe_le_norm _ m
  exact hsum_le.trans_lt (hs₀ t ht)

private lemma le_tsum_odd_of_nonneg {u : ℕ → ExAlg}
    (hu_nn : ∀ n : ℕ, 0 ≤ u n) (hu : Summable u) {c : ℕ → ℝ}
    (hc0 : ∀ n : ℕ, 0 ≤ c n) (hc1 : ∀ n : ℕ, c n ≤ 1) :
    (∑' k : ℕ, c (2 * k + 1) • u (2 * k + 1)) ≤ ∑' n : ℕ, u n := by
  have heven : Summable fun k : ℕ ↦ u (2 * k) :=
    hu.comp_injective fun _ _ (h : 2 * _ = 2 * _) ↦ by omega
  have hodd : Summable fun k : ℕ ↦ u (2 * k + 1) :=
    hu.comp_injective fun _ _ (h : 2 * _ + 1 = 2 * _ + 1) ↦ by omega
  have hodd_c : Summable fun k : ℕ ↦ c (2 * k + 1) • u (2 * k + 1) := by
    have hfull := summable_scaled_nat_of_summable hu_nn hu hc0 hc1
    exact hfull.comp_injective fun _ _ (h : 2 * _ + 1 = 2 * _ + 1) ↦ by omega
  have heven_nn : 0 ≤ ∑' k : ℕ, u (2 * k) :=
    CStarAlgebra.isClosed_nonneg.mem_of_tendsto heven.hasSum
      (Eventually.of_forall fun s ↦ Finset.sum_nonneg fun k _ ↦ hu_nn (2 * k))
  have hle_odd : (∑' k : ℕ, c (2 * k + 1) • u (2 * k + 1)) ≤ ∑' k : ℕ, u (2 * k + 1) := by
    rw [← sub_nonneg]
    refine CStarAlgebra.isClosed_nonneg.mem_of_tendsto (hodd.hasSum.sub hodd_c.hasSum)
      (Eventually.of_forall fun s ↦ ?_)
    change 0 ≤ ∑ k ∈ s, (u (2 * k + 1) - c (2 * k + 1) • u (2 * k + 1))
    rw [Finset.sum_sub_distrib, sub_nonneg]
    refine Finset.sum_le_sum fun k _ m ↦ ?_
    have hpt := Complex.nonneg_iff.mp
      ((BoundedComplexOrder.nonneg_iff_apply.mp (hu_nn (2 * k + 1))) m)
    have hval : (u (2 * k + 1) - c (2 * k + 1) • u (2 * k + 1)) m =
        (((1 - c (2 * k + 1)) * (u (2 * k + 1) m).re : ℝ) : ℂ) := by
      simp only [sub_apply, FunLike.coe_smul,
        Pi.smul_apply, Complex.real_smul]
      apply Complex.ext
      · simp; ring
      · simp [hpt.2.symm]
    rw [← sub_nonneg]
    change 0 ≤ (u (2 * k + 1) - c (2 * k + 1) • u (2 * k + 1)) m
    rw [hval]
    exact Complex.nonneg_iff.mpr ⟨mul_nonneg (sub_nonneg.mpr (hc1 _)) hpt.1, rfl⟩
  have hsplit : (∑' k : ℕ, u (2 * k)) + ∑' k : ℕ, u (2 * k + 1) = ∑' n : ℕ, u n :=
    tsum_even_add_odd heven hodd
  calc ∑' k : ℕ, c (2 * k + 1) • u (2 * k + 1)
      ≤ ∑' k : ℕ, u (2 * k + 1) := hle_odd
    _ ≤ (∑' k : ℕ, u (2 * k)) + ∑' k : ℕ, u (2 * k + 1) := le_add_of_nonneg_left heven_nn
    _ = ∑' n : ℕ, u n := hsplit

private lemma isPosInvertible_real_smul_one {A H : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul A H] [CStarModule A H]
    [CompleteSpace H] {α : ℝ} (hα : 0 < α) :
    IsPosInvertible ((α : ℂ) • (1 : AdjointableEnd A H)) := by
  refine ⟨?_, ?_⟩
  · rw [AdjointableEnd.nonneg_iff_forall_inner_self_nonneg]
    intro x
    rw [AdjointableMap.smul_apply', AdjointableMap.one_apply, CStarModule.inner_smul_right_complex,
      Complex.coe_smul]
    exact smul_nonneg hα.le inner_self_nonneg
  · refine ⟨⟨(α : ℂ) • (1 : AdjointableEnd A H), ((α⁻¹ : ℝ) : ℂ) • (1 : AdjointableEnd A H),
      ?_, ?_⟩, rfl⟩
    · rw [smul_mul_smul_comm, mul_one, ← Complex.ofReal_mul, mul_inv_cancel₀ hα.ne',
        Complex.ofReal_one, one_smul]
    · rw [smul_mul_smul_comm, mul_one, ← Complex.ofReal_mul, inv_mul_cancel₀ hα.ne',
        Complex.ofReal_one, one_smul]

/-- Repaired operator sequence `Λ_k` for the Section 2 example over `A = ℕ →ᵇ ℂ` and
`H = L2 ℕ (ℕ →ᵇ ℂ) (ℕ →ᵇ ℂ)`: `(repairedExampleOp k x)` places
`(Real.sqrt (2 * k + 1))⁻¹ • x (2 * k + 1)` at coordinate `2 * k + 1` and `0` elsewhere. -/
@[expose] noncomputable def repairedExampleOp (k : ℕ) :
    AdjointableEnd (ℕ →ᵇ ℂ) (L2 ℕ (ℕ →ᵇ ℂ) (ℕ →ᵇ ℂ)) :=
  let f : L2 ℕ (ℕ →ᵇ ℂ) (ℕ →ᵇ ℂ) → L2 ℕ (ℕ →ᵇ ℂ) (ℕ →ᵇ ℂ) := fun x ↦
    L2.single (2 * k + 1) ((Real.sqrt (2 * k + 1))⁻¹ • x (2 * k + 1))
  AdjointableMap.ofIsAdjointPair f f fun x y ↦ by
    dsimp [f]
    rw [L2.inner_single_left, L2.inner_single_right, CStarModule.inner_smul_left_real,
      CStarModule.inner_smul_right_real]

@[simp, grind =]
lemma repairedExampleOp_apply (k : ℕ) (x : L2 ℕ (ℕ →ᵇ ℂ) (ℕ →ᵇ ℂ)) :
    repairedExampleOp k x = L2.single (2 * k + 1) ((Real.sqrt (2 * k + 1))⁻¹ • x (2 * k + 1)) :=
  rfl

@[simp, grind =]
lemma repairedExampleOp_adjoint_apply (k : ℕ) (x : L2 ℕ (ℕ →ᵇ ℂ) (ℕ →ᵇ ℂ)) :
    (repairedExampleOp k).adjoint x =
      L2.single (2 * k + 1) ((Real.sqrt (2 * k + 1))⁻¹ • x (2 * k + 1)) := rfl

/-- Repaired operator `K` for the Section 2 example on `L2 ℕ (ℕ →ᵇ ℂ) (ℕ →ᵇ ℂ)`: keeps odd
coordinates scaled by `(Real.sqrt n)⁻¹` and zeroes even coordinates. -/
@[expose] noncomputable def repairedExampleK :
    AdjointableEnd (ℕ →ᵇ ℂ) (L2 ℕ (ℕ →ᵇ ℂ) (ℕ →ᵇ ℂ)) :=
  let kVec : L2 ℕ (ℕ →ᵇ ℂ) (ℕ →ᵇ ℂ) → L2 ℕ (ℕ →ᵇ ℂ) (ℕ →ᵇ ℂ) := fun x ↦
    ⟨fun n ↦ if n % 2 = 1 then (Real.sqrt n)⁻¹ • x n else 0, by
      let c : ℕ → ℝ := fun n ↦ if n % 2 = 1 then (n : ℝ)⁻¹ else 0
      have hc0 : ∀ n : ℕ, 0 ≤ c n := fun n ↦ by
        dsimp [c]; split_ifs <;> positivity
      have hc1 : ∀ n : ℕ, c n ≤ 1 := fun n ↦ by
        dsimp [c]
        split_ifs with hn
        · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (by omega : 1 ≤ n)
          exact inv_le_one_of_one_le₀ hn1
        · exact zero_le_one
      have heq : (fun n : ℕ ↦ ⟪if n % 2 = 1 then (Real.sqrt n)⁻¹ • x n else 0,
            if n % 2 = 1 then (Real.sqrt n)⁻¹ • x n else 0⟫_(ℕ →ᵇ ℂ)) =
          fun n : ℕ ↦ c n • ⟪x n, x n⟫_(ℕ →ᵇ ℂ) := by
        ext n
        dsimp [c]
        split_ifs with hn
        · rw [CStarModule.inner_smul_left_real, CStarModule.inner_smul_right_real, smul_smul,
            ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
        · simp
      rw [heq]
      exact summable_scaled_nat_of_summable (fun _ ↦ inner_self_nonneg) x.summable_inner hc0 hc1⟩
  AdjointableMap.ofIsAdjointPair kVec kVec fun x y ↦ by
    rw [L2.inner_eq_tsum, L2.inner_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    dsimp [kVec]
    split_ifs
    · rw [CStarModule.inner_smul_left_real, CStarModule.inner_smul_right_real]
    · simp

@[simp, grind =]
lemma repairedExampleK_apply (x : L2 ℕ (ℕ →ᵇ ℂ) (ℕ →ᵇ ℂ)) (n : ℕ) :
    repairedExampleK x n = if n % 2 = 1 then (Real.sqrt n)⁻¹ • x n else 0 := rfl

@[simp, grind =]
lemma repairedExampleK_adjoint_apply (x : L2 ℕ (ℕ →ᵇ ℂ) (ℕ →ᵇ ℂ)) (n : ℕ) :
    repairedExampleK.adjoint x n = if n % 2 = 1 then (Real.sqrt n)⁻¹ • x n else 0 := rfl

private lemma repairedExample_tsum_eq {α β : ℝ} (x : ExMod) :
    Summable (fun k : ℕ ↦ ⟪repairedExampleOp k (((α : ℂ) • (1 : ExEnd)) x),
        repairedExampleOp k (((β : ℂ) • (1 : ExEnd)) x)⟫_ExAlg) ∧
    ∑' k : ℕ, ⟪repairedExampleOp k (((α : ℂ) • (1 : ExEnd)) x),
        repairedExampleOp k (((β : ℂ) • (1 : ExEnd)) x)⟫_ExAlg =
      (α * β) • ⟪repairedExampleK.adjoint x, repairedExampleK.adjoint x⟫_ExAlg := by
  have hterm : ∀ k : ℕ, ⟪repairedExampleOp k (((α : ℂ) • (1 : ExEnd)) x),
        repairedExampleOp k (((β : ℂ) • (1 : ExEnd)) x)⟫_ExAlg =
      (α * β) • ⟪repairedExampleK.adjoint x (2 * k + 1),
        repairedExampleK.adjoint x (2 * k + 1)⟫_ExAlg := by
    intro k
    have hmod : (2 * k + 1) % 2 = 1 := by omega
    simp only [repairedExampleOp_apply, AdjointableMap.smul_apply', AdjointableMap.one_apply,
      L2.inner_single_left, L2.single_apply_self, L2.smul_complex_apply,
      repairedExampleK_adjoint_apply, hmod, ↓reduceIte]
    rw [CStarModule.inner_smul_left_real, CStarModule.inner_smul_right_real,
      CStarModule.inner_smul_left_complex, CStarModule.inner_smul_right_complex,
      CStarModule.inner_smul_left_real, CStarModule.inner_smul_right_real,
      Complex.star_def, Complex.conj_ofReal]
    simp only [Complex.coe_smul, smul_smul]
    congr 1
    push_cast
    ring
  have hsumK : Summable fun n : ℕ ↦
      ⟪repairedExampleK.adjoint x n, repairedExampleK.adjoint x n⟫_ExAlg :=
    (repairedExampleK.adjoint x).summable_inner
  have heven : Summable fun k : ℕ ↦
      ⟪repairedExampleK.adjoint x (2 * k), repairedExampleK.adjoint x (2 * k)⟫_ExAlg :=
    hsumK.comp_injective fun (a b : ℕ) (h : 2 * a = 2 * b) ↦ by omega
  have hodd : Summable fun k : ℕ ↦
      ⟪repairedExampleK.adjoint x (2 * k + 1),
        repairedExampleK.adjoint x (2 * k + 1)⟫_ExAlg :=
    hsumK.comp_injective fun (a b : ℕ) (h : 2 * a + 1 = 2 * b + 1) ↦ by omega
  have hsum : Summable fun k : ℕ ↦ ⟪repairedExampleOp k (((α : ℂ) • (1 : ExEnd)) x),
      repairedExampleOp k (((β : ℂ) • (1 : ExEnd)) x)⟫_ExAlg := by
    simp_rw [hterm]
    exact hodd.const_smul (α * β)
  refine ⟨hsum, ?_⟩
  have heven0 : ∑' k : ℕ, ⟪repairedExampleK.adjoint x (2 * k),
      repairedExampleK.adjoint x (2 * k)⟫_ExAlg = 0 := by
    have h0 : (fun k : ℕ ↦ ⟪repairedExampleK.adjoint x (2 * k),
        repairedExampleK.adjoint x (2 * k)⟫_ExAlg) = fun _ ↦ 0 := by
      ext k
      simp [repairedExampleK_adjoint_apply]
    have hz : HasSum (fun k : ℕ ↦ ⟪repairedExampleK.adjoint x (2 * k),
        repairedExampleK.adjoint x (2 * k)⟫_ExAlg) 0 := by
      rw [h0]
      exact hasSum_zero
    exact hz.tsum_eq
  have hsplit : ∑' k : ℕ, ⟪repairedExampleK.adjoint x (2 * k + 1),
        repairedExampleK.adjoint x (2 * k + 1)⟫_ExAlg =
      ⟪repairedExampleK.adjoint x, repairedExampleK.adjoint x⟫_ExAlg := by
    rw [L2.inner_eq_tsum,
      ← tsum_even_add_odd (f := fun n : ℕ ↦
        ⟪repairedExampleK.adjoint x n, repairedExampleK.adjoint x n⟫_ExAlg) heven hodd,
      heven0, zero_add]
  simp_rw [hterm]
  rw [hodd.tsum_const_smul (α * β), hsplit]

/-- **Section 2, Example (repaired)**: `{repairedExampleOp k}` is an `A_bd`-tight
`((α : ℂ) • 1, (β : ℂ) • 1)`-controlled `*-repairedExampleK`-operator frame with tight bound
`A_bd = (Real.sqrt (α * β) : ℂ) • 1`. -/
theorem repairedExample_isTightControlledStarKOperatorFrame {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsTightControlledStarKOperatorFrame
      ((α : ℂ) • (1 : AdjointableEnd (ℕ →ᵇ ℂ) (L2 ℕ (ℕ →ᵇ ℂ) (ℕ →ᵇ ℂ))))
      ((β : ℂ) • (1 : AdjointableEnd (ℕ →ᵇ ℂ) (L2 ℕ (ℕ →ᵇ ℂ) (ℕ →ᵇ ℂ))))
      repairedExampleK repairedExampleOp ((Real.sqrt (α * β) : ℂ) • (1 : ℕ →ᵇ ℂ)) := by
  let s : ℝ := Real.sqrt (α * β)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos hα hβ)
  let bd : ExAlg := (s : ℂ) • (1 : ExAlg)
  have hbd_ne : bd ≠ 0 := by
    intro h0
    have h0' := DFunLike.congr_fun h0 0
    have hval : bd 0 = (s : ℂ) := by
      simp only [bd, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      change (s : ℂ) * 1 = (s : ℂ)
      exact mul_one _
    rw [hval] at h0'
    exact hs_pos.ne' (Complex.ofReal_eq_zero.mp h0')
  have hconj_eq : ∀ z : ExAlg, bd * z * star bd = (α * β) • z := by
    intro z
    have hstar : star bd = bd := by
      ext n
      simp [bd]
    rw [hstar]
    ext n
    have hbdn : bd n = (s : ℂ) := by
      simp only [bd, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      change (s : ℂ) * 1 = (s : ℂ)
      exact mul_one _
    change bd n * z n * bd n = ((α * β : ℝ) : ℂ) * z n
    rw [hbdn]
    calc (s : ℂ) * z n * (s : ℂ) = ((s * s : ℝ) : ℂ) * z n := by push_cast; ring
      _ = ((α * β : ℝ) : ℂ) * z n := by rw [Real.mul_self_sqrt (mul_pos hα hβ).le]
  have htight : ∀ x : ExMod,
      bd * ⟪repairedExampleK.adjoint x, repairedExampleK.adjoint x⟫_ExAlg * star bd =
        ∑' k : ℕ, ⟪repairedExampleOp k (((α : ℂ) • (1 : ExEnd)) x),
          repairedExampleOp k (((β : ℂ) • (1 : ExEnd)) x)⟫_ExAlg := by
    intro x
    rw [hconj_eq, (repairedExample_tsum_eq x).2]
  refine ⟨⟨bd, ⟨isPosInvertible_real_smul_one hα, isPosInvertible_real_smul_one hβ, hbd_ne,
    fun x ↦ (repairedExample_tsum_eq x).1, fun x ↦ ?_⟩, hbd_ne,
    fun x ↦ (htight x).le⟩, htight⟩
  rw [(repairedExample_tsum_eq x).2, hconj_eq]
  refine smul_le_smul_of_nonneg_left ?_ (mul_pos hα hβ).le
  have hK_le : ⟪repairedExampleK.adjoint x, repairedExampleK.adjoint x⟫_ExAlg ≤
      ⟪x, x⟫_ExAlg := by
    rw [L2.inner_eq_tsum, L2.inner_eq_tsum]
    let c : ℕ → ℝ := fun n ↦ if n % 2 = 1 then (n : ℝ)⁻¹ else 0
    have hc0 : ∀ n : ℕ, 0 ≤ c n := fun n ↦ by dsimp [c]; split_ifs <;> positivity
    have hc1 : ∀ n : ℕ, c n ≤ 1 := fun n ↦ by
      dsimp [c]
      split_ifs with hn
      · exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ n))
      · exact zero_le_one
    have hsplit_K : ∑' n : ℕ, ⟪repairedExampleK.adjoint x n,
          repairedExampleK.adjoint x n⟫_ExAlg =
        ∑' k : ℕ, c (2 * k + 1) • ⟪x (2 * k + 1), x (2 * k + 1)⟫_ExAlg := by
      have hsumK := (repairedExampleK.adjoint x).summable_inner
      have heven := hsumK.comp_injective fun (a b : ℕ) (h : 2 * a = 2 * b) ↦ by omega
      have hodd := hsumK.comp_injective fun (a b : ℕ) (h : 2 * a + 1 = 2 * b + 1) ↦ by omega
      have heven0 : ∑' k : ℕ, ⟪repairedExampleK.adjoint x (2 * k),
          repairedExampleK.adjoint x (2 * k)⟫_ExAlg = 0 := by
        have h0 : (fun k : ℕ ↦ ⟪repairedExampleK.adjoint x (2 * k),
            repairedExampleK.adjoint x (2 * k)⟫_ExAlg) = fun _ ↦ 0 := by
          ext k
          simp [repairedExampleK_adjoint_apply]
        have hz : HasSum (fun k : ℕ ↦ ⟪repairedExampleK.adjoint x (2 * k),
            repairedExampleK.adjoint x (2 * k)⟫_ExAlg) 0 := by
          rw [h0]
          exact hasSum_zero
        exact hz.tsum_eq
      rw [← tsum_even_add_odd (f := fun n : ℕ ↦
        ⟪repairedExampleK.adjoint x n, repairedExampleK.adjoint x n⟫_ExAlg) heven hodd,
        heven0, zero_add]
      refine tsum_congr fun k ↦ ?_
      have hk : (2 * k + 1) % 2 = 1 := by omega
      simp only [repairedExampleK_adjoint_apply, hk, ↓reduceIte, c]
      rw [CStarModule.inner_smul_left_real, CStarModule.inner_smul_right_real, smul_smul,
        ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    rw [hsplit_K]
    exact le_tsum_odd_of_nonneg (fun _ ↦ inner_self_nonneg) x.summable_inner hc0 hc1
  exact hK_le

/-- **Section 2, Example (Parseval case)**: for `α = 1` and `β = 1`, `{repairedExampleOp k}` is
a Parseval `(1, 1)`-controlled `*-repairedExampleK`-operator frame. -/
theorem repairedExample_isParsevalControlledStarKOperatorFrame :
    IsParsevalControlledStarKOperatorFrame
      (1 : AdjointableEnd (ℕ →ᵇ ℂ) (L2 ℕ (ℕ →ᵇ ℂ) (ℕ →ᵇ ℂ)))
      (1 : AdjointableEnd (ℕ →ᵇ ℂ) (L2 ℕ (ℕ →ᵇ ℂ) (ℕ →ᵇ ℂ)))
      repairedExampleK repairedExampleOp := by
  have h := repairedExample_isTightControlledStarKOperatorFrame (α := 1) (β := 1) one_pos one_pos
  rw [isParsevalControlledStarKOperatorFrame_def]
  simpa only [Complex.ofReal_one, one_smul, mul_one, Real.sqrt_one] using h

/-- **Section 2, Example (failure of `⋆`-operator frame)**: `{repairedExampleOp k}` is not a
`((α : ℂ) • 1, (β : ℂ) • 1)`-controlled `⋆`-operator frame because `L2.single 0 1` lies in its
kernel. -/
theorem repairedExample_not_isControlledStarOperatorFrame {α β : ℝ} :
    ¬ IsControlledStarOperatorFrame
      ((α : ℂ) • (1 : AdjointableEnd (ℕ →ᵇ ℂ) (L2 ℕ (ℕ →ᵇ ℂ) (ℕ →ᵇ ℂ))))
      ((β : ℂ) • (1 : AdjointableEnd (ℕ →ᵇ ℂ) (L2 ℕ (ℕ →ᵇ ℂ) (ℕ →ᵇ ℂ))))
      repairedExampleOp := by
  intro hfr
  rw [isControlledStarOperatorFrame_iff, isControlledStarKOperatorFrame_iff] at hfr
  obtain ⟨A_bd, B_bd, hwith⟩ := hfr
  let x₀ : ExMod := L2.single 0 (1 : ExAlg)
  have hlow := hwith.lower_le x₀
  have hsum0 : ∑' k : ℕ, ⟪repairedExampleOp k (((α : ℂ) • (1 : ExEnd)) x₀),
      repairedExampleOp k (((β : ℂ) • (1 : ExEnd)) x₀)⟫_ExAlg = 0 := by
    have hterm : ∀ k : ℕ, ⟪repairedExampleOp k (((α : ℂ) • (1 : ExEnd)) x₀),
        repairedExampleOp k (((β : ℂ) • (1 : ExEnd)) x₀)⟫_ExAlg = 0 := fun k ↦ by
      have hne : (2 * k + 1 : ℕ) ≠ 0 := by omega
      simp only [repairedExampleOp_apply, AdjointableMap.smul_apply', AdjointableMap.one_apply,
        L2.smul_complex_apply, x₀, L2.single_apply_of_ne hne, smul_zero,
        L2.inner_single_right, L2.single_apply_self, CStarModule.inner_zero_left]
    simp_rw [hterm, tsum_zero]
  have hK1 : ⟪(1 : ExEnd).adjoint x₀, (1 : ExEnd).adjoint x₀⟫_ExAlg = 1 := by
    simp only [AdjointableMap.adjoint_one, one_apply_eq_self, x₀, L2.inner_single_right,
      L2.single_apply_self, WithCStarModule.inner_def, star_one, mul_one]
  rw [hK1, hsum0, mul_one] at hlow
  have hnn : 0 ≤ A_bd * star A_bd := mul_star_self_nonneg A_bd
  have h0 : A_bd * star A_bd = 0 := le_antisymm hlow hnn
  exact hwith.lower_ne_zero (mul_star_self_eq_zero.mp h0)

end RepairedSection2Example

end Papers.arxiv_2302_07847
