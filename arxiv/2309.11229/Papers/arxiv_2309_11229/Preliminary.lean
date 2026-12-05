module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinjie Gao, Haibin Kan, Yuan Li, Jiahua Xu,
   Qichun Wang, "Trace Monomial Boolean Functions with Large High-Order Nonlinearities",
   arXiv:2309.11229 (v1), https://arxiv.org/abs/2309.11229. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Papers.arxiv_2309_11229.ReedMullerDegree

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Walsh Spectrum of Quadratic Boolean Functions, Parity Lemma, and Carlet Bounds

This module formalizes the Walsh-spectrum characterization of quadratic Boolean functions,
the parity of linear-kernel dimension, and Carlet's recursive higher-order nonlinearity bounds
from `arXiv:2309.11229v1`.

## Main results

- `firstNonlinearity_eq_walsh`: Equation `\eqref{nonlinearity_walsh}`,
  $\mathrm{nl}(f) = 2^{n-1} - \frac{1}{2}\max_\alpha |W_f(\alpha)|$.
- `walshTransform_quadratic_mem_values`, `card_walshTransform_quadratic`,
  `firstNonlinearity_quadratic_real`, `firstNonlinearity_quadratic`: `Lemma \ref{Walsh_spec_quar}`,
  giving the three-valued Walsh spectrum distribution and nonlinearity of a quadratic function.
- `parity_dim_kernel`, `finrank_linearKernelSubmodule_mod_two`: `Lemma \ref{parity_dim}`,
  showing $\dim \mathcal{E}_q \equiv n \pmod 2$ via symplectic basis theory modulo the radical.
- `lower_nonlinearity_of_deriv`, `lower_nonlinearity_two_steps`, `carletIterBound`,
  `lower_nonlinearity_iter`: Carlet's recursive bounds (`Proposition \ref{lower_non}`,
  `Proposition \ref{pro3}`, and `Proposition \ref{high_nonlinearity}`).
-/

public section

open Finset

namespace Papers.arxiv_2309_11229

/-! ### 1. First-order nonlinearity via Walsh transform and quadratic Walsh spectrum -/

section WalshAndKernel

private lemma zmod2_val_eq_ite (a : ZMod 2) :
    (if a = 0 then (0 : ℝ) else 1) =
      (1 - BooleanFunction.zmod2Sign a) / 2 := by
  have ha : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases ha a with rfl | rfl <;> norm_num

/-- Equation `\eqref{nonlinearity_walsh}`:
$\mathrm{nl}(f) = 2^{n-1} - \frac{1}{2}\max_{\alpha \in F} |W_f(\alpha)|$. -/
theorem firstNonlinearity_eq_walsh {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (f : F → ZMod 2) :
    (firstNonlinearity F f : ℝ) =
      (2 : ℝ) ^ (Module.finrank (ZMod 2) F - 1) - (1 / 2 : ℝ) * maxAbsWalsh F f := by
  set n := Module.finrank (ZMod 2) F
  have hn : 1 ≤ n := Module.finrank_pos (R := ZMod 2) (M := F)
  have hcard : (Fintype.card F : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast BooleanFunction.card_eq_two_pow_finrank F
  have hpow2 : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have hdist : ∀ (α : F) (c : ZMod 2),
      (hammingDist f (fun x ↦ absTrace F (α * x) + c) : ℝ) =
        (2 : ℝ) ^ (n - 1) -
          (1 / 2 : ℝ) * BooleanFunction.zmod2Sign c * walshTransform F f α := by
    intro α c
    rw [hammingDist_eq_hammingWeight_add, hammingWeight_apply]
    have hsum_ite : (#(Finset.univ.filter fun x : F ↦
          (f + fun y ↦ absTrace F (α * y) + c) x ≠ 0) : ℝ) =
        ∑ x : F, (if f x + absTrace F (α * x) + c = 0 then (0 : ℝ) else 1) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [Pi.add_apply]
      split_ifs with h1 h2 h2 <;> simp_all [add_assoc]
    rw [hsum_ite]
    simp_rw [zmod2_val_eq_ite]
    have hsplit : ∑ x : F, (1 - BooleanFunction.zmod2Sign (f x + absTrace F (α * x) + c)) / 2 =
        ((Fintype.card F : ℝ) -
          BooleanFunction.zmod2Sign c * walshTransform F f α) / 2 := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      congr 1
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, walshTransform_apply, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [BooleanFunction.zmod2Sign_add, mul_comm (BooleanFunction.zmod2Sign c)]
    rw [hsplit, hcard, hpow2]
    ring
  apply le_antisymm
  · obtain ⟨α, hα⟩ := exists_abs_walshTransform_eq_maxAbsWalsh F f
    set c : ZMod 2 := if 0 ≤ walshTransform F f α then 0 else 1
    have hsign : BooleanFunction.zmod2Sign c * walshTransform F f α = |walshTransform F f α| := by
      by_cases hw : 0 ≤ walshTransform F f α
      · simp [c, hw, abs_of_nonneg hw]
      · have hw' : walshTransform F f α < 0 := lt_of_not_ge hw
        simp [c, hw, abs_of_neg hw']
    have hle : (firstNonlinearity F f : ℝ) ≤
        (hammingDist f (fun x ↦ absTrace F (α * x) + c) : ℝ) := by
      exact_mod_cast nonlinearityOrder_le_hammingDist (f := f)
        ((mem_rmCodeOver_one_iff).mpr ⟨α, c, rfl⟩)
    rw [hdist α c, mul_assoc, hsign, hα] at hle
    exact hle
  · obtain ⟨g, hg, hd⟩ := exists_rmCodeOver_hammingDist_eq 1 f
    change _ ≤ (nonlinearityOrder F 1 f : ℝ)
    rw [← hd]
    obtain ⟨α, c, rfl⟩ := (mem_rmCodeOver_one_iff).mp hg
    rw [hdist α c]
    have hsign : BooleanFunction.zmod2Sign c * walshTransform F f α ≤ maxAbsWalsh F f := by
      calc
        BooleanFunction.zmod2Sign c * walshTransform F f α
            ≤ |BooleanFunction.zmod2Sign c * walshTransform F f α| := le_abs_self _
        _ = |walshTransform F f α| := by rw [abs_mul, BooleanFunction.abs_zmod2Sign, one_mul]
        _ ≤ maxAbsWalsh F f := abs_walshTransform_le_maxAbsWalsh F f α
    linarith

/-- On the linear kernel $\mathcal{E}_q$ of a quadratic function `q`, `b ↦ deriv b q 0` is
`ZMod 2`-linear. -/
private def kernelDerivZeroLinear {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {q : F → ZMod 2} (hq : IsQuadraticFunction F q) :
    linearKernelSubmodule hq →ₗ[ZMod 2] ZMod 2 where
  toFun b := deriv b.1 q 0
  map_add' b₁ b₂ := by
    have hb₁ : b₁.1 ∈ linearKernel F q := (mem_linearKernelSubmodule_iff hq).mp b₁.2
    have h0 := (mem_linearKernel_iff_polarMap_eq_zero).mp hb₁ b₂.1
    rw [polarMap_comm q b₂.1 b₁.1, polarMap_apply] at h0
    rw [deriv_apply, deriv_apply, deriv_apply, Submodule.coe_add]
    simp only [zero_add]
    have hz : ∀ a b c d : ZMod 2, a + b + c + d = 0 → a + d = b + c := by decide
    have hp : q 0 + q (b₁.1 + b₂.1) = q b₁.1 + q b₂.1 := hz _ _ _ _ h0
    have hadd : q 0 + q b₁.1 + (q 0 + q b₂.1) = (q 0 + q 0) + (q b₁.1 + q b₂.1) := by ring
    rw [hadd, CharTwo.add_self_eq_zero, zero_add, ← hp]
  map_smul' c b := by
    have hc : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hc c with rfl | rfl
    · have hz : ∀ u : ZMod 2, u + u = 0 := by decide
      simp [hz]
    · simp

private lemma sum_zmod2Sign_eq_zero_of_ne_const {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {q : F → ZMod 2} (hq : IsQuadraticFunction F q) {b : F}
    (hb : b ∉ linearKernelSubmodule hq) (μ : F) :
    ∑ x : F, BooleanFunction.zmod2Sign (deriv b q x + absTrace F (μ * b)) = 0 := by
  have hder : deriv b q ∈ rmCodeOver F 1 := by
    simpa using deriv_mem_rmCodeOver ((isQuadraticFunction_iff F).mp hq) b
  obtain ⟨α, c, hαc⟩ := (mem_rmCodeOver_one_iff).mp hder
  have hα0 : α ≠ 0 := by
    rintro rfl
    apply hb
    rw [mem_linearKernelSubmodule_iff, mem_linearKernel_iff_deriv_eq_const]
    intro x
    rw [hαc]
    simp only [zero_mul, absTrace_zero, zero_add]
  let φ : F →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x ↦ absTrace F (α * x)
      map_add' := fun x y ↦ by rw [mul_add, absTrace_add]
      map_smul' := fun r x ↦ by
        rw [RingHom.id_apply, Algebra.smul_def, mul_left_comm, ← Algebra.smul_def, absTrace_smul,
          smul_eq_mul] }
  have hφ0 : φ ≠ 0 := by
    intro h0
    exact hα0 (eq_zero_of_forall_absTrace_mul_eq_zero fun x ↦ LinearMap.congr_fun h0 x)
  have heq : (∑ x : F, BooleanFunction.zmod2Sign (deriv b q x + absTrace F (μ * b))) =
      BooleanFunction.zmod2Sign (c + absTrace F (μ * b)) *
        ∑ x : F, BooleanFunction.zmod2Sign (φ x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hαc, add_assoc, BooleanFunction.zmod2Sign_add, mul_comm]
    rfl
  rw [heq, BooleanFunction.sum_zmod2Sign_eq_zero_of_ne hφ0, mul_zero]

/-- Square of the Walsh transform of a quadratic Boolean function equals `2 ^ (n + k)` on the
affine coset where `μ ↦ tr_n(μ * b)` agrees with `D_b q 0` on `E_q`, and `0` elsewhere. -/
theorem walshTransform_sq_quadratic {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {q : F → ZMod 2} (hq : IsQuadraticFunction F q) (μ : F) :
    ((∀ b ∈ linearKernel F q, absTrace F (μ * b) = deriv b q 0) →
        (walshTransform F q μ) ^ 2 =
          (2 : ℝ) ^ (Module.finrank (ZMod 2) F +
            Module.finrank (ZMod 2) (linearKernelSubmodule hq))) ∧
      (¬ (∀ b ∈ linearKernel F q, absTrace F (μ * b) = deriv b q 0) →
        (walshTransform F q μ) ^ 2 = 0) := by
  classical
  set n := Module.finrank (ZMod 2) F
  set E := linearKernelSubmodule hq
  let _ : Fintype E := Fintype.ofFinite E
  set k := Module.finrank (ZMod 2) E
  have hsq : (walshTransform F q μ) ^ 2 =
      ∑ b : F, ∑ x : F,
        BooleanFunction.zmod2Sign (deriv b q x + absTrace F (μ * b)) := by
    rw [sq, walshTransform_apply, Finset.sum_mul]
    have hreindex : (∑ x : F, BooleanFunction.zmod2Sign (q x + absTrace F (μ * x)) *
          ∑ y : F, BooleanFunction.zmod2Sign (q y + absTrace F (μ * y))) =
        ∑ x : F, ∑ b : F,
          BooleanFunction.zmod2Sign (q x + absTrace F (μ * x)) *
            BooleanFunction.zmod2Sign (q (x + b) + absTrace F (μ * (x + b))) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      exact (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ ↦ rfl).symm
    rw [hreindex, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← BooleanFunction.zmod2Sign_add]
    congr 1
    rw [deriv_apply, mul_add, absTrace_add]
    have hx2 : absTrace F (μ * x) + absTrace F (μ * x) = 0 := CharTwo.add_self_eq_zero _
    calc
      q x + absTrace F (μ * x) + (q (x + b) + (absTrace F (μ * x) + absTrace F (μ * b)))
          = q x + q (x + b) + (absTrace F (μ * x) + absTrace F (μ * x)) + absTrace F (μ * b) := by
            ring
      _ = q x + q (x + b) + absTrace F (μ * b) := by rw [hx2, add_zero]
  have hsplit : (∑ b : F, ∑ x : F, BooleanFunction.zmod2Sign (deriv b q x + absTrace F (μ * b))) =
      ∑ b : E, ∑ x : F, BooleanFunction.zmod2Sign (deriv b.1 q x + absTrace F (μ * b.1)) := by
    have hfilt : ∑ b : F, ∑ x : F, BooleanFunction.zmod2Sign (deriv b q x + absTrace F (μ * b)) =
        ∑ b ∈ Finset.univ.filter (fun b : F ↦ b ∈ E),
          ∑ x : F, BooleanFunction.zmod2Sign (deriv b q x + absTrace F (μ * b)) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun b _ hb ↦ ?_).symm
      exact sum_zmod2Sign_eq_zero_of_ne_const hq (by simpa using hb) μ
    rw [hfilt]
    refine Finset.sum_bij (fun b hb ↦ (⟨b, (Finset.mem_filter.mp hb).2⟩ : E))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun b _ ↦ ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, Subtype.eta b b.2⟩)
      fun _ _ ↦ rfl
  have hconst_E : ∀ b : E, (∑ x : F,
        BooleanFunction.zmod2Sign (deriv b.1 q x + absTrace F (μ * b.1))) =
      (2 : ℝ) ^ n * BooleanFunction.zmod2Sign (deriv b.1 q 0 + absTrace F (μ * b.1)) := by
    intro b
    have hcb := (mem_linearKernel_iff_deriv_eq_const).mp
      ((mem_linearKernelSubmodule_iff hq).mp b.2)
    have hcard : (Fintype.card F : ℝ) = (2 : ℝ) ^ n := by
      exact_mod_cast BooleanFunction.card_eq_two_pow_finrank F
    simp_rw [hcb]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have hsum_all : (walshTransform F q μ) ^ 2 =
      (2 : ℝ) ^ n * ∑ b : E, BooleanFunction.zmod2Sign (deriv b.1 q 0 + absTrace F (μ * b.1)) := by
    rw [hsq, hsplit]
    simp_rw [hconst_E, ← Finset.mul_sum]
  let φμ : Module.Dual (ZMod 2) E :=
    kernelDerivZeroLinear hq +
      { toFun := fun b : E ↦ absTrace F (μ * b.1)
        map_add' := fun b₁ b₂ ↦ by
          change absTrace F (μ * (b₁ + b₂ : E).1) =
            absTrace F (μ * b₁.1) + absTrace F (μ * b₂.1)
          rw [Submodule.coe_add, mul_add, absTrace_add]
        map_smul' := fun c b ↦ by
          change absTrace F (μ * (c • b : E).1) = c * absTrace F (μ * b.1)
          rw [SetLike.val_smul, Algebra.smul_def, mul_left_comm, ← Algebra.smul_def,
            absTrace_smul] }
  have hφμ_eq : (∀ b ∈ linearKernel F q, absTrace F (μ * b) = deriv b q 0) ↔ φμ = 0 := by
    constructor
    · intro h
      ext b
      change deriv b.1 q 0 + absTrace F (μ * b.1) = 0
      rw [h b.1 ((mem_linearKernelSubmodule_iff hq).mp b.2)]
      exact CharTwo.add_self_eq_zero _
    · intro h b hb
      have hb' : b ∈ E := (mem_linearKernelSubmodule_iff hq).mpr hb
      have hlin := LinearMap.congr_fun h ⟨b, hb'⟩
      change deriv b q 0 + absTrace F (μ * b) = 0 at hlin
      have hz : ∀ u v : ZMod 2, u + v = 0 → v = u := by decide
      exact hz _ _ hlin
  rw [hsum_all, hφμ_eq]
  constructor
  · intro h0
    have hsum : ∑ b : E, BooleanFunction.zmod2Sign (deriv b.1 q 0 + absTrace F (μ * b.1)) =
        (2 : ℝ) ^ k := by
      have hcardE : (Fintype.card E : ℝ) = (2 : ℝ) ^ k := by
        rw [← Nat.card_eq_fintype_card, card_linearKernelSubmodule hq]
        push_cast
        rfl
      have hterm : ∀ b : E, deriv b.1 q 0 + absTrace F (μ * b.1) = 0 := fun b ↦
        LinearMap.congr_fun h0 b
      simp_rw [hterm, BooleanFunction.zmod2Sign_zero, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, hcardE]
    rw [hsum, ← pow_add]
  · intro hne
    change (2 : ℝ) ^ n * ∑ b : E, BooleanFunction.zmod2Sign (φμ b) = 0
    rw [BooleanFunction.sum_zmod2Sign_eq_zero_of_ne hne, mul_zero]

/-- `Lemma \ref{Walsh_spec_quar}` (Part 1): Every Walsh transform value of a quadratic Boolean
function lies in `{0, ± 2 ^ ((n + k) / 2)}`. -/
theorem walshTransform_quadratic_mem_values {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {q : F → ZMod 2} (hq : IsQuadraticFunction F q) (μ : F) :
    walshTransform F q μ = 0 ∨
      walshTransform F q μ =
        (2 : ℝ) ^ (((Module.finrank (ZMod 2) F : ℝ) +
          Module.finrank (ZMod 2) (linearKernelSubmodule hq)) / 2) ∨
      walshTransform F q μ =
        -((2 : ℝ) ^ (((Module.finrank (ZMod 2) F : ℝ) +
          Module.finrank (ZMod 2) (linearKernelSubmodule hq)) / 2)) := by
  have hsq := walshTransform_sq_quadratic hq μ
  by_cases hcoset : ∀ b ∈ linearKernel F q, absTrace F (μ * b) = deriv b q 0
  · have hpos := hsq.1 hcoset
    set S : ℝ := (2 : ℝ) ^ (((Module.finrank (ZMod 2) F : ℝ) +
      Module.finrank (ZMod 2) (linearKernelSubmodule hq)) / 2)
    have hS2 : S ^ 2 = (2 : ℝ) ^
        (Module.finrank (ZMod 2) F + Module.finrank (ZMod 2) (linearKernelSubmodule hq)) := by
      dsimp [S]
      rw [← Real.rpow_natCast S 2, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (2 : ℝ)
          (Module.finrank (ZMod 2) F + Module.finrank (ZMod 2) (linearKernelSubmodule hq))]
      congr 1
      push_cast
      rw [div_mul_cancel₀ _ (by norm_num)]
    rw [← hS2, sq_eq_sq_iff_eq_or_eq_neg] at hpos
    exact hpos.elim (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr h))
  · exact Or.inl (sq_eq_zero_iff.mp (hsq.2 hcoset))

/-- `Lemma \ref{Walsh_spec_quar}` (Part 2): Exact Walsh spectrum distribution counts for a
quadratic Boolean function with `k = dim E_q`. -/
theorem card_walshTransform_quadratic {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {q : F → ZMod 2} (hq : IsQuadraticFunction F q) :
    let n : ℕ := Module.finrank (ZMod 2) F
    let k : ℕ := Module.finrank (ZMod 2) (linearKernelSubmodule hq)
    let M : ℝ := (2 : ℝ) ^ (((n : ℝ) + k) / 2)
    (#(Finset.univ.filter fun μ : F ↦ walshTransform F q μ = 0) : ℝ) =
        (2 : ℝ) ^ n - (2 : ℝ) ^ (n - k) ∧
      (#(Finset.univ.filter fun μ : F ↦ walshTransform F q μ = M) : ℝ) =
        (2 : ℝ) ^ ((n : ℝ) - k - 1) +
          ((-1 : ℝ) ^ (q 0).val) * (2 : ℝ) ^ (((n : ℝ) - k - 2) / 2) ∧
      (#(Finset.univ.filter fun μ : F ↦ walshTransform F q μ = -M) : ℝ) =
        (2 : ℝ) ^ ((n : ℝ) - k - 1) -
          ((-1 : ℝ) ^ (q 0).val) * (2 : ℝ) ^ (((n : ℝ) - k - 2) / 2) := by
  classical
  set n := Module.finrank (ZMod 2) F
  set E := linearKernelSubmodule hq
  let _ : Fintype E := Fintype.ofFinite E
  set k := Module.finrank (ZMod 2) E
  set M : ℝ := (2 : ℝ) ^ (((n : ℝ) + k) / 2)
  have hk_le : k ≤ n := Submodule.finrank_le E
  have hM_pos : 0 < M := Real.rpow_pos_of_pos (by norm_num) _
  have hM_ne : M ≠ 0 := hM_pos.ne'
  let res : F →ₗ[ZMod 2] Module.Dual (ZMod 2) E :=
    { toFun := fun μ ↦
        { toFun := fun b ↦ absTrace F (μ * b.1)
          map_add' := fun b₁ b₂ ↦ by
            change absTrace F (μ * (b₁ + b₂ : E).1) =
              absTrace F (μ * b₁.1) + absTrace F (μ * b₂.1)
            rw [Submodule.coe_add, mul_add, absTrace_add]
          map_smul' := fun c b ↦ by
            change absTrace F (μ * (c • b : E).1) = c * absTrace F (μ * b.1)
            rw [SetLike.val_smul, Algebra.smul_def, mul_left_comm, ← Algebra.smul_def,
              absTrace_smul] }
      map_add' := fun μ₁ μ₂ ↦ LinearMap.ext fun b ↦ by
        change absTrace F ((μ₁ + μ₂) * b.1) = absTrace F (μ₁ * b.1) + absTrace F (μ₂ * b.1)
        rw [add_mul, absTrace_add]
      map_smul' := fun c μ ↦ LinearMap.ext fun b ↦ by
        change absTrace F ((c • μ) * b.1) = c * absTrace F (μ * b.1)
        rw [smul_mul_assoc, absTrace_smul] }
  have hres_surj : Function.Surjective res := by
    let pair : F →ₗ[ZMod 2] Module.Dual (ZMod 2) F :=
      { toFun := fun μ ↦
          { toFun := fun x ↦ absTrace F (μ * x)
            map_add' := fun x y ↦ by rw [mul_add, absTrace_add]
            map_smul' := fun c x ↦ by
              rw [RingHom.id_apply, Algebra.smul_def, mul_left_comm, ← Algebra.smul_def,
                absTrace_smul, smul_eq_mul] }
        map_add' := fun μ₁ μ₂ ↦ LinearMap.ext fun x ↦ by
          change absTrace F ((μ₁ + μ₂) * x) = absTrace F (μ₁ * x) + absTrace F (μ₂ * x)
          rw [add_mul, absTrace_add]
        map_smul' := fun c μ ↦ LinearMap.ext fun x ↦ by
          change absTrace F ((c • μ) * x) = c * absTrace F (μ * x)
          rw [smul_mul_assoc, absTrace_smul] }
    have hpair_surj : Function.Surjective pair :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (Subspace.dual_finrank_eq (K := ZMod 2) (V := F)).symm).mp
          ((injective_iff_map_eq_zero _).mpr fun μ hμ ↦
            eq_zero_of_forall_absTrace_mul_eq_zero fun x ↦ LinearMap.congr_fun hμ x)
    have hsub_surj : Function.Surjective (E.subtype.dualMap) :=
      LinearMap.dualMap_surjective_of_injective E.injective_subtype
    have hcomp : res = E.subtype.dualMap.comp pair := by
      ext μ b; rfl
    rw [hcomp]
    exact hsub_surj.comp hpair_surj
  have hcoset_card :
      #(Finset.univ.filter fun μ : F ↦ walshTransform F q μ ≠ 0) = 2 ^ (n - k) := by
    have hfilt : (Finset.univ.filter fun μ : F ↦ walshTransform F q μ ≠ 0) =
        Finset.univ.filter fun μ : F ↦ res μ = kernelDerivZeroLinear hq := by
      ext μ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hsq := walshTransform_sq_quadratic hq μ
      have heq_res : (∀ b ∈ linearKernel F q, absTrace F (μ * b) = deriv b q 0) ↔
          res μ = kernelDerivZeroLinear hq := by
        constructor
        · intro h
          ext b
          exact h b.1 ((mem_linearKernelSubmodule_iff hq).mp b.2)
        · intro h b hb
          exact LinearMap.congr_fun h ⟨b, (mem_linearKernelSubmodule_iff hq).mpr hb⟩
      by_cases hμ : res μ = kernelDerivZeroLinear hq
      · have hpos := hsq.1 (heq_res.mpr hμ)
        constructor
        · intro _; exact hμ
        · intro _ h0
          rw [h0, zero_pow two_ne_zero] at hpos
          exact absurd hpos.symm (pow_ne_zero _ two_ne_zero)
      · have hneg := hsq.2 fun h ↦ hμ (heq_res.mp h)
        exact ⟨fun h0 ↦ absurd (sq_eq_zero_iff.mp hneg) h0, fun h ↦ absurd h hμ⟩
    rw [hfilt]
    obtain ⟨μ₀, hμ₀⟩ := hres_surj (kernelDerivZeroLinear hq)
    have hbij : #(Finset.univ.filter fun μ : F ↦ res μ = kernelDerivZeroLinear hq) =
        #(Finset.univ.filter fun ν : F ↦ ν ∈ LinearMap.ker res) := by
      refine Finset.card_bij (fun μ _ ↦ μ - μ₀) ?_ (fun a b _ _ h ↦ by simpa using h) ?_
      · intro μ hμ
        have hμ' : res μ = kernelDerivZeroLinear hq := (Finset.mem_filter.mp hμ).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.mem_ker, map_sub,
          hμ', hμ₀, sub_self]
      · intro ν hν
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.mem_ker] at hν
        refine ⟨ν + μ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [map_add, hν, hμ₀]⟩,
          by simp⟩
    rw [hbij]
    have hker_card : #(Finset.univ.filter fun ν : F ↦ ν ∈ LinearMap.ker res) =
        Fintype.card (LinearMap.ker res) := by
      rw [Fintype.card_subtype]
    rw [hker_card, BooleanFunction.card_eq_two_pow_finrank]
    congr 1
    have hrk := LinearMap.finrank_range_add_finrank_ker res
    rw [LinearMap.range_eq_top.mpr hres_surj, finrank_top, Subspace.dual_finrank_eq] at hrk
    omega
  have hcardF : Fintype.card F = 2 ^ n := BooleanFunction.card_eq_two_pow_finrank F
  set S₀ := Finset.univ.filter fun μ : F ↦ walshTransform F q μ = 0
  set Spos := Finset.univ.filter fun μ : F ↦ walshTransform F q μ = M
  set Sneg := Finset.univ.filter fun μ : F ↦ walshTransform F q μ = -M
  have hS₀ : (#S₀ : ℝ) = (2 : ℝ) ^ n - (2 : ℝ) ^ (n - k) := by
    have hcomp : #S₀ =
        Fintype.card F - #(Finset.univ.filter fun μ : F ↦ walshTransform F q μ ≠ 0) := by
      have hdisj :
          S₀ = Finset.univ \ (Finset.univ.filter fun μ : F ↦ walshTransform F q μ ≠ 0) := by
        ext μ; simp [S₀]
      rw [hdisj, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ]
    rw [hcomp, hcardF, hcoset_card, Nat.cast_sub (Nat.pow_le_pow_right two_pos (Nat.sub_le n k))]
    push_cast
    rfl
  have hsum_pm : (#Spos : ℝ) + (#Sneg : ℝ) = (2 : ℝ) ^ (n - k) := by
    have hdisj : Disjoint Spos Sneg := by
      rw [Finset.disjoint_filter]
      intro μ _ h1 h2
      linarith [hM_pos]
    have hunion : Spos ∪ Sneg = Finset.univ.filter fun μ : F ↦ walshTransform F q μ ≠ 0 := by
      ext μ
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Spos, Sneg]
      rcases walshTransform_quadratic_mem_values hq μ with h0 | h1 | h2
      · simp [h0, hM_ne, hM_ne.symm]
      · change walshTransform F q μ = M at h1
        simp [h1, hM_ne]
      · change walshTransform F q μ = -M at h2
        simp [h2, hM_ne]
    have hc : #Spos + #Sneg = 2 ^ (n - k) := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hcoset_card]
    exact_mod_cast hc
  have hsum_walsh : ∑ μ : F, walshTransform F q μ = (2 : ℝ) ^ n * (-1 : ℝ) ^ (q 0).val := by
    have horth : ∀ x : F, (∑ μ : F, BooleanFunction.zmod2Sign (absTrace F (μ * x))) =
        if x = 0 then (2 : ℝ) ^ n else 0 := by
      intro x
      by_cases hx : x = 0
      · subst hx
        simp [hcardF]
      · let ψx : Module.Dual (ZMod 2) F :=
          { toFun := fun μ ↦ absTrace F (μ * x)
            map_add' := fun μ₁ μ₂ ↦ by rw [add_mul, absTrace_add]
            map_smul' := fun c μ ↦ by
              change absTrace F ((c • μ) * x) = c * absTrace F (μ * x)
              rw [smul_mul_assoc, absTrace_smul] }
        have hψx0 : ψx ≠ 0 := by
          intro h0
          apply hx
          exact eq_zero_of_forall_absTrace_mul_eq_zero fun μ ↦ by
            have hμ := LinearMap.congr_fun h0 μ
            change absTrace F (μ * x) = 0 at hμ
            rwa [mul_comm]
        rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hx]
        exact BooleanFunction.sum_zmod2Sign_eq_zero_of_ne hψx0
    have hcalc : ∑ μ : F, walshTransform F q μ =
        ∑ x : F, BooleanFunction.zmod2Sign (q x) *
          ∑ μ : F, BooleanFunction.zmod2Sign (absTrace F (μ * x)) := by
      simp_rw [walshTransform_apply, BooleanFunction.zmod2Sign_add]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hcalc]
    simp_rw [horth]
    rw [Finset.sum_eq_single (0 : F) (fun x _ hx ↦ by simp [hx]) (by simp)]
    simp only [↓reduceIte, mul_comm (BooleanFunction.zmod2Sign (q 0))]
    congr 1
    have hq0 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hq0 (q 0) with hq_0 | hq_1
    · simp [hq_0]
    · simp [hq_1, ZMod.val_one]
  have hsum_walsh2 : ∑ μ : F, walshTransform F q μ = ((#Spos : ℝ) - (#Sneg : ℝ)) * M := by
    have hpart : ∀ μ : F, walshTransform F q μ =
        (if μ ∈ Spos then M else 0) + (if μ ∈ Sneg then -M else 0) := by
      intro μ
      rcases walshTransform_quadratic_mem_values hq μ with h0 | h1 | h2
      · simp [h0, Spos, Sneg, hM_ne, hM_ne.symm]
      · change walshTransform F q μ = M at h1
        have hne : M ≠ -M := by linarith
        simp [h1, Spos, Sneg, hne]
      · change walshTransform F q μ = -M at h2
        have hne : -M ≠ M := by linarith
        simp [h2, Spos, Sneg, hne]
    simp_rw [hpart, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
    ring
  have hdiff_pm : ((#Spos : ℝ) - (#Sneg : ℝ)) =
      (-1 : ℝ) ^ (q 0).val * (2 : ℝ) ^ (((n : ℝ) - k) / 2) := by
    have hmul : ((#Spos : ℝ) - (#Sneg : ℝ)) * M = (2 : ℝ) ^ n * (-1 : ℝ) ^ (q 0).val :=
      hsum_walsh2.symm.trans hsum_walsh
    have hexp : (2 : ℝ) ^ n / M = (2 : ℝ) ^ (((n : ℝ) - k) / 2) := by
      dsimp [M]
      rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_sub (by norm_num)]
      congr 1
      ring
    calc
      (#Spos : ℝ) - (#Sneg : ℝ) = ((2 : ℝ) ^ n * (-1 : ℝ) ^ (q 0).val) / M :=
        eq_div_of_mul_eq hM_ne hmul
      _ = (-1 : ℝ) ^ (q 0).val * ((2 : ℝ) ^ n / M) := by ring
      _ = (-1 : ℝ) ^ (q 0).val * (2 : ℝ) ^ (((n : ℝ) - k) / 2) := by rw [hexp]
  have hrpow1 : (2 : ℝ) ^ (n - k) = 2 * (2 : ℝ) ^ ((n : ℝ) - k - 1) := by
    conv_lhs =>
      rw [← Real.rpow_natCast (2 : ℝ) (n - k), Nat.cast_sub hk_le,
        show (n : ℝ) - k = 1 + ((n : ℝ) - k - 1) by ring,
        Real.rpow_add (by norm_num), Real.rpow_one]
  have hrpow2 : (2 : ℝ) ^ (((n : ℝ) - k) / 2) = 2 * (2 : ℝ) ^ (((n : ℝ) - k - 2) / 2) := by
    conv_lhs =>
      rw [show ((n : ℝ) - k) / 2 = 1 + ((n : ℝ) - k - 2) / 2 by ring,
        Real.rpow_add (by norm_num), Real.rpow_one]
  have hsum2 : (#Spos : ℝ) + (#Sneg : ℝ) = 2 * (2 : ℝ) ^ ((n : ℝ) - k - 1) := hsum_pm.trans hrpow1
  have hdiff2 : (#Spos : ℝ) - (#Sneg : ℝ) =
      2 * ((-1 : ℝ) ^ (q 0).val * (2 : ℝ) ^ (((n : ℝ) - k - 2) / 2)) := by
    rw [hdiff_pm, hrpow2]
    ring
  dsimp only [S₀, Spos, Sneg, M] at hS₀ hsum2 hdiff2
  refine ⟨hS₀, ?_, ?_⟩ <;> linarith

/-- `Lemma \ref{Walsh_spec_quar}` (nonlinearity corollary): for a quadratic Boolean function `q` on
`F` (`n = finrank (ZMod 2) F`) with linear kernel dimension `k = finrank (ZMod 2) E_q`,
`(firstNonlinearity F q : ℝ) = (2 : ℝ) ^ (n - 1) - (2 : ℝ) ^ (((n : ℝ) + k - 2) / 2)`. -/
theorem firstNonlinearity_quadratic_real {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {q : F → ZMod 2} (hq : IsQuadraticFunction F q) :
    (firstNonlinearity F q : ℝ) =
      (2 : ℝ) ^ (Module.finrank (ZMod 2) F - 1) -
        (2 : ℝ) ^ (((Module.finrank (ZMod 2) F : ℝ) +
          Module.finrank (ZMod 2) (linearKernelSubmodule hq) - 2) / 2) := by
  set n := Module.finrank (ZMod 2) F
  set k := Module.finrank (ZMod 2) (linearKernelSubmodule hq)
  set M : ℝ := (2 : ℝ) ^ (((n : ℝ) + k) / 2)
  have hM_pos : 0 < M := Real.rpow_pos_of_pos (by norm_num) _
  have hmax : maxAbsWalsh F q = M := by
    apply le_antisymm
    · obtain ⟨α, hα⟩ := exists_abs_walshTransform_eq_maxAbsWalsh F q
      rw [← hα]
      rcases walshTransform_quadratic_mem_values hq α with h0 | h1 | h2
      · simp [h0, hM_pos.le]
      · rw [h1]
        change |M| ≤ M
        rw [abs_of_pos hM_pos]
      · rw [h2]
        change |-M| ≤ M
        rw [abs_neg, abs_of_pos hM_pos]
    · have hc := card_walshTransform_quadratic hq
      have hsum_gt : 0 <
          (#(Finset.univ.filter fun μ : F ↦ walshTransform F q μ = M) : ℝ) +
            (#(Finset.univ.filter fun μ : F ↦ walshTransform F q μ = -M) : ℝ) := by
        rw [hc.2.1, hc.2.2]
        have : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) - k - 1) := Real.rpow_pos_of_pos (by norm_num) _
        linarith
      have hne_both : (Finset.univ.filter fun μ : F ↦ walshTransform F q μ = M).Nonempty ∨
          (Finset.univ.filter fun μ : F ↦ walshTransform F q μ = -M).Nonempty := by
        by_contra hnone
        simp only [not_or, Finset.not_nonempty_iff_eq_empty] at hnone
        rw [hnone.1, hnone.2] at hsum_gt
        simp at hsum_gt
      rcases hne_both with ⟨μ, hμ⟩ | ⟨μ, hμ⟩
      · have hμ' := (Finset.mem_filter.mp hμ).2
        calc
          M = |walshTransform F q μ| := by rw [hμ', abs_of_pos hM_pos]
          _ ≤ maxAbsWalsh F q := abs_walshTransform_le_maxAbsWalsh F q μ
      · have hμ' := (Finset.mem_filter.mp hμ).2
        calc
          M = |walshTransform F q μ| := by rw [hμ', abs_neg, abs_of_pos hM_pos]
          _ ≤ maxAbsWalsh F q := abs_walshTransform_le_maxAbsWalsh F q μ
  rw [firstNonlinearity_eq_walsh, hmax]
  congr 1
  have hsplit : ((n : ℝ) + k) / 2 = 1 + ((n : ℝ) + k - 2) / 2 := by ring
  dsimp [M]
  rw [hsplit, Real.rpow_add (by norm_num), Real.rpow_one]
  ring

/-- `Lemma \ref{parity_dim}`: over any field `K` of characteristic `2` and finite-dimensional
`K`-vector space `V`, the kernel of the polar bilinear form `Q.polarBilin` of any quadratic form
`Q : QuadraticForm K V` has the same parity of dimension as `V`. -/
theorem parity_dim_kernel {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (Q : QuadraticForm K V) :
    Module.finrank K (LinearMap.ker Q.polarBilin) % 2 = Module.finrank K V % 2 := by
  let B : LinearMap.BilinForm K V := Q.polarBilin
  have hB_alt : B.IsAlt := fun x ↦ by
    change Q.polarBilin x x = 0
    have hpol : Q.polarBilin x x = QuadraticMap.polar Q x x := rfl
    rw [hpol, QuadraticMap.polar_self, ← Nat.cast_smul_eq_nsmul K 2 (Q x)]
    simp [CharTwo.two_eq_zero]
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.ker B)
  have hnd : (B.restrict W).Nondegenerate :=
    hB_alt.isRefl.nondegenerate_restrict_of_isCompl_ker hW.symm
  have hW_alt : (B.restrict W).IsAlt := fun x ↦ hB_alt x.1
  have hWeven : Even (Module.finrank K W) := hW_alt.even_finrank hnd
  have hadd := Submodule.finrank_add_eq_of_isCompl hW
  rcases hWeven with ⟨m, hm⟩
  change Module.finrank K (LinearMap.ker B) % 2 = Module.finrank K V % 2
  omega

/-- Specialization of `Lemma \ref{parity_dim}` to a quadratic Boolean function `q : F → ZMod 2`:
`dim E_q` and `n` have the same parity. -/
theorem finrank_linearKernelSubmodule_mod_two {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {q : F → ZMod 2} (hq : IsQuadraticFunction F q) :
    Module.finrank (ZMod 2) (linearKernelSubmodule hq) % 2 =
      Module.finrank (ZMod 2) F % 2 := by
  set B := polarBilin hq
  have hB_alt : B.IsAlt := polarBilin_isAlt hq
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.ker B)
  have hnd : (B.restrict W).Nondegenerate :=
    hB_alt.isRefl.nondegenerate_restrict_of_isCompl_ker hW.symm
  have hW_alt : (B.restrict W).IsAlt := fun x ↦ hB_alt x.1
  have hWeven : Even (Module.finrank (ZMod 2) W) := hW_alt.even_finrank hnd
  have hadd := Submodule.finrank_add_eq_of_isCompl hW
  rcases hWeven with ⟨m, hm⟩
  dsimp only [B] at hadd
  rw [linearKernelSubmodule_def]
  omega

/-- Natural-number form of `Lemma \ref{Walsh_spec_quar}` for a quadratic Boolean function `q`:
`firstNonlinearity F q = 2 ^ (n - 1) - 2 ^ ((n + k) / 2 - 1)`. -/
theorem firstNonlinearity_quadratic {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {q : F → ZMod 2} (hq : IsQuadraticFunction F q) :
    firstNonlinearity F q =
      2 ^ (Module.finrank (ZMod 2) F - 1) -
        2 ^ ((Module.finrank (ZMod 2) F + Module.finrank (ZMod 2) (linearKernelSubmodule hq)) / 2 -
          1) := by
  set n := Module.finrank (ZMod 2) F
  set k := Module.finrank (ZMod 2) (linearKernelSubmodule hq)
  have hn : 1 ≤ n := Module.finrank_pos (R := ZMod 2) (M := F)
  have hk_le : k ≤ n := Submodule.finrank_le (linearKernelSubmodule hq)
  have hpar : k % 2 = n % 2 := finrank_linearKernelSubmodule_mod_two hq
  have heven : 2 ∣ n + k := by omega
  have hge2 : 2 ≤ n + k := by
    by_cases hn1 : n = 1
    · have : k = 1 := by omega
      omega
    · omega
  have hhalf : 1 ≤ (n + k) / 2 := (Nat.le_div_iff_mul_le two_pos).mpr (by omega)
  have hreal := firstNonlinearity_quadratic_real hq
  have hrpow : (2 : ℝ) ^ (((n : ℝ) + k - 2) / 2) =
      ((2 ^ ((n + k) / 2 - 1) : ℕ) : ℝ) := by
    push_cast
    rw [← Real.rpow_natCast (2 : ℝ) ((n + k) / 2 - 1)]
    congr 1
    rcases heven with ⟨m, hm⟩
    have hm1 : 1 ≤ m := by omega
    rw [hm, Nat.mul_div_right m two_pos, Nat.cast_sub hm1]
    have hmk : ((2 * m : ℕ) : ℝ) = (n : ℝ) + k := by exact_mod_cast hm.symm
    push_cast at hmk
    linarith
  rw [hrpow] at hreal
  have hle_pow : 2 ^ ((n + k) / 2 - 1) ≤ 2 ^ (n - 1) :=
    Nat.pow_le_pow_right two_pos (by omega)
  have hsub : ((2 ^ (n - 1) : ℕ) : ℝ) - ((2 ^ ((n + k) / 2 - 1) : ℕ) : ℝ) =
      ((2 ^ (n - 1) - 2 ^ ((n + k) / 2 - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sub hle_pow]
  have h2pow : (2 : ℝ) ^ (n - 1) = ((2 ^ (n - 1) : ℕ) : ℝ) := by push_cast; rfl
  rw [h2pow, hsub] at hreal
  exact Nat.cast_injective hreal

end WalshAndKernel

/-! ### 2. Carlet's recursive nonlinearity bounds -/

section CarletBounds

private lemma sum_hammingWeight_deriv {F : Type*} [AddCommGroup F] [Fintype F] (h : F → ZMod 2) :
    ∑ a : F, hammingWeight (deriv a h) =
      2 * hammingWeight h * (Fintype.card F - hammingWeight h) := by
  classical
  have h1 : ∀ a : F, hammingWeight (deriv a h) =
      ∑ x : F, if h x ≠ h (x + a) then 1 else 0 := fun a ↦ by
    rw [hammingWeight_apply, Finset.card_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [deriv_apply]
    have hneq : h x + h (x + a) ≠ 0 ↔ h x ≠ h (x + a) := by
      have hz : ∀ u v : ZMod 2, u + v ≠ 0 ↔ u ≠ v := by decide
      exact hz _ _
    simp [hneq]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hfiber : ∀ x : F, (∑ a : F, if h x ≠ h (x + a) then 1 else 0) =
      if h x = 0 then hammingWeight h else Fintype.card F - hammingWeight h := fun x ↦ by
    have hbij : (∑ a : F, if h x ≠ h (x + a) then 1 else 0) =
        ∑ y : F, if h x ≠ h y then 1 else 0 :=
      Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ ↦ rfl
    rw [hbij]
    have hx01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hx01 (h x) with hx0 | hx1
    · rw [ite_eq_left_iff.mpr fun hne ↦ absurd hx0 hne, hx0, hammingWeight_apply,
        Finset.card_filter]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp [ne_comm]
    · have hne0 : h x ≠ 0 := by rw [hx1]; decide
      rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne0, hx1, hammingWeight_apply,
        Finset.card_filter]
      have hcompl : (∑ y : F, if (1 : ZMod 2) ≠ h y then 1 else 0) +
          (∑ y : F, if h y ≠ 0 then 1 else 0) = Fintype.card F := by
        rw [← Finset.sum_add_distrib]
        have hpt : ∀ y : F, (if (1 : ZMod 2) ≠ h y then 1 else 0) +
            (if h y ≠ 0 then 1 else 0) = 1 := fun y ↦ by
          rcases hx01 (h y) with hy0 | hy1
          · simp [hy0]
          · simp [hy1]
        simp_rw [hpt, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      omega
  simp_rw [hfiber]
  have hsplit : (∑ x : F, if h x = 0 then hammingWeight h else Fintype.card F - hammingWeight h) =
      #{x : F | h x = 0} * hammingWeight h +
        #{x : F | h x ≠ 0} * (Fintype.card F - hammingWeight h) := by
    have hpt : ∀ x : F,
        (if h x = 0 then hammingWeight h else Fintype.card F - hammingWeight h) =
          (if h x = 0 then hammingWeight h else 0) +
            (if h x ≠ 0 then Fintype.card F - hammingWeight h else 0) := fun x ↦ by
      by_cases hx : h x = 0 <;> simp [hx]
    have hsum0 : (∑ x : F, if h x = 0 then hammingWeight h else 0) =
        #{x : F | h x = 0} * hammingWeight h := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hsum1 : (∑ x : F, if h x ≠ 0 then Fintype.card F - hammingWeight h else 0) =
        #{x : F | h x ≠ 0} * (Fintype.card F - hammingWeight h) := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    simp_rw [hpt, Finset.sum_add_distrib, hsum0, hsum1]
  have hwt0 : #{x : F | h x = 0} = Fintype.card F - hammingWeight h := by
    rw [hammingWeight_apply]
    have hsdiff : (Finset.univ.filter fun x : F ↦ h x = 0) =
        Finset.univ \ (Finset.univ.filter fun x : F ↦ h x ≠ 0) := by
      ext x; simp
    rw [hsdiff, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ]
  have hwt1 : #{x : F | h x ≠ 0} = hammingWeight h := by rw [hammingWeight_apply]
  rw [hsplit, hwt0, hwt1]
  ring

/-- `Proposition \ref{lower_non}` \cite{Car08}:
$\mathrm{nl}_r(f) \ge 2^{n-1} -
\frac{1}{2}\sqrt{2^{2n} - 2 \sum_{a \in F} \mathrm{nl}_{r-1}(D_a f)}$
for any integer `r ≥ 1`. -/
theorem lower_nonlinearity_of_deriv {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {r : ℤ} (hr : 1 ≤ r) (f : F → ZMod 2) :
    (nonlinearityOrder F r f : ℝ) ≥
      (2 : ℝ) ^ (Module.finrank (ZMod 2) F - 1) -
        (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ (2 * Module.finrank (ZMod 2) F) -
          2 * ∑ a : F, (nonlinearityOrder F (r - 1) (deriv a f) : ℝ)) := by
  set n := Module.finrank (ZMod 2) F
  have hn : 1 ≤ n := Module.finrank_pos (R := ZMod 2) (M := F)
  have hcard : (Fintype.card F : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast BooleanFunction.card_eq_two_pow_finrank F
  obtain ⟨g, hg, hdist⟩ := exists_rmCodeOver_hammingDist_eq r f
  let h := f + g
  have hwt : hammingWeight h = nonlinearityOrder F r f := by
    rw [← hdist, hammingDist_eq_hammingWeight_add]
  have hder_le : ∀ a : F,
      nonlinearityOrder F (r - 1) (deriv a f) ≤ hammingWeight (deriv a h) := fun a ↦ by
    calc
      nonlinearityOrder F (r - 1) (deriv a f)
          ≤ hammingDist (deriv a f) (deriv a g) :=
            nonlinearityOrder_le_hammingDist (deriv_mem_rmCodeOver hg a)
      _ = hammingWeight (deriv a h) := by rw [hammingDist_eq_hammingWeight_add, deriv_add]
  have hsum_nat : ∑ a : F, nonlinearityOrder F (r - 1) (deriv a f) ≤
      2 * nonlinearityOrder F r f * (Fintype.card F - nonlinearityOrder F r f) := by
    calc
      ∑ a : F, nonlinearityOrder F (r - 1) (deriv a f)
          ≤ ∑ a : F, hammingWeight (deriv a h) := Finset.sum_le_sum fun a _ ↦ hder_le a
      _ = 2 * hammingWeight h * (Fintype.card F - hammingWeight h) := sum_hammingWeight_deriv h
      _ = 2 * nonlinearityOrder F r f * (Fintype.card F - nonlinearityOrder F r f) := by rw [hwt]
  have hnl_le : 2 * nonlinearityOrder F r f ≤ Fintype.card F :=
    nonlinearityOrder_le_half_card (by omega) f
  have hsum_real : ∑ a : F, (nonlinearityOrder F (r - 1) (deriv a f) : ℝ) ≤
      2 * (nonlinearityOrder F r f : ℝ) * ((2 : ℝ) ^ n - (nonlinearityOrder F r f : ℝ)) := by
    have hr' : (∑ a : F, (nonlinearityOrder F (r - 1) (deriv a f) : ℝ)) ≤
        ((2 * nonlinearityOrder F r f * (Fintype.card F - nonlinearityOrder F r f) : ℕ) : ℝ) := by
      exact_mod_cast hsum_nat
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega), hcard] at hr'
  have h2n : (2 : ℝ) ^ (2 * n) = (2 * (2 : ℝ) ^ (n - 1)) ^ 2 := by
    have h2 : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    rw [mul_comm 2 n, pow_mul, h2]
  have hsq_bound : (2 * ((2 : ℝ) ^ (n - 1) - (nonlinearityOrder F r f : ℝ))) ^ 2 ≤
      (2 : ℝ) ^ (2 * n) - 2 * ∑ a : F, (nonlinearityOrder F (r - 1) (deriv a f) : ℝ) := by
    have h2pow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    rw [h2n]
    nlinarith
  have hsqrt : 2 * ((2 : ℝ) ^ (n - 1) - (nonlinearityOrder F r f : ℝ)) ≤
      Real.sqrt ((2 : ℝ) ^ (2 * n) - 2 * ∑ a : F, (nonlinearityOrder F (r - 1) (deriv a f) : ℝ)) :=
    Real.le_sqrt_of_sq_le hsq_bound
  linarith

/-- `Proposition \ref{pro3}` \cite{Car08}: applying `Proposition \ref{lower_non}` twice gives
$\mathrm{nl}_r(f) \ge 2^{n-1} -
\frac{1}{2}\sqrt{\sum_{a \in F}\sqrt{2^{2n} -
2\sum_{b \in F} \mathrm{nl}_{r-2}(D_a D_b f)}}$ for `2 ≤ r`. -/
theorem lower_nonlinearity_two_steps {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {r : ℤ} (hr : 2 ≤ r) (f : F → ZMod 2) :
    (nonlinearityOrder F r f : ℝ) ≥
      (2 : ℝ) ^ (Module.finrank (ZMod 2) F - 1) -
        (1 / 2 : ℝ) * Real.sqrt (∑ a : F, Real.sqrt ((2 : ℝ) ^ (2 * Module.finrank (ZMod 2) F) -
          2 * ∑ b : F, (nonlinearityOrder F (r - 2) (deriv a (deriv b f)) : ℝ))) := by
  set n := Module.finrank (ZMod 2) F
  have hn : 1 ≤ n := Module.finrank_pos (R := ZMod 2) (M := F)
  have hcard : (Fintype.card F : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast BooleanFunction.card_eq_two_pow_finrank F
  have h1 := lower_nonlinearity_of_deriv (by omega : 1 ≤ r) f
  have hinner : ∀ a : F, (2 : ℝ) * (nonlinearityOrder F (r - 1) (deriv a f) : ℝ) ≥
      (2 : ℝ) ^ n - Real.sqrt ((2 : ℝ) ^ (2 * n) -
        2 * ∑ b : F, (nonlinearityOrder F (r - 2) (deriv a (deriv b f)) : ℝ)) := fun a ↦ by
    have ha := lower_nonlinearity_of_deriv (by omega : 1 ≤ r - 1) (deriv a f)
    have hcomm : ∑ b : F, (nonlinearityOrder F (r - 1 - 1) (deriv b (deriv a f)) : ℝ) =
        ∑ b : F, (nonlinearityOrder F (r - 2) (deriv a (deriv b f)) : ℝ) := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [deriv_comm b a f, show r - 1 - 1 = r - 2 by ring]
    rw [hcomm] at ha
    have h2pow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    linarith
  have hsum_le : (2 : ℝ) ^ (2 * n) -
      2 * ∑ a : F, (nonlinearityOrder F (r - 1) (deriv a f) : ℝ) ≤
      ∑ a : F, Real.sqrt ((2 : ℝ) ^ (2 * n) -
        2 * ∑ b : F, (nonlinearityOrder F (r - 2) (deriv a (deriv b f)) : ℝ)) := by
    have hsum_2 : (2 : ℝ) * ∑ a : F, (nonlinearityOrder F (r - 1) (deriv a f) : ℝ) ≥
        ∑ a : F, ((2 : ℝ) ^ n - Real.sqrt ((2 : ℝ) ^ (2 * n) -
          2 * ∑ b : F, (nonlinearityOrder F (r - 2) (deriv a (deriv b f)) : ℝ))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ ↦ hinner a
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
      ← pow_add, show n + n = 2 * n by ring] at hsum_2
    linarith
  have hsqrt_le : Real.sqrt ((2 : ℝ) ^ (2 * n) -
        2 * ∑ a : F, (nonlinearityOrder F (r - 1) (deriv a f) : ℝ)) ≤
      Real.sqrt (∑ a : F, Real.sqrt ((2 : ℝ) ^ (2 * n) -
        2 * ∑ b : F, (nonlinearityOrder F (r - 2) (deriv a (deriv b f)) : ℝ))) :=
    Real.sqrt_le_sqrt hsum_le
  linarith

/-- Recursive Carlet bound $E_t(r, f)$: $E_0(r, f) = 2^n - 2\mathrm{nl}_r(f)$ and
$E_{t+1}(r, f) = \sqrt{\sum_{a \in F} E_t(r - 1, D_a f)}$. -/
noncomputable def carletIterBound (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 2) F] :
    ℕ → ℤ → (F → ZMod 2) → ℝ
  | 0, r, f => (2 : ℝ) ^ Module.finrank (ZMod 2) F - 2 * (nonlinearityOrder F r f : ℝ)
  | t + 1, r, f => Real.sqrt (∑ a : F, carletIterBound F t (r - 1) (deriv a f))

lemma carletIterBound_zero {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (r : ℤ) (f : F → ZMod 2) :
    carletIterBound F 0 r f =
      (2 : ℝ) ^ Module.finrank (ZMod 2) F - 2 * (nonlinearityOrder F r f : ℝ) := by
  rw [carletIterBound]

lemma carletIterBound_succ {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (t : ℕ) (r : ℤ) (f : F → ZMod 2) :
    carletIterBound F (t + 1) r f =
      Real.sqrt (∑ a : F, carletIterBound F t (r - 1) (deriv a f)) := by
  rw [carletIterBound]

lemma carletIterBound_one {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (r : ℤ) (f : F → ZMod 2) :
    carletIterBound F 1 r f =
      Real.sqrt ((2 : ℝ) ^ (2 * Module.finrank (ZMod 2) F) -
        2 * ∑ a : F, (nonlinearityOrder F (r - 1) (deriv a f) : ℝ)) := by
  rw [carletIterBound_succ]
  simp_rw [carletIterBound_zero, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have hcard : (Fintype.card F : ℝ) = (2 : ℝ) ^ Module.finrank (ZMod 2) F := by
    exact_mod_cast BooleanFunction.card_eq_two_pow_finrank F
  rw [hcard, ← pow_add, ← Finset.mul_sum,
    show Module.finrank (ZMod 2) F + Module.finrank (ZMod 2) F =
      2 * Module.finrank (ZMod 2) F by ring]

/-- `Proposition \ref{high_nonlinearity}` \cite{Car08}: iterating `Proposition \ref{lower_non}` `t`
times (`0 ≤ t ≤ r`) gives $\mathrm{nl}_r(f) \ge 2^{n-1} - \frac{1}{2} E_t(r, f)$. -/
theorem lower_nonlinearity_iter {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (t : ℕ) : ∀ {r : ℤ} (_ht : (t : ℤ) ≤ r) (f : F → ZMod 2),
      (nonlinearityOrder F r f : ℝ) ≥
        (2 : ℝ) ^ (Module.finrank (ZMod 2) F - 1) - (1 / 2 : ℝ) * carletIterBound F t r f := by
  set n := Module.finrank (ZMod 2) F
  have hn : 1 ≤ n := Module.finrank_pos (R := ZMod 2) (M := F)
  have h2pow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  induction t with
  | zero =>
    intro r _ f
    rw [carletIterBound_zero]
    linarith
  | succ t ih =>
    intro r ht f
    rw [carletIterBound_succ]
    have h1 := lower_nonlinearity_of_deriv (by omega : 1 ≤ r) f
    have hsum : (2 : ℝ) ^ (2 * n) -
        2 * ∑ a : F, (nonlinearityOrder F (r - 1) (deriv a f) : ℝ) ≤
        ∑ a : F, carletIterBound F t (r - 1) (deriv a f) := by
      have hcard : (Fintype.card F : ℝ) = (2 : ℝ) ^ n := by
        exact_mod_cast BooleanFunction.card_eq_two_pow_finrank F
      have hsub : (2 : ℝ) ^ (2 * n) -
          2 * ∑ a : F, (nonlinearityOrder F (r - 1) (deriv a f) : ℝ) =
          ∑ a : F, ((2 : ℝ) ^ n - 2 * (nonlinearityOrder F (r - 1) (deriv a f) : ℝ)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
          ← pow_add, show n + n = 2 * n by ring, ← Finset.mul_sum]
      rw [hsub]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      have hia := ih (r := r - 1) (by omega) (deriv a f)
      linarith
    have hsqrt := Real.sqrt_le_sqrt hsum
    linarith

end CarletBounds

end Papers.arxiv_2309_11229
