module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Jarosław Błasiok, "Matrix
   Multiplication and Number On the Forehead Communication", arXiv:2302.11476,
   https://arxiv.org/abs/2302.11476. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Exponent
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2302_11476.AsymptoticSpectrum
public import Papers.arxiv_2302_11476.ColoringAndHypergraph
public import Papers.arxiv_2302_11476.Communication
public import Papers.arxiv_2302_11476.Defs
public import Papers.arxiv_2302_11476.SliceRankAndCapSet

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intermediate Group Promise Problems and Triangle Inequality

This module formalizes Section 2.10 of `arXiv:2302.11476` (`math.tex:557-621`) and unconditional
non-degenerate joint-hypothesis non-vacuity witnesses under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- `commComplexity_triangle_le` (`fact:triangleineq`, `math.tex:562-568`):
  `CC(T₁, T₃) ≤ CC(T₁, T₂) + CC(T₂, T₃)` for `T₁ ⊆ T₂ ⊆ T₃`.
- `groupT3`, `mmZModSet`, `mmZModSet_subset_groupT3` (`math.tex:572-586`), and exact complex DFT
  rank bound `tensorRank_groupT3_le` (`R_ℂ(T₃) ≤ n²`, `math.tex:606`).
- `mmInGroupT3`, `lem_NOFingroup_lb`, `lem_NOFingroup_ub`, `lem_NOFingroup_ub_pow_two`
  (`lem:NOFingroup`, `math.tex:601-609`): `(ω(ℂ) - 2) log₂ n ≤ CC(P_NOF, T₃) ≤ ⌈log₂ n⌉` (with
  exact `≤ log₂ n` when `n = 2^m`), plus the compiling Case-1 counterexample
  `lem_NOFingroup_literal_counterexample_three` showing `log₂ 3 < CC(P_NOF, T₃(3))`.
- `commComplexity_nof_ge_groupT3_sub_clog` (`fact:noftogroup`, `math.tex:615-617`):
  `CC(T₁, T₃) - ⌈log₂ n⌉ ≤ CC(T₁, P_NOF)`.
- Unconditional non-degenerate joint-hypothesis non-vacuity witnesses for the main theorems.
-/

public section

namespace Papers.arxiv_2302_11476

open Finset Filter
open Cslib (Tensor)
open Cslib.Circuits.Arithmetic.MatrixMultiplication

/-! ### Triangle Inequality & Intermediate Group Promise Problems (`math.tex:557-621`) -/

section GroupT3

/-- **Fact (`fact:triangleineq`, `math.tex:562-568`)**:
For any chain of `{0, 1}`-valued tensors `T₁ ⊆ T₂ ⊆ T₃`,
`CC(T₁, T₃) ≤ CC(T₁, T₂) + CC(T₂, T₃)`. -/
theorem commComplexity_triangle_le {A B C : Type*} [Finite A] [Finite B]
    {T₁ T₂ T₃ : Finset (A × B × C)} (h₁₂ : T₁ ⊆ T₂) (h₂₃ : T₂ ⊆ T₃) :
    commComplexity (⟨T₁, T₃, h₁₂.trans h₂₃⟩ : PromiseProblem A B C) ≤
      commComplexity (⟨T₁, T₂, h₁₂⟩ : PromiseProblem A B C) +
      commComplexity (⟨T₂, T₃, h₂₃⟩ : PromiseProblem A B C) := by
  obtain ⟨p₁₂, hsol₁₂, hd₁₂⟩ :=
    exists_protocol_depth_le_commComplexity (⟨T₁, T₂, h₁₂⟩ : PromiseProblem A B C)
  obtain ⟨p₂₃, hsol₂₃, hd₂₃⟩ :=
    exists_protocol_depth_le_commComplexity (⟨T₂, T₃, h₂₃⟩ : PromiseProblem A B C)
  have hsol : (p₂₃.seqAnd p₁₂).Solves ⟨T₁, T₃, h₁₂.trans h₂₃⟩ := by
    intro t ht₃
    rw [BlackboardProtocol.accepts_seqAnd, Bool.and_eq_true]
    constructor
    · rintro ⟨h₂, h₁⟩
      have ht₂ : t ∈ T₂ := (hsol₂₃ t ht₃).mp h₂
      exact (hsol₁₂ t ht₂).mp h₁
    · intro ht₁
      have ht₂ : t ∈ T₂ := h₁₂ ht₁
      exact ⟨(hsol₂₃ t ht₃).mpr ht₂, (hsol₁₂ t ht₂).mpr ht₁⟩
  have hle := commComplexity_le_of_solves hsol
  have hdepth := p₂₃.depth_seqAnd p₁₂
  omega

/-- The matrix multiplication tensor `T₂ = ⟨n, n, n⟩` indexed over `ZMod n` (`math.tex:577-578`). -/
def mmZModSet (n : ℕ) [NeZero n] :
    Finset ((ZMod n × ZMod n) × (ZMod n × ZMod n) × (ZMod n × ZMod n)) :=
  nofPromise (ZMod n)

/-- The intermediate permuted abelian group tensor `T₃` for `(ℤ / nℤ)²` (`math.tex:574-575`):
`{((a + b, b), (c, d + c), (b + d, a + c)) | a, b, c, d ∈ ZMod n}`. -/
def groupT3 (n : ℕ) [NeZero n] :
    Finset ((ZMod n × ZMod n) × (ZMod n × ZMod n) × (ZMod n × ZMod n)) :=
  (Finset.univ : Finset (ZMod n × ZMod n × ZMod n × ZMod n)).image fun q =>
    let a := q.1; let b := q.2.1; let c := q.2.2.1; let d := q.2.2.2
    ((a + b, b), (c, d + c), (b + d, a + c))

theorem mem_groupT3_iff {n : ℕ} [NeZero n] {x y z : ZMod n × ZMod n} :
    (x, y, z) ∈ groupT3 n ↔
      z.1 = x.2 + (y.2 - y.1) ∧ z.2 = (x.1 - x.2) + y.1 := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩; rcases z with ⟨z1, z2⟩
  simp only [groupT3, mem_image, mem_univ, true_and, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, c, d, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩
    subst hx1; subst hx2; subst hy1; subst hy2; subst hz1; subst hz2
    exact ⟨by ring, by ring⟩
  · rintro ⟨hz1, hz2⟩
    refine ⟨x1 - x2, x2, y1, y2 - y1, ⟨by ring, rfl⟩, ⟨rfl, by ring⟩,
      ⟨hz1.symm, hz2.symm⟩⟩

/-- **Fact (`math.tex:580-586`)**: `T₂ ⊆ T₃`, i.e., `mmZModSet n ⊆ groupT3 n`. -/
theorem mmZModSet_subset_groupT3 (n : ℕ) [NeZero n] : mmZModSet n ⊆ groupT3 n := by
  rintro ⟨x, y, z⟩ h
  rw [mmZModSet, mem_nofPromise] at h
  rw [mem_groupT3_iff]
  rcases h with ⟨h1, h2, h3⟩
  exact ⟨by rw [h1, h2]; ring, by rw [h1, h3]; ring⟩

/-- The intermediate promise problem `(P_NOF, T₃)` (`lem:NOFingroup`, `math.tex:601-609`). -/
def mmInGroupT3 (n : ℕ) [NeZero n] :
    PromiseProblem (ZMod n × ZMod n) (ZMod n × ZMod n) (ZMod n × ZMod n) where
  accept := mmZModSet n
  promise := groupT3 n
  accept_subset := mmZModSet_subset_groupT3 n

/-- Complex DFT orthogonality on `ZMod n`:
`∑_{p : ZMod n} exp(2πi · p.val · k.val / n) = if k = 0 then n else 0`. -/
private theorem sum_zmod_char_eq {n : ℕ} [NeZero n] (k : ZMod n) :
    (∑ p : ZMod n,
        Complex.exp (2 * Real.pi * Complex.I * ((p.val * k.val : ℕ) : ℂ) / (n : ℂ))) =
      if k = 0 then (n : ℂ) else 0 := by
  have hn0 : n ≠ 0 := NeZero.ne n
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ))
  have hterm : ∀ p : ZMod n,
      Complex.exp (2 * Real.pi * Complex.I * ((p.val * k.val : ℕ) : ℂ) / (n : ℂ)) =
        ζ ^ p.val := fun p => by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  have hsum_fin : (∑ p : ZMod n, ζ ^ p.val) = ∑ j ∈ Finset.range n, ζ ^ j := by
    cases n with
    | zero => exact absurd rfl hn0
    | succ m =>
      rw [← Fin.sum_univ_eq_sum_range (fun j => ζ ^ j) (m + 1)]
      exact Fintype.sum_equiv (ZMod.finEquiv (m + 1)).symm.toEquiv _ _ fun _ => rfl
  rw [hsum_fin]
  by_cases hk : k = 0
  · subst hk
    have hζ1 : ζ = 1 := by simp [ζ]
    simp [hζ1]
  · simp only [hk, ↓reduceIte]
    have hk_pos : 0 < k.val := Nat.pos_of_ne_zero fun h => hk ((ZMod.val_eq_zero k).mp h)
    have hk_lt : k.val < n := k.val_lt
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hm_eq : ((k.val : ℂ) / (n : ℂ)) = (m : ℂ) := by
        have hmul : (2 * Real.pi * Complex.I) * ((k.val : ℂ) / (n : ℂ)) =
            (2 * Real.pi * Complex.I) * (m : ℂ) := by
          calc (2 * Real.pi * Complex.I) * ((k.val : ℂ) / (n : ℂ))
              = 2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ) := by ring
            _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
            _ = (2 * Real.pi * Complex.I) * (m : ℂ) := by ring
        exact mul_left_cancel₀ h2piI hmul
      have hmR : ((k.val : ℝ) / (n : ℝ)) = (m : ℝ) := by
        apply Complex.ofReal_injective
        push_cast
        exact hm_eq
      have hmZ : (k.val : ℤ) = m * (n : ℤ) := by
        have hR : (k.val : ℝ) = (m : ℝ) * (n : ℝ) := (div_eq_iff (by exact_mod_cast hn0)).mp hmR
        exact_mod_cast hR
      have hm_pos : 0 < m := by nlinarith
      have : (n : ℤ) ≤ (k.val : ℤ) := by nlinarith
      omega
    have hζn : ζ ^ n = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : (n : ℂ) * (2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ)) =
          (k.val : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hnC]
      rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    rw [geom_sum_eq hζ_ne1, hζn, sub_self, zero_div]

/-- **Complex DFT rank bound (`math.tex:606`)**:
The abelian group structure tensor `T₃` for `(ℤ / nℤ)²` has tensor rank at most `n²` over `ℂ`. -/
theorem tensorRank_groupT3_le (n : ℕ) [NeZero n] :
    tensorRank (Tensor.indicatorThreeTensor ℂ
      (groupT3 n : Set ((ZMod n × ZMod n) × (ZMod n × ZMod n) × (ZMod n × ZMod n)))) ≤ n ^ 2 := by
  classical
  have hn0 : n ≠ 0 := NeZero.ne n
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
  -- Reindex `groupT3 n` to the standard group multiplication tensor `((a, b), (c, d), (a+c, b+d))`.
  let e₁ : ZMod n × ZMod n ≃ ZMod n × ZMod n :=
    { toFun := fun p => (p.1 + p.2, p.2)
      invFun := fun p => (p.1 - p.2, p.2)
      left_inv := fun ⟨a, b⟩ => Prod.ext (by ring) rfl
      right_inv := fun ⟨a, b⟩ => Prod.ext (by ring) rfl }
  let e₂ : ZMod n × ZMod n ≃ ZMod n × ZMod n :=
    { toFun := fun p => (p.1, p.2 + p.1)
      invFun := fun p => (p.1, p.2 - p.1)
      left_inv := fun ⟨c, d⟩ => Prod.ext rfl (by ring)
      right_inv := fun ⟨c, d⟩ => Prod.ext rfl (by ring) }
  let e₃ : ZMod n × ZMod n ≃ ZMod n × ZMod n := Equiv.prodComm (ZMod n) (ZMod n)
  let stdSet : Set ((ZMod n × ZMod n) × (ZMod n × ZMod n) × (ZMod n × ZMod n)) :=
    {t | t.2.2.1 = t.1.1 + t.2.1.1 ∧ t.2.2.2 = t.1.2 + t.2.1.2}
  have hre : Tensor.indicatorThreeTensor ℂ
      (groupT3 n : Set ((ZMod n × ZMod n) × (ZMod n × ZMod n) × (ZMod n × ZMod n))) =
      Tensor.reindex e₁ e₂ e₃ (Tensor.indicatorThreeTensor ℂ stdSet) := by
    funext x y z
    simp only [Tensor.indicatorThreeTensor_apply, mem_coe, mem_groupT3_iff, Tensor.reindex_apply,
      Set.mem_ofPred_eq, e₁, e₂, e₃, Equiv.coe_fn_symm_mk, Equiv.prodComm_symm,
      Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, stdSet]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by linear_combination h2, by linear_combination h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨by linear_combination h2, by linear_combination h1⟩
  rw [hre, tensorRank_reindex]
  -- Explicit DFT rank-`n²` decomposition of `stdSet` over `ℂ`.
  let idx : Fin (n ^ 2) ≃ ZMod n × ZMod n :=
    (finCongr (sq n)).trans (finProdFinEquiv.symm.trans
      (Equiv.prodCongr (ZMod.finEquiv n) (ZMod.finEquiv n)))
  let χ (p : ZMod n) (a : ZMod n) : ℂ :=
    Complex.exp (2 * Real.pi * Complex.I * ((p.val * a.val : ℕ) : ℂ) / (n : ℂ))
  have hχ_add : ∀ p a b : ZMod n, χ p (a + b) = χ p a * χ p b := fun p a b => by
    simp only [χ, ← Complex.exp_add]
    have hmod : ((p.val * (a + b).val : ℕ) : ℤ) ≡ ((p.val * a.val + p.val * b.val : ℕ) : ℤ)
        [ZMOD (n : ℤ)] := by
      have h1 : (a + b).val ≡ a.val + b.val [MOD n] := by
        rw [Nat.ModEq, ZMod.val_add, Nat.mod_mod]
      have h2 : p.val * (a + b).val ≡ p.val * (a.val + b.val) [MOD n] := h1.mul_left p.val
      rw [mul_add] at h2
      exact Int.natCast_modEq_iff.mpr h2
    obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hmod.symm
    have hdiff : 2 * Real.pi * Complex.I * ((p.val * (a + b).val : ℕ) : ℂ) / (n : ℂ) =
        (2 * Real.pi * Complex.I * ((p.val * a.val : ℕ) : ℂ) / (n : ℂ) +
          2 * Real.pi * Complex.I * ((p.val * b.val : ℕ) : ℂ) / (n : ℂ)) +
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
      have hmC : ((p.val * (a + b).val : ℕ) : ℂ) - ((p.val * a.val + p.val * b.val : ℕ) : ℂ) =
          (n : ℂ) * (m : ℂ) := by exact_mod_cast hm
      have hnum : (p.val : ℂ) * ((a + b).val : ℂ) =
          (p.val : ℂ) * (a.val : ℂ) + (p.val : ℂ) * (b.val : ℂ) + (n : ℂ) * (m : ℂ) := by
        push_cast at hmC; linear_combination hmC
      push_cast
      rw [hnum]
      field_simp [hnC]
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hχ_neg : ∀ p a : ZMod n, χ p (-a) = (χ p a)⁻¹ := fun p a => by
    have h1 : χ p a * χ p (-a) = 1 := by
      rw [← hχ_add, add_neg_cancel]
      simp [χ]
    exact eq_inv_of_mul_eq_one_right h1
  let α : Matrix (Fin (n ^ 2)) (ZMod n × ZMod n) ℂ :=
    Matrix.of fun ν x => ((n : ℂ) ^ 2)⁻¹ * (χ (idx ν).1 x.1 * χ (idx ν).2 x.2)
  let β : Matrix (Fin (n ^ 2)) (ZMod n × ZMod n) ℂ :=
    Matrix.of fun ν y => χ (idx ν).1 y.1 * χ (idx ν).2 y.2
  let γ : Matrix (ZMod n × ZMod n) (Fin (n ^ 2)) ℂ :=
    Matrix.of fun z ν => χ (idx ν).1 (-z.1) * χ (idx ν).2 (-z.2)
  refine tensorRank_le_of_rank ⟨α, β, γ, ?_⟩
  funext x y z
  rw [Tensor.restrict_unit]
  simp only [Tensor.indicatorThreeTensor_apply, Set.mem_ofPred_eq, stdSet, α, β, γ,
    Matrix.of_apply]
  rw [← idx.symm.sum_comp]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
  have hfact :
      (∑ p : ZMod n, ∑ q : ZMod n,
        ((n : ℂ) ^ 2)⁻¹ * (χ p x.1 * χ q x.2) * (χ p y.1 * χ q y.2) *
          (χ p (-z.1) * χ q (-z.2))) =
      ((n : ℂ) ^ 2)⁻¹ *
        ((∑ p : ZMod n, χ p (x.1 + y.1 - z.1)) * (∑ q : ZMod n, χ q (x.2 + y.2 - z.2))) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [sub_eq_add_neg, sub_eq_add_neg, hχ_add, hχ_add, hχ_add, hχ_add]
    ring
  rw [hfact, sum_zmod_char_eq (x.1 + y.1 - z.1), sum_zmod_char_eq (x.2 + y.2 - z.2)]
  have h1 : x.1 + y.1 - z.1 = 0 ↔ z.1 = x.1 + y.1 := by
    constructor <;> intro h
    · exact (sub_eq_zero.mp h).symm
    · rw [h, sub_self]
  have h2 : x.2 + y.2 - z.2 = 0 ↔ z.2 = x.2 + y.2 := by
    constructor <;> intro h
    · exact (sub_eq_zero.mp h).symm
    · rw [h, sub_self]
  simp only [h1, h2]
  by_cases hc1 : z.1 = x.1 + y.1 <;> by_cases hc2 : z.2 = x.2 + y.2
  · simp only [hc1, hc2, and_self, ite_true]
    field_simp [hnC]
  · simp [hc1, hc2]
  · simp [hc1, hc2]
  · simp [hc1, hc2]

/-- **Lemma (`lem:NOFingroup`, lower bound, `math.tex:601-606`)**:
For every `n ≥ 2`, `(omega ℂ - 2) * log₂ n ≤ CC(P_NOF, T₃)`. -/
theorem lem_NOFingroup_lb {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (omega ℂ - 2) * Real.logb 2 n ≤ (commComplexity (mmInGroupT3 n) : ℝ) := by
  have hre_accept : tensorRank ((mmInGroupT3 n).acceptTensor ℂ) =
      tensorRank (mmTensor ℂ n n n) := by
    let e : ZMod n × ZMod n ≃ Fin n × Fin n :=
      Equiv.prodCongr (ZMod.finEquiv n).symm (ZMod.finEquiv n).symm
    have hEq : mmTensor ℂ n n n = Tensor.reindex e e e ((mmInGroupT3 n).acceptTensor ℂ) := by
      classical
      funext a b c
      simp only [mmTensor_apply_eq_ite, Tensor.reindex_apply,
        PromiseProblem.acceptTensor_apply_eq_ite, mmInGroupT3, mmZModSet, mem_nofPromise,
        e, Equiv.prodCongr_symm, Equiv.prodCongr_apply]
      simp [EmbeddingLike.apply_eq_iff_eq]
    rw [hEq, tensorRank_reindex]
  have hI_lb : (n : ℝ) ^ (omega ℂ) ≤ (tensorRank ((mmInGroupT3 n).acceptTensor ℂ) : ℝ) := by
    rw [hre_accept]; exact rpow_omega_le_tensorRank_mm ℂ hn
  have hP_ub : (tensorRank ((mmInGroupT3 n).commTensor ℂ) : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast tensorRank_groupT3_le n
  have hNpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hI_pos : 0 < tensorRank ((mmInGroupT3 n).acceptTensor ℂ) := by
    have : (0 : ℝ) < tensorRank ((mmInGroupT3 n).acceptTensor ℂ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hI_lb
    exact_mod_cast this
  have hP_pos : 0 < tensorRank ((mmInGroupT3 n).commTensor ℂ) := by
    -- Since `mmInGroupT3 n` has `accept ⊆ promise`, `T₃` is nonzero (`(0, 0, 0) ∈ groupT3 n`).
    by_contra h0
    have h0' : tensorRank ((mmInGroupT3 n).commTensor ℂ) = 0 := by omega
    have hspec : Tensor.Rank 0 ((mmInGroupT3 n).commTensor ℂ) :=
      h0' ▸ tensorRank_spec ((mmInGroupT3 n).commTensor ℂ)
    obtain ⟨α, β, γ, hEq⟩ := hspec
    have h := congrFun (congrFun (congrFun hEq (0, 0)) (0, 0)) (0, 0)
    rw [Tensor.restrict_unit] at h
    have hmem : ((0, 0), (0, 0), (0, 0)) ∈ groupT3 n := by rw [mem_groupT3_iff]; simp
    have hcomm : (mmInGroupT3 n).commTensor ℂ (0, 0) (0, 0) (0, 0) = 1 := by
      classical
      rw [PromiseProblem.commTensor_apply_eq_ite]
      simp [mmInGroupT3, hmem]
    simp [hcomm] at h
  have hsub := commComplexity_ge_logb_tensorRank (K := ℂ) (mmInGroupT3 n) hP_pos hI_pos
  have hratio : (n : ℝ) ^ (omega ℂ) / (n : ℝ) ^ 2 ≤
      (tensorRank ((mmInGroupT3 n).acceptTensor ℂ) : ℝ) /
        (tensorRank ((mmInGroupT3 n).commTensor ℂ) : ℝ) :=
    div_le_div₀ (by positivity) hI_lb (by exact_mod_cast hP_pos) hP_ub
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hratio
  have hlog_lhs : Real.logb 2 ((n : ℝ) ^ (omega ℂ) / (n : ℝ) ^ 2) =
      (omega ℂ - 2) * Real.logb 2 n := by
    rw [Real.logb_div (by positivity) (by positivity),
      Real.logb_rpow_eq_mul_logb_of_pos hNpos,
      Real.logb_pow]
    push_cast
    ring
  rw [hlog_lhs] at hlog
  exact hlog.trans hsub

/-- **Lemma (`lem:NOFingroup`, sharp upper bound, `math.tex:602, 608`)**:
For every `n ≥ 1`, `CC(P_NOF, T₃) ≤ ⌈log₂ n⌉` (Player 1 sends `b = x.2 : ZMod n` in
`Nat.clog 2 n` bits, and Player 2 checks `y.1 = b`). -/
theorem lem_NOFingroup_ub (n : ℕ) [NeZero n] :
    commComplexity (mmInGroupT3 n) ≤ Nat.clog 2 n := by
  let d := Nat.clog 2 n
  let msg : ZMod n × ZMod n → Fin d → Bool := fun x =>
    BlackboardProtocol.encodeFin n ((ZMod.finEquiv n).symm x.2)
  let cont : (Fin d → Bool) →
      BlackboardProtocol (ZMod n × ZMod n) (ZMod n × ZMod n) (ZMod n × ZMod n) := fun m =>
    BlackboardProtocol.leaf (fun _ => true)
      (fun y => decide (BlackboardProtocol.encodeFin n ((ZMod.finEquiv n).symm y.1) = m))
      (fun _ => true)
  let p : BlackboardProtocol (ZMod n × ZMod n) (ZMod n × ZMod n) (ZMod n × ZMod n) :=
    BlackboardProtocol.sendBitsA d msg cont
  have hsol : p.Solves (mmInGroupT3 n) := by
    rintro ⟨x, y, z⟩ hP
    rw [mmInGroupT3, mem_groupT3_iff] at hP
    simp only [p, cont, BlackboardProtocol.accepts_sendBitsA, BlackboardProtocol.accepts_leaf,
      Bool.true_and, Bool.and_true, decide_eq_true_eq, msg]
    have hinj : Function.Injective (BlackboardProtocol.encodeFin n) :=
      BlackboardProtocol.encodeFin_injective n
    rw [hinj.eq_iff, EmbeddingLike.apply_eq_iff_eq]
    simp only [mmInGroupT3, mmZModSet, mem_nofPromise]
    constructor
    · intro h
      refine ⟨h.symm, ?_, ?_⟩
      · rw [hP.1, h]; ring
      · rw [hP.2, h]; ring
    · rintro ⟨h1, -, -⟩
      exact h1.symm
  have hdepth : p.depth ≤ d := by
    have h := BlackboardProtocol.depth_sendBitsA_le (msg := msg) (d := 0) (cont := cont)
      (fun _ => le_rfl)
    omega
  exact (commComplexity_le_of_solves hsol).trans hdepth

/-- Exact `log₂ n` upper bound in `lem:NOFingroup` whenever `n = 2^m` (`math.tex:602`). -/
theorem lem_NOFingroup_ub_pow_two (m : ℕ) :
    (commComplexity (mmInGroupT3 (2 ^ m)) : ℝ) ≤ Real.logb 2 ((2 ^ m : ℕ) : ℝ) := by
  have hclog : Nat.clog 2 (2 ^ m) = m := Nat.clog_pow 2 m Nat.one_lt_two
  have h1 : (commComplexity (mmInGroupT3 (2 ^ m)) : ℝ) ≤ m := by
    have h := lem_NOFingroup_ub (2 ^ m)
    rw [hclog] at h
    exact_mod_cast h
  have h2 : Real.logb 2 ((2 ^ m : ℕ) : ℝ) = m := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  linarith

/-- **Case-1 counterexample (`math.tex:602`, `arXiv:2302.11476`)**:
For `n = 3`, `CC(P_NOF, T₃(3)) ≥ 2 > log₂ 3`, showing that the upper bound `≤ log₂ n` in
`lem:NOFingroup` requires a ceiling `⌈log₂ n⌉` when `n` is not a power of `2` (proved in
`lem_NOFingroup_ub` and `lem_NOFingroup_ub_pow_two`). -/
theorem lem_NOFingroup_literal_counterexample_three :
    Real.logb 2 3 < (commComplexity (mmInGroupT3 3) : ℝ) := by
  -- Every monochromatic cube `A × B × C` in `mmInGroupT3 3` covers at most `12` of the `27`
  -- accepting triples, so `≤ 2` cubes cover at most `24 < 27`, forcing `CC ≥ 2`.
  have hcube_le12 : ∀ (A B C : Finset (ZMod 3 × ZMod 3)),
      (∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C, (x, y, z) ∈ groupT3 3 → (x, y, z) ∈ mmZModSet 3) →
      ((mmZModSet 3).filter fun t => t.1 ∈ A ∧ t.2.1 ∈ B ∧ t.2.2 ∈ C).card ≤ 12 := by
    intro A B C hmono
    let As (s : ZMod 3) : Finset (ZMod 3) := Finset.univ.filter fun a => (a + s, s) ∈ A
    let Bs (s : ZMod 3) : Finset (ZMod 3) := Finset.univ.filter fun d => (s, d + s) ∈ B
    let Ms (s : ZMod 3) : Finset (ZMod 3 × ZMod 3) :=
      Finset.univ.filter fun p => (p.1 + s, s) ∈ A ∧ (s, p.2 + s) ∈ B ∧ (s + p.2, p.1 + s) ∈ C
    have hMcard : ((mmZModSet 3).filter fun t => t.1 ∈ A ∧ t.2.1 ∈ B ∧ t.2.2 ∈ C).card =
        ∑ s : ZMod 3, (Ms s).card := by
      -- Biject accepting triples `((i, j), (j, k), (k, i))` with `(j, (i - j, k - j))`.
      rw [← Finset.card_sigma]
      refine Finset.card_bij
        (fun t _ => ⟨t.1.2, (t.1.1 - t.1.2, t.2.1.2 - t.1.2)⟩)
        (fun t ht => ?_) ?_ ?_
      · rw [mem_filter] at ht
        have hP := ht.1; rw [mmZModSet, mem_nofPromise] at hP
        rw [mem_sigma]
        refine ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩⟩
        · simpa [sub_add_cancel] using ht.2.1
        · simpa [hP.1, sub_add_cancel] using ht.2.2.1
        · have h1 : t.1.2 + (t.2.1.2 - t.1.2) = t.2.2.1 := by rw [← hP.2.1]; ring
          have h2 : t.1.1 - t.1.2 + t.1.2 = t.2.2.2 := by rw [hP.2.2]; ring
          simpa [h1, h2] using ht.2.2.2
      · intro t₁ ht₁ t₂ ht₂ hEq
        rw [mem_filter] at ht₁ ht₂
        have hP₁ := ht₁.1; rw [mmZModSet, mem_nofPromise] at hP₁
        have hP₂ := ht₂.1; rw [mmZModSet, mem_nofPromise] at hP₂
        have hj : t₁.1.2 = t₂.1.2 := congrArg Sigma.fst hEq
        have hp : (t₁.1.1 - t₁.1.2, t₁.2.1.2 - t₁.1.2) = (t₂.1.1 - t₂.1.2, t₂.2.1.2 - t₂.1.2) := by
          have h := Sigma.mk.inj_iff.mp hEq
          exact eq_of_heq h.2
        have ha : t₁.1.1 = t₂.1.1 := by
          have := (Prod.mk.injEq .. ▸ hp).1; rw [hj] at this; exact sub_left_inj.mp this
        have hk : t₁.2.1.2 = t₂.2.1.2 := by
          have := (Prod.mk.injEq .. ▸ hp).2; rw [hj] at this; exact sub_left_inj.mp this
        refine Prod.ext (Prod.ext ha hj) (Prod.ext (Prod.ext (hP₁.1.symm.trans (hj.trans hP₂.1)) hk)
          (Prod.ext (hP₁.2.1.symm.trans (hk.trans hP₂.2.1))
            (hP₁.2.2.trans (ha.trans hP₂.2.2.symm))))
      · rintro ⟨s, a, d⟩ h
        rw [mem_sigma, mem_filter] at h
        refine ⟨((a + s, s), (s, d + s), (s + d, a + s)), mem_filter.mpr ⟨?_, h.2.2⟩, ?_⟩
        · rw [mmZModSet, mem_nofPromise]; exact ⟨rfl, by ring, rfl⟩
        · refine Sigma.ext rfl (heq_of_eq (Prod.ext (by ring) (by ring)))
    -- Bound each `(Ms s).card` by `(As s).card * (Bs s).card` and by `C.card`.
    have hMs_prod : ∀ s : ZMod 3, (Ms s).card ≤ (As s).card * (Bs s).card := fun s => by
      rw [← Finset.card_product]
      refine Finset.card_le_card fun ⟨a, d⟩ h => ?_
      rw [mem_filter] at h
      rw [mem_product, mem_filter, mem_filter]
      exact ⟨⟨mem_univ _, h.2.1⟩, ⟨mem_univ _, h.2.2.1⟩⟩
    have hMs_C : ∀ s : ZMod 3, (Ms s).card ≤ C.card := fun s => by
      refine Finset.card_le_card_of_injOn (fun p => (s + p.2, p.1 + s))
        (fun p hp => (mem_filter.mp hp).2.2.2) ?_
      intro ⟨a₁, d₁⟩ _ ⟨a₂, d₂⟩ _ hEq
      simp only [Prod.mk.injEq] at hEq
      exact Prod.ext (add_right_cancel hEq.2) (add_left_cancel hEq.1)
    -- Off-diagonal bound: for `s ≠ t`, `(As s).card * (Bs t).card + C.card ≤ 9`.
    have hoff : ∀ s t : ZMod 3, s ≠ t → (As s).card * (Bs t).card + C.card ≤ 9 := by
      intro s t hst
      let bad : Finset (ZMod 3 × ZMod 3) :=
        (As s ×ˢ Bs t).image fun p => (s + p.2, p.1 + t)
      have hinj : Set.InjOn (fun p : ZMod 3 × ZMod 3 => (s + p.2, p.1 + t))
          (As s ×ˢ Bs t : Finset (ZMod 3 × ZMod 3)) := by
        intro ⟨a₁, d₁⟩ _ ⟨a₂, d₂⟩ _ hEq
        simp only [Prod.mk.injEq] at hEq
        exact Prod.ext (add_right_cancel hEq.2) (add_left_cancel hEq.1)
      have hbad_card : bad.card = (As s).card * (Bs t).card := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_product]
      have hdisj : Disjoint bad C := by
        rw [Finset.disjoint_left]
        intro z hzbad hzC
        rw [mem_image] at hzbad
        obtain ⟨⟨a, d⟩, had, rfl⟩ := hzbad
        rw [mem_product, mem_filter, mem_filter] at had
        have hT3 : ((a + s, s), (t, d + t), (s + d, a + t)) ∈ groupT3 3 := by
          rw [mem_groupT3_iff]; exact ⟨by ring, by ring⟩
        have hMM := hmono _ had.1.2 _ had.2.2 _ hzC hT3
        rw [mmZModSet, mem_nofPromise] at hMM
        exact hst hMM.1
      have hle : (bad ∪ C).card ≤ Fintype.card (ZMod 3 × ZMod 3) := Finset.card_le_univ _
      rw [Finset.card_union_of_disjoint hdisj, hbad_card] at hle
      simpa [ZMod.card] using hle
    have hAs_le : ∀ s : ZMod 3, (As s).card ≤ 3 := fun s => by
      simpa [ZMod.card] using Finset.card_le_univ (As s)
    have hBs_le : ∀ s : ZMod 3, (Bs s).card ≤ 3 := fun s => by
      simpa [ZMod.card] using Finset.card_le_univ (Bs s)
    rw [hMcard]
    have hsum3 : (∑ s : ZMod 3, (Ms s).card) = (Ms 0).card + (Ms 1).card + (Ms 2).card := by
      have : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
      rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      ring
    rw [hsum3]
    have hm0 := hMs_prod 0; have hm1 := hMs_prod 1; have hm2 := hMs_prod 2
    have hc0 := hMs_C 0; have hc1 := hMs_C 1; have hc2 := hMs_C 2
    have ha0 := hAs_le 0; have ha1 := hAs_le 1; have ha2 := hAs_le 2
    have hb0 := hBs_le 0; have hb1 := hBs_le 1; have hb2 := hBs_le 2
    have h01 := hoff 0 1 (by decide); have h02 := hoff 0 2 (by decide)
    have h10 := hoff 1 0 (by decide); have h12 := hoff 1 2 (by decide)
    have h20 := hoff 2 0 (by decide); have h21 := hoff 2 1 (by decide)
    have hne : ∀ a0 a1 a2 b0 b1 b2 c m0 m1 m2 : ℕ,
        a0 ≤ 3 → a1 ≤ 3 → a2 ≤ 3 → b0 ≤ 3 → b1 ≤ 3 → b2 ≤ 3 →
        m0 ≤ a0 * b0 → m1 ≤ a1 * b1 → m2 ≤ a2 * b2 →
        m0 ≤ c → m1 ≤ c → m2 ≤ c →
        a0 * b1 + c ≤ 9 → a0 * b2 + c ≤ 9 →
        a1 * b0 + c ≤ 9 → a1 * b2 + c ≤ 9 →
        a2 * b0 + c ≤ 9 → a2 * b1 + c ≤ 9 →
        m0 + m1 + m2 ≤ 12 := by
      intro a0 a1 a2 b0 b1 b2 c m0 m1 m2 ha0 ha1 ha2 hb0 hb1 hb2 hm0 hm1 hm2 hc0 hc1 hc2
        h01 h02 h10 h12 h20 h21
      by_cases hc4 : c ≤ 4
      · omega
      · by_cases ha : a0 ≤ 2 ∧ a1 ≤ 2 ∧ a2 ≤ 2 ∧ b0 ≤ 2 ∧ b1 ≤ 2 ∧ b2 ≤ 2
        · have k0 : m0 ≤ 4 := hm0.trans (Nat.mul_le_mul ha.1 ha.2.2.2.1)
          have k1 : m1 ≤ 4 := hm1.trans (Nat.mul_le_mul ha.2.1 ha.2.2.2.2.1)
          have k2 : m2 ≤ 4 := hm2.trans (Nat.mul_le_mul ha.2.2.1 ha.2.2.2.2.2)
          omega
        · have l0 : m0 ≤ 3 * b0 := hm0.trans (Nat.mul_le_mul_right b0 ha0)
          have l1 : m1 ≤ 3 * b1 := hm1.trans (Nat.mul_le_mul_right b1 ha1)
          have l2 : m2 ≤ 3 * b2 := hm2.trans (Nat.mul_le_mul_right b2 ha2)
          have r0 : m0 ≤ a0 * 3 := hm0.trans (Nat.mul_le_mul_left a0 hb0)
          have r1 : m1 ≤ a1 * 3 := hm1.trans (Nat.mul_le_mul_left a1 hb1)
          have r2 : m2 ≤ a2 * 3 := hm2.trans (Nat.mul_le_mul_left a2 hb2)
          rcases (by omega : a0 = 3 ∨ a1 = 3 ∨ a2 = 3 ∨ b0 = 3 ∨ b1 = 3 ∨ b2 = 3) with
            rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    exact hne _ _ _ _ _ _ _ _ _ _ ha0 ha1 ha2 hb0 hb1 hb2 hm0 hm1 hm2 hc0 hc1 hc2
      h01 h02 h10 h12 h20 h21
  have hcc_ge2 : 2 ≤ commComplexity (mmInGroupT3 3) := by
    by_contra hlt
    have hle1 : commComplexity (mmInGroupT3 3) ≤ 1 := by omega
    obtain ⟨p, hsol, hdepth⟩ := exists_protocol_depth_le_commComplexity (mmInGroupT3 3)
    have hleaves : p.leafCount ≤ 2 := by
      have h1 := p.leafCount_le_two_pow_depth
      exact h1.trans (Nat.pow_le_pow_right Nat.two_pos (hdepth.trans hle1))
    classical
    have hcov : mmZModSet 3 ⊆
        (Finset.univ : Finset (Fin p.leafCount)).biUnion fun l =>
          (mmZModSet 3).filter fun t =>
            t.1 ∈ (p.leafAcceptSet l).1 ∧ t.2.1 ∈ (p.leafAcceptSet l).2.1 ∧
              t.2.2 ∈ (p.leafAcceptSet l).2.2 := by
      intro t ht
      rw [mem_biUnion]
      refine ⟨p.leafIdx t, mem_univ _, mem_filter.mpr ⟨ht, ?_⟩⟩
      have hacc : p.accepts t = true :=
        (hsol t (mmZModSet_subset_groupT3 3 ht)).mpr ht
      exact (p.mem_leafAcceptSet_iff (p.leafIdx t) t).mpr ⟨rfl, hacc⟩
    have hcard_le : (mmZModSet 3).card ≤ p.leafCount * 12 := by
      calc (mmZModSet 3).card
          ≤ ((Finset.univ : Finset (Fin p.leafCount)).biUnion fun l =>
              (mmZModSet 3).filter fun t =>
                t.1 ∈ (p.leafAcceptSet l).1 ∧ t.2.1 ∈ (p.leafAcceptSet l).2.1 ∧
                  t.2.2 ∈ (p.leafAcceptSet l).2.2).card := Finset.card_le_card hcov
        _ ≤ ∑ l : Fin p.leafCount,
              ((mmZModSet 3).filter fun t =>
                t.1 ∈ (p.leafAcceptSet l).1 ∧ t.2.1 ∈ (p.leafAcceptSet l).2.1 ∧
                  t.2.2 ∈ (p.leafAcceptSet l).2.2).card := Finset.card_biUnion_le
        _ ≤ ∑ _l : Fin p.leafCount, 12 := by
              refine Finset.sum_le_sum fun l _ => ?_
              let A := Finset.univ.filter fun x => x ∈ (p.leafAcceptSet l).1
              let B := Finset.univ.filter fun y => y ∈ (p.leafAcceptSet l).2.1
              let C := Finset.univ.filter fun z => z ∈ (p.leafAcceptSet l).2.2
              have hmono : ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C,
                  (x, y, z) ∈ groupT3 3 → (x, y, z) ∈ mmZModSet 3 := by
                intro x hx y hy z hz hT3
                have hacc : p.accepts (x, y, z) = true :=
                  ((p.mem_leafAcceptSet_iff l (x, y, z)).mp
                    ⟨(mem_filter.mp hx).2, (mem_filter.mp hy).2, (mem_filter.mp hz).2⟩).2
                exact (hsol (x, y, z) hT3).mp hacc
              have hfilt : ((mmZModSet 3).filter fun t =>
                  t.1 ∈ (p.leafAcceptSet l).1 ∧ t.2.1 ∈ (p.leafAcceptSet l).2.1 ∧
                    t.2.2 ∈ (p.leafAcceptSet l).2.2) =
                  (mmZModSet 3).filter fun t => t.1 ∈ A ∧ t.2.1 ∈ B ∧ t.2.2 ∈ C := by
                ext t; simp [A, B, C]
              rw [hfilt]
              exact hcube_le12 A B C hmono
        _ = p.leafCount * 12 := by simp
    have h27 : (mmZModSet 3).card = 27 := by
      simp [mmZModSet, card_nofPromise, ZMod.card]
    omega
  have hlog3_lt2 : Real.logb 2 3 < 2 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num)]
    norm_num
  have h2_le : (2 : ℝ) ≤ (commComplexity (mmInGroupT3 3) : ℝ) := by exact_mod_cast hcc_ge2
  linarith

/-- **Fact (`fact:noftogroup`, `math.tex:615-617`)**:
For every NOF problem `T₁ ⊆ mmZModSet n`,
`CC(T₁, T₃) - ⌈log₂ n⌉ ≤ CC(T₁, P_NOF)` (equivalently `CC(T₁, T₃) ≤ CC(T₁, P_NOF) + ⌈log₂ n⌉`). -/
theorem commComplexity_nof_ge_groupT3_sub_clog {n : ℕ} [NeZero n]
    {T₁ : Finset ((ZMod n × ZMod n) × (ZMod n × ZMod n) × (ZMod n × ZMod n))}
    (hsub : T₁ ⊆ mmZModSet n) :
    (commComplexity (⟨T₁, groupT3 n, hsub.trans (mmZModSet_subset_groupT3 n)⟩ :
        PromiseProblem _ _ _) : ℝ) - (Nat.clog 2 n : ℝ) ≤
      (commComplexity (⟨T₁, mmZModSet n, hsub⟩ : PromiseProblem _ _ _) : ℝ) := by
  have htri := commComplexity_triangle_le hsub (mmZModSet_subset_groupT3 n)
  have hub : commComplexity (⟨mmZModSet n, groupT3 n, mmZModSet_subset_groupT3 n⟩ :
      PromiseProblem _ _ _) ≤ Nat.clog 2 n := lem_NOFingroup_ub n
  have hnat : commComplexity (⟨T₁, groupT3 n, hsub.trans (mmZModSet_subset_groupT3 n)⟩ :
        PromiseProblem _ _ _) ≤
      commComplexity (⟨T₁, mmZModSet n, hsub⟩ : PromiseProblem _ _ _) + Nat.clog 2 n :=
    htri.trans (Nat.add_le_add_left hub _)
  have hR : (commComplexity (⟨T₁, groupT3 n, hsub.trans (mmZModSet_subset_groupT3 n)⟩ :
        PromiseProblem _ _ _) : ℝ) ≤
      (commComplexity (⟨T₁, mmZModSet n, hsub⟩ : PromiseProblem _ _ _) : ℝ) +
        (Nat.clog 2 n : ℝ) := by
    exact_mod_cast hnat
  linarith

end GroupT3

/-! ### Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

section NonVacuity

/-- Non-degenerate witness: `evalNOF (ZMod 3)` is a genuine NOF permutation problem on 3 elements
(so `nofLift (evalNOF (ZMod 3))` is a permutation problem of size 9 with `CC ≥ 1`). -/
theorem nonvacuity_evalNOF_zmod3 :
    IsNOFPermutationProblem (evalNOF (ZMod 3)) ∧
    IsPermutationProblem (nofLift (evalNOF (ZMod 3))) ∧
    1 ≤ commComplexity (nofLift (evalNOF (ZMod 3))) := by
  have hperm : IsNOFPermutationProblem (evalNOF (ZMod 3)) :=
    isNOFPermutationProblem_evalNOF (ZMod 3)
  have hlift := (isNOFPermutationProblem_iff_isPermutationProblem_nofLift _).mp hperm
  refine ⟨hperm, hlift, ?_⟩
  by_contra hlt
  have h0 : commComplexity (nofLift (evalNOF (ZMod 3))) = 0 := by omega
  have hchi := chromaticNum_le_two_pow_commComplexity hlift.1
  rw [h0, pow_zero] at hchi
  have hind : indepNum (nofLift (evalNOF (ZMod 3))) ≥ 9 := by
    have hpig := card_accept_le_chromaticNum_mul_indepNum (nofLift (evalNOF (ZMod 3)))
    have hcard : (nofLift (evalNOF (ZMod 3))).accept.card = 9 := by
      rw [hlift.2, Fintype.card_prod, ZMod.card]
    nlinarith
  -- A single independent set of size 9 in `nofLift (evalNOF (ZMod 3))` is impossible since
  -- `((0, 0), (0, 0), (0, 0))` and `((1, 0), (0, 2), (2, 1))` are in accept while
  -- `((0, 0), (0, 2), (2, 0)) ∈ P_NOF \ accept`!
  obtain ⟨S, hS, hScard⟩ := exists_isIndependentSet_card_eq_indepNum (nofLift (evalNOF (ZMod 3)))
  have hcardA : (nofLift (evalNOF (ZMod 3))).accept.card = 9 := by
    rw [hlift.2, Fintype.card_prod, ZMod.card]
  have hSeq : S = (nofLift (evalNOF (ZMod 3))).accept :=
    Finset.eq_of_subset_of_card_le hS.1 (by omega)
  have hu : (((0 : ZMod 3), (0 : ZMod 3)), ((0 : ZMod 3), (0 : ZMod 3)),
      ((0 : ZMod 3), (0 : ZMod 3))) ∈ S := by
    rw [hSeq, mem_nofLift_accept, mem_evalNOF]; decide
  have hv : (((1 : ZMod 3), (0 : ZMod 3)), ((0 : ZMod 3), (2 : ZMod 3)),
      ((2 : ZMod 3), (1 : ZMod 3))) ∈ S := by
    rw [hSeq, mem_nofLift_accept, mem_evalNOF]; decide
  have hw : (((0 : ZMod 3), (1 : ZMod 3)), ((1 : ZMod 3), (2 : ZMod 3)),
      ((2 : ZMod 3), (0 : ZMod 3))) ∈ S := by
    rw [hSeq, mem_nofLift_accept, mem_evalNOF]; decide
  have hbadP : (((0 : ZMod 3), (0 : ZMod 3)), ((0 : ZMod 3), (2 : ZMod 3)),
      ((2 : ZMod 3), (0 : ZMod 3))) ∈ (nofLift (evalNOF (ZMod 3))).promise := by
    rw [nofLift_promise, mem_nofPromise]; exact ⟨rfl, rfl, rfl⟩
  have hbadA := hS.2.2 _ hbadP ⟨_, hu, rfl⟩ ⟨_, hv, rfl⟩ ⟨_, hw, rfl⟩
  rw [hSeq, mem_nofLift_accept, mem_evalNOF] at hbadA
  exact absurd hbadA.2.2.2 (by decide)

/-- Non-degenerate witness for `commComplexity_eqGroup_le_of_threeAPFree`:
`S = {0, 1} ⊆ ZMod 3` is a 3-AP-free set of size `2 ≥ 3^(1 - 1/2)` in a group of order `3 ≥ 2`. -/
theorem nonvacuity_threeAPFree_zmod3 :
    2 ≤ Fintype.card (ZMod 3) ∧
    ThreeAPFree (({(0 : ZMod 3), (1 : ZMod 3)} : Finset (ZMod 3)) : Set (ZMod 3)) ∧
    (Fintype.card (ZMod 3) : ℝ) ^ (1 - (1 / 2 : ℝ)) ≤
      (({(0 : ZMod 3), (1 : ZMod 3)} : Finset (ZMod 3)).card : ℝ) := by
  refine ⟨by simp [ZMod.card], ?_, ?_⟩
  · intro a ha b hb c hc hEq
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb hc
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
      first | rfl | exact absurd hEq (by decide)
  · simp only [ZMod.card, Nat.cast_ofNat]
    have hcard : ({(0 : ZMod 3), (1 : ZMod 3)} : Finset (ZMod 3)).card = 2 := by decide
    rw [hcard, Nat.cast_ofNat]
    have hsq : ((3 : ℝ) ^ (1 - (1 / 2 : ℝ))) ^ (2 : ℕ) ≤ (2 : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast ((3 : ℝ) ^ (1 - (1 / 2 : ℝ))) 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by norm_num) hsq

end NonVacuity

end Papers.arxiv_2302_11476
