module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Vignat, M. Milgram, "Curious
   multisection identities by index factorization", arXiv:2305.17585,
   https://arxiv.org/abs/2305.17585. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Papers.arxiv_2305_17585.IndexFactorization

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units

/-!
# General Weighted Multisections and Finite-Block $q$-Telescoping

This module formalizes the core weighted $(\varphi, \chi)$ multisection theorems (Section 3,
Proposition 3.1) and the finite-block $q$-multisection telescoping framework (`qBlockFinset`,
`sum_qBlockFinset`, `prod_qBlockFinset_zpow`) used in Section 2 of C. Vignat and M. Milgram,
*"Curious multisection identities by index factorization"* (`arXiv:2305.17585`,
`main.tex`).
-/

@[expose] public section

namespace Papers.arxiv_2305_17585

open Filter Finset
open scoped Topology

section Helpers

private def natSuccSubtypeEquiv : {m : ℕ // 1 ≤ m} ≃ ℕ where
  toFun m := m.1 - 1
  invFun m := ⟨m + 1, Nat.succ_pos m⟩
  left_inv m := Subtype.ext (Nat.sub_add_cancel m.2)
  right_inv m := Nat.add_sub_cancel m 1

private lemma natSuccSubtypeEquiv_symm_apply (m : ℕ) :
    (natSuccSubtypeEquiv.symm m).1 = m + 1 := rfl

private def tripleToIcoEquiv (b : ℕ) :
    ℕ × {r : ℕ // 1 ≤ r ∧ r < b} × ℕ ≃ (ℕ × ℕ) × {r : ℕ // r ∈ Finset.Ico 1 b} where
  toFun p := ((p.1, p.2.2), ⟨p.2.1.1, Finset.mem_Ico.mpr p.2.1.2⟩)
  invFun q := (q.1.1, ⟨q.2.1, Finset.mem_Ico.mp q.2.2⟩, q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma prod_zpow_eq_zpow_sum {ι G : Type*} [CommGroup G] (s : Finset ι)
    (f : ι → ℤ) (a : G) :
    ∏ k ∈ s, a ^ f k = a ^ ∑ k ∈ s, f k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add]

private lemma hasSum_log_of_hasProd_pos {ι : Type*} {f : ι → ℝ} {P : ℝ}
    (hf : ∀ i, 0 < f i) (hP : 0 < P) (h : HasProd f P) :
    HasSum (fun i ↦ Real.log (f i)) (Real.log P) :=
  ((Real.continuousAt_log hP.ne').tendsto.comp h).congr fun _ ↦
    Real.log_prod fun i _ ↦ (hf i).ne'

private lemma units_val_prod {ι G₀ : Type*} [CommGroupWithZero G₀] (s : Finset ι) (f : ι → G₀ˣ) :
    ((∏ i ∈ s, f i : G₀ˣ) : G₀) = ∏ i ∈ s, (f i : G₀) :=
  map_prod (Units.coeHom G₀) f s

private noncomputable def unitsSeq {G₀ : Type*} [CommGroupWithZero G₀] (a : ℕ → G₀)
    (ha : ∀ m, 1 ≤ m → a m ≠ 0) : ℕ → G₀ˣ :=
  fun m ↦ if h : 1 ≤ m then Units.mk0 (a m) (ha m h) else 1

private lemma unitsSeq_val {G₀ : Type*} [CommGroupWithZero G₀] (a : ℕ → G₀)
    (ha : ∀ m, 1 ≤ m → a m ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    (unitsSeq a ha m : G₀) = a m := by
  simp [unitsSeq, hm]

private lemma base_c_pos {b : ℕ} (p : ℕ × ℕ) {k : ℕ} (hk : k ∈ Finset.Ico 1 b) :
    1 ≤ (b * (p.2 + 1) - k) * b ^ p.1 := by
  have hk' := Finset.mem_Ico.mp hk
  exact Nat.mul_pos (Nat.sub_pos_of_lt (hk'.2.trans_le
    (Nat.le_mul_of_pos_right b (Nat.succ_pos _)))) (Nat.pow_pos (by omega))

private lemma base_d_pos {b : ℕ} (hb : 2 ≤ b) (p : ℕ × ℕ) : 1 ≤ b * (p.2 + 1) * b ^ p.1 :=
  Nat.mul_pos (Nat.mul_pos (by omega) (Nat.succ_pos _)) (Nat.pow_pos (by omega))

end Helpers

section GeneralMultisection

/-- Additive $(\varphi, \chi)$ multisection: combining `HasSum` on the $C_b$- and $D_b$-pieces
yields `HasSum` of the valuation-weighted series over $m \ge 1$ with sum `S₁ + S₂`. -/
theorem hasSum_multisection_add {R E : Type*} [Semiring R] [AddCommMonoid E] [Module R E]
    [TopologicalSpace E] [ContinuousAdd E] [RegularSpace E]
    {b : ℕ} (hb : 2 ≤ b) (φ χ : ℕ → R) (u : ℕ → E) {S₁ S₂ : E}
    (hC : HasSum (fun p : ℕ × {r : ℕ // 1 ≤ r ∧ r < b} × ℕ ↦
      φ p.1 • u ((b * (p.2.2 + 1) - p.2.1.1) * b ^ p.1)) S₁)
    (hD : HasSum (fun p : ℕ × ℕ ↦ χ p.1 • u (b * (p.2 + 1) * b ^ p.1)) S₂) :
    HasSum (fun m : ℕ ↦
      (φ (multiplicity b (m + 1)) + ∑ k ∈ Finset.range (multiplicity b (m + 1)), χ k) •
        u (m + 1)) (S₁ + S₂) := by
  have hC1 : HasSum (fun m : {m : ℕ // 1 ≤ m} ↦ φ (multiplicity b m.1) • u m.1) S₁ := by
    rw [← (baseFactorEquiv b hb).hasSum_iff]
    refine hC.congr_fun fun p ↦ ?_
    dsimp only [Function.comp_def]
    rw [multiplicity_baseFactorEquiv, baseFactorEquiv_apply]
  have hD_sigma : HasSum (fun q : Σ m : {m : ℕ // 1 ≤ m}, Fin (multiplicity b m.1) ↦
      χ q.2.1 • u q.1.1) S₂ := by
    rw [← (baseMulEquiv b hb).hasSum_iff]
    exact hD.congr_fun fun p ↦ by simp only [Function.comp_def, baseMulEquiv_apply]
  have hD1 : HasSum (fun m : {m : ℕ // 1 ≤ m} ↦
      (∑ k ∈ Finset.range (multiplicity b m.1), χ k) • u m.1) S₂ := by
    refine hD_sigma.sigma fun m ↦ ?_
    have hfin := hasSum_fintype (fun k : Fin (multiplicity b m.1) ↦ χ k.1 • u m.1)
    rwa [← Finset.sum_smul, Fin.sum_univ_eq_sum_range] at hfin
  have hadd : HasSum (fun m : {m : ℕ // 1 ≤ m} ↦
      (φ (multiplicity b m.1) + ∑ k ∈ Finset.range (multiplicity b m.1), χ k) • u m.1)
      (S₁ + S₂) := by simpa only [add_smul] using hC1.add hD1
  exact (natSuccSubtypeEquiv.symm.hasSum_iff.mpr hadd).congr_fun fun m ↦ by
    simp only [Function.comp_def, natSuccSubtypeEquiv_symm_apply]

/-- Grouped $(j, n) \in \mathbb{N}^2$ form of the general additive $(\varphi, \chi)$
multisection from `HasSum` on the $C_b$- and $D_b$-pieces. -/
theorem hasSum_multisection_grouped {R E : Type*} [Semiring R] [AddCommMonoid E] [Module R E]
    [TopologicalSpace E] [ContinuousAdd E] [RegularSpace E]
    (b : ℕ) (φ χ : ℕ → R) (u : ℕ → E) {S₁ S₂ : E}
    (hC : HasSum (fun p : ℕ × {r : ℕ // 1 ≤ r ∧ r < b} × ℕ ↦
      φ p.1 • u ((b * (p.2.2 + 1) - p.2.1.1) * b ^ p.1)) S₁)
    (hD : HasSum (fun p : ℕ × ℕ ↦ χ p.1 • u (b * (p.2 + 1) * b ^ p.1)) S₂) :
    HasSum (fun p : ℕ × ℕ ↦
      (∑ k ∈ Finset.Ico 1 b, φ p.1 • u ((b * (p.2 + 1) - k) * b ^ p.1)) +
        χ p.1 • u (b * (p.2 + 1) * b ^ p.1)) (S₁ + S₂) := by
  have hC' : HasSum (fun q : (ℕ × ℕ) × {r : ℕ // r ∈ Finset.Ico 1 b} ↦
      φ q.1.1 • u ((b * (q.1.2 + 1) - q.2.1) * b ^ q.1.1)) S₁ :=
    (tripleToIcoEquiv b).symm.hasSum_iff.mpr hC
  have hC_grp : HasSum (fun p : ℕ × ℕ ↦
      ∑ k ∈ Finset.Ico 1 b, φ p.1 • u ((b * (p.2 + 1) - k) * b ^ p.1)) S₁ := by
    refine hC'.prod_fiberwise fun p ↦ ?_
    simpa only [Finset.sum_coe_sort (Finset.Ico 1 b)
      (fun k ↦ φ p.1 • u ((b * (p.2 + 1) - k) * b ^ p.1))] using
      hasSum_fintype (fun r : {r : ℕ // r ∈ Finset.Ico 1 b} ↦
        φ p.1 • u ((b * (p.2 + 1) - r.1) * b ^ p.1))
  exact hC_grp.add hD

/-- Combined additive $(\varphi, \chi)$ multisection: when the $C_b$- and $D_b$-pieces are
summable and the valuation-weighted series over $m \ge 1$ has sum `S`, the grouped $(j, n)$ series
also has sum `S`. -/
theorem hasSum_multisection {R E : Type*} [Semiring R] [AddCommMonoid E] [Module R E]
    [TopologicalSpace E] [ContinuousAdd E] [RegularSpace E] [T2Space E]
    {b : ℕ} (hb : 2 ≤ b) (φ χ : ℕ → R) (u : ℕ → E) {S : E}
    (hC : Summable (fun p : ℕ × {r : ℕ // 1 ≤ r ∧ r < b} × ℕ ↦
      φ p.1 • u ((b * (p.2.2 + 1) - p.2.1.1) * b ^ p.1)))
    (hD : Summable (fun p : ℕ × ℕ ↦ χ p.1 • u (b * (p.2 + 1) * b ^ p.1)))
    (hS : HasSum (fun m : ℕ ↦
      (φ (multiplicity b (m + 1)) + ∑ k ∈ Finset.range (multiplicity b (m + 1)), χ k) •
        u (m + 1)) S) :
    HasSum (fun p : ℕ × ℕ ↦
      (∑ k ∈ Finset.Ico 1 b, φ p.1 • u ((b * (p.2 + 1) - k) * b ^ p.1)) +
        χ p.1 • u (b * (p.2 + 1) * b ^ p.1)) S := by
  have heq := (hasSum_multisection_add hb φ χ u hC.hasSum hD.hasSum).unique hS
  rw [← heq]
  exact hasSum_multisection_grouped b φ χ u hC.hasSum hD.hasSum

/-- Integer-weight multiplicative $(\varphi, \chi)$ multisection in a commutative topological
group. -/
theorem hasProd_multisection_int {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] {b : ℕ} (hb : 2 ≤ b) (φ χ : ℕ → ℤ) (a : ℕ → G)
    {P₁ P₂ : G}
    (hC : HasProd (fun p : ℕ × {r : ℕ // 1 ≤ r ∧ r < b} × ℕ ↦
      a ((b * (p.2.2 + 1) - p.2.1.1) * b ^ p.1) ^ φ p.1) P₁)
    (hD : HasProd (fun p : ℕ × ℕ ↦ a (b * (p.2 + 1) * b ^ p.1) ^ χ p.1) P₂) :
    HasProd (fun m : ℕ ↦
      a (m + 1) ^ (φ (multiplicity b (m + 1)) + ∑ k ∈ Finset.range (multiplicity b (m + 1)), χ k))
      (P₁ * P₂) ∧
    HasProd (fun p : ℕ × ℕ ↦
      (∏ k ∈ Finset.Ico 1 b, a ((b * (p.2 + 1) - k) * b ^ p.1) ^ φ p.1) *
        a (b * (p.2 + 1) * b ^ p.1) ^ χ p.1) (P₁ * P₂) := by
  have hC1 : HasProd (fun m : {m : ℕ // 1 ≤ m} ↦ a m.1 ^ φ (multiplicity b m.1)) P₁ := by
    rw [← (baseFactorEquiv b hb).hasProd_iff]
    refine hC.congr_fun fun p ↦ ?_
    dsimp only [Function.comp_def]
    rw [multiplicity_baseFactorEquiv, baseFactorEquiv_apply]
  have hD_sigma : HasProd (fun q : Σ m : {m : ℕ // 1 ≤ m}, Fin (multiplicity b m.1) ↦
      a q.1.1 ^ χ q.2.1) P₂ := by
    rw [← (baseMulEquiv b hb).hasProd_iff]
    exact hD.congr_fun fun p ↦ by simp only [Function.comp_def, baseMulEquiv_apply]
  have hD1 : HasProd (fun m : {m : ℕ // 1 ≤ m} ↦
      a m.1 ^ (∑ k ∈ Finset.range (multiplicity b m.1), χ k)) P₂ := by
    refine hD_sigma.sigma fun m ↦ ?_
    have hfin := hasProd_fintype (fun k : Fin (multiplicity b m.1) ↦ a m.1 ^ χ k.1)
    rwa [prod_zpow_eq_zpow_sum, Fin.sum_univ_eq_sum_range] at hfin
  have hmul : HasProd (fun m : {m : ℕ // 1 ≤ m} ↦
      a m.1 ^ (φ (multiplicity b m.1) + ∑ k ∈ Finset.range (multiplicity b m.1), χ k))
      (P₁ * P₂) := by simpa only [zpow_add] using hC1.mul hD1
  have hres1 : HasProd (fun m : ℕ ↦
      a (m + 1) ^ (φ (multiplicity b (m + 1)) + ∑ k ∈ Finset.range (multiplicity b (m + 1)), χ k))
      (P₁ * P₂) := by
    have hfun : (fun m : ℕ ↦ a (m + 1) ^
        (φ (multiplicity b (m + 1)) + ∑ k ∈ Finset.range (multiplicity b (m + 1)), χ k)) =
        (fun m : {m : ℕ // 1 ≤ m} ↦
          a m.1 ^ (φ (multiplicity b m.1) + ∑ k ∈ Finset.range (multiplicity b m.1), χ k)) ∘
          natSuccSubtypeEquiv.symm := rfl
    rw [hfun, natSuccSubtypeEquiv.symm.hasProd_iff]
    exact hmul
  have hC' : HasProd (fun q : (ℕ × ℕ) × {r : ℕ // r ∈ Finset.Ico 1 b} ↦
      a ((b * (q.1.2 + 1) - q.2.1) * b ^ q.1.1) ^ φ q.1.1) P₁ :=
    (tripleToIcoEquiv b).symm.hasProd_iff.mpr hC
  have hC_grp : HasProd (fun p : ℕ × ℕ ↦
      ∏ k ∈ Finset.Ico 1 b, a ((b * (p.2 + 1) - k) * b ^ p.1) ^ φ p.1) P₁ := by
    refine hC'.prod_fiberwise fun p ↦ ?_
    simpa only [Finset.prod_coe_sort (Finset.Ico 1 b)
      (fun k ↦ a ((b * (p.2 + 1) - k) * b ^ p.1) ^ φ p.1)] using
      hasProd_fintype (fun r : {r : ℕ // r ∈ Finset.Ico 1 b} ↦
        a ((b * (p.2 + 1) - r.1) * b ^ p.1) ^ φ p.1)
  exact ⟨hres1, hC_grp.mul hD⟩

/-- Positive-real multiplicative $(\varphi, \chi)$ multisection for real weights
`φ χ : ℕ → ℝ` and strictly positive `a m`, `P₁`, `P₂`. -/
theorem hasProd_multisection_posReal {b : ℕ} (hb : 2 ≤ b) (φ χ : ℕ → ℝ) (a : ℕ → ℝ)
    (ha : ∀ m, 1 ≤ m → 0 < a m) {P₁ P₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (hC : HasProd (fun p : ℕ × {r : ℕ // 1 ≤ r ∧ r < b} × ℕ ↦
      a ((b * (p.2.2 + 1) - p.2.1.1) * b ^ p.1) ^ φ p.1) P₁)
    (hD : HasProd (fun p : ℕ × ℕ ↦ a (b * (p.2 + 1) * b ^ p.1) ^ χ p.1) P₂) :
    HasProd (fun m : ℕ ↦
      a (m + 1) ^ (φ (multiplicity b (m + 1)) + ∑ k ∈ Finset.range (multiplicity b (m + 1)), χ k))
      (P₁ * P₂) ∧
    HasProd (fun p : ℕ × ℕ ↦
      (∏ k ∈ Finset.Ico 1 b, a ((b * (p.2 + 1) - k) * b ^ p.1) ^ φ p.1) *
        a (b * (p.2 + 1) * b ^ p.1) ^ χ p.1) (P₁ * P₂) := by
  have hc_pos : ∀ p : ℕ × {r : ℕ // 1 ≤ r ∧ r < b} × ℕ,
      0 < a ((b * (p.2.2 + 1) - p.2.1.1) * b ^ p.1) ^ φ p.1 :=
    fun p ↦ Real.rpow_pos_of_pos (ha _ (baseFactorEquiv b hb p).2) _
  have hd_pos : ∀ p : ℕ × ℕ, 0 < a (b * (p.2 + 1) * b ^ p.1) ^ χ p.1 :=
    fun p ↦ Real.rpow_pos_of_pos (ha _ (base_d_pos hb p)) _
  have hC_sum := (hasSum_log_of_hasProd_pos hc_pos hP₁ hC).congr_fun fun p ↦
    (Real.log_rpow (ha _ (baseFactorEquiv b hb p).2) _).symm
  have hD_sum := (hasSum_log_of_hasProd_pos hd_pos hP₂ hD).congr_fun fun p ↦
    (Real.log_rpow (ha _ (base_d_pos hb p)) _).symm
  have hexp_mul : Real.exp (Real.log P₁ + Real.log P₂) = P₁ * P₂ := by
    rw [Real.exp_add, Real.exp_log hP₁, Real.exp_log hP₂]
  refine ⟨?_, ?_⟩
  · have hprod1 := (hasSum_multisection_add hb φ χ (fun m ↦ Real.log (a m)) hC_sum hD_sum).rexp
    rw [hexp_mul] at hprod1
    exact hprod1.congr_fun fun m ↦ by
      dsimp only [Function.comp_def, smul_eq_mul]
      rw [Real.rpow_def_of_pos (ha (m + 1) (Nat.succ_pos m)), mul_comm]
  · have hprod2 := (hasSum_multisection_grouped b φ χ (fun m ↦ Real.log (a m)) hC_sum hD_sum).rexp
    rw [hexp_mul] at hprod2
    refine hprod2.congr_fun fun p ↦ ?_
    dsimp only [Function.comp_def, smul_eq_mul]
    rw [Real.exp_add, Real.exp_sum]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun k hk ↦ ?_) ?_
    · rw [Real.rpow_def_of_pos (ha _ (base_c_pos p hk)), mul_comm]
    · rw [Real.rpow_def_of_pos (ha _ (base_d_pos hb p)), mul_comm]

/-- Branch-safe complex multiplicative $(\varphi, \chi)$ multisection via `Complex.log` and
`Complex.exp` for nonzero `a m : ℂ` (`m ≥ 1`). -/
theorem hasProd_multisection_complex {b : ℕ} (hb : 2 ≤ b) (φ χ : ℕ → ℂ) (a : ℕ → ℂ)
    (ha : ∀ m, 1 ≤ m → a m ≠ 0) {S₁ S₂ : ℂ}
    (hC : HasSum (fun p : ℕ × {r : ℕ // 1 ≤ r ∧ r < b} × ℕ ↦
      φ p.1 * Complex.log (a ((b * (p.2.2 + 1) - p.2.1.1) * b ^ p.1))) S₁)
    (hD : HasSum (fun p : ℕ × ℕ ↦
      χ p.1 * Complex.log (a (b * (p.2 + 1) * b ^ p.1))) S₂) :
    HasProd (fun m : ℕ ↦
      a (m + 1) ^ (φ (multiplicity b (m + 1)) + ∑ k ∈ Finset.range (multiplicity b (m + 1)), χ k))
      (Complex.exp (S₁ + S₂)) ∧
    HasProd (fun p : ℕ × ℕ ↦
      (∏ k ∈ Finset.Ico 1 b, a ((b * (p.2 + 1) - k) * b ^ p.1) ^ φ p.1) *
        a (b * (p.2 + 1) * b ^ p.1) ^ χ p.1) (Complex.exp (S₁ + S₂)) := by
  refine ⟨?_, ?_⟩
  · refine (hasSum_multisection_add hb φ χ (fun m ↦ Complex.log (a m)) hC hD).cexp.congr_fun
      fun m ↦ ?_
    dsimp only [Function.comp_def, smul_eq_mul]
    rw [Complex.cpow_def_of_ne_zero (ha (m + 1) (Nat.succ_pos m)), mul_comm]
  · refine (hasSum_multisection_grouped b φ χ (fun m ↦ Complex.log (a m)) hC hD).cexp.congr_fun
      fun p ↦ ?_
    dsimp only [Function.comp_def, smul_eq_mul]
    rw [Complex.exp_add, Complex.exp_sum]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun k hk ↦ ?_) ?_
    · rw [Complex.cpow_def_of_ne_zero (ha _ (base_c_pos p hk)), mul_comm]
    · rw [Complex.cpow_def_of_ne_zero (ha _ (base_d_pos hb p)), mul_comm]

end GeneralMultisection

section QBlockTelescoping

/-- Finite block $A_K^{(b)} = \{(j, n) : j < K,\; n < b^{K - j - 1}\}$ used for exact telescoping
of base-$b$ $q$-multisections. -/
def qBlockFinset (b K : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range K).biUnion fun j ↦ (Finset.range (b ^ (K - j - 1))).image (j, ·)

/-- Explicit unfolding lemma for `qBlockFinset`. -/
theorem qBlockFinset_def (b K : ℕ) :
    qBlockFinset b K =
      (Finset.range K).biUnion fun j ↦ (Finset.range (b ^ (K - j - 1))).image (j, ·) :=
  rfl

/-- Membership characterization for `qBlockFinset`. -/
@[simp, grind =]
theorem mem_qBlockFinset_iff (b K : ℕ) (p : ℕ × ℕ) :
    p ∈ qBlockFinset b K ↔ p.1 < K ∧ p.2 < b ^ (K - p.1 - 1) := by
  rw [qBlockFinset_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨j, hj, hp⟩
    rcases Finset.mem_image.mp hp with ⟨n, hn, rfl⟩
    exact ⟨Finset.mem_range.mp hj, Finset.mem_range.mp hn⟩
  · rintro ⟨hp1, hp2⟩
    refine ⟨p.1, Finset.mem_range.mpr hp1, Finset.mem_image.mpr ⟨p.2, Finset.mem_range.mpr hp2, ?_⟩⟩
    ext <;> rfl

/-- Monotonicity of `qBlockFinset b` in `K` for `1 ≤ b`. -/
theorem qBlockFinset_mono {b : ℕ} (hb : 1 ≤ b) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    qBlockFinset b K₁ ⊆ qBlockFinset b K₂ := by
  intro p hp
  rw [mem_qBlockFinset_iff] at hp ⊢
  exact ⟨hp.1.trans_le hK, lt_of_lt_of_le hp.2 (Nat.pow_le_pow_right hb (by omega))⟩

/-- Cofinality of `qBlockFinset b` in `Finset (ℕ × ℕ)` when `2 ≤ b`. -/
theorem exists_subset_qBlockFinset {b : ℕ} (hb : 2 ≤ b) (s : Finset (ℕ × ℕ)) :
    ∃ K : ℕ, s ⊆ qBlockFinset b K := by
  refine ⟨s.sup fun p ↦ p.1 + p.2 + 2, fun p hp ↦ ?_⟩
  have hle : p.1 + p.2 + 2 ≤ s.sup fun q ↦ q.1 + q.2 + 2 :=
    Finset.le_sup (f := fun q ↦ q.1 + q.2 + 2) hp
  rw [mem_qBlockFinset_iff]
  refine ⟨by omega, ?_⟩
  calc
    p.2 < (s.sup fun q ↦ q.1 + q.2 + 2) - p.1 - 1 := by omega
    _ < 2 ^ ((s.sup fun q ↦ q.1 + q.2 + 2) - p.1 - 1) := Nat.lt_two_pow_self
    _ ≤ b ^ ((s.sup fun q ↦ q.1 + q.2 + 2) - p.1 - 1) := Nat.pow_le_pow_left hb _

/-- Cofinality of `qBlockFinset b K` as `K → ∞` for `2 ≤ b`. -/
theorem tendsto_qBlockFinset_atTop {b : ℕ} (hb : 2 ≤ b) :
    Tendsto (qBlockFinset b) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro s
  obtain ⟨K₀, hK₀⟩ := exists_subset_qBlockFinset hb s
  exact ⟨K₀, fun K hK ↦ hK₀.trans (qBlockFinset_mono (by omega) hK)⟩

/-- Finite block grouping of `Finset.Icc 1 (b * L)` into `L` blocks of size `b`. -/
@[to_additive /-- Finite additive block grouping of `Finset.Icc 1 (b * L)` into `L` blocks of
size `b`. -/]
theorem prod_range_block_eq_Icc {M : Type*} [CommMonoid M] {b : ℕ} (hb : 1 ≤ b)
    (L : ℕ) (f : ℕ → M) :
    ∏ n ∈ Finset.range L,
      ((∏ k ∈ Finset.Ico 1 b, f (b * (n + 1) - k)) * f (b * (n + 1))) =
      ∏ p ∈ Finset.Icc 1 (b * L), f p := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.prod_range_succ, ih]
    have hstep : (∏ k ∈ Finset.Ico 1 b, f (b * (L + 1) - k)) * f (b * (L + 1)) =
        ∏ p ∈ Finset.Ico (b * L + 1) (b * L + b + 1), f p := by
      have h0 : (∏ k ∈ Finset.Ico 1 b, f (b * (L + 1) - k)) * f (b * (L + 1)) =
          ∏ k ∈ Finset.range b, f (b * (L + 1) - k) := by
        rw [← Nat.Ico_zero_eq_range, mul_comm,
          show Finset.Ico 0 b = insert 0 (Finset.Ico 1 b) by
            ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega,
          Finset.prod_insert (by simp), Nat.sub_zero]
      rw [h0, ← Finset.prod_range_reflect (fun k ↦ f (b * (L + 1) - k)) b]
      have hcongr : ∏ j ∈ Finset.range b, f (b * (L + 1) - (b - 1 - j)) =
          ∏ j ∈ Finset.range b, f (b * L + 1 + j) :=
        Finset.prod_congr rfl fun j hj ↦ congrArg f (by
          have hj' := Finset.mem_range.mp hj; rw [Nat.mul_succ]; omega)
      rw [hcongr, Finset.prod_Ico_eq_prod_range f (b * L + 1) (b * L + b + 1),
        show b * L + b + 1 - (b * L + 1) = b by omega]
    rw [hstep, Nat.mul_succ, ← Finset.Ico_succ_right_eq_Icc, ← Finset.Ico_succ_right_eq_Icc,
      Order.succ_eq_add_one, Order.succ_eq_add_one,
      Finset.prod_Ico_consecutive f (Nat.le_add_left 1 (b * L)) (by omega)]

private lemma pairwiseDisjoint_qBlockSlices (b K : ℕ) :
    (Finset.range K : Set ℕ).PairwiseDisjoint
      fun j ↦ (Finset.range (b ^ (K - j - 1))).image (j, ·) := by
  intro j₁ _ j₂ _ hne
  rw [Function.onFun_apply, Finset.disjoint_left]
  intro p hp₁ hp₂
  rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
  rcases Finset.mem_image.mp hp₂ with ⟨_, _, h⟩
  exact hne (congrArg Prod.fst h).symm

/-- Exact additive finite-block telescoping identity over `qBlockFinset b K` for `1 ≤ b`. -/
theorem sum_qBlockFinset {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    {b : ℕ} (hb : 1 ≤ b) (K : ℕ) (q : R) (a : ℕ → E) :
    ∑ p ∈ qBlockFinset b K, q ^ p.1 •
      ((∑ k ∈ Finset.Ico 1 b, a ((b * (p.2 + 1) - k) * b ^ p.1)) -
        (q - 1) • a (b * (p.2 + 1) * b ^ p.1)) =
      ∑ m ∈ Finset.Icc 1 (b ^ K), a m - q ^ K • a (b ^ K) := by
  rw [qBlockFinset_def, Finset.sum_biUnion (pairwiseDisjoint_qBlockSlices b K)]
  have hslice : ∀ j ∈ Finset.range K,
      ∑ p ∈ (Finset.range (b ^ (K - j - 1))).image (j, ·), q ^ p.1 •
        ((∑ k ∈ Finset.Ico 1 b, a ((b * (p.2 + 1) - k) * b ^ p.1)) -
          (q - 1) • a (b * (p.2 + 1) * b ^ p.1)) =
      (q ^ j • ∑ m ∈ Finset.Icc 1 (b ^ (K - j)), a (m * b ^ j)) -
        (q ^ (j + 1) • ∑ m ∈ Finset.Icc 1 (b ^ (K - (j + 1))), a (m * b ^ (j + 1))) := by
    intro j hj
    have hj_lt : j < K := Finset.mem_range.mp hj
    rw [Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.snd h)]
    have hrewrite : ∀ n : ℕ,
        q ^ j • ((∑ k ∈ Finset.Ico 1 b, a ((b * (n + 1) - k) * b ^ j)) -
          (q - 1) • a (b * (n + 1) * b ^ j)) =
        q ^ j • ((∑ k ∈ Finset.Ico 1 b, a ((b * (n + 1) - k) * b ^ j)) +
          a (b * (n + 1) * b ^ j)) - q ^ (j + 1) • a (b * (n + 1) * b ^ j) := fun n ↦ by
      rw [sub_smul, one_smul, sub_sub_eq_add_sub, smul_sub, smul_smul, ← pow_succ]
    simp_rw [hrewrite, Finset.sum_sub_distrib, ← Finset.smul_sum]
    have hpow : b * b ^ (K - j - 1) = b ^ (K - j) := by
      rw [← pow_succ', show K - j - 1 + 1 = K - j by omega]
    have h1 : ∑ n ∈ Finset.range (b ^ (K - j - 1)),
        ((∑ k ∈ Finset.Ico 1 b, a ((b * (n + 1) - k) * b ^ j)) + a (b * (n + 1) * b ^ j)) =
        ∑ m ∈ Finset.Icc 1 (b ^ (K - j)), a (m * b ^ j) := by
      rw [← hpow]
      exact sum_range_block_eq_Icc hb (b ^ (K - j - 1)) (fun m ↦ a (m * b ^ j))
    have h2 : ∑ n ∈ Finset.range (b ^ (K - j - 1)), a (b * (n + 1) * b ^ j) =
        ∑ m ∈ Finset.Icc 1 (b ^ (K - (j + 1))), a (m * b ^ (j + 1)) := by
      rw [show K - j - 1 = K - (j + 1) by omega, ← Finset.Ico_succ_right_eq_Icc,
        Order.succ_eq_add_one, Finset.sum_Ico_eq_sum_range]
      exact Finset.sum_congr rfl fun n _ ↦ by congr 1; rw [pow_succ']; ring
    rw [h1, h2]
  rw [Finset.sum_congr rfl hslice, Finset.sum_range_sub'
    (fun j ↦ q ^ j • ∑ m ∈ Finset.Icc 1 (b ^ (K - j)), a (m * b ^ j)) K]
  simp

/-- Exact multiplicative finite-block telescoping identity over `qBlockFinset b K` in a
commutative group (`1 ≤ b`, `q : ℤ`). -/
theorem prod_qBlockFinset_zpow {G : Type*} [CommGroup G]
    {b : ℕ} (hb : 1 ≤ b) (K : ℕ) (q : ℤ) (a : ℕ → G) :
    ∏ p ∈ qBlockFinset b K,
      ((∏ k ∈ Finset.Ico 1 b, a ((b * (p.2 + 1) - k) * b ^ p.1)) /
        a (b * (p.2 + 1) * b ^ p.1) ^ (q - 1)) ^ (q ^ p.1) =
      (∏ m ∈ Finset.Icc 1 (b ^ K), a m) / a (b ^ K) ^ (q ^ K) := by
  rw [qBlockFinset_def, Finset.prod_biUnion (pairwiseDisjoint_qBlockSlices b K)]
  have hslice : ∀ j ∈ Finset.range K,
      ∏ p ∈ (Finset.range (b ^ (K - j - 1))).image (j, ·),
        ((∏ k ∈ Finset.Ico 1 b, a ((b * (p.2 + 1) - k) * b ^ p.1)) /
          a (b * (p.2 + 1) * b ^ p.1) ^ (q - 1)) ^ (q ^ p.1) =
      (∏ m ∈ Finset.Icc 1 (b ^ (K - j)), a (m * b ^ j)) ^ (q ^ j) /
        (∏ m ∈ Finset.Icc 1 (b ^ (K - (j + 1))), a (m * b ^ (j + 1))) ^ (q ^ (j + 1)) := by
    intro j hj
    have hj_lt : j < K := Finset.mem_range.mp hj
    rw [Finset.prod_image (fun _ _ _ _ h ↦ congrArg Prod.snd h)]
    have hrewrite : ∀ n : ℕ,
        ((∏ k ∈ Finset.Ico 1 b, a ((b * (n + 1) - k) * b ^ j)) /
          a (b * (n + 1) * b ^ j) ^ (q - 1)) ^ (q ^ j) =
        ((∏ k ∈ Finset.Ico 1 b, a ((b * (n + 1) - k) * b ^ j)) *
          a (b * (n + 1) * b ^ j)) ^ (q ^ j) /
          (a (b * (n + 1) * b ^ j)) ^ (q ^ (j + 1)) := by
      intro n
      have hdiv : (∏ k ∈ Finset.Ico 1 b, a ((b * (n + 1) - k) * b ^ j)) /
          a (b * (n + 1) * b ^ j) ^ (q - 1) =
          ((∏ k ∈ Finset.Ico 1 b, a ((b * (n + 1) - k) * b ^ j)) *
            a (b * (n + 1) * b ^ j)) / a (b * (n + 1) * b ^ j) ^ q := by
        simp only [div_eq_mul_inv, zpow_sub_one, mul_inv_rev, inv_inv]
        group
      rw [hdiv, div_zpow, ← zpow_mul, mul_comm q (q ^ j), ← pow_succ]
    simp_rw [hrewrite, Finset.prod_div_distrib, Finset.prod_zpow]
    have hpow : b * b ^ (K - j - 1) = b ^ (K - j) := by
      rw [← pow_succ', show K - j - 1 + 1 = K - j by omega]
    have h1 : ∏ n ∈ Finset.range (b ^ (K - j - 1)),
        ((∏ k ∈ Finset.Ico 1 b, a ((b * (n + 1) - k) * b ^ j)) * a (b * (n + 1) * b ^ j)) =
        ∏ m ∈ Finset.Icc 1 (b ^ (K - j)), a (m * b ^ j) := by
      rw [← hpow]
      exact prod_range_block_eq_Icc hb (b ^ (K - j - 1)) (fun m ↦ a (m * b ^ j))
    have h2 : ∏ n ∈ Finset.range (b ^ (K - j - 1)), a (b * (n + 1) * b ^ j) =
        ∏ m ∈ Finset.Icc 1 (b ^ (K - (j + 1))), a (m * b ^ (j + 1)) := by
      rw [show K - j - 1 = K - (j + 1) by omega, ← Finset.Ico_succ_right_eq_Icc,
        Order.succ_eq_add_one, Finset.prod_Ico_eq_prod_range]
      exact Finset.prod_congr rfl fun n _ ↦ by congr 1; rw [pow_succ']; ring
    rw [h1, h2]
  rw [Finset.prod_congr rfl hslice, Finset.prod_range_div'
    (fun j ↦ (∏ m ∈ Finset.Icc 1 (b ^ (K - j)), a (m * b ^ j)) ^ (q ^ j)) K]
  simp

/-- Exact multiplicative finite-block telescoping identity over `qBlockFinset b K` in a
`CommGroupWithZero` under `a m ≠ 0` for all `m ≥ 1`. -/
theorem prod_qBlockFinset_zpow₀ {G₀ : Type*} [CommGroupWithZero G₀]
    {b : ℕ} (hb : 1 ≤ b) (K : ℕ) (q : ℤ) (a : ℕ → G₀) (ha : ∀ m, 1 ≤ m → a m ≠ 0) :
    ∏ p ∈ qBlockFinset b K,
      ((∏ k ∈ Finset.Ico 1 b, a ((b * (p.2 + 1) - k) * b ^ p.1)) /
        a (b * (p.2 + 1) * b ^ p.1) ^ (q - 1)) ^ (q ^ p.1) =
      (∏ m ∈ Finset.Icc 1 (b ^ K), a m) / a (b ^ K) ^ (q ^ K) := by
  have hval := congrArg Units.val (prod_qBlockFinset_zpow hb K q (unitsSeq a ha))
  simp only [Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val, units_val_prod] at hval
  have hL : ∏ p ∈ qBlockFinset b K,
      ((∏ k ∈ Finset.Ico 1 b, a ((b * (p.2 + 1) - k) * b ^ p.1)) /
        a (b * (p.2 + 1) * b ^ p.1) ^ (q - 1)) ^ (q ^ p.1) =
      ∏ p ∈ qBlockFinset b K,
        ((∏ k ∈ Finset.Ico 1 b, (unitsSeq a ha ((b * (p.2 + 1) - k) * b ^ p.1) : G₀)) /
          (unitsSeq a ha (b * (p.2 + 1) * b ^ p.1) : G₀) ^ (q - 1)) ^ (q ^ p.1) := by
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    congr 2
    · exact Finset.prod_congr rfl fun k hk ↦ (unitsSeq_val a ha (base_c_pos p hk)).symm
    · rw [unitsSeq_val a ha (Nat.mul_pos (Nat.mul_pos hb (Nat.succ_pos _)) (Nat.pow_pos hb))]
  have hR : (∏ m ∈ Finset.Icc 1 (b ^ K), a m) / a (b ^ K) ^ (q ^ K) =
      (∏ m ∈ Finset.Icc 1 (b ^ K), (unitsSeq a ha m : G₀)) /
        (unitsSeq a ha (b ^ K) : G₀) ^ (q ^ K) := by
    congr 1
    · exact Finset.prod_congr rfl fun m hm ↦ (unitsSeq_val a ha (Finset.mem_Icc.mp hm).1).symm
    · rw [unitsSeq_val a ha (Nat.pow_pos hb)]
  rw [hL, hval, ← hR]

end QBlockTelescoping

end Papers.arxiv_2305_17585
