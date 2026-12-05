module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. P. Duggal, "On strict isometric and
   strict symmetric commuting $d$-tuples of Banach space operators", arXiv:2305.00898,
   https://arxiv.org/abs/2305.00898. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00898.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Product Strictness Criteria and Direct-Sum Examples for Operator Tuples

This module formalizes the second half of Section 3 of B. P. Duggal, *"On strict isometric and
strict symmetric commuting $d$-tuples of Banach space operators"* (`arXiv:2305.00898`), proving
Theorem 3.5, Remark 3.6 (both the product version and a disproof of the literal tensor-product
claim), and Theorem 3.7 (including a disproof of the literal typo in Equations (4)–(5), its sharp
repair, and the direct-sum examples) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_00898.isoDelta_tupleProd_eq_sum_nested`,
  `Papers.arxiv_2305_00898.isoDelta_tupleProd_top`,
  `Papers.arxiv_2305_00898.isMIsometric_tupleProd`: binomial decomposition for products of
  $m$-isometric tuples.
- `Papers.arxiv_2305_00898.theorem_3_5_i`, `Papers.arxiv_2305_00898.theorem_3_5_ii`,
  `Papers.arxiv_2305_00898.theorem_3_5_iii`,
  `Papers.arxiv_2305_00898.theorem_3_5_iii_concrete`: Theorem 3.5 on strictness of products of
  $m$-isometric commuting $d$-tuples.
- `Papers.arxiv_2305_00898.isStrictMIsometric_tupleTensor`,
  `Papers.arxiv_2305_00898.remark_3_6_product`,
  `Papers.arxiv_2305_00898.remark_3_6_tensor_counterexample`,
  `Papers.arxiv_2305_00898.remark_3_6_tensor_counterexample_concrete`: Remark 3.6 analysis.
- `Papers.arxiv_2305_00898.symDelta_tupleProd_eq_sum`,
  `Papers.arxiv_2305_00898.symDelta_tupleProd_top`,
  `Papers.arxiv_2305_00898.isMSymmetric_tupleProd`: binomial decomposition for products of
  $m$-symmetric tuples.
- `Papers.arxiv_2305_00898.theorem_3_7_i`,
  `Papers.arxiv_2305_00898.theorem_3_7_i_leftInvertible`,
  `Papers.arxiv_2305_00898.theorem_3_7_eq_4_5_counterexample`,
  `Papers.arxiv_2305_00898.theorem_3_7_ii`,
  `Papers.arxiv_2305_00898.theorem_3_7_iii`,
  `Papers.arxiv_2305_00898.theorem_3_7_iii_concrete`: Theorem 3.7 on strictness of products of
  $m$-symmetric commuting $d$-tuples.
-/

public section

namespace Papers.arxiv_2305_00898

open scoped TensorProduct
open Finset

/-! ### Private Algebraic and Operator Helpers -/

private lemma nsmul_ne_zero_iff {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]
    {n : ℕ} (hn : n ≠ 0) (x : 𝒜) : n • x ≠ 0 ↔ x ≠ 0 := by
  rw [← Nat.cast_smul_eq_nsmul ℂ n x, smul_ne_zero_iff]
  exact ⟨fun h => h.2, fun hx => ⟨Nat.cast_ne_zero.mpr hn, hx⟩⟩

private lemma isoStep_eq {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] {d : ℕ} (A B : Fin d → 𝒜) :
    isoStep A B = 1 - elemOp A B := by
  ext X; simp [isoStep_apply]

private lemma symStep_eq {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] {d : ℕ} (A B : Fin d → 𝒜) :
    symStep A B = tupleLeftMul A - tupleRightMul B := by
  ext X; simp [symStep_apply]

private lemma prodMap_one_one {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] :
    (1 : BanachOp X).prodMap (1 : BanachOp Y) = (1 : BanachOp (X × Y)) := by
  ext p <;> rfl

private lemma prodMap_zero_zero {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] :
    (0 : BanachOp X).prodMap (0 : BanachOp Y) = (0 : BanachOp (X × Y)) := by
  ext p <;> rfl

private lemma prodMap_mul {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (S₁ : BanachOp X) (T₁ : BanachOp Y) (S₂ : BanachOp X) (T₂ : BanachOp Y) :
    (S₁.prodMap T₁) * (S₂.prodMap T₂) = (S₁ * S₂).prodMap (T₁ * T₂) := by
  ext p <;> rfl

private lemma prodMap_sub {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (S₁ : BanachOp X) (T₁ : BanachOp Y) (S₂ : BanachOp X) (T₂ : BanachOp Y) :
    (S₁.prodMap T₁) - (S₂.prodMap T₂) = (S₁ - S₂).prodMap (T₁ - T₂) := by
  ext p <;> rfl

private lemma prodMap_eq_zero_iff {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (S : BanachOp X) (T : BanachOp Y) : S.prodMap T = 0 ↔ S = 0 ∧ T = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext x
      simpa using congrArg (fun f : BanachOp (X × Y) => (f (x, 0)).1) h
    · ext y
      simpa using congrArg (fun f : BanachOp (X × Y) => (f (0, y)).2) h
  · rintro ⟨rfl, rfl⟩
    exact prodMap_zero_zero

private lemma ker_toSpanSingleton_eq_bot {E : Type*} [AddCommGroup E] [Module ℂ E]
    {w : E} (hw : w ≠ 0) :
    LinearMap.ker (LinearMap.toSpanSingleton ℂ E w) = ⊥ := by
  ext c
  simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, Submodule.mem_bot,
    smul_eq_zero]
  exact ⟨fun h => h.resolve_right hw, fun h => Or.inl h⟩

private lemma tmul_ne_zero_of_ne_zero {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {u : V} {v : W} (hu : u ≠ 0) (hv : v ≠ 0) :
    u ⊗ₜ[ℂ] v ≠ 0 := by
  obtain ⟨φ, hφ⟩ := (LinearMap.toSpanSingleton ℂ V u).exists_leftInverse_of_injective
    (ker_toSpanSingleton_eq_bot hu)
  obtain ⟨ψ, hψ⟩ := (LinearMap.toSpanSingleton ℂ W v).exists_leftInverse_of_injective
    (ker_toSpanSingleton_eq_bot hv)
  have hφu : φ u = 1 := by
    simpa [LinearMap.toSpanSingleton_apply] using LinearMap.congr_fun hφ (1 : ℂ)
  have hψv : ψ v = 1 := by
    simpa [LinearMap.toSpanSingleton_apply] using LinearMap.congr_fun hψ (1 : ℂ)
  intro hzero
  have hmap := congrArg (fun t => TensorProduct.lid ℂ ℂ (TensorProduct.map φ ψ t)) hzero
  simp only [map_zero, TensorProduct.map_tmul, hφu, hψv, TensorProduct.lid_tmul, smul_eq_mul,
    mul_one] at hmap
  exact one_ne_zero hmap

/-! ### Section 1: Theorem 3.5 — Product Strictness Criterion for $m$-Isometries -/

section Theorem35Alg

variable {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]

/-- If $[\mathbb{A}_1, \mathbb{A}_2] = [\mathbb{B}_1, \mathbb{B}_2] = 0$, then
$\triangle_{\mathbb{A}_1, \mathbb{B}_1}^{k_1}$ and
$\triangle_{\mathbb{A}_2, \mathbb{B}_2}^{k_2}$ commute. -/
lemma commute_isoDelta {d₁ d₂ : ℕ} {A₁ B₁ : Fin d₁ → 𝒜} {A₂ B₂ : Fin d₂ → 𝒜}
    (hA : TuplesCommute A₁ A₂) (hB : TuplesCommute B₁ B₂) (k₁ k₂ : ℕ) :
    Commute (isoDelta A₁ B₁ k₁) (isoDelta A₂ B₂ k₂) := by
  have hE : Commute (elemOp A₁ B₁) (elemOp A₂ B₂) := commute_elemOp hA hB
  have hstep : Commute (1 - elemOp A₁ B₁) (1 - elemOp A₂ B₂) :=
    (Commute.one_left _).sub_left ((Commute.one_right _).sub_right hE)
  rw [isoDelta_def, isoDelta_def]
  exact (hstep.pow_left k₁).pow_right k₂

private lemma isoStep_tupleProd {d : ℕ} {A₁ A₂ B₁ B₂ : Fin d → 𝒜}
    (hB : TuplesCommute B₁ B₂) :
    isoStep (tupleProd A₁ A₂) (tupleProd B₁ B₂) =
      isoStep A₁ B₁ + elemOp A₁ B₁ * isoStep A₂ B₂ := by
  ext X
  simp only [isoStep_apply, elemOp_tupleProd hB, LinearMap.add_apply, mul_apply_eq_comp]
  rw [map_sub]
  abel

private lemma commute_elemOp_isoDelta_other {d₁ d₂ : ℕ} {A₁ B₁ : Fin d₁ → 𝒜} {A₂ B₂ : Fin d₂ → 𝒜}
    (hA : TuplesCommute A₁ A₂) (hB : TuplesCommute B₁ B₂) (k : ℕ) :
    Commute (elemOp A₁ B₁) (isoDelta A₂ B₂ k) := by
  rw [isoDelta_def]
  exact ((Commute.one_right _).sub_right (commute_elemOp hA hB)).pow_right k

/-- Binomial expansion of $\triangle_{\mathbb{A}_1 \mathbb{A}_2, \mathbb{B}_1 \mathbb{B}_2}^k(X)$
when $[\mathbb{A}_1, \mathbb{A}_2] = [\mathbb{B}_1, \mathbb{B}_2] = 0$. -/
lemma isoDelta_tupleProd_eq_sum_nested {d : ℕ} {A₁ A₂ B₁ B₂ : Fin d → 𝒜}
    (hA : TuplesCommute A₁ A₂) (hB : TuplesCommute B₁ B₂) (k : ℕ) (X : 𝒜) :
    isoDelta (tupleProd A₁ A₂) (tupleProd B₁ B₂) k X =
      ∑ j ∈ range (k + 1),
        (k.choose j : ℕ) •
          isoDelta A₂ B₂ (k - j) (((elemOp A₁ B₁) ^ (k - j)) (isoDelta A₁ B₁ j X)) := by
  have h12 : Commute (isoStep A₁ B₁) (isoStep A₂ B₂) := by
    rw [isoStep_eq, isoStep_eq]; simpa only [isoDelta_one] using commute_isoDelta hA hB 1 1
  have hE1 : Commute (elemOp A₁ B₁) (isoStep A₁ B₁) := by
    rw [isoStep_eq]; simpa only [isoDelta_one] using commute_elemOp_isoDelta A₁ B₁ 1
  have hE2 : Commute (elemOp A₁ B₁) (isoStep A₂ B₂) := by
    rw [isoStep_eq]
    simpa only [isoDelta_one] using commute_elemOp_isoDelta_other hA hB 1
  have hcomm : Commute (isoStep A₁ B₁) (elemOp A₁ B₁ * isoStep A₂ B₂) :=
    hE1.symm.mul_right h12
  have hpow : isoDelta (tupleProd A₁ A₂) (tupleProd B₁ B₂) k =
      ∑ j ∈ range (k + 1),
        (k.choose j : ℕ) •
          (isoDelta A₂ B₂ (k - j) * ((elemOp A₁ B₁) ^ (k - j) * isoDelta A₁ B₁ j)) := by
    rw [isoDelta_def, ← isoStep_eq, isoStep_tupleProd hB, hcomm.add_pow]
    refine sum_congr rfl fun j _ => ?_
    rw [← nsmul_eq_mul', hE2.mul_pow, isoStep_eq, isoStep_eq, ← isoDelta_def, ← isoDelta_def]
    congr 1
    have hEj : Commute (isoDelta A₁ B₁ j) ((elemOp A₁ B₁) ^ (k - j)) :=
      (commute_elemOp_isoDelta A₁ B₁ j).symm.pow_right (k - j)
    have hDj : Commute (isoDelta A₁ B₁ j) (isoDelta A₂ B₂ (k - j)) :=
      commute_isoDelta hA hB j (k - j)
    have hE2k : Commute ((elemOp A₁ B₁) ^ (k - j)) (isoDelta A₂ B₂ (k - j)) :=
      (commute_elemOp_isoDelta_other hA hB (k - j)).pow_left (k - j)
    rw [← mul_assoc, hEj.eq, mul_assoc, hDj.eq, ← mul_assoc, hE2k.eq, mul_assoc]
  rw [hpow, LinearMap.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  simp [mul_apply_eq_comp]

private lemma isoDelta_tupleProd_term_zero {d m₁ m₂ k j : ℕ} {A₁ A₂ B₁ B₂ : Fin d → 𝒜}
    (hA : TuplesCommute A₁ A₂) (hB : TuplesCommute B₁ B₂)
    (h₁ : IsMIsometric m₁ A₁ B₁) (h₂ : IsMIsometric m₂ A₂ B₂)
    (hcase : m₁ ≤ j ∨ m₂ ≤ k - j) :
    isoDelta A₂ B₂ (k - j) (((elemOp A₁ B₁) ^ (k - j)) (isoDelta A₁ B₁ j 1)) = 0 := by
  rcases hcase with hjm₁ | hsub
  · rw [isoDelta_eq_zero_of_le ((isMIsometric_iff _ _ _).mp h₁) hjm₁, map_zero, map_zero]
  · have hcomm : Commute (isoDelta A₂ B₂ (k - j))
        ((elemOp A₁ B₁) ^ (k - j) * isoDelta A₁ B₁ j) :=
      ((commute_elemOp_isoDelta_other hA hB (k - j)).symm.pow_right _).mul_right
        (commute_isoDelta hA hB j (k - j)).symm
    change (isoDelta A₂ B₂ (k - j) * ((elemOp A₁ B₁) ^ (k - j) * isoDelta A₁ B₁ j)) 1 = 0
    rw [hcomm.eq, mul_apply_eq_comp,
      isoDelta_eq_zero_of_le ((isMIsometric_iff _ _ _).mp h₂) hsub, map_zero]

/-- If $(\mathbb{A}_1, \mathbb{B}_1)$ is $m_1$-isometric, $(\mathbb{A}_2, \mathbb{B}_2)$ is
$m_2$-isometric, and $[\mathbb{A}_1, \mathbb{A}_2] = [\mathbb{B}_1, \mathbb{B}_2] = 0$, then
$(\mathbb{A}_1 \mathbb{A}_2, \mathbb{B}_1 \mathbb{B}_2)$ is $(m_1 + m_2 - 1)$-isometric. -/
lemma isMIsometric_tupleProd {d m₁ m₂ : ℕ} {A₁ A₂ B₁ B₂ : Fin d → 𝒜}
    (hA : TuplesCommute A₁ A₂) (hB : TuplesCommute B₁ B₂)
    (h₁ : IsMIsometric m₁ A₁ B₁) (h₂ : IsMIsometric m₂ A₂ B₂) :
    IsMIsometric (m₁ + m₂ - 1) (tupleProd A₁ A₂) (tupleProd B₁ B₂) := by
  rw [isMIsometric_iff, isoDelta_tupleProd_eq_sum_nested hA hB]
  refine sum_eq_zero fun j hj => ?_
  rw [mem_range] at hj
  rw [isoDelta_tupleProd_term_zero hA hB h₁ h₂ (by omega), smul_zero]

/-- Exact top-order identity in the proof of Theorem 3.5(i):
$\triangle_{\mathbb{A}_1 \mathbb{A}_2, \mathbb{B}_1 \mathbb{B}_2}^{m_1 + m_2 - 2}(I) =
\binom{m_1 + m_2 - 2}{m_1 - 1}
\triangle_{\mathbb{A}_2, \mathbb{B}_2}^{m_2 - 1}
(\triangle_{\mathbb{A}_1, \mathbb{B}_1}^{m_1 - 1}(I))$. -/
lemma isoDelta_tupleProd_top {d m₁ m₂ : ℕ} {A₁ A₂ B₁ B₂ : Fin d → 𝒜}
    (hA : TuplesCommute A₁ A₂) (hB : TuplesCommute B₁ B₂)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (h₁ : IsMIsometric m₁ A₁ B₁) (h₂ : IsMIsometric m₂ A₂ B₂) :
    isoDelta (tupleProd A₁ A₂) (tupleProd B₁ B₂) (m₁ + m₂ - 2) 1 =
      ((m₁ + m₂ - 2).choose (m₁ - 1) : ℕ) •
        isoDelta A₂ B₂ (m₂ - 1) (isoDelta A₁ B₁ (m₁ - 1) 1) := by
  rw [isoDelta_tupleProd_eq_sum_nested hA hB]
  have hmem : m₁ - 1 ∈ range (m₁ + m₂ - 2 + 1) := by rw [mem_range]; omega
  rw [sum_eq_single (m₁ - 1)]
  · have hsub : m₁ + m₂ - 2 - (m₁ - 1) = m₂ - 1 := by omega
    have h1' : isoDelta A₁ B₁ ((m₁ - 1) + 1) 1 = 0 := by
      have hm1eq : m₁ - 1 + 1 = m₁ := by omega
      rw [hm1eq]
      exact (isMIsometric_iff _ _ _).mp h₁
    rw [hsub, elemOp_pow_isoDelta_eq h1' (m₂ - 1)]
  · intro j hj hne
    rw [mem_range] at hj
    rw [isoDelta_tupleProd_term_zero hA hB h₁ h₂ (by omega), smul_zero]
  · exact fun hnot => absurd hmem hnot

/-- Algebraic form of Theorem 3.5(i) for any $\mathbb{C}$-algebra $\mathcal{A}$. -/
theorem theorem_3_5_i_alg {d m₁ m₂ : ℕ} {A₁ A₂ B₁ B₂ : Fin d → 𝒜}
    (hA : TuplesCommute A₁ A₂) (hB : TuplesCommute B₁ B₂)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (h₁ : IsMIsometric m₁ A₁ B₁) (h₂ : IsMIsometric m₂ A₂ B₂) :
    isoDelta A₁ B₁ (m₁ - 1) (isoDelta A₂ B₂ (m₂ - 1) 1) =
      isoDelta A₂ B₂ (m₂ - 1) (isoDelta A₁ B₁ (m₁ - 1) 1) ∧
    (IsStrictMIsometric (m₁ + m₂ - 1) (tupleProd A₁ A₂) (tupleProd B₁ B₂) ↔
      isoDelta A₁ B₁ (m₁ - 1) (isoDelta A₂ B₂ (m₂ - 1) 1) ≠ 0) := by
  have heq : isoDelta A₁ B₁ (m₁ - 1) (isoDelta A₂ B₂ (m₂ - 1) 1) =
      isoDelta A₂ B₂ (m₂ - 1) (isoDelta A₁ B₁ (m₁ - 1) 1) := by
    change (isoDelta A₁ B₁ (m₁ - 1) * isoDelta A₂ B₂ (m₂ - 1)) 1 =
      (isoDelta A₂ B₂ (m₂ - 1) * isoDelta A₁ B₁ (m₁ - 1)) 1
    rw [(commute_isoDelta hA hB (m₁ - 1) (m₂ - 1)).eq]
  refine ⟨heq, ?_⟩
  have hpos : 1 ≤ m₁ + m₂ - 1 := by omega
  have hiso : isoDelta (tupleProd A₁ A₂) (tupleProd B₁ B₂) (m₁ + m₂ - 1) 1 = 0 :=
    (isMIsometric_iff _ _ _).mp (isMIsometric_tupleProd hA hB h₁ h₂)
  have hsub : m₁ + m₂ - 1 - 1 = m₁ + m₂ - 2 := by omega
  have hchoose : (m₁ + m₂ - 2).choose (m₁ - 1) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  rw [isStrictMIsometric_iff, hsub, isoDelta_tupleProd_top hA hB hm₁ hm₂ h₁ h₂,
    nsmul_ne_zero_iff hchoose, heq]
  exact ⟨fun h => h.2.2, fun h => ⟨hpos, hiso, h⟩⟩

/-- Algebraic form of Theorem 3.5(ii) for any $\mathbb{C}$-algebra $\mathcal{A}$. -/
theorem theorem_3_5_ii_alg {d m₁ m₂ : ℕ} {A₁ A₂ B₁ B₂ : Fin d → 𝒜}
    (hA : TuplesCommute A₁ A₂) (hB : TuplesCommute B₁ B₂)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (h₁ : IsMIsometric m₁ A₁ B₁) (h₂ : IsMIsometric m₂ A₂ B₂)
    (hstrict : IsStrictMIsometric (m₁ + m₂ - 1) (tupleProd A₁ A₂) (tupleProd B₁ B₂)) :
    IsStrictMIsometric m₁ A₁ B₁ ∧ IsStrictMIsometric m₂ A₂ B₂ := by
  obtain ⟨heq, hiff⟩ := theorem_3_5_i_alg hA hB hm₁ hm₂ h₁ h₂
  have hne : isoDelta A₁ B₁ (m₁ - 1) (isoDelta A₂ B₂ (m₂ - 1) 1) ≠ 0 := hiff.mp hstrict
  rw [isStrictMIsometric_iff, isStrictMIsometric_iff]
  refine ⟨⟨hm₁, (isMIsometric_iff _ _ _).mp h₁, ?_⟩, ⟨hm₂, (isMIsometric_iff _ _ _).mp h₂, ?_⟩⟩
  · intro h0; rw [heq, h0, map_zero] at hne; exact hne rfl
  · intro h0; rw [h0, map_zero] at hne; exact hne rfl

end Theorem35Alg

/-- Theorem 3.5(i) for Banach space operator tuples. -/
theorem theorem_3_5_i {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {d m₁ m₂ : ℕ} {A₁ A₂ B₁ B₂ : Fin d → BanachOp X}
    (hA : TuplesCommute A₁ A₂) (hB : TuplesCommute B₁ B₂)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (h₁ : IsMIsometric m₁ A₁ B₁) (h₂ : IsMIsometric m₂ A₂ B₂) :
    isoDelta A₁ B₁ (m₁ - 1) (isoDelta A₂ B₂ (m₂ - 1) 1) =
      isoDelta A₂ B₂ (m₂ - 1) (isoDelta A₁ B₁ (m₁ - 1) 1) ∧
    (IsStrictMIsometric (m₁ + m₂ - 1) (tupleProd A₁ A₂) (tupleProd B₁ B₂) ↔
      isoDelta A₁ B₁ (m₁ - 1) (isoDelta A₂ B₂ (m₂ - 1) 1) ≠ 0) :=
  theorem_3_5_i_alg hA hB hm₁ hm₂ h₁ h₂

/-- Theorem 3.5(ii) for Banach space operator tuples. -/
theorem theorem_3_5_ii {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {d m₁ m₂ : ℕ} {A₁ A₂ B₁ B₂ : Fin d → BanachOp X}
    (hA : TuplesCommute A₁ A₂) (hB : TuplesCommute B₁ B₂)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (h₁ : IsMIsometric m₁ A₁ B₁) (h₂ : IsMIsometric m₂ A₂ B₂)
    (hstrict : IsStrictMIsometric (m₁ + m₂ - 1) (tupleProd A₁ A₂) (tupleProd B₁ B₂)) :
    IsStrictMIsometric m₁ A₁ B₁ ∧ IsStrictMIsometric m₂ A₂ B₂ :=
  theorem_3_5_ii_alg hA hB hm₁ hm₂ h₁ h₂ hstrict

/-! ### Section 2: Theorem 3.5(iii) — Direct-Sum Example and Concrete Instantiation -/

section Theorem35Example

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- First direct-sum $d$-tuple $\mathbb{A}_1 = \frac{1}{\sqrt{d}}(A \oplus I, \dots, A \oplus I)$
for Theorem 3.5(iii). -/
noncomputable def isoExA₁ (d : ℕ) (A : BanachOp X) : Fin d → BanachOp (X × X) :=
  fun _ => ((Real.sqrt (d : ℝ) : ℂ)⁻¹) • (A.prodMap (1 : BanachOp X))

@[simp]
lemma isoExA₁_apply (d : ℕ) (A : BanachOp X) (i : Fin d) :
    isoExA₁ d A i = ((Real.sqrt (d : ℝ) : ℂ)⁻¹) • (A.prodMap (1 : BanachOp X)) := by rfl

/-- Second direct-sum $d$-tuple $\mathbb{A}_2 = \frac{1}{\sqrt{d}}(I \oplus A, \dots, I \oplus A)$
for Theorem 3.5(iii). -/
noncomputable def isoExA₂ (d : ℕ) (A : BanachOp X) : Fin d → BanachOp (X × X) :=
  fun _ => ((Real.sqrt (d : ℝ) : ℂ)⁻¹) • ((1 : BanachOp X).prodMap A)

@[simp]
lemma isoExA₂_apply (d : ℕ) (A : BanachOp X) (i : Fin d) :
    isoExA₂ d A i = ((Real.sqrt (d : ℝ) : ℂ)⁻¹) • ((1 : BanachOp X).prodMap A) := by rfl

/-- First direct-sum $d$-tuple $\mathbb{B}_1 = \frac{1}{\sqrt{d}}(B \oplus I, \dots, B \oplus I)$
for Theorem 3.5(iii). -/
noncomputable def isoExB₁ (d : ℕ) (B : BanachOp X) : Fin d → BanachOp (X × X) :=
  fun _ => ((Real.sqrt (d : ℝ) : ℂ)⁻¹) • (B.prodMap (1 : BanachOp X))

@[simp]
lemma isoExB₁_apply (d : ℕ) (B : BanachOp X) (i : Fin d) :
    isoExB₁ d B i = ((Real.sqrt (d : ℝ) : ℂ)⁻¹) • (B.prodMap (1 : BanachOp X)) := by rfl

/-- Second direct-sum $d$-tuple $\mathbb{B}_2 = \frac{1}{\sqrt{d}}(I \oplus B, \dots, I \oplus B)$
for Theorem 3.5(iii). -/
noncomputable def isoExB₂ (d : ℕ) (B : BanachOp X) : Fin d → BanachOp (X × X) :=
  fun _ => ((Real.sqrt (d : ℝ) : ℂ)⁻¹) • ((1 : BanachOp X).prodMap B)

@[simp]
lemma isoExB₂_apply (d : ℕ) (B : BanachOp X) (i : Fin d) :
    isoExB₂ d B i = ((Real.sqrt (d : ℝ) : ℂ)⁻¹) • ((1 : BanachOp X).prodMap B) := by rfl

private lemma inv_sqrt_mul_inv_sqrt {d : ℕ} :
    ((Real.sqrt (d : ℝ) : ℂ)⁻¹) * ((Real.sqrt (d : ℝ) : ℂ)⁻¹) = ((d : ℂ)⁻¹) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d),
    Complex.ofReal_natCast]

private lemma isoDelta_prodMap_of_elemOp {n : ℕ} {F G : Fin n → BanachOp (X × X)}
    {A₁' A₂' B₁' B₂' : BanachOp X}
    (helem : ∀ U V : BanachOp X,
      elemOp F G (U.prodMap V) = (A₁' * U * B₁').prodMap (A₂' * V * B₂')) (k : ℕ) :
    isoDelta F G k 1 =
      (isoDelta (fun _ : Fin 1 => A₁') (fun _ : Fin 1 => B₁') k 1).prodMap
        (isoDelta (fun _ : Fin 1 => A₂') (fun _ : Fin 1 => B₂') k 1) := by
  induction k with
  | zero => simp [prodMap_one_one]
  | succ k ih =>
    rw [isoDelta_succ, mul_apply_eq_comp, ih, isoStep_apply, helem, prodMap_sub,
      isoDelta_succ, mul_apply_eq_comp, isoStep_apply,
      isoDelta_succ, mul_apply_eq_comp, isoStep_apply]
    simp only [elemOp_apply, Finset.univ_unique, Finset.sum_singleton]

private lemma isoDelta_fin_one_one_eq_zero {k : ℕ} (hk : 1 ≤ k) :
    isoDelta (fun _ : Fin 1 => (1 : BanachOp X)) (fun _ : Fin 1 => (1 : BanachOp X)) k 1 = 0 := by
  have h1 : isoDelta (fun _ : Fin 1 => (1 : BanachOp X))
      (fun _ : Fin 1 => (1 : BanachOp X)) 1 1 = 0 := by
    simp [isoDelta_one, elemOp_apply]
  exact isoDelta_eq_zero_of_le h1 hk

private lemma elemOp_const_prodMap {n : ℕ} (c : ℂ) (hn : (n : ℂ) * (c * c) = 1)
    (A₁' A₂' B₁' B₂' U V : BanachOp X) :
    elemOp (fun _ : Fin n => c • (A₁'.prodMap A₂'))
        (fun _ : Fin n => c • (B₁'.prodMap B₂')) (U.prodMap V) =
      (A₁' * U * B₁').prodMap (A₂' * V * B₂') := by
  rw [elemOp_apply]
  have hterm :
      (c • (A₁'.prodMap A₂')) * (U.prodMap V) * (c • (B₁'.prodMap B₂')) =
        (c * c) • ((A₁' * U * B₁').prodMap (A₂' * V * B₂')) := by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, prodMap_mul]
  simp only [hterm, sum_const, card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ n, smul_smul, hn, one_smul]

/-- Theorem 3.5(iii) direct-sum construction: given any strict $m$-isometric single operator pair
$(A, B)$ with $m \ge 2$ and $d \ge 1$, the commuting $d$-tuples $(\mathbb{A}_1, \mathbb{B}_1)$ and
$(\mathbb{A}_2, \mathbb{B}_2)$ on $\mathcal{X} \times \mathcal{X}$ satisfy
$[\mathbb{A}_1, \mathbb{A}_2] = [\mathbb{B}_1, \mathbb{B}_2] = 0$, are both strict $m$-isometric,
and their product $(\mathbb{A}_1 \mathbb{A}_2, \mathbb{B}_1 \mathbb{B}_2)$ is strict $m$-isometric
and $(2m - 1)$-isometric, hence not strict $(2m - 1)$-isometric. -/
theorem theorem_3_5_iii {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) {A B : BanachOp X}
    (hAB : IsStrictMIsometric m (fun _ : Fin 1 => A) (fun _ : Fin 1 => B)) :
    IsCommutingTuple (isoExA₁ d A) ∧ IsCommutingTuple (isoExA₂ d A) ∧
    IsCommutingTuple (isoExB₁ d B) ∧ IsCommutingTuple (isoExB₂ d B) ∧
    TuplesCommute (isoExA₁ d A) (isoExA₂ d A) ∧
    TuplesCommute (isoExB₁ d B) (isoExB₂ d B) ∧
    IsStrictMIsometric m (isoExA₁ d A) (isoExB₁ d B) ∧
    IsStrictMIsometric m (isoExA₂ d A) (isoExB₂ d B) ∧
    IsStrictMIsometric m (tupleProd (isoExA₁ d A) (isoExA₂ d A))
      (tupleProd (isoExB₁ d B) (isoExB₂ d B)) ∧
    IsMIsometric (2 * m - 1) (tupleProd (isoExA₁ d A) (isoExA₂ d A))
      (tupleProd (isoExB₁ d B) (isoExB₂ d B)) ∧
    ¬ IsStrictMIsometric (2 * m - 1) (tupleProd (isoExA₁ d A) (isoExA₂ d A))
      (tupleProd (isoExB₁ d B) (isoExB₂ d B)) := by
  obtain ⟨hm1, hAB0, hAB1⟩ := (isStrictMIsometric_iff _ _ _).mp hAB
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsc : (d : ℂ) * (((Real.sqrt (d : ℝ) : ℂ)⁻¹) * ((Real.sqrt (d : ℝ) : ℂ)⁻¹)) = 1 := by
    rw [inv_sqrt_mul_inv_sqrt, mul_inv_cancel₀ hd0]
  have hAcomm : TuplesCommute (isoExA₁ d A) (isoExA₂ d A) := by
    rw [tuplesCommute_def]
    intro _ _
    rw [Commute, SemiconjBy]
    simp only [isoExA₁_apply, isoExA₂_apply, smul_mul_assoc, mul_smul_comm, prodMap_mul,
      one_mul, mul_one]
  have hBcomm : TuplesCommute (isoExB₁ d B) (isoExB₂ d B) := by
    rw [tuplesCommute_def]
    intro _ _
    rw [Commute, SemiconjBy]
    simp only [isoExB₁_apply, isoExB₂_apply, smul_mul_assoc, mul_smul_comm, prodMap_mul,
      one_mul, mul_one]
  have he1 : ∀ U V : BanachOp X,
      elemOp (isoExA₁ d A) (isoExB₁ d B) (U.prodMap V) =
        (A * U * B).prodMap ((1 : BanachOp X) * V * 1) := fun U V =>
    elemOp_const_prodMap _ hsc A 1 B 1 U V
  have he2 : ∀ U V : BanachOp X,
      elemOp (isoExA₂ d A) (isoExB₂ d B) (U.prodMap V) =
        ((1 : BanachOp X) * U * 1).prodMap (A * V * B) := fun U V =>
    elemOp_const_prodMap _ hsc 1 A 1 B U V
  have he12 : ∀ U V : BanachOp X,
      elemOp (tupleProd (isoExA₁ d A) (isoExA₂ d A))
          (tupleProd (isoExB₁ d B) (isoExB₂ d B)) (U.prodMap V) =
        (A * U * B).prodMap (A * V * B) := fun U V => by
    rw [elemOp_tupleProd hBcomm, mul_apply_eq_comp, he2, he1]
    simp only [one_mul, mul_one]
  have hS1 : IsStrictMIsometric m (isoExA₁ d A) (isoExB₁ d B) := by
    rw [isStrictMIsometric_iff]
    refine ⟨hm1, ?_, ?_⟩
    · rw [isoDelta_prodMap_of_elemOp he1, hAB0, isoDelta_fin_one_one_eq_zero hm1, prodMap_zero_zero]
    · rw [isoDelta_prodMap_of_elemOp he1, ne_eq, prodMap_eq_zero_iff]
      exact fun h => hAB1 h.1
  have hS2 : IsStrictMIsometric m (isoExA₂ d A) (isoExB₂ d B) := by
    rw [isStrictMIsometric_iff]
    refine ⟨hm1, ?_, ?_⟩
    · rw [isoDelta_prodMap_of_elemOp he2, hAB0, isoDelta_fin_one_one_eq_zero hm1, prodMap_zero_zero]
    · rw [isoDelta_prodMap_of_elemOp he2, ne_eq, prodMap_eq_zero_iff]
      exact fun h => hAB1 h.2
  have hSprod : IsStrictMIsometric m (tupleProd (isoExA₁ d A) (isoExA₂ d A))
      (tupleProd (isoExB₁ d B) (isoExB₂ d B)) := by
    rw [isStrictMIsometric_iff]
    refine ⟨hm1, ?_, ?_⟩
    · rw [isoDelta_prodMap_of_elemOp he12, hAB0, prodMap_zero_zero]
    · rw [isoDelta_prodMap_of_elemOp he12, ne_eq, prodMap_eq_zero_iff]
      exact fun h => hAB1 h.1
  have h2m : IsMIsometric (2 * m - 1) (tupleProd (isoExA₁ d A) (isoExA₂ d A))
      (tupleProd (isoExB₁ d B) (isoExB₂ d B)) :=
    hSprod.isMIsometric.mono (by omega)
  have hnot : ¬ IsStrictMIsometric (2 * m - 1) (tupleProd (isoExA₁ d A) (isoExA₂ d A))
      (tupleProd (isoExB₁ d B) (isoExB₂ d B)) := by
    intro hstrict
    exact ((isStrictMIsometric_iff _ _ _).mp hstrict).2.2
      (isoDelta_eq_zero_of_le ((isMIsometric_iff _ _ _).mp hSprod.isMIsometric) (by omega))
  refine ⟨(isCommutingTuple_def _).mpr fun _ _ => Commute.refl _,
    (isCommutingTuple_def _).mpr fun _ _ => Commute.refl _,
    (isCommutingTuple_def _).mpr fun _ _ => Commute.refl _,
    (isCommutingTuple_def _).mpr fun _ _ => Commute.refl _,
    hAcomm, hBcomm, hS1, hS2, hSprod, h2m, hnot⟩

end Theorem35Example

/-! ### Concrete Truncated Shift on $\ell^2(\mathbb{N}, \mathbb{C})$ -/

section ConcreteL2

/-- The complex Hilbert space $\ell^2(\mathbb{N}, \mathbb{C})$. -/
abbrev L2Seq : Type := lp (fun _ : ℕ => ℂ) 2

private noncomputable def coordEval (k : ℕ) : L2Seq →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun x => x k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun x => by
      change ‖x k‖ ≤ 1 * ‖x‖
      rw [one_mul]
      exact lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) x k)

private lemma coordEval_apply (k : ℕ) (x : L2Seq) : coordEval k x = x k := rfl

/-- Truncated backward shift on $\ell^2(\mathbb{N}, \mathbb{C})$ supported on the first $m - 1$
coordinates: $(N_m x)_k = x_{k+1}$ for $k < m - 1$ and $0$ otherwise. -/
noncomputable def truncShift (m : ℕ) : BanachOp L2Seq :=
  ∑ k ∈ range (m - 1), (coordEval (k + 1)).smulRight (lp.single 2 k (1 : ℂ))

private lemma lp_sum_apply {ι : Type*} (s : Finset ι) (f : ι → L2Seq) (i : ℕ) :
    (∑ k ∈ s, f k) i = ∑ k ∈ s, f k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]

@[simp]
lemma truncShift_apply (m : ℕ) (x : L2Seq) (i : ℕ) :
    truncShift m x i = if i < m - 1 then x (i + 1) else 0 := by
  rw [truncShift, sum_apply, lp_sum_apply]
  split_ifs with hi
  · rw [sum_eq_single i]
    · simp [coordEval_apply]
    · intro k _ hki
      simp [lp.single_apply, Ne.symm hki]
    · exact fun hnot => absurd (mem_range.mpr hi) hnot
  · refine sum_eq_zero fun k hk => ?_
    have hki : i ≠ k := by rw [mem_range] at hk; omega
    simp [lp.single_apply, hki]

private lemma truncShift_pow_apply (m : ℕ) {t : ℕ} (ht : 1 ≤ t) (x : L2Seq) (i : ℕ) :
    ((truncShift m) ^ t) x i = if i + t < m then x (i + t) else 0 := by
  induction t generalizing i with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero =>
      rw [pow_one, truncShift_apply]
      split_ifs <;> first | rfl | omega
    | succ t =>
      rw [pow_succ', mul_apply_eq_comp, truncShift_apply, ih (by omega)]
      split_ifs with h1 h2 h3
      · exact congrArg x (by omega)
      · omega
      · omega
      · rfl
      · omega
      · rfl

/-- The truncated shift $N_m$ on $\ell^2(\mathbb{N}, \mathbb{C})$ satisfies $N_m^m = 0$ for
$m \ge 1$. -/
lemma truncShift_pow_eq_zero {m : ℕ} (hm : 1 ≤ m) :
    (truncShift m) ^ m = 0 := by
  ext x i
  rw [truncShift_pow_apply m hm]
  split_ifs with h
  · omega
  · rfl

/-- The truncated shift $N_m$ on $\ell^2(\mathbb{N}, \mathbb{C})$ satisfies $N_m^{m - 1} \ne 0$
for $m \ge 2$. -/
lemma truncShift_pow_pred_ne_zero {m : ℕ} (hm : 2 ≤ m) :
    (truncShift m) ^ (m - 1) ≠ 0 := by
  intro hzero
  have hval := congrArg (fun T : BanachOp L2Seq => T (lp.single 2 (m - 1) (1 : ℂ)) 0) hzero
  rw [truncShift_pow_apply m (by omega)] at hval
  have hlt : 0 + (m - 1) < m := by omega
  rw [ite_eq_left_iff.mpr (fun h => absurd hlt h), zero_add, lp.single_apply_self] at hval
  exact one_ne_zero hval

/-- For every $m \ge 2$, the pair $(1 + N_m, 1)$ on $\ell^2(\mathbb{N}, \mathbb{C})$ is strict
$m$-isometric. -/
lemma isStrictMIsometric_one_add_truncShift {m : ℕ} (hm : 2 ≤ m) :
    IsStrictMIsometric m
      (fun _ : Fin 1 => (1 : BanachOp L2Seq) + truncShift m)
      (fun _ : Fin 1 => (1 : BanachOp L2Seq)) := by
  have hstep : isoStep (fun _ : Fin 1 => (1 : BanachOp L2Seq) + truncShift m)
      (fun _ : Fin 1 => (1 : BanachOp L2Seq)) = -leftMul (truncShift m) := by
    ext X
    simp [isoStep_apply, elemOp_apply, add_mul]
  have hdelta : ∀ k : ℕ, isoDelta (fun _ : Fin 1 => (1 : BanachOp L2Seq) + truncShift m)
      (fun _ : Fin 1 => (1 : BanachOp L2Seq)) k 1 = (-1 : ℂ) ^ k • (truncShift m) ^ k := by
    intro k
    rw [isoDelta_def, ← isoStep_eq, hstep, ← neg_one_smul ℂ (leftMul (truncShift m)),
      smul_pow, leftMul_pow]
    simp
  rw [isStrictMIsometric_iff]
  refine ⟨by omega, ?_, ?_⟩
  · rw [hdelta, truncShift_pow_eq_zero (by omega), smul_zero]
  · rw [hdelta, smul_ne_zero_iff]
    exact ⟨pow_ne_zero _ (by norm_num), truncShift_pow_pred_ne_zero hm⟩

/-- Concrete parameter-free instantiation of Theorem 3.5(iii) on
$\ell^2(\mathbb{N}, \mathbb{C}) \times \ell^2(\mathbb{N}, \mathbb{C})$ for every $d \ge 1$ and
$m \ge 2$. -/
theorem theorem_3_5_iii_concrete {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) :
    ∃ A₁ A₂ B₁ B₂ : Fin d → BanachOp (L2Seq × L2Seq),
      IsCommutingTuple A₁ ∧ IsCommutingTuple A₂ ∧
      IsCommutingTuple B₁ ∧ IsCommutingTuple B₂ ∧
      TuplesCommute A₁ A₂ ∧ TuplesCommute B₁ B₂ ∧
      IsStrictMIsometric m A₁ B₁ ∧ IsStrictMIsometric m A₂ B₂ ∧
      IsMIsometric (2 * m - 1) (tupleProd A₁ A₂) (tupleProd B₁ B₂) ∧
      ¬ IsStrictMIsometric (2 * m - 1) (tupleProd A₁ A₂) (tupleProd B₁ B₂) := by
  have h := theorem_3_5_iii hd hm (isStrictMIsometric_one_add_truncShift hm)
  exact ⟨isoExA₁ d (1 + truncShift m), isoExA₂ d (1 + truncShift m),
    isoExB₁ d 1, isoExB₂ d 1,
    h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2⟩

end ConcreteL2

/-! ### Section 3: Remark 3.6 — Product vs. Tensor Product Strictness -/

section Remark36

variable {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]

/-- Left tensor embedding of a $d$-tuple:
$\mathbb{U} \otimes I = (U_1 \otimes 1, \dots, U_d \otimes 1)$. -/
def leftTensorTuple {d : ℕ} (U : Fin d → 𝒜) : Fin d → (𝒜 ⊗[ℂ] 𝒜) :=
  fun i => U i ⊗ₜ[ℂ] (1 : 𝒜)

@[simp]
lemma leftTensorTuple_apply {d : ℕ} (U : Fin d → 𝒜) (i : Fin d) :
    leftTensorTuple U i = U i ⊗ₜ[ℂ] (1 : 𝒜) := by rfl

/-- Right tensor embedding of a $d$-tuple:
$I \otimes \mathbb{U} = (1 \otimes U_1, \dots, 1 \otimes U_d)$. -/
def rightTensorTuple {d : ℕ} (U : Fin d → 𝒜) : Fin d → (𝒜 ⊗[ℂ] 𝒜) :=
  fun i => (1 : 𝒜) ⊗ₜ[ℂ] U i

@[simp]
lemma rightTensorTuple_apply {d : ℕ} (U : Fin d → 𝒜) (i : Fin d) :
    rightTensorTuple U i = (1 : 𝒜) ⊗ₜ[ℂ] U i := by rfl

private lemma isoDelta_leftTensorTuple_tmul {d : ℕ} (U V : Fin d → 𝒜) (k : ℕ) (X Y : 𝒜) :
    isoDelta (leftTensorTuple U) (leftTensorTuple V) k (X ⊗ₜ[ℂ] Y) =
      isoDelta U V k X ⊗ₜ[ℂ] Y := by
  induction k with
  | zero => simp
  | succ k ih =>
    have helem : elemOp (leftTensorTuple U) (leftTensorTuple V) (isoDelta U V k X ⊗ₜ[ℂ] Y) =
        elemOp U V (isoDelta U V k X) ⊗ₜ[ℂ] Y := by
      rw [elemOp_apply, elemOp_apply, TensorProduct.sum_tmul]
      refine sum_congr rfl fun i _ => ?_
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [isoDelta_succ, mul_apply_eq_comp, ih, isoStep_apply, helem,
      ← TensorProduct.sub_tmul, isoDelta_succ, mul_apply_eq_comp, isoStep_apply]

private lemma isoDelta_rightTensorTuple_tmul {d : ℕ} (U V : Fin d → 𝒜) (k : ℕ) (X Y : 𝒜) :
    isoDelta (rightTensorTuple U) (rightTensorTuple V) k (X ⊗ₜ[ℂ] Y) =
      X ⊗ₜ[ℂ] isoDelta U V k Y := by
  induction k with
  | zero => simp
  | succ k ih =>
    have helem : elemOp (rightTensorTuple U) (rightTensorTuple V) (X ⊗ₜ[ℂ] isoDelta U V k Y) =
        X ⊗ₜ[ℂ] elemOp U V (isoDelta U V k Y) := by
      rw [elemOp_apply, elemOp_apply, TensorProduct.tmul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [isoDelta_succ, mul_apply_eq_comp, ih, isoStep_apply, helem,
      ← TensorProduct.tmul_sub, isoDelta_succ, mul_apply_eq_comp, isoStep_apply]

private lemma isStrictMIsometric_leftTensorTuple {d m : ℕ} {U V : Fin d → 𝒜}
    (h : IsStrictMIsometric m U V) :
    IsStrictMIsometric m (leftTensorTuple U) (leftTensorTuple V) := by
  obtain ⟨hm, h0, hne⟩ := (isStrictMIsometric_iff _ _ _).mp h
  rw [isStrictMIsometric_iff]
  refine ⟨hm, ?_, ?_⟩
  · rw [Algebra.TensorProduct.one_def, isoDelta_leftTensorTuple_tmul, h0, TensorProduct.zero_tmul]
  · rw [Algebra.TensorProduct.one_def, isoDelta_leftTensorTuple_tmul]
    intro hz
    exact hne (by simpa using congrArg (LinearMap.mul' ℂ 𝒜) hz)

private lemma tupleProd_leftTensorTuple {d : ℕ} (U₁ U₂ : Fin d → 𝒜) :
    tupleProd (leftTensorTuple U₁) (leftTensorTuple U₂) =
      leftTensorTuple (tupleProd U₁ U₂) := by
  funext ik
  simp [tupleProd_apply, leftTensorTuple_apply, Algebra.TensorProduct.tmul_mul_tmul]

/-- The tensor product of a strict $m_1$-isometric $d$-tuple and a strict $m_2$-isometric
$d$-tuple over $\mathbb{C}$ is always strict $(m_1 + m_2 - 1)$-isometric. -/
theorem isStrictMIsometric_tupleTensor {d m₁ m₂ : ℕ} {P₁ P₂ Q₁ Q₂ : Fin d → 𝒜}
    (h₁ : IsStrictMIsometric m₁ P₁ Q₁) (h₂ : IsStrictMIsometric m₂ P₂ Q₂) :
    IsStrictMIsometric (m₁ + m₂ - 1) (tupleTensor P₁ P₂) (tupleTensor Q₁ Q₂) := by
  obtain ⟨hm₁, h₁0, h₁ne⟩ := (isStrictMIsometric_iff _ _ _).mp h₁
  obtain ⟨hm₂, h₂0, h₂ne⟩ := (isStrictMIsometric_iff _ _ _).mp h₂
  have hrew : ∀ U V : Fin d → 𝒜,
      tupleTensor U V = tupleProd (leftTensorTuple U) (rightTensorTuple V) := fun U V => by
    funext ik
    simp [tupleTensor_apply, tupleProd_apply, leftTensorTuple_apply, rightTensorTuple_apply,
      Algebra.TensorProduct.tmul_mul_tmul]
  have hcomm : ∀ U V : Fin d → 𝒜, TuplesCommute (leftTensorTuple U) (rightTensorTuple V) :=
    fun U V => (tuplesCommute_def _ _).mpr fun i j => by
      rw [Commute, SemiconjBy, leftTensorTuple_apply, rightTensorTuple_apply,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, mul_one, mul_one, one_mul]
  rw [hrew P₁ P₂, hrew Q₁ Q₂]
  have hL : IsMIsometric m₁ (leftTensorTuple P₁) (leftTensorTuple Q₁) := by
    rw [isMIsometric_iff, Algebra.TensorProduct.one_def, isoDelta_leftTensorTuple_tmul,
      h₁0, TensorProduct.zero_tmul]
  have hR : IsMIsometric m₂ (rightTensorTuple P₂) (rightTensorTuple Q₂) := by
    rw [isMIsometric_iff, Algebra.TensorProduct.one_def, isoDelta_rightTensorTuple_tmul,
      h₂0, TensorProduct.tmul_zero]
  rw [(theorem_3_5_i_alg (hcomm P₁ P₂) (hcomm Q₁ Q₂) hm₁ hm₂ hL hR).2]
  rw [Algebra.TensorProduct.one_def, isoDelta_rightTensorTuple_tmul, isoDelta_leftTensorTuple_tmul]
  exact tmul_ne_zero_of_ne_zero h₁ne h₂ne

/-- Remark 3.6 (product version): for $\mathbb{S}_i = \mathbb{A}_i \otimes I_2$ and
$\mathbb{T}_i = \mathbb{B}_i \otimes I_2$, the pairs $(\mathbb{S}_1, \mathbb{T}_1)$,
$(\mathbb{S}_2, \mathbb{T}_2)$, and the product
$(\mathbb{S}_1 \mathbb{S}_2, \mathbb{T}_1 \mathbb{T}_2)$ are all strict $m$-isometric. -/
theorem remark_3_6_product {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) {A B : BanachOp X}
    (hAB : IsStrictMIsometric m (fun _ : Fin 1 => A) (fun _ : Fin 1 => B)) :
    let S₁ : Fin d → TensorBanachOp (X × X) := leftTensorTuple (isoExA₁ d A)
    let S₂ : Fin d → TensorBanachOp (X × X) := leftTensorTuple (isoExA₂ d A)
    let T₁ : Fin d → TensorBanachOp (X × X) := leftTensorTuple (isoExB₁ d B)
    let T₂ : Fin d → TensorBanachOp (X × X) := leftTensorTuple (isoExB₂ d B)
    IsStrictMIsometric m S₁ T₁ ∧
    IsStrictMIsometric m S₂ T₂ ∧
    IsStrictMIsometric m (tupleProd S₁ S₂) (tupleProd T₁ T₂) := by
  have h := theorem_3_5_iii hd hm hAB
  refine ⟨isStrictMIsometric_leftTensorTuple h.2.2.2.2.2.2.1,
    isStrictMIsometric_leftTensorTuple h.2.2.2.2.2.2.2.1, ?_⟩
  rw [tupleProd_leftTensorTuple, tupleProd_leftTensorTuple]
  exact isStrictMIsometric_leftTensorTuple h.2.2.2.2.2.2.2.2.1

/-- Disproof of the literal tensor-product claim in Remark 3.6: for
$\mathbb{S}_i = \mathbb{A}_i \otimes I_2$ and $\mathbb{T}_i = \mathbb{B}_i \otimes I_2$ with
$m \ge 2$, the tensor product $(\mathbb{S}_1 \otimes \mathbb{S}_2, \mathbb{T}_1 \otimes
\mathbb{T}_2)$ is strict $(2m - 1)$-isometric, and therefore neither $m$-isometric nor strict
$m$-isometric. -/
theorem remark_3_6_tensor_counterexample {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) {A B : BanachOp X}
    (hAB : IsStrictMIsometric m (fun _ : Fin 1 => A) (fun _ : Fin 1 => B)) :
    let S₁ : Fin d → TensorBanachOp (X × X) := leftTensorTuple (isoExA₁ d A)
    let S₂ : Fin d → TensorBanachOp (X × X) := leftTensorTuple (isoExA₂ d A)
    let T₁ : Fin d → TensorBanachOp (X × X) := leftTensorTuple (isoExB₁ d B)
    let T₂ : Fin d → TensorBanachOp (X × X) := leftTensorTuple (isoExB₂ d B)
    IsStrictMIsometric (2 * m - 1) (tupleTensor S₁ S₂) (tupleTensor T₁ T₂) ∧
    ¬ IsMIsometric m (tupleTensor S₁ S₂) (tupleTensor T₁ T₂) ∧
    ¬ IsStrictMIsometric m (tupleTensor S₁ S₂) (tupleTensor T₁ T₂) := by
  dsimp only
  have hprod := remark_3_6_product hd hm hAB
  have hstrict : IsStrictMIsometric (2 * m - 1)
      (tupleTensor (leftTensorTuple (isoExA₁ d A)) (leftTensorTuple (isoExA₂ d A)))
      (tupleTensor (leftTensorTuple (isoExB₁ d B)) (leftTensorTuple (isoExB₂ d B))) := by
    have h2 : m + m - 1 = 2 * m - 1 := by omega
    rw [← h2]
    exact isStrictMIsometric_tupleTensor hprod.1 hprod.2.1
  have hnot_iso : ¬ IsMIsometric m
      (tupleTensor (leftTensorTuple (isoExA₁ d A)) (leftTensorTuple (isoExA₂ d A)))
      (tupleTensor (leftTensorTuple (isoExB₁ d B)) (leftTensorTuple (isoExB₂ d B))) := by
    intro hmiso
    exact ((isStrictMIsometric_iff _ _ _).mp hstrict).2.2
      (isoDelta_eq_zero_of_le ((isMIsometric_iff _ _ _).mp hmiso) (by omega))
  exact ⟨hstrict, hnot_iso, fun hs => hnot_iso hs.isMIsometric⟩

/-- Concrete instantiation on $\ell^2(\mathbb{N}, \mathbb{C})$ refuting the literal tensor-product
claim of Remark 3.6 for every $d \ge 1$ and $m \ge 2$. -/
theorem remark_3_6_tensor_counterexample_concrete {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) :
    let S₁ : Fin d → TensorBanachOp (L2Seq × L2Seq) :=
      leftTensorTuple (isoExA₁ d (1 + truncShift m))
    let S₂ : Fin d → TensorBanachOp (L2Seq × L2Seq) :=
      leftTensorTuple (isoExA₂ d (1 + truncShift m))
    let T₁ : Fin d → TensorBanachOp (L2Seq × L2Seq) :=
      leftTensorTuple (isoExB₁ d 1)
    let T₂ : Fin d → TensorBanachOp (L2Seq × L2Seq) :=
      leftTensorTuple (isoExB₂ d 1)
    IsStrictMIsometric m S₁ T₁ ∧
    IsStrictMIsometric m S₂ T₂ ∧
    IsStrictMIsometric (2 * m - 1) (tupleTensor S₁ S₂) (tupleTensor T₁ T₂) ∧
    ¬ IsStrictMIsometric m (tupleTensor S₁ S₂) (tupleTensor T₁ T₂) := by
  have hAB := isStrictMIsometric_one_add_truncShift hm
  have hp := remark_3_6_product hd hm hAB
  have ht := remark_3_6_tensor_counterexample hd hm hAB
  exact ⟨hp.1, hp.2.1, ht.1, ht.2.2⟩

end Remark36

/-! ### Section 4: Theorem 3.7 — Product Strictness Criterion for $m$-Symmetries -/

section Theorem37Alg

variable {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]

private lemma symStep_tupleProd {d : ℕ} (A₁ A₂ B₁ B₂ : Fin d → 𝒜) :
    symStep (tupleProd A₁ A₂) (tupleProd B₁ B₂) =
      tupleLeftMul A₁ * symStep A₂ B₂ + tupleRightMul B₂ * symStep A₁ B₁ := by
  ext X
  simp only [symStep_apply, tupleSum_tupleProd, LinearMap.add_apply, mul_apply_eq_comp,
    tupleLeftMul_apply, tupleRightMul_apply]
  noncomm_ring

private lemma commute_symDelta {d₁ d₂ : ℕ} {A₁ B₁ : Fin d₁ → 𝒜} {A₂ B₂ : Fin d₂ → 𝒜}
    (hA : TuplesCommute A₁ A₂) (hB : TuplesCommute B₁ B₂) (k₁ k₂ : ℕ) :
    Commute (symDelta A₁ B₁ k₁) (symDelta A₂ B₂ k₂) := by
  have hstep : Commute (tupleLeftMul A₁ - tupleRightMul B₁)
      (tupleLeftMul A₂ - tupleRightMul B₂) :=
    (hA.commute_tupleLeftMul.sub_right (commute_tupleLeftMul_tupleRightMul A₁ B₂)).sub_left
      ((commute_tupleLeftMul_tupleRightMul A₂ B₁).symm.sub_right hB.commute_tupleRightMul)
  rw [symDelta_def, symDelta_def]
  exact (hstep.pow_left k₁).pow_right k₂

private lemma commute_tupleLeftMul_symDelta_other {d₁ d₂ : ℕ} {A₁ : Fin d₁ → 𝒜}
    {A₂ B₂ : Fin d₂ → 𝒜} (hA : TuplesCommute A₁ A₂) (k : ℕ) :
    Commute (tupleLeftMul A₁) (symDelta A₂ B₂ k) := by
  rw [symDelta_def]
  exact (hA.commute_tupleLeftMul.sub_right (commute_tupleLeftMul_tupleRightMul A₁ B₂)).pow_right k

private lemma commute_tupleRightMul_symDelta_other {d₁ d₂ : ℕ} {A₁ B₁ : Fin d₁ → 𝒜}
    {B₂ : Fin d₂ → 𝒜} (hB : TuplesCommute B₁ B₂) (k : ℕ) :
    Commute (tupleRightMul B₂) (symDelta A₁ B₁ k) := by
  rw [symDelta_def]
  exact ((commute_tupleLeftMul_tupleRightMul A₁ B₂).symm.sub_right
    hB.symm.commute_tupleRightMul).pow_right k

private lemma commute_symProdFactors {d : ℕ} {A₁ A₂ B₁ B₂ : Fin d → 𝒜}
    (hA : TuplesCommute A₁ A₂) (hB : TuplesCommute B₁ B₂) (p q : ℕ) :
    Commute ((tupleLeftMul A₁) ^ p * symDelta A₂ B₂ p)
      ((tupleRightMul B₂) ^ q * symDelta A₁ B₁ q) := by
  have h1 : Commute ((tupleLeftMul A₁) ^ p) ((tupleRightMul B₂) ^ q) :=
    ((commute_tupleLeftMul_tupleRightMul A₁ B₂).pow_left _).pow_right _
  have h2 : Commute ((tupleLeftMul A₁) ^ p) (symDelta A₁ B₁ q) :=
    (commute_tupleLeftMul_symDelta A₁ B₁ q).pow_left _
  have h3 : Commute (symDelta A₂ B₂ p) ((tupleRightMul B₂) ^ q) :=
    (commute_tupleRightMul_symDelta A₂ B₂ p).symm.pow_right _
  have h4 : Commute (symDelta A₂ B₂ p) (symDelta A₁ B₁ q) :=
    (commute_symDelta hA hB q p).symm
  exact (h1.mul_right h2).mul_left (h3.mul_right h4)

/-- Binomial expansion of $\delta_{\mathbb{A}_1 \mathbb{A}_2, \mathbb{B}_1 \mathbb{B}_2}^k(X)$
when $[\mathbb{A}_1, \mathbb{A}_2] = [\mathbb{B}_1, \mathbb{B}_2] = 0$. -/
lemma symDelta_tupleProd_eq_sum {d : ℕ} {A₁ A₂ B₁ B₂ : Fin d → 𝒜}
    (hA : TuplesCommute A₁ A₂) (hB : TuplesCommute B₁ B₂) (k : ℕ) (X : 𝒜) :
    symDelta (tupleProd A₁ A₂) (tupleProd B₁ B₂) k X =
      ∑ j ∈ range (k + 1),
        (k.choose j : ℕ) •
          (((tupleLeftMul A₁) ^ (k - j) * symDelta A₂ B₂ (k - j))
            (((tupleRightMul B₂) ^ j * symDelta A₁ B₁ j) X)) := by
  have hL1D2 : Commute (tupleLeftMul A₁) (symStep A₂ B₂) := by
    rw [symStep_eq]; simpa only [symDelta_one] using commute_tupleLeftMul_symDelta_other hA 1
  have hR2D1 : Commute (tupleRightMul B₂) (symStep A₁ B₁) := by
    rw [symStep_eq]; simpa only [symDelta_one] using commute_tupleRightMul_symDelta_other hB 1
  have hcomm : Commute (tupleRightMul B₂ * symStep A₁ B₁)
      (tupleLeftMul A₁ * symStep A₂ B₂) := by
    have h := (commute_symProdFactors hA hB 1 1).symm
    simpa only [pow_one, symDelta_one, ← symStep_eq] using h
  have hpow : symDelta (tupleProd A₁ A₂) (tupleProd B₁ B₂) k =
      ∑ j ∈ range (k + 1),
        (k.choose j : ℕ) •
          (((tupleLeftMul A₁) ^ (k - j) * symDelta A₂ B₂ (k - j)) *
            ((tupleRightMul B₂) ^ j * symDelta A₁ B₁ j)) := by
    rw [symDelta_def, ← symStep_eq, symStep_tupleProd, add_comm, hcomm.add_pow]
    refine sum_congr rfl fun j _ => ?_
    rw [← nsmul_eq_mul']
    congr 1
    rw [((hcomm.pow_left j).pow_right (k - j)).eq, hL1D2.mul_pow, hR2D1.mul_pow,
      symStep_eq, symStep_eq, ← symDelta_def, ← symDelta_def]
  rw [hpow, LinearMap.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  simp [mul_apply_eq_comp]

private lemma symDelta_tupleProd_term_zero {d m₁ m₂ k j : ℕ} {A₁ A₂ B₁ B₂ : Fin d → 𝒜}
    (hA : TuplesCommute A₁ A₂) (hB : TuplesCommute B₁ B₂)
    (h₁ : IsMSymmetric m₁ A₁ B₁) (h₂ : IsMSymmetric m₂ A₂ B₂)
    (hcase : m₁ ≤ j ∨ m₂ ≤ k - j) :
    ((tupleLeftMul A₁) ^ (k - j) * symDelta A₂ B₂ (k - j))
      (((tupleRightMul B₂) ^ j * symDelta A₁ B₁ j) 1) = 0 := by
  rcases hcase with hjm₁ | hsub
  · rw [mul_apply_eq_comp, mul_apply_eq_comp,
      symDelta_eq_zero_of_le ((isMSymmetric_iff _ _ _).mp h₁) hjm₁,
      map_zero, map_zero, map_zero]
  · change (((tupleLeftMul A₁) ^ (k - j) * symDelta A₂ B₂ (k - j)) *
      ((tupleRightMul B₂) ^ j * symDelta A₁ B₁ j)) 1 = 0
    rw [(commute_symProdFactors hA hB (k - j) j).eq, mul_apply_eq_comp, mul_apply_eq_comp,
      mul_apply_eq_comp,
      symDelta_eq_zero_of_le ((isMSymmetric_iff _ _ _).mp h₂) hsub,
      map_zero, map_zero, map_zero]

/-- If $(\mathbb{A}_1, \mathbb{B}_1)$ is $m_1$-symmetric, $(\mathbb{A}_2, \mathbb{B}_2)$ is
$m_2$-symmetric, and $[\mathbb{A}_1, \mathbb{A}_2] = [\mathbb{B}_1, \mathbb{B}_2] = 0$, then
$(\mathbb{A}_1 \mathbb{A}_2, \mathbb{B}_1 \mathbb{B}_2)$ is $(m_1 + m_2 - 1)$-symmetric. -/
lemma isMSymmetric_tupleProd {d m₁ m₂ : ℕ} {A₁ A₂ B₁ B₂ : Fin d → 𝒜}
    (hA : TuplesCommute A₁ A₂) (hB : TuplesCommute B₁ B₂)
    (_hm₁ : 1 ≤ m₁) (_hm₂ : 1 ≤ m₂)
    (h₁ : IsMSymmetric m₁ A₁ B₁) (h₂ : IsMSymmetric m₂ A₂ B₂) :
    IsMSymmetric (m₁ + m₂ - 1) (tupleProd A₁ A₂) (tupleProd B₁ B₂) := by
  rw [isMSymmetric_iff, symDelta_tupleProd_eq_sum hA hB]
  refine sum_eq_zero fun j hj => ?_
  rw [mem_range] at hj
  rw [symDelta_tupleProd_term_zero hA hB h₁ h₂ (by omega), smul_zero]

/-- Exact top-order identity for the sharp repair of Theorem 3.7(i):
$\delta_{\mathbb{A}_1 \mathbb{A}_2, \mathbb{B}_1 \mathbb{B}_2}^{m_1 + m_2 - 2}(I) =
\binom{m_1 + m_2 - 2}{m_1 - 1}
(\mathbb{L}_{\mathbb{A}_1}^{m_2 - 1} \delta_{\mathbb{A}_2, \mathbb{B}_2}^{m_2 - 1})
(\mathbb{R}_{\mathbb{B}_2}^{m_1 - 1} \delta_{\mathbb{A}_1, \mathbb{B}_1}^{m_1 - 1})(I)$. -/
lemma symDelta_tupleProd_top {d m₁ m₂ : ℕ} {A₁ A₂ B₁ B₂ : Fin d → 𝒜}
    (hA : TuplesCommute A₁ A₂) (hB : TuplesCommute B₁ B₂)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (h₁ : IsMSymmetric m₁ A₁ B₁) (h₂ : IsMSymmetric m₂ A₂ B₂) :
    symDelta (tupleProd A₁ A₂) (tupleProd B₁ B₂) (m₁ + m₂ - 2) 1 =
      ((m₁ + m₂ - 2).choose (m₁ - 1) : ℕ) •
        (((tupleLeftMul A₁) ^ (m₂ - 1) * symDelta A₂ B₂ (m₂ - 1))
          (((tupleRightMul B₂) ^ (m₁ - 1) * symDelta A₁ B₁ (m₁ - 1)) 1)) := by
  rw [symDelta_tupleProd_eq_sum hA hB]
  have hmem : m₁ - 1 ∈ range (m₁ + m₂ - 2 + 1) := by rw [mem_range]; omega
  rw [sum_eq_single (m₁ - 1)]
  · have hsub : m₁ + m₂ - 2 - (m₁ - 1) = m₂ - 1 := by omega
    rw [hsub]
  · intro j hj hne
    rw [mem_range] at hj
    rw [symDelta_tupleProd_term_zero hA hB h₁ h₂ (by omega), smul_zero]
  · exact fun hnot => absurd hmem hnot

/-- Algebraic form of the sharply repaired Theorem 3.7(i), with
$\mathbb{R}_{\mathbb{B}_2}^{m_1 - 1}$ and $\mathbb{L}_{\mathbb{A}_1}^{m_2 - 1}$
correcting Equations (4)–(5). -/
theorem theorem_3_7_i_alg {d m₁ m₂ : ℕ} {A₁ A₂ B₁ B₂ : Fin d → 𝒜}
    (hA : TuplesCommute A₁ A₂) (hB : TuplesCommute B₁ B₂)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (h₁ : IsMSymmetric m₁ A₁ B₁) (h₂ : IsMSymmetric m₂ A₂ B₂) :
    ((tupleLeftMul A₁) ^ (m₂ - 1) * symDelta A₂ B₂ (m₂ - 1))
      (((tupleRightMul B₂) ^ (m₁ - 1) * symDelta A₁ B₁ (m₁ - 1)) 1) =
    ((tupleRightMul B₂) ^ (m₁ - 1) * symDelta A₁ B₁ (m₁ - 1))
      (((tupleLeftMul A₁) ^ (m₂ - 1) * symDelta A₂ B₂ (m₂ - 1)) 1) ∧
    (IsStrictMSymmetric (m₁ + m₂ - 1) (tupleProd A₁ A₂) (tupleProd B₁ B₂) ↔
      ((tupleLeftMul A₁) ^ (m₂ - 1) * symDelta A₂ B₂ (m₂ - 1))
        (((tupleRightMul B₂) ^ (m₁ - 1) * symDelta A₁ B₁ (m₁ - 1)) 1) ≠ 0) := by
  have heq :
      ((tupleLeftMul A₁) ^ (m₂ - 1) * symDelta A₂ B₂ (m₂ - 1))
        (((tupleRightMul B₂) ^ (m₁ - 1) * symDelta A₁ B₁ (m₁ - 1)) 1) =
      ((tupleRightMul B₂) ^ (m₁ - 1) * symDelta A₁ B₁ (m₁ - 1))
        (((tupleLeftMul A₁) ^ (m₂ - 1) * symDelta A₂ B₂ (m₂ - 1)) 1) := by
    change (((tupleLeftMul A₁) ^ (m₂ - 1) * symDelta A₂ B₂ (m₂ - 1)) *
      ((tupleRightMul B₂) ^ (m₁ - 1) * symDelta A₁ B₁ (m₁ - 1))) 1 =
      (((tupleRightMul B₂) ^ (m₁ - 1) * symDelta A₁ B₁ (m₁ - 1)) *
        ((tupleLeftMul A₁) ^ (m₂ - 1) * symDelta A₂ B₂ (m₂ - 1))) 1
    rw [(commute_symProdFactors hA hB (m₂ - 1) (m₁ - 1)).eq]
  refine ⟨heq, ?_⟩
  have hpos : 1 ≤ m₁ + m₂ - 1 := by omega
  have hsym : symDelta (tupleProd A₁ A₂) (tupleProd B₁ B₂) (m₁ + m₂ - 1) 1 = 0 :=
    (isMSymmetric_iff _ _ _).mp (isMSymmetric_tupleProd hA hB hm₁ hm₂ h₁ h₂)
  have hsub : m₁ + m₂ - 1 - 1 = m₁ + m₂ - 2 := by omega
  have hchoose : (m₁ + m₂ - 2).choose (m₁ - 1) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  rw [isStrictMSymmetric_iff, hsub, symDelta_tupleProd_top hA hB hm₁ hm₂ h₁ h₂,
    nsmul_ne_zero_iff hchoose]
  exact ⟨fun h => h.2.2, fun h => ⟨hpos, hsym, h⟩⟩

/-- Algebraic form of Theorem 3.7(ii) for any $\mathbb{C}$-algebra $\mathcal{A}$. -/
theorem theorem_3_7_ii_alg {d m₁ m₂ : ℕ} {A₁ A₂ B₁ B₂ : Fin d → 𝒜}
    (hA : TuplesCommute A₁ A₂) (hB : TuplesCommute B₁ B₂)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (h₁ : IsMSymmetric m₁ A₁ B₁) (h₂ : IsMSymmetric m₂ A₂ B₂)
    (hstrict : IsStrictMSymmetric (m₁ + m₂ - 1) (tupleProd A₁ A₂) (tupleProd B₁ B₂)) :
    IsStrictMSymmetric m₁ A₁ B₁ ∧ IsStrictMSymmetric m₂ A₂ B₂ := by
  obtain ⟨heq, hiff⟩ := theorem_3_7_i_alg hA hB hm₁ hm₂ h₁ h₂
  have hne : ((tupleLeftMul A₁) ^ (m₂ - 1) * symDelta A₂ B₂ (m₂ - 1))
      (((tupleRightMul B₂) ^ (m₁ - 1) * symDelta A₁ B₁ (m₁ - 1)) 1) ≠ 0 := hiff.mp hstrict
  rw [isStrictMSymmetric_iff, isStrictMSymmetric_iff]
  refine ⟨⟨hm₁, (isMSymmetric_iff _ _ _).mp h₁, ?_⟩, ⟨hm₂, (isMSymmetric_iff _ _ _).mp h₂, ?_⟩⟩
  · intro h0
    rw [mul_apply_eq_comp, mul_apply_eq_comp, h0, map_zero, map_zero, map_zero] at hne
    exact hne rfl
  · intro h0
    rw [heq, mul_apply_eq_comp, mul_apply_eq_comp, h0, map_zero, map_zero, map_zero] at hne
    exact hne rfl

end Theorem37Alg

/-- Theorem 3.7(i) (sharp repair) for Banach space operator tuples. -/
theorem theorem_3_7_i {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {d m₁ m₂ : ℕ} {A₁ A₂ B₁ B₂ : Fin d → BanachOp X}
    (hA : TuplesCommute A₁ A₂) (hB : TuplesCommute B₁ B₂)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (h₁ : IsMSymmetric m₁ A₁ B₁) (h₂ : IsMSymmetric m₂ A₂ B₂) :
    ((tupleLeftMul A₁) ^ (m₂ - 1) * symDelta A₂ B₂ (m₂ - 1))
      (((tupleRightMul B₂) ^ (m₁ - 1) * symDelta A₁ B₁ (m₁ - 1)) 1) =
    ((tupleRightMul B₂) ^ (m₁ - 1) * symDelta A₁ B₁ (m₁ - 1))
      (((tupleLeftMul A₁) ^ (m₂ - 1) * symDelta A₂ B₂ (m₂ - 1)) 1) ∧
    (IsStrictMSymmetric (m₁ + m₂ - 1) (tupleProd A₁ A₂) (tupleProd B₁ B₂) ↔
      ((tupleLeftMul A₁) ^ (m₂ - 1) * symDelta A₂ B₂ (m₂ - 1))
        (((tupleRightMul B₂) ^ (m₁ - 1) * symDelta A₁ B₁ (m₁ - 1)) 1) ≠ 0) :=
  theorem_3_7_i_alg hA hB hm₁ hm₂ h₁ h₂

/-- Simplified characterization under left invertibility of $\mathbb{A}_1$ and $\mathbb{A}_2$:
$(\mathbb{A}_1 \mathbb{A}_2, \mathbb{B}_1 \mathbb{B}_2)$ is strict $(m_1 + m_2 - 1)$-symmetric
if and only if
$\delta_{\mathbb{A}_1, \mathbb{B}_1}^{m_1 - 1}
(\delta_{\mathbb{A}_2, \mathbb{B}_2}^{m_2 - 1}(I)) \ne 0$. -/
theorem theorem_3_7_i_leftInvertible {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {d m₁ m₂ : ℕ} {A₁ A₂ B₁ B₂ : Fin d → BanachOp X}
    (hA : TuplesCommute A₁ A₂) (hB : TuplesCommute B₁ B₂)
    (hinv₁ : IsTupleLeftInvertible A₁) (hinv₂ : IsTupleLeftInvertible A₂)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (h₁ : IsMSymmetric m₁ A₁ B₁) (h₂ : IsMSymmetric m₂ A₂ B₂) :
    IsStrictMSymmetric (m₁ + m₂ - 1) (tupleProd A₁ A₂) (tupleProd B₁ B₂) ↔
      symDelta A₁ B₁ (m₁ - 1) (symDelta A₂ B₂ (m₂ - 1) 1) ≠ 0 := by
  obtain ⟨heq, hiff⟩ := theorem_3_7_i hA hB hm₁ hm₂ h₁ h₂
  rw [hiff, heq]
  have h2' : symDelta A₂ B₂ ((m₂ - 1) + 1) 1 = 0 := by
    have hm2eq : m₂ - 1 + 1 = m₂ := by omega
    rw [hm2eq]
    exact (isMSymmetric_iff _ _ _).mp h₂
  have hshift := (tupleLeftMul_pow_symDelta_eq_tupleRightMul_pow h2' (m₁ - 1)).symm
  have hL1R2 : Commute ((tupleRightMul B₂) ^ (m₁ - 1)) ((tupleLeftMul A₁) ^ (m₂ - 1)) :=
    ((commute_tupleLeftMul_tupleRightMul A₁ B₂).symm.pow_left _).pow_right _
  have hD1L1 : Commute (symDelta A₁ B₁ (m₁ - 1)) ((tupleLeftMul A₁) ^ (m₂ - 1)) :=
    (commute_tupleLeftMul_symDelta A₁ B₁ (m₁ - 1)).symm.pow_right _
  have hR2D1 : Commute ((tupleRightMul B₂) ^ (m₁ - 1)) (symDelta A₁ B₁ (m₁ - 1)) :=
    (commute_tupleRightMul_symDelta_other hB (m₁ - 1)).pow_left _
  have hL2D1 : Commute ((tupleLeftMul A₂) ^ (m₁ - 1)) (symDelta A₁ B₁ (m₁ - 1)) :=
    (commute_tupleLeftMul_symDelta_other hA.symm (m₁ - 1)).pow_left _
  have hrewrite :
      ((tupleRightMul B₂) ^ (m₁ - 1) * symDelta A₁ B₁ (m₁ - 1))
        (((tupleLeftMul A₁) ^ (m₂ - 1) * symDelta A₂ B₂ (m₂ - 1)) 1) =
      ((tupleLeftMul A₁) ^ (m₂ - 1))
        (((tupleLeftMul A₂) ^ (m₁ - 1))
          (symDelta A₁ B₁ (m₁ - 1) (symDelta A₂ B₂ (m₂ - 1) 1))) := by
    calc ((tupleRightMul B₂) ^ (m₁ - 1) * symDelta A₁ B₁ (m₁ - 1))
            (((tupleLeftMul A₁) ^ (m₂ - 1) * symDelta A₂ B₂ (m₂ - 1)) 1)
        = (((tupleRightMul B₂) ^ (m₁ - 1) * symDelta A₁ B₁ (m₁ - 1)) *
            (tupleLeftMul A₁) ^ (m₂ - 1)) (symDelta A₂ B₂ (m₂ - 1) 1) := by
          simp [mul_apply_eq_comp]
      _ = ((tupleLeftMul A₁) ^ (m₂ - 1) * (symDelta A₁ B₁ (m₁ - 1) *
            (tupleRightMul B₂) ^ (m₁ - 1))) (symDelta A₂ B₂ (m₂ - 1) 1) := by
          rw [mul_assoc, hD1L1.eq, ← mul_assoc, hL1R2.eq, mul_assoc, hR2D1.eq]
      _ = ((tupleLeftMul A₁) ^ (m₂ - 1))
            (symDelta A₁ B₁ (m₁ - 1)
              (((tupleLeftMul A₂) ^ (m₁ - 1)) (symDelta A₂ B₂ (m₂ - 1) 1))) := by
          simp only [mul_apply_eq_comp, hshift]
      _ = ((tupleLeftMul A₁) ^ (m₂ - 1))
            (((tupleLeftMul A₂) ^ (m₁ - 1))
              (symDelta A₁ B₁ (m₁ - 1) (symDelta A₂ B₂ (m₂ - 1) 1))) := by
          congr 1
          change (symDelta A₁ B₁ (m₁ - 1) * (tupleLeftMul A₂) ^ (m₁ - 1)) _ =
            ((tupleLeftMul A₂) ^ (m₁ - 1) * symDelta A₁ B₁ (m₁ - 1)) _
          rw [hL2D1.eq]
  rw [hrewrite]
  have hinj₁ := hinv₁.tupleLeftMul_pow_injective (m₂ - 1)
  have hinj₂ := hinv₂.tupleLeftMul_pow_injective (m₁ - 1)
  exact ⟨fun hne h0 => hne (by rw [h0, map_zero, map_zero]),
    fun hne h0 => hne (hinj₂ (hinj₁ (by simpa [map_zero] using h0)))⟩

/-- Theorem 3.7(ii) for Banach space operator tuples. -/
theorem theorem_3_7_ii {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {d m₁ m₂ : ℕ} {A₁ A₂ B₁ B₂ : Fin d → BanachOp X}
    (hA : TuplesCommute A₁ A₂) (hB : TuplesCommute B₁ B₂)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (h₁ : IsMSymmetric m₁ A₁ B₁) (h₂ : IsMSymmetric m₂ A₂ B₂)
    (hstrict : IsStrictMSymmetric (m₁ + m₂ - 1) (tupleProd A₁ A₂) (tupleProd B₁ B₂)) :
    IsStrictMSymmetric m₁ A₁ B₁ ∧ IsStrictMSymmetric m₂ A₂ B₂ :=
  theorem_3_7_ii_alg hA hB hm₁ hm₂ h₁ h₂ hstrict

/-! ### Counterexample to the Literal Equations (4)–(5) of Theorem 3.7(i) -/

section Theorem37Counterexample

private lemma prodMap_apply_pair (f g : BanachOp L2Seq) (p : L2Seq × L2Seq) :
    f.prodMap g p = (f p.1, g p.2) := rfl

private noncomputable def ceA2Block : BanachOp L2Seq :=
  1 + (coordEval 1).smulRight (lp.single 2 0 (1 : ℂ) : L2Seq)

private noncomputable def ceA2InvBlock : BanachOp L2Seq :=
  1 - (coordEval 1).smulRight (lp.single 2 0 (1 : ℂ) : L2Seq)

private noncomputable def ceB2Block : BanachOp L2Seq :=
  1 + (2 : ℂ) • (coordEval 1).smulRight (lp.single 2 0 (1 : ℂ) : L2Seq) +
    (coordEval 2).smulRight (lp.single 2 1 (1 : ℂ) : L2Seq)

private noncomputable def ceShift : BanachOp (L2Seq × L2Seq) :=
  ContinuousLinearMap.prod (ContinuousLinearMap.snd ℂ L2Seq L2Seq) 0

private lemma ceA2Block_apply (v : L2Seq) (i : ℕ) :
    ceA2Block v i = v i + if i = 0 then v 1 else 0 := by
  change (v + v 1 • (lp.single 2 0 (1 : ℂ) : L2Seq)) i = _
  rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply,
    Pi.single_apply]
  split_ifs <;> ring

private lemma ceA2InvBlock_apply (v : L2Seq) (i : ℕ) :
    ceA2InvBlock v i = v i - if i = 0 then v 1 else 0 := by
  change (v - v 1 • (lp.single 2 0 (1 : ℂ) : L2Seq)) i = _
  rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply,
    Pi.single_apply]
  split_ifs <;> ring

private lemma ceB2Block_apply (v : L2Seq) (i : ℕ) :
    ceB2Block v i =
      v i + (if i = 0 then 2 * v 1 else 0) + (if i = 1 then v 2 else 0) := by
  change (v + (2 : ℂ) • (v 1 • (lp.single 2 0 (1 : ℂ) : L2Seq)) +
    v 2 • (lp.single 2 1 (1 : ℂ) : L2Seq)) i = _
  rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_add, Pi.add_apply,
    lp.coeFn_smul, Pi.smul_apply, lp.coeFn_smul, Pi.smul_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
  split_ifs <;> ring

private lemma ceShift_apply (p : L2Seq × L2Seq) :
    ceShift p = (p.2, 0) := rfl

private lemma ceA2_inv_mul : ceA2InvBlock * ceA2Block = 1 := by
  ext v i
  rw [mul_apply_eq_comp, ceA2InvBlock_apply, ceA2Block_apply, ceA2Block_apply]
  simp only [one_apply_eq_self]
  split_ifs <;> first | contradiction | omega | ring

private lemma ceA2_sq_sub_two_mul_add_sq :
    ceA2Block * ceA2Block - (2 : ℂ) • (ceA2Block * ceB2Block) + ceB2Block * ceB2Block = 0 := by
  ext v i
  change ((ceA2Block (ceA2Block v) - (2 : ℂ) • ceA2Block (ceB2Block v)) +
    ceB2Block (ceB2Block v)) i = 0
  rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul]
  simp only [ceA2Block_apply, ceB2Block_apply]
  split_ifs <;> first | contradiction | omega | ring

/-- Disproof of the literal equality between Equations (4) and (5) in Theorem 3.7(i)
(where $\mathbb{R}_{\mathbb{A}_2}^{m_1 - 1}$ appears instead of
$\mathbb{R}_{\mathbb{B}_2}^{m_1 - 1}$): even for $d = 1$ and $m_1 = m_2 = 2$ on the
infinite-dimensional complex Banach space $\ell^2(\mathbb{N}, \mathbb{C}) \times
\ell^2(\mathbb{N}, \mathbb{C})$ with invertible $\mathbb{A}_1, \mathbb{A}_2$ and strict
$2$-symmetric factors, the two sides are unequal. -/
theorem theorem_3_7_eq_4_5_counterexample :
    ∃ A₁ A₂ B₁ B₂ : Fin 1 → BanachOp (L2Seq × L2Seq),
      IsCommutingTuple A₁ ∧ IsCommutingTuple A₂ ∧
      IsCommutingTuple B₁ ∧ IsCommutingTuple B₂ ∧
      TuplesCommute A₁ A₂ ∧ TuplesCommute B₁ B₂ ∧
      IsTupleLeftInvertible A₁ ∧ IsTupleLeftInvertible A₂ ∧
      IsStrictMSymmetric 2 A₁ B₁ ∧ IsStrictMSymmetric 2 A₂ B₂ ∧
      IsMSymmetric 3 (tupleProd A₁ A₂) (tupleProd B₁ B₂) ∧
      ((tupleLeftMul A₁) ^ 1 * symDelta A₂ B₂ 1)
        (((tupleRightMul A₂) ^ 1 * symDelta A₁ B₁ 1) 1) ≠
      ((tupleRightMul A₂) ^ 1 * symDelta A₁ B₁ 1)
        ((tupleLeftMul A₁ * symDelta A₂ B₂ 1) 1) := by
  let a₁ : BanachOp (L2Seq × L2Seq) := 1 + ceShift
  let a₂ : BanachOp (L2Seq × L2Seq) := ceA2Block.prodMap ceA2Block
  let b₁ : BanachOp (L2Seq × L2Seq) := 1
  let b₂ : BanachOp (L2Seq × L2Seq) := ceB2Block.prodMap ceB2Block
  let A₁ : Fin 1 → BanachOp (L2Seq × L2Seq) := fun _ => a₁
  let A₂ : Fin 1 → BanachOp (L2Seq × L2Seq) := fun _ => a₂
  let B₁ : Fin 1 → BanachOp (L2Seq × L2Seq) := fun _ => b₁
  let B₂ : Fin 1 → BanachOp (L2Seq × L2Seq) := fun _ => b₂
  have hM2 : ceShift * ceShift = 0 := by
    ext p i <;> simp [ceShift_apply]
  have hMA2 : ceShift * a₂ = a₂ * ceShift := by
    ext p i <;> simp [a₂, ceShift_apply]
  have hA12 : TuplesCommute A₁ A₂ := (tuplesCommute_def _ _).mpr fun _ _ => by
    rw [Commute, SemiconjBy]
    change (1 + ceShift) * a₂ = a₂ * (1 + ceShift)
    rw [add_mul, mul_add, one_mul, mul_one, hMA2]
  have hB12 : TuplesCommute B₁ B₂ := (tuplesCommute_def _ _).mpr fun _ _ => Commute.one_left _
  have hinv₁ : IsTupleLeftInvertible A₁ := by
    rw [isTupleLeftInvertible_def]
    refine ⟨1 - ceShift, ?_⟩
    rw [tupleSum_def, Finset.univ_unique, Finset.sum_singleton]
    change (1 - ceShift) * (1 + ceShift) = 1
    calc (1 - ceShift) * (1 + ceShift) = 1 - ceShift * ceShift := by noncomm_ring
      _ = 1 := by rw [hM2, sub_zero]
  have hinv₂ : IsTupleLeftInvertible A₂ := by
    rw [isTupleLeftInvertible_def]
    refine ⟨ceA2InvBlock.prodMap ceA2InvBlock, ?_⟩
    rw [tupleSum_def, Finset.univ_unique, Finset.sum_singleton]
    change ceA2InvBlock.prodMap ceA2InvBlock * ceA2Block.prodMap ceA2Block = 1
    rw [prodMap_mul, ceA2_inv_mul, prodMap_one_one]
  have hS1 : IsStrictMSymmetric 2 A₁ B₁ := by
    rw [isStrictMSymmetric_iff]
    refine ⟨by omega, ?_, ?_⟩
    · rw [symDelta_succ, symDelta_one, mul_apply_eq_comp, ← symStep_def]
      have h1 : symStep A₁ B₁ 1 = ceShift := by
        simp [symStep_apply, tupleSum_def, A₁, B₁, a₁, b₁]
      rw [h1]
      simp [symStep_apply, tupleSum_def, A₁, B₁, a₁, b₁, add_mul, hM2]
    · intro h0
      have h1 : symDelta A₁ B₁ 1 1 = ceShift := by
        simp [symDelta_one, tupleLeftMul_apply, tupleRightMul_apply, tupleSum_def, A₁, B₁, a₁, b₁]
      rw [h1] at h0
      have hv := congrArg (fun f : BanachOp (L2Seq × L2Seq) =>
        (f (0, lp.single 2 0 (1 : ℂ))).1 0) h0
      simp [ceShift_apply] at hv
  have hS2 : IsStrictMSymmetric 2 A₂ B₂ := by
    rw [isStrictMSymmetric_iff]
    refine ⟨by omega, ?_, ?_⟩
    · rw [symDelta_succ, symDelta_one, mul_apply_eq_comp, ← symStep_def]
      have hcalc : symStep A₂ B₂ (symStep A₂ B₂ 1) =
          (ceA2Block * ceA2Block - (2 : ℂ) • (ceA2Block * ceB2Block) +
            ceB2Block * ceB2Block).prodMap
          (ceA2Block * ceA2Block - (2 : ℂ) • (ceA2Block * ceB2Block) +
            ceB2Block * ceB2Block) := by
        simp only [symStep_apply, tupleSum_def, Finset.univ_unique, Finset.sum_singleton,
          A₂, B₂, a₂, b₂, mul_one, one_mul]
        refine ContinuousLinearMap.ext fun p =>
          Prod.ext (lp.ext (funext fun i => ?_)) (lp.ext (funext fun i => ?_))
        · simp only [sub_apply, add_apply, smul_apply, prodMap_apply_pair,
            mul_apply_eq_comp, Prod.fst_sub, map_sub,
            lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul,
            Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        · simp only [sub_apply, add_apply, smul_apply, prodMap_apply_pair,
            mul_apply_eq_comp, Prod.snd_sub, map_sub,
            lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul,
            Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
      rw [hcalc, ceA2_sq_sub_two_mul_add_sq, prodMap_zero_zero]
    · intro h0
      change symDelta A₂ B₂ 1 1 = 0 at h0
      have hv := congrArg (fun f : BanachOp (L2Seq × L2Seq) =>
        (f (lp.single 2 1 (1 : ℂ), 0)).1 0) h0
      simp only [symDelta_one, LinearMap.sub_apply, tupleLeftMul_apply, tupleRightMul_apply,
        tupleSum_def, Finset.univ_unique, Finset.sum_singleton, A₂, B₂, a₂, b₂, mul_one, one_mul,
        sub_apply, prodMap_apply_pair, zero_apply, Prod.fst_sub, Prod.fst_zero,
        lp.coeFn_sub, lp.coeFn_zero, Pi.sub_apply, Pi.zero_apply,
        ceA2Block_apply, ceB2Block_apply, lp.single_apply_self,
        lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 1 (1 : ℂ) (by decide : (0 : ℕ) ≠ 1),
        lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 1 (1 : ℂ) (by decide : (2 : ℕ) ≠ 1)] at hv
      norm_num at hv
  have h3 : IsMSymmetric 3 (tupleProd A₁ A₂) (tupleProd B₁ B₂) :=
    isMSymmetric_tupleProd hA12 hB12 (by omega) (by omega) hS1.isMSymmetric hS2.isMSymmetric
  have hne : ((tupleLeftMul A₁) ^ 1 * symDelta A₂ B₂ 1)
        (((tupleRightMul A₂) ^ 1 * symDelta A₁ B₁ 1) 1) ≠
      ((tupleRightMul A₂) ^ 1 * symDelta A₁ B₁ 1)
        ((tupleLeftMul A₁ * symDelta A₂ B₂ 1) 1) := by
    intro heq
    have hv := congrArg (fun f : BanachOp (L2Seq × L2Seq) =>
      (f (0, lp.single 2 2 (1 : ℂ))).1 0) heq
    simp only [pow_one, mul_apply_eq_comp, symDelta_one, LinearMap.sub_apply,
      tupleLeftMul_apply, tupleRightMul_apply, tupleSum_def, Finset.univ_unique,
      Finset.sum_singleton, A₁, A₂, B₁, B₂, a₁, a₂, b₁, b₂, mul_one, one_mul,
      add_apply, sub_apply, one_apply_eq_self, prodMap_apply_pair,
      ceShift_apply, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      lp.coeFn_add, lp.coeFn_sub, lp.coeFn_zero,
      Pi.add_apply, Pi.sub_apply, Pi.zero_apply, ceA2Block_apply, ceB2Block_apply,
      lp.single_apply_self,
      lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 2 (1 : ℂ) (by decide : (0 : ℕ) ≠ 2),
      lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 2 (1 : ℂ) (by decide : (1 : ℕ) ≠ 2)] at hv
    norm_num at hv
  exact ⟨A₁, A₂, B₁, B₂,
    (isCommutingTuple_def _).mpr fun _ _ => Commute.refl _,
    (isCommutingTuple_def _).mpr fun _ _ => Commute.refl _,
    (isCommutingTuple_def _).mpr fun _ _ => Commute.refl _,
    (isCommutingTuple_def _).mpr fun _ _ => Commute.refl _,
    hA12, hB12, hinv₁, hinv₂, hS1, hS2, h3, hne⟩

end Theorem37Counterexample

/-! ### Theorem 3.7(iii) — Direct-Sum Example and Concrete Instantiation -/

section Theorem37Example

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- First direct-sum $d$-tuple $\mathbb{A}_1 = \frac{1}{d}(A \oplus I, \dots, A \oplus I)$
for Theorem 3.7(iii). -/
noncomputable def symExA₁ (d : ℕ) (A : BanachOp X) : Fin d → BanachOp (X × X) :=
  fun _ => ((d : ℂ)⁻¹) • (A.prodMap (1 : BanachOp X))

@[simp]
lemma symExA₁_apply (d : ℕ) (A : BanachOp X) (i : Fin d) :
    symExA₁ d A i = ((d : ℂ)⁻¹) • (A.prodMap (1 : BanachOp X)) := by rfl

/-- Second direct-sum $d$-tuple $\mathbb{A}_2 = \frac{1}{d}(I \oplus A, \dots, I \oplus A)$
for Theorem 3.7(iii). -/
noncomputable def symExA₂ (d : ℕ) (A : BanachOp X) : Fin d → BanachOp (X × X) :=
  fun _ => ((d : ℂ)⁻¹) • ((1 : BanachOp X).prodMap A)

@[simp]
lemma symExA₂_apply (d : ℕ) (A : BanachOp X) (i : Fin d) :
    symExA₂ d A i = ((d : ℂ)⁻¹) • ((1 : BanachOp X).prodMap A) := by rfl

/-- First direct-sum $d$-tuple $\mathbb{B}_1 = \frac{1}{d}(B \oplus I, \dots, B \oplus I)$
for Theorem 3.7(iii). -/
noncomputable def symExB₁ (d : ℕ) (B : BanachOp X) : Fin d → BanachOp (X × X) :=
  fun _ => ((d : ℂ)⁻¹) • (B.prodMap (1 : BanachOp X))

@[simp]
lemma symExB₁_apply (d : ℕ) (B : BanachOp X) (i : Fin d) :
    symExB₁ d B i = ((d : ℂ)⁻¹) • (B.prodMap (1 : BanachOp X)) := by rfl

/-- Second direct-sum $d$-tuple $\mathbb{B}_2 = \frac{1}{d}(I \oplus B, \dots, I \oplus B)$
for Theorem 3.7(iii). -/
noncomputable def symExB₂ (d : ℕ) (B : BanachOp X) : Fin d → BanachOp (X × X) :=
  fun _ => ((d : ℂ)⁻¹) • ((1 : BanachOp X).prodMap B)

@[simp]
lemma symExB₂_apply (d : ℕ) (B : BanachOp X) (i : Fin d) :
    symExB₂ d B i = ((d : ℂ)⁻¹) • ((1 : BanachOp X).prodMap B) := by rfl

private lemma tupleSum_const_inv {d : ℕ} (hd : 1 ≤ d) (T : BanachOp (X × X)) :
    tupleSum (fun _ : Fin d => ((d : ℂ)⁻¹) • T) = T := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [tupleSum_def, sum_const, card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ d, smul_smul, mul_inv_cancel₀ hd0, one_smul]

private lemma symDelta_prodMap_of_tupleSum {n : ℕ} {F G : Fin n → BanachOp (X × X)}
    {A₁' A₂' B₁' B₂' : BanachOp X}
    (hF : tupleSum F = A₁'.prodMap A₂') (hG : tupleSum G = B₁'.prodMap B₂') (k : ℕ) :
    symDelta F G k 1 =
      (symDelta (fun _ : Fin 1 => A₁') (fun _ : Fin 1 => B₁') k 1).prodMap
        (symDelta (fun _ : Fin 1 => A₂') (fun _ : Fin 1 => B₂') k 1) := by
  induction k with
  | zero => simp [prodMap_one_one]
  | succ k ih =>
    rw [symDelta_succ, mul_apply_eq_comp, ih, symStep_apply, hF, hG, prodMap_mul, prodMap_mul,
      prodMap_sub, symDelta_succ, mul_apply_eq_comp, symStep_apply,
      symDelta_succ, mul_apply_eq_comp, symStep_apply]
    simp only [tupleSum_def, Finset.univ_unique, Finset.sum_singleton]

private lemma symDelta_fin_one_one_eq_zero {k : ℕ} (hk : 1 ≤ k) :
    symDelta (fun _ : Fin 1 => (1 : BanachOp X)) (fun _ : Fin 1 => (1 : BanachOp X)) k 1 = 0 := by
  have h1 : symDelta (fun _ : Fin 1 => (1 : BanachOp X))
      (fun _ : Fin 1 => (1 : BanachOp X)) 1 1 = 0 := by
    simp [symDelta_one, tupleSum_def]
  exact symDelta_eq_zero_of_le h1 hk

/-- Theorem 3.7(iii) direct-sum construction: given any strict $m$-symmetric single operator pair
$(A, B)$ with $m \ge 2$, $A$ left invertible, and $d \ge 1$, the commuting $d$-tuples
$(\mathbb{A}_1, \mathbb{B}_1)$ and $(\mathbb{A}_2, \mathbb{B}_2)$ on $\mathcal{X} \times
\mathcal{X}$ satisfy $[\mathbb{A}_1, \mathbb{A}_2] = [\mathbb{B}_1, \mathbb{B}_2] = 0$, have
left-invertible $\mathbb{A}_1, \mathbb{A}_2$, are both strict $m$-symmetric, and their product
$(\mathbb{A}_1 \mathbb{A}_2, \mathbb{B}_1 \mathbb{B}_2)$ is strict $m$-symmetric and
$(2m - 1)$-symmetric, hence not strict $(2m - 1)$-symmetric. -/
theorem theorem_3_7_iii {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) {A B : BanachOp X}
    (hinv : IsTupleLeftInvertible (fun _ : Fin 1 => A))
    (hAB : IsStrictMSymmetric m (fun _ : Fin 1 => A) (fun _ : Fin 1 => B)) :
    IsCommutingTuple (symExA₁ d A) ∧ IsCommutingTuple (symExA₂ d A) ∧
    IsCommutingTuple (symExB₁ d B) ∧ IsCommutingTuple (symExB₂ d B) ∧
    TuplesCommute (symExA₁ d A) (symExA₂ d A) ∧
    TuplesCommute (symExB₁ d B) (symExB₂ d B) ∧
    IsTupleLeftInvertible (symExA₁ d A) ∧
    IsTupleLeftInvertible (symExA₂ d A) ∧
    IsStrictMSymmetric m (symExA₁ d A) (symExB₁ d B) ∧
    IsStrictMSymmetric m (symExA₂ d A) (symExB₂ d B) ∧
    IsStrictMSymmetric m (tupleProd (symExA₁ d A) (symExA₂ d A))
      (tupleProd (symExB₁ d B) (symExB₂ d B)) ∧
    IsMSymmetric (2 * m - 1) (tupleProd (symExA₁ d A) (symExA₂ d A))
      (tupleProd (symExB₁ d B) (symExB₂ d B)) ∧
    ¬ IsStrictMSymmetric (2 * m - 1) (tupleProd (symExA₁ d A) (symExA₂ d A))
      (tupleProd (symExB₁ d B) (symExB₂ d B)) := by
  obtain ⟨hm1, hAB0, hAB1⟩ := (isStrictMSymmetric_iff _ _ _).mp hAB
  obtain ⟨E, hE⟩ := (isTupleLeftInvertible_def _).mp hinv
  rw [tupleSum_def, Finset.univ_unique, Finset.sum_singleton] at hE
  have hsA₁ : tupleSum (symExA₁ d A) = A.prodMap (1 : BanachOp X) := tupleSum_const_inv hd _
  have hsA₂ : tupleSum (symExA₂ d A) = (1 : BanachOp X).prodMap A := tupleSum_const_inv hd _
  have hsB₁ : tupleSum (symExB₁ d B) = B.prodMap (1 : BanachOp X) := tupleSum_const_inv hd _
  have hsB₂ : tupleSum (symExB₂ d B) = (1 : BanachOp X).prodMap B := tupleSum_const_inv hd _
  have hsA₁₂ : tupleSum (tupleProd (symExA₁ d A) (symExA₂ d A)) = A.prodMap A := by
    rw [tupleSum_tupleProd, hsA₁, hsA₂, prodMap_mul, mul_one, one_mul]
  have hsB₁₂ : tupleSum (tupleProd (symExB₁ d B) (symExB₂ d B)) = B.prodMap B := by
    rw [tupleSum_tupleProd, hsB₁, hsB₂, prodMap_mul, mul_one, one_mul]
  have hinv₁ : IsTupleLeftInvertible (symExA₁ d A) := (isTupleLeftInvertible_def _).mpr
    ⟨E.prodMap 1, by rw [hsA₁, prodMap_mul, hE, mul_one, prodMap_one_one]⟩
  have hinv₂ : IsTupleLeftInvertible (symExA₂ d A) := (isTupleLeftInvertible_def _).mpr
    ⟨(1 : BanachOp X).prodMap E, by rw [hsA₂, prodMap_mul, hE, mul_one, prodMap_one_one]⟩
  have hS1 : IsStrictMSymmetric m (symExA₁ d A) (symExB₁ d B) := by
    rw [isStrictMSymmetric_iff]
    refine ⟨hm1, ?_, ?_⟩
    · rw [symDelta_prodMap_of_tupleSum hsA₁ hsB₁, hAB0, symDelta_fin_one_one_eq_zero hm1,
        prodMap_zero_zero]
    · rw [symDelta_prodMap_of_tupleSum hsA₁ hsB₁, ne_eq, prodMap_eq_zero_iff]
      exact fun h => hAB1 h.1
  have hS2 : IsStrictMSymmetric m (symExA₂ d A) (symExB₂ d B) := by
    rw [isStrictMSymmetric_iff]
    refine ⟨hm1, ?_, ?_⟩
    · rw [symDelta_prodMap_of_tupleSum hsA₂ hsB₂, hAB0, symDelta_fin_one_one_eq_zero hm1,
        prodMap_zero_zero]
    · rw [symDelta_prodMap_of_tupleSum hsA₂ hsB₂, ne_eq, prodMap_eq_zero_iff]
      exact fun h => hAB1 h.2
  have hSprod : IsStrictMSymmetric m (tupleProd (symExA₁ d A) (symExA₂ d A))
      (tupleProd (symExB₁ d B) (symExB₂ d B)) := by
    rw [isStrictMSymmetric_iff]
    refine ⟨hm1, ?_, ?_⟩
    · rw [symDelta_prodMap_of_tupleSum hsA₁₂ hsB₁₂, hAB0, prodMap_zero_zero]
    · rw [symDelta_prodMap_of_tupleSum hsA₁₂ hsB₁₂, ne_eq, prodMap_eq_zero_iff]
      exact fun h => hAB1 h.1
  have h2m : IsMSymmetric (2 * m - 1) (tupleProd (symExA₁ d A) (symExA₂ d A))
      (tupleProd (symExB₁ d B) (symExB₂ d B)) :=
    hSprod.isMSymmetric.mono (by omega)
  have hnot : ¬ IsStrictMSymmetric (2 * m - 1) (tupleProd (symExA₁ d A) (symExA₂ d A))
      (tupleProd (symExB₁ d B) (symExB₂ d B)) := by
    intro hstrict
    exact ((isStrictMSymmetric_iff _ _ _).mp hstrict).2.2
      (symDelta_eq_zero_of_le ((isMSymmetric_iff _ _ _).mp hSprod.isMSymmetric) (by omega))
  refine ⟨(isCommutingTuple_def _).mpr fun _ _ => Commute.refl _,
    (isCommutingTuple_def _).mpr fun _ _ => Commute.refl _,
    (isCommutingTuple_def _).mpr fun _ _ => Commute.refl _,
    (isCommutingTuple_def _).mpr fun _ _ => Commute.refl _, ?_, ?_,
    hinv₁, hinv₂, hS1, hS2, hSprod, h2m, hnot⟩
  · exact (tuplesCommute_def _ _).mpr fun _ _ => by
      rw [Commute, SemiconjBy]
      simp only [symExA₁_apply, symExA₂_apply, smul_mul_assoc, mul_smul_comm, prodMap_mul,
        one_mul, mul_one]
  · exact (tuplesCommute_def _ _).mpr fun _ _ => by
      rw [Commute, SemiconjBy]
      simp only [symExB₁_apply, symExB₂_apply, smul_mul_assoc, mul_smul_comm, prodMap_mul,
        one_mul, mul_one]

/-- For every $m \ge 2$, the pair $(1, 1 + N_m)$ on $\ell^2(\mathbb{N}, \mathbb{C})$ is strict
$m$-symmetric. -/
lemma isStrictMSymmetric_one_one_add_truncShift {m : ℕ} (hm : 2 ≤ m) :
    IsStrictMSymmetric m
      (fun _ : Fin 1 => (1 : BanachOp L2Seq))
      (fun _ : Fin 1 => (1 : BanachOp L2Seq) + truncShift m) := by
  have hstep : symStep (fun _ : Fin 1 => (1 : BanachOp L2Seq))
      (fun _ : Fin 1 => (1 : BanachOp L2Seq) + truncShift m) = -rightMul (truncShift m) := by
    ext X
    simp [symStep_apply, tupleSum_def, mul_add]
  have hdelta : ∀ k : ℕ, symDelta (fun _ : Fin 1 => (1 : BanachOp L2Seq))
      (fun _ : Fin 1 => (1 : BanachOp L2Seq) + truncShift m) k 1 =
        (-1 : ℂ) ^ k • (truncShift m) ^ k := by
    intro k
    rw [symDelta_def, ← symStep_eq, hstep, ← neg_one_smul ℂ (rightMul (truncShift m)),
      smul_pow, rightMul_pow]
    simp
  rw [isStrictMSymmetric_iff]
  refine ⟨by omega, ?_, ?_⟩
  · rw [hdelta, truncShift_pow_eq_zero (by omega), smul_zero]
  · rw [hdelta, smul_ne_zero_iff]
    exact ⟨pow_ne_zero _ (by norm_num), truncShift_pow_pred_ne_zero hm⟩

/-- Concrete parameter-free instantiation of Theorem 3.7(iii) on
$\ell^2(\mathbb{N}, \mathbb{C}) \times \ell^2(\mathbb{N}, \mathbb{C})$ for every $d \ge 1$ and
$m \ge 2$. -/
theorem theorem_3_7_iii_concrete {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) :
    ∃ A₁ A₂ B₁ B₂ : Fin d → BanachOp (L2Seq × L2Seq),
      IsCommutingTuple A₁ ∧ IsCommutingTuple A₂ ∧
      IsCommutingTuple B₁ ∧ IsCommutingTuple B₂ ∧
      TuplesCommute A₁ A₂ ∧ TuplesCommute B₁ B₂ ∧
      IsTupleLeftInvertible A₁ ∧ IsTupleLeftInvertible A₂ ∧
      IsStrictMSymmetric m A₁ B₁ ∧ IsStrictMSymmetric m A₂ B₂ ∧
      IsMSymmetric (2 * m - 1) (tupleProd A₁ A₂) (tupleProd B₁ B₂) ∧
      ¬ IsStrictMSymmetric (2 * m - 1) (tupleProd A₁ A₂) (tupleProd B₁ B₂) := by
  have hinv : IsTupleLeftInvertible (fun _ : Fin 1 => (1 : BanachOp L2Seq)) :=
    (isTupleLeftInvertible_def _).mpr ⟨1, by simp [tupleSum_def]⟩
  have h := theorem_3_7_iii hd hm hinv (isStrictMSymmetric_one_one_add_truncShift hm)
  exact ⟨symExA₁ d 1, symExA₂ d 1,
    symExB₁ d (1 + truncShift m), symExB₂ d (1 + truncShift m),
    h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2⟩

end Theorem37Example

end Papers.arxiv_2305_00898
