module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masood Aryapoor, "Explicit Hilbert's
   Nullstellensatz over the division ring of quaternions", arXiv:2312.10799 (arXiv:2312.10799v1),
   https://arxiv.org/abs/2312.10799v1, DOI: https://doi.org/10.1016/j.jalgebra.2024.04.030.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quaternion.AxisAngle
public import Papers.arxiv_2312_10799.Rabinowitsch

import PaperLib.Algebra.Quaternion.PureLie
import Mathlib.Analysis.Real.Sqrt

/-!
# Pure-Unit Multipliers, Sharpness at Roots of `-1`, and Left Radical

This module formalizes Subsection 2.4 ("Some comments") of Masood Aryapoor, *Hilbert's
Nullstellensatz over quaternions* (*Explicit Hilbert's Nullstellensatz over the division ring of
quaternions*), `arXiv:2312.10799v1`, under standard Lean axioms, together with explicit
noncommutative separating witnesses.

## Main declarations

* `Papers.arxiv_2312_10799.sq_eq_neg_one_iff_isPureRootNegOne`,
  `Papers.arxiv_2312_10799.exists_isPureRootNegOne_commute_mul`,
  `Papers.arxiv_2312_10799.exists_sq_eq_neg_one_commute_mul`: pure-unit roots of `-1` in `ℍ[ℝ]`
  centralizing any `p ∈ ℍ^σ_c` after right multiplication by `d ≠ 0`.
* `Papers.arxiv_2312_10799.vanishes_of_forall_sq_eq_neg_one_rightPowerSum`,
  `Papers.arxiv_2312_10799.hilbert_nullstellensatz_quaternions_sq_neg_one`,
  `Papers.arxiv_2312_10799.hilbert_nullstellensatz_quaternions_sq_neg_one_finite`: weakened
  quaternionic Nullstellensatz quantified only over roots `b : ℍ[ℝ]` of `b ^ 2 = -1`.
* `Papers.arxiv_2312_10799.exampleXSubIIdeal`,
  `Papers.arxiv_2312_10799.example_x_sub_i_decomposition`,
  `Papers.arxiv_2312_10799.example_sharpness_x_sub_i`: sharpness witness for `I = ⟨x₁ - i⟩`,
  `F = 1`, where the right-power sum condition holds for all `b ^ 2 = -1` except `b = ±i`.
* `Papers.arxiv_2312_10799.strong_nullstellensatz_quaternions`,
  `Papers.arxiv_2312_10799.mem_leftRadical_iff_forall_rightPowerSum`,
  `Papers.arxiv_2312_10799.leftRadical_eq_setOf_forall_rightPowerSum`,
  `Papers.arxiv_2312_10799.leftRadical_eq_setOf_forall_sq_eq_neg_one_rightPowerSum`: strong
  quaternionic Nullstellensatz and explicit right-power sum characterizations of `I.leftRadical`.
* `Papers.arxiv_2312_10799.separating_x_sub_i_mul_x_sub_j`,
  `Papers.arxiv_2312_10799.exists_leftRadical_rightPowerSum_and_not_pow_mem`: separating witness
  `I = ⟨(x₁ - i)(x₁ - j)⟩`, `F = x₁ - j` lying in `I.leftRadical` with no power `F ^ N ∈ I`.

## Source correspondence

Cites `StrongNullestellensatzOverH.tex` (`arXiv:2312.10799v1`):
* Subsection 2.4, first corollary (`StrongNullestellensatzOverH.tex:159-167`) —
  `sq_eq_neg_one_iff_isPureRootNegOne`, `exists_isPureRootNegOne_commute_mul`,
  `exists_sq_eq_neg_one_commute_mul`, `vanishes_of_forall_sq_eq_neg_one_rightPowerSum`,
  `hilbert_nullstellensatz_quaternions_sq_neg_one_finite`,
  `hilbert_nullstellensatz_quaternions_sq_neg_one`.
* Subsection 2.4, Example 2.1 (`StrongNullestellensatzOverH.tex:169-175`) — `exampleXSubIIdeal`,
  `exampleXSubIIdeal_def`, `commZeroLocus_exampleXSubIIdeal`,
  `one_not_vanishes_exampleXSubIIdeal`, `mul_basisI_sub_basisI_mul_ne_zero`,
  `example_x_sub_i_decomposition`, `not_pow_mem_rightPowerSum_exampleXSubIIdeal`,
  `example_sharpness_x_sub_i`.
* Subsection 2.4, left-radical discussion and second corollary
  (`StrongNullestellensatzOverH.tex:176-183`) — `strong_nullstellensatz_quaternions_finite`,
  `strong_nullstellensatz_quaternions`, `mem_leftRadical_of_forall_sq_eq_neg_one_rightPowerSum`,
  `mem_leftRadical_of_forall_rightPowerSum`, `mem_leftRadical_iff_forall_rightPowerSum_finite`,
  `mem_leftRadical_iff_forall_rightPowerSum`, `leftRadical_eq_setOf_forall_rightPowerSum_finite`,
  `leftRadical_eq_setOf_forall_rightPowerSum`,
  `mem_leftRadical_iff_forall_sq_eq_neg_one_rightPowerSum`,
  `leftRadical_eq_setOf_forall_sq_eq_neg_one_rightPowerSum`, `separating_x_sub_i_mul_x_sub_j`,
  `exists_leftRadical_rightPowerSum_and_not_pow_mem`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2312_10799

open scoped Quaternion

/-! ### Centralizing Pure-Unit Left Multipliers in `ℍ[ℝ]` -/

section CentralizingMultipliers

/-- Over `ℝ`, `b : ℍ[ℝ]` satisfies `b ^ 2 = -1` if and only if `b.IsPureRootNegOne`. -/
theorem sq_eq_neg_one_iff_isPureRootNegOne {b : ℍ[ℝ]} : b ^ 2 = -1 ↔ b.IsPureRootNegOne := by
  rw [← Quaternion.isRootNegOne_iff, Quaternion.isRootNegOne_iff_exists_coe_or_isPureRootNegOne]
  exact ⟨fun h ↦ h.elim (fun ⟨c, hc, _⟩ ↦ False.elim (by linarith [sq_nonneg c])) id, Or.inr⟩

private lemma commute_coe_left (r : ℝ) (q : ℍ[ℝ]) : Commute (r : ℍ[ℝ]) q := by
  change (r : ℍ[ℝ]) * q = q * (r : ℍ[ℝ]); ext <;> simp [mul_comm]

private lemma eq_coe_add_smul_of_commute {x y : ℍ[ℝ]} (hxy : x * y = y * x) (hy : y.im ≠ 0) :
    ∃ α β : ℝ, x = (α : ℍ[ℝ]) + β • y.im := by
  have him_eq : ∀ z : ℍ[ℝ], QuaternionAlgebra.im z = z.im := fun z ↦ by ext <;> simp
  have hsub : x * y - y * x = 0 := sub_eq_zero.mpr hxy
  rw [QuaternionAlgebra.commutator_eq_two_smul_crossProd (-1 : ℝ) (-1 : ℝ) x y] at hsub
  have hcp := (smul_eq_zero.mp hsub).resolve_left two_ne_zero
  have hjac := QuaternionAlgebra.crossProd_crossProd (-1 : ℝ) (-1 : ℝ) y x y
  rw [hcp, map_zero, him_eq x, him_eq y] at hjac
  have hre_ne : (y.im * y.im).re ≠ 0 := by
    rw [← sq, (Quaternion.isPure_im y).re_sq, neg_ne_zero, ne_eq, Quaternion.normSq_eq_zero]
    exact hy
  have heq : (y.im * y.im).re • x.im = (y.im * x.im).re • y.im := (sub_eq_zero.mp hjac.symm).symm
  refine ⟨x.re, (y.im * y.im).re⁻¹ * (y.im * x.im).re, ?_⟩
  rw [← smul_smul, ← heq, smul_smul, inv_mul_cancel₀ hre_ne, one_smul, Quaternion.re_add_im]

private lemma commute_coe_add_smul (v : ℍ[ℝ]) (α₁ β₁ α₂ β₂ : ℝ) :
    Commute ((α₁ : ℍ[ℝ]) + β₁ • v) ((α₂ : ℍ[ℝ]) + β₂ • v) :=
  Commute.add_left
    (Commute.add_right (commute_coe_left α₁ _) ((commute_coe_left α₁ v).smul_right β₂))
    (Commute.add_right ((commute_coe_left α₂ v).symm.smul_left β₁)
      (((Commute.refl v).smul_left β₁).smul_right β₂))

private lemma exists_pure_ne_zero_mul_eq_coe_add_smul {v d : ℍ[ℝ]} (hv : v.IsPure) (hv0 : v ≠ 0)
    (hd : d ≠ 0) : ∃ (w : ℍ[ℝ]) (α β : ℝ), w ≠ 0 ∧ w.IsPure ∧ w * d = (α : ℍ[ℝ]) + β • v := by
  let x : ℝ := d.re
  let y : ℝ := (v * star d).re
  by_cases hxy : x = 0 ∧ y = 0
  · refine ⟨d⁻¹, 1, 0, inv_ne_zero hd, ?_, ?_⟩
    · rw [Quaternion.isPure_iff, Quaternion.inv_def, Quaternion.re_smul, Quaternion.re_star]
      simp [x, hxy.1]
    · rw [inv_mul_cancel₀ hd, zero_smul, add_zero, Quaternion.coe_one]
  · let q₀ : ℍ[ℝ] := ((-y : ℝ) : ℍ[ℝ]) + x • v
    have hq₀ : q₀ ≠ 0 := fun h0 ↦ by
      have him : q₀.im = 0 := by rw [h0, Quaternion.im_zero]
      rw [Quaternion.im_add, Quaternion.im_coe, zero_add, Quaternion.im_smul,
        hv.eq_im.symm] at him
      have hx0 : x = 0 := (smul_eq_zero.mp him).resolve_right hv0
      exact hxy ⟨hx0, neg_eq_zero.mp
        (by simpa [q₀, hx0, hv.re_eq_zero] using congrArg QuaternionAlgebra.re h0)⟩
    have hre_star : (q₀ * star d).re = 0 := by
      have hcalc : q₀ * star d = (-y) • star d + x • (v * star d) := by
        simp [q₀, add_mul, Quaternion.coe_mul_eq_smul]
      rw [hcalc, Quaternion.re_add, Quaternion.re_smul, Quaternion.re_smul, Quaternion.re_star]
      change -y * x + x * y = 0; ring
    refine ⟨q₀ * d⁻¹, -y, x, mul_ne_zero hq₀ (inv_ne_zero hd), ?_, by
      rw [mul_assoc, inv_mul_cancel₀ hd, mul_one]⟩
    rw [Quaternion.isPure_iff, Quaternion.inv_def, mul_smul_comm, Quaternion.re_smul,
      hre_star, smul_zero]

/-- For every commuting point `p ∈ ℍ^σ_c` and nonzero `d : ℍ[ℝ]`, there exists a pure unit
quaternion `b : ℍ[ℝ]` (`b.IsPureRootNegOne`) such that `b * d` commutes with every `p s`. -/
theorem exists_isPureRootNegOne_commute_mul {σ : Type*} {p : σ → ℍ[ℝ]}
    (hp : p ∈ AddMonoidAlgebra.commPointSet ℍ[ℝ] σ) {d : ℍ[ℝ]} (hd : d ≠ 0) :
    ∃ b : ℍ[ℝ], b.IsPureRootNegOne ∧ ∀ s : σ, Commute (b * d) (p s) := by
  by_cases hall : ∀ s : σ, (p s).im = 0
  · refine ⟨Quaternion.basisI ℝ, Quaternion.isPureRootNegOne_basisI, fun s ↦ ?_⟩
    have hps : p s = ((p s).re : ℍ[ℝ]) := by
      conv_lhs => rw [← Quaternion.re_add_im (p s)]; rw [hall s, add_zero]
    rw [hps]; exact (commute_coe_left (p s).re (Quaternion.basisI ℝ * d)).symm
  · push Not at hall; obtain ⟨s₀, hs₀⟩ := hall
    obtain ⟨w, α, β, hw0, hw_pure, hwd⟩ :=
      exists_pure_ne_zero_mul_eq_coe_add_smul (Quaternion.isPure_im (p s₀)) hs₀ hd
    have hpos : 0 < w.normSq :=
      lt_of_le_of_ne Quaternion.normSq_nonneg (Ne.symm (mt Quaternion.normSq_eq_zero.mp hw0))
    let r : ℝ := (Real.sqrt w.normSq)⁻¹
    refine ⟨r • w, ?_, fun s ↦ ?_⟩
    · rw [(hw_pure.smul r).isPureRootNegOne_iff_normSq_eq_one, Quaternion.normSq_smul, inv_pow,
        Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    · obtain ⟨α_s, β_s, hps⟩ :=
        eq_coe_add_smul_of_commute ((AddMonoidAlgebra.mem_commPointSet_iff.mp hp) s s₀) hs₀
      rw [smul_mul_assoc, hwd, smul_add, Quaternion.smul_coe, smul_smul, hps]
      exact commute_coe_add_smul (p s₀).im (r * α) (r * β) α_s β_s

/-- For every commuting point `p ∈ ℍ^σ_c` and nonzero `d : ℍ[ℝ]`, there exists `b : ℍ[ℝ]` with
`b ^ 2 = -1` such that `b * d` commutes with every coordinate `p s`. -/
theorem exists_sq_eq_neg_one_commute_mul {σ : Type*} {p : σ → ℍ[ℝ]}
    (hp : p ∈ AddMonoidAlgebra.commPointSet ℍ[ℝ] σ) {d : ℍ[ℝ]} (hd : d ≠ 0) :
    ∃ b : ℍ[ℝ], b ^ 2 = -1 ∧ ∀ s : σ, Commute (b * d) (p s) :=
  let ⟨b, hb, hcomm⟩ := exists_isPureRootNegOne_commute_mul hp hd
  ⟨b, hb.sq_eq_neg_one, hcomm⟩

end CentralizingMultipliers

/-! ### Converse of the Weakened `b ^ 2 = -1` Quaternionic Nullstellensatz -/

section RootNegOneConverse

private lemma commEval_mul_smul_pow_eq_of_commute {σ : Type*} {p : σ → ℍ[ℝ]}
    (hp : p ∈ AddMonoidAlgebra.commPointSet ℍ[ℝ] σ) (H F : AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ))
    {b : ℍ[ℝ]} (hcomm : ∀ s : σ, Commute (b * AddMonoidAlgebra.commEval p F) (p s)) (k : ℕ) :
    AddMonoidAlgebra.commEval p (H * (b • F) ^ k) =
      AddMonoidAlgebra.commEval p H * (b * AddMonoidAlgebra.commEval p F) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := AddMonoidAlgebra.commEval_mul_single_zero_mul_eq_of_commute hp (H * (b • F) ^ k)
      F hcomm
    rw [single_zero_mul_eq_smul] at h1
    rw [pow_succ, ← mul_assoc, h1, ih, mul_assoc, ← pow_succ]

/-- Evaluating any element of `rightPowerSum I (b • F) N` at `p ∈ 𝒱(I)` yields `0` whenever
`b * F(p)` commutes with every coordinate `p s`. -/
theorem commEval_eq_zero_of_mem_rightPowerSum_smul {σ : Type*}
    {I : Ideal (AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ))} {F G : AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ)}
    {p : σ → ℍ[ℝ]}
    (hpI : p ∈ AddMonoidAlgebra.commZeroLocus ℍ[ℝ] (I : Set (AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ))))
    {b : ℍ[ℝ]} (hcomm : ∀ s : σ, Commute (b * AddMonoidAlgebra.commEval p F) (p s)) {N : ℕ}
    (hG : G ∈ rightPowerSum I (b • F) N) : AddMonoidAlgebra.commEval p G = 0 := by
  obtain ⟨hp, hvan⟩ := AddMonoidAlgebra.mem_commZeroLocus_iff.mp hpI
  obtain ⟨g, hgI, rfl⟩ := mem_rightPowerSum_iff.mp hG
  rw [AddMonoidAlgebra.commEval_sum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [commEval_mul_smul_pow_eq_of_commute hp (g k) F hcomm k,
    hvan (g k) (hgI k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))), zero_mul]

/-- Converse direction of the weakened quaternionic Nullstellensatz: if for every `b : ℍ[ℝ]` with
`b ^ 2 = -1` there exists `N ≥ 1` such that `(b • F) ^ N ∈ rightPowerSum I (b • F) N`, then `F`
vanishes at every point of `𝒱(I) ⊆ ℍ^σ_c`. -/
theorem vanishes_of_forall_sq_eq_neg_one_rightPowerSum {σ : Type*}
    (I : Ideal (AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ))) (F : AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ))
    (h : ∀ b : ℍ[ℝ], b ^ 2 = -1 →
      ∃ N : ℕ, 1 ≤ N ∧ (b • F) ^ N ∈ rightPowerSum I (b • F) N) :
    ∀ p ∈ AddMonoidAlgebra.commZeroLocus ℍ[ℝ] (I : Set (AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ))),
      AddMonoidAlgebra.commEval p F = 0 := by
  intro p hpI
  have hp := (AddMonoidAlgebra.mem_commZeroLocus_iff.mp hpI).1
  by_contra hFp
  obtain ⟨b, hb, hcomm⟩ := exists_sq_eq_neg_one_commute_mul hp hFp
  obtain ⟨N, -, hmem⟩ := h b hb
  have heval_zero := commEval_eq_zero_of_mem_rightPowerSum_smul hpI hcomm hmem
  rw [← single_zero_mul_eq_smul b F,
    AddMonoidAlgebra.commEval_single_zero_mul_pow_eq_of_commute hp F hcomm N] at heval_zero
  exact pow_ne_zero N (mul_ne_zero (sq_eq_neg_one_iff_isPureRootNegOne.mp hb).ne_zero hFp)
    heval_zero

/-- Polymorphic finite-variable formulation of the pure-unit root `-1` characterization of
vanishing on `commZeroLocus ℍ[ℝ] I`. -/
theorem hilbert_nullstellensatz_quaternions_sq_neg_one_finite {σ : Type*} [Finite σ]
    (I : Ideal (AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ))) (F : AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ)) :
    (∀ p ∈ AddMonoidAlgebra.commZeroLocus ℍ[ℝ] (I : Set (AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ))),
      AddMonoidAlgebra.commEval p F = 0) ↔
      ∀ b : ℍ[ℝ], b ^ 2 = -1 →
        ∃ N : ℕ, 1 ≤ N ∧ (b • F) ^ N ∈ rightPowerSum I (b • F) N :=
  ⟨fun h b _ ↦ forall_smul_pow_mem_rightPowerSum_of_vanishes h b,
   vanishes_of_forall_sq_eq_neg_one_rightPowerSum I F⟩

/-- **Weakened quaternionic Nullstellensatz (`b ^ 2 = -1`)**: a polynomial `F` in
`ℍ[x₁, …, xₙ]` vanishes on `commZeroLocus ℍ[ℝ] I` if and only if for every `b : ℍ[ℝ]` with
`b ^ 2 = -1`, there exists `N ≥ 1` such that
`(b • F) ^ N ∈ I + I (b • F) + I (b • F)² + ⋯ + I (b • F) ^ N`. -/
theorem hilbert_nullstellensatz_quaternions_sq_neg_one {n : ℕ}
    (I : Ideal (AddMonoidAlgebra ℍ[ℝ] (Fin n →₀ ℕ)))
    (F : AddMonoidAlgebra ℍ[ℝ] (Fin n →₀ ℕ)) :
    (∀ p ∈ AddMonoidAlgebra.commZeroLocus ℍ[ℝ]
        (I : Set (AddMonoidAlgebra ℍ[ℝ] (Fin n →₀ ℕ))),
      AddMonoidAlgebra.commEval p F = 0) ↔
      ∀ b : ℍ[ℝ], b ^ 2 = -1 →
        ∃ N : ℕ, 1 ≤ N ∧ (b • F) ^ N ∈ rightPowerSum I (b • F) N :=
  hilbert_nullstellensatz_quaternions_sq_neg_one_finite I F

end RootNegOneConverse

/-! ### Strong Nullstellensatz Bridge and Left-Radical Characterizations -/

section LeftRadicalCharacterization

/-- Polymorphic finite-variable form of the Alon–Paran strong quaternionic Nullstellensatz:
a polynomial `F` vanishes on `commZeroLocus ℍ[ℝ] I` if and only if `F ∈ I.leftRadical`. -/
theorem strong_nullstellensatz_quaternions_finite {σ : Type*} [Finite σ]
    (I : Ideal (AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ))) (F : AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ)) :
    (∀ p ∈ AddMonoidAlgebra.commZeroLocus ℍ[ℝ] (I : Set (AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ))),
      AddMonoidAlgebra.commEval p F = 0) ↔ F ∈ I.leftRadical := by
  rw [AddMonoidAlgebra.leftRadical_eq_commVanishingIdeal, mem_commVanishingIdeal_commZeroLocus_iff]

/-- **Strong Nullstellensatz over quaternions** (Alon–Paran): a polynomial `F` in `ℍ[x₁, …, xₙ]`
vanishes on `commZeroLocus ℍ[ℝ] I` if and only if `F ∈ I.leftRadical`. -/
theorem strong_nullstellensatz_quaternions {n : ℕ}
    (I : Ideal (AddMonoidAlgebra ℍ[ℝ] (Fin n →₀ ℕ)))
    (F : AddMonoidAlgebra ℍ[ℝ] (Fin n →₀ ℕ)) :
    (∀ p ∈ AddMonoidAlgebra.commZeroLocus ℍ[ℝ]
        (I : Set (AddMonoidAlgebra ℍ[ℝ] (Fin n →₀ ℕ))),
      AddMonoidAlgebra.commEval p F = 0) ↔ F ∈ I.leftRadical :=
  strong_nullstellensatz_quaternions_finite I F

/-- If `(b • F) ^ N ∈ rightPowerSum I (b • F) N` holds for some `N ≥ 1` at every root `b : ℍ[ℝ]`
of `b ^ 2 = -1`, then `F ∈ I.leftRadical`. -/
theorem mem_leftRadical_of_forall_sq_eq_neg_one_rightPowerSum {σ : Type*} [Finite σ]
    (I : Ideal (AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ))) (F : AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ))
    (h : ∀ b : ℍ[ℝ], b ^ 2 = -1 →
      ∃ N : ℕ, 1 ≤ N ∧ (b • F) ^ N ∈ rightPowerSum I (b • F) N) :
    F ∈ I.leftRadical :=
  (strong_nullstellensatz_quaternions_finite I F).mp
    (vanishes_of_forall_sq_eq_neg_one_rightPowerSum I F h)

/-- If `(a • F) ^ N ∈ rightPowerSum I (a • F) N` holds for some `N ≥ 1` at every `a : ℍ[ℝ]`, then
`F ∈ I.leftRadical`. -/
theorem mem_leftRadical_of_forall_rightPowerSum {σ : Type*} [Finite σ]
    (I : Ideal (AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ))) (F : AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ))
    (h : ∀ a : ℍ[ℝ], ∃ N : ℕ, 1 ≤ N ∧ (a • F) ^ N ∈ rightPowerSum I (a • F) N) :
    F ∈ I.leftRadical :=
  mem_leftRadical_of_forall_sq_eq_neg_one_rightPowerSum I F fun b _ ↦ h b

/-- Polymorphic finite-variable characterization of `I.leftRadical`: `F ∈ I.leftRadical` if and
only if for every `a : ℍ[ℝ]` there exists `N ≥ 1` with `(a • F) ^ N ∈ rightPowerSum I (a • F) N`.
Holds for every left ideal `I`, including `I = ⊤` where both sides hold trivially. -/
theorem mem_leftRadical_iff_forall_rightPowerSum_finite {σ : Type*} [Finite σ]
    (I : Ideal (AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ))) (F : AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ)) :
    F ∈ I.leftRadical ↔
      ∀ a : ℍ[ℝ], ∃ N : ℕ, 1 ≤ N ∧ (a • F) ^ N ∈ rightPowerSum I (a • F) N :=
  (strong_nullstellensatz_quaternions_finite I F).symm.trans
    (hilbert_nullstellensatz_quaternions_finite I F)

/-- Explicit membership characterization of `I.leftRadical` in `ℍ[x₁, …, xₙ]`: `F ∈ I.leftRadical`
if and only if for every `a : ℍ[ℝ]` there exists `N ≥ 1` with
`(a • F) ^ N ∈ rightPowerSum I (a • F) N` (holding for every left ideal `I`, including
`I = ⊤`). -/
theorem mem_leftRadical_iff_forall_rightPowerSum {n : ℕ}
    (I : Ideal (AddMonoidAlgebra ℍ[ℝ] (Fin n →₀ ℕ)))
    (F : AddMonoidAlgebra ℍ[ℝ] (Fin n →₀ ℕ)) :
    F ∈ I.leftRadical ↔
      ∀ a : ℍ[ℝ], ∃ N : ℕ, 1 ≤ N ∧ (a • F) ^ N ∈ rightPowerSum I (a • F) N :=
  mem_leftRadical_iff_forall_rightPowerSum_finite I F

/-- Polymorphic finite-variable set-equality characterization of `I.leftRadical`, strictly
generalizing the proper-ideal case (`I ≠ ⊤`) to every left ideal `I` (at `I = ⊤` both sides equal
`Set.univ`). -/
theorem leftRadical_eq_setOf_forall_rightPowerSum_finite {σ : Type*} [Finite σ]
    (I : Ideal (AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ))) :
    (I.leftRadical : Set (AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ))) =
      {F | ∀ a : ℍ[ℝ], ∃ N : ℕ, 1 ≤ N ∧ (a • F) ^ N ∈ rightPowerSum I (a • F) N} :=
  Set.ext fun F ↦ mem_leftRadical_iff_forall_rightPowerSum_finite I F

/-- **Explicit left radical in `ℍ[x₁, …, xₙ]`**: `I.leftRadical` coincides with the set of
polynomials `F` such that `(a • F) ^ N ∈ I + I (a • F) + ⋯ + I (a • F) ^ N` for every
`a : ℍ[ℝ]` and some `N ≥ 1` (holding for all left ideals `I`, including `I = ⊤`). -/
theorem leftRadical_eq_setOf_forall_rightPowerSum {n : ℕ}
    (I : Ideal (AddMonoidAlgebra ℍ[ℝ] (Fin n →₀ ℕ))) :
    (I.leftRadical : Set (AddMonoidAlgebra ℍ[ℝ] (Fin n →₀ ℕ))) =
      {F | ∀ a : ℍ[ℝ], ∃ N : ℕ, 1 ≤ N ∧ (a • F) ^ N ∈ rightPowerSum I (a • F) N} :=
  leftRadical_eq_setOf_forall_rightPowerSum_finite I

/-- Pure-unit root `-1` membership characterization of `I.leftRadical` in `ℍ[x₁, …, xₙ]`. -/
theorem mem_leftRadical_iff_forall_sq_eq_neg_one_rightPowerSum {n : ℕ}
    (I : Ideal (AddMonoidAlgebra ℍ[ℝ] (Fin n →₀ ℕ)))
    (F : AddMonoidAlgebra ℍ[ℝ] (Fin n →₀ ℕ)) :
    F ∈ I.leftRadical ↔
      ∀ b : ℍ[ℝ], b ^ 2 = -1 →
        ∃ N : ℕ, 1 ≤ N ∧ (b • F) ^ N ∈ rightPowerSum I (b • F) N :=
  (strong_nullstellensatz_quaternions I F).symm.trans
    (hilbert_nullstellensatz_quaternions_sq_neg_one I F)

/-- Pure-unit root `-1` set-equality characterization of `I.leftRadical` in `ℍ[x₁, …, xₙ]`. -/
theorem leftRadical_eq_setOf_forall_sq_eq_neg_one_rightPowerSum {n : ℕ}
    (I : Ideal (AddMonoidAlgebra ℍ[ℝ] (Fin n →₀ ℕ))) :
    (I.leftRadical : Set (AddMonoidAlgebra ℍ[ℝ] (Fin n →₀ ℕ))) =
      {F | ∀ b : ℍ[ℝ], b ^ 2 = -1 →
        ∃ N : ℕ, 1 ≤ N ∧ (b • F) ^ N ∈ rightPowerSum I (b • F) N} :=
  Set.ext fun F ↦ mem_leftRadical_iff_forall_sq_eq_neg_one_rightPowerSum I F

end LeftRadicalCharacterization

/-! ### Sharpness for `I = ⟨x - i⟩` and `F = 1` over `ℍ[x₁]` -/

section SharpnessExample

private abbrev QuatPoly1 := AddMonoidAlgebra ℍ[ℝ] (Fin 1 →₀ ℕ)

private lemma mem_commPointSet_fin_one (p : Fin 1 → ℍ[ℝ]) :
    p ∈ AddMonoidAlgebra.commPointSet ℍ[ℝ] (Fin 1) :=
  AddMonoidAlgebra.mem_commPointSet_iff.mpr fun r s ↦ by rw [Subsingleton.elim r s]

private lemma commEval_linear_fin_one (p : Fin 1 → ℍ[ℝ]) (q : ℍ[ℝ]) :
    AddMonoidAlgebra.commEval p
        (AddMonoidAlgebra.centralX ℍ[ℝ] 0 - AddMonoidAlgebra.single 0 q) = p 0 - q := by
  have hp := mem_commPointSet_fin_one p
  rw [AddMonoidAlgebra.commEval_sub, AddMonoidAlgebra.commEval_centralX hp 0,
    AddMonoidAlgebra.commEval_single_zero hp]

private lemma mem_commZeroLocus_span_singleton_fin_one (g : QuatPoly1) (p : Fin 1 → ℍ[ℝ]) :
    p ∈ AddMonoidAlgebra.commZeroLocus ℍ[ℝ] (Ideal.span {g} : Set QuatPoly1) ↔
      AddMonoidAlgebra.commEval p g = 0 := by
  have hp := mem_commPointSet_fin_one p
  rw [AddMonoidAlgebra.mem_commZeroLocus_iff]
  refine ⟨fun ⟨_, hvan⟩ ↦ hvan g (Ideal.subset_span (Set.mem_singleton g)), fun hg0 ↦ ⟨hp, ?_⟩⟩
  have hle : Ideal.span {g} ≤ AddMonoidAlgebra.commVanishingIdeal ({p} : Set _) := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      AddMonoidAlgebra.mem_commVanishingIdeal_iff]
    rintro _ hq -; rwa [Set.mem_singleton_iff.mp hq]
  exact fun G hG ↦ (AddMonoidAlgebra.mem_commVanishingIdeal_iff.mp (hle hG)) p rfl hp

private lemma smul_mem_ideal {R σ : Type*} [Semiring R]
    {I : Ideal (AddMonoidAlgebra R (σ →₀ ℕ))} (a : R)
    {P : AddMonoidAlgebra R (σ →₀ ℕ)} (hP : P ∈ I) : a • P ∈ I := by
  rw [← single_zero_mul_eq_smul]; exact I.mul_mem_left (AddMonoidAlgebra.single 0 a) hP

private lemma mem_rightPowerSum_one_of_eq {R : Type*} [Semiring R] {I : Ideal R}
    {G H g₀ g₁ : R} (hg₀ : g₀ ∈ I) (hg₁ : g₁ ∈ I) (h : H = g₀ + g₁ * G) :
    H ∈ rightPowerSum I G 1 := by
  rw [mem_rightPowerSum_iff]
  refine ⟨fun k ↦ if k = 0 then g₀ else g₁, fun k _ ↦ ?_, ?_⟩
  · dsimp only; split_ifs <;> assumption
  · rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, pow_one]; simpa using h

/-- The principal left ideal `⟨x₁ - i⟩` of `ℍ[x₁] = AddMonoidAlgebra ℍ[ℝ] (Fin 1 →₀ ℕ)`. -/
noncomputable def exampleXSubIIdeal : Ideal (AddMonoidAlgebra ℍ[ℝ] (Fin 1 →₀ ℕ)) :=
  Ideal.span {AddMonoidAlgebra.centralX ℍ[ℝ] 0 - AddMonoidAlgebra.single 0 (Quaternion.basisI ℝ)}

/-- Definitional expansion of `exampleXSubIIdeal`. -/
theorem exampleXSubIIdeal_def :
    exampleXSubIIdeal = Ideal.span
      {AddMonoidAlgebra.centralX ℍ[ℝ] 0 - AddMonoidAlgebra.single 0 (Quaternion.basisI ℝ)} := by
  rfl

/-- The commuting zero locus of `exampleXSubIIdeal = ⟨x₁ - i⟩` in `ℍ¹_c` is `{i}`. -/
theorem commZeroLocus_exampleXSubIIdeal :
    AddMonoidAlgebra.commZeroLocus ℍ[ℝ]
        (exampleXSubIIdeal : Set (AddMonoidAlgebra ℍ[ℝ] (Fin 1 →₀ ℕ))) =
      {fun _ ↦ Quaternion.basisI ℝ} := by
  ext p
  rw [exampleXSubIIdeal_def, mem_commZeroLocus_span_singleton_fin_one, commEval_linear_fin_one,
    sub_eq_zero, Set.mem_singleton_iff]
  exact ⟨fun hp0 ↦ funext fun m ↦ by rw [Subsingleton.elim m 0, hp0], fun h ↦ congrFun h 0⟩

/-- The constant polynomial `1 : ℍ[x₁]` does not vanish on `𝒱(exampleXSubIIdeal)`. -/
theorem one_not_vanishes_exampleXSubIIdeal :
    ¬ ∀ p ∈ AddMonoidAlgebra.commZeroLocus ℍ[ℝ]
        (exampleXSubIIdeal : Set (AddMonoidAlgebra ℍ[ℝ] (Fin 1 →₀ ℕ))),
      AddMonoidAlgebra.commEval p 1 = 0 := fun hall ↦ by
  let p₀ : Fin 1 → ℍ[ℝ] := fun _ ↦ Quaternion.basisI ℝ
  have h1 := hall p₀ (by rw [commZeroLocus_exampleXSubIIdeal]; exact Set.mem_singleton p₀)
  rw [AddMonoidAlgebra.commEval_one (mem_commPointSet_fin_one p₀)] at h1; exact one_ne_zero h1

/-- For `b : ℍ[ℝ]` with `b ^ 2 = -1`, `b ≠ i`, and `b ≠ -i`, `b * i - i * b ≠ 0`. -/
theorem mul_basisI_sub_basisI_mul_ne_zero {b : ℍ[ℝ]} (hb : b ^ 2 = -1)
    (hbi : b ≠ Quaternion.basisI ℝ) (hbni : b ≠ -Quaternion.basisI ℝ) :
    b * Quaternion.basisI ℝ - Quaternion.basisI ℝ * b ≠ 0 := fun hcomm0 ↦ by
  have hbpure : b.IsPureRootNegOne := sq_eq_neg_one_iff_isPureRootNegOne.mp hb
  have hre : b.re = 0 := hbpure.isPure.re_eq_zero
  have hnorm : b.imI ^ 2 + b.imJ ^ 2 + b.imK ^ 2 = 1 := by
    rw [← hbpure.isPure.normSq_eq_imI_sq_add_imJ_sq_add_imK_sq, hbpure.normSq_eq_one]
  have himJ0 := congrArg QuaternionAlgebra.imJ hcomm0
  have himK0 := congrArg QuaternionAlgebra.imK hcomm0
  simp only [Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_basisI, Quaternion.imI_basisI, Quaternion.imJ_basisI, Quaternion.imK_basisI,
    Quaternion.imJ_zero, Quaternion.imK_zero] at himJ0 himK0
  have hbJ : b.imJ = 0 := by linarith
  have hbK : b.imK = 0 := by linarith
  rw [hbJ, hbK, zero_pow two_ne_zero, add_zero, add_zero, sq_eq_one_iff] at hnorm
  exact hnorm.elim (fun hbI ↦ hbi (by ext <;> simp [hre, hbI, hbJ, hbK]))
    fun hbI ↦ hbni (by ext <;> simp [hre, hbI, hbJ, hbK])

/-- Explicit right-power decomposition of `b • 1` modulo `exampleXSubIIdeal = ⟨x₁ - i⟩` for every
`b : ℍ[ℝ]` with `b ^ 2 = -1` and `b ≠ ±i`: setting `c = (b * i - i * b)⁻¹`,
`b • 1 = -((b * c * b) • (x₁ - i)) + ((b * c) • (x₁ - i)) * (b • 1) ∈ I + I (b • 1)`. -/
theorem example_x_sub_i_decomposition {b : ℍ[ℝ]} (hb : b ^ 2 = -1)
    (hbi : b ≠ Quaternion.basisI ℝ) (hbni : b ≠ -Quaternion.basisI ℝ) :
    let F : AddMonoidAlgebra ℍ[ℝ] (Fin 1 →₀ ℕ) := 1
    let x : AddMonoidAlgebra ℍ[ℝ] (Fin 1 →₀ ℕ) := AddMonoidAlgebra.centralX ℍ[ℝ] 0
    let i_p : AddMonoidAlgebra ℍ[ℝ] (Fin 1 →₀ ℕ) :=
      AddMonoidAlgebra.single 0 (Quaternion.basisI ℝ)
    let c : ℍ[ℝ] := (b * Quaternion.basisI ℝ - Quaternion.basisI ℝ * b)⁻¹
    b • F = -((b * c * b) • (x - i_p)) + ((b * c) • (x - i_p)) * (b • F) ∧
      b • F ∈ rightPowerSum exampleXSubIIdeal (b • F) 1 := by
  intro F x i_p c
  have hcb : c * (b * Quaternion.basisI ℝ - Quaternion.basisI ℝ * b) = 1 :=
    inv_mul_cancel₀ (mul_basisI_sub_basisI_mul_ne_zero hb hbi hbni)
  have hident : b • F = -((b * c * b) • (x - i_p)) + ((b * c) • (x - i_p)) * (b • F) := by
    have hbF : b • F = AddMonoidAlgebra.single 0 b := by rw [← single_zero_mul_eq_smul, mul_one]
    rw [hbF, ← single_zero_mul_eq_smul (b * c * b), ← single_zero_mul_eq_smul (b * c)]
    change AddMonoidAlgebra.single 0 b = -(AddMonoidAlgebra.single 0 (b * c * b) * (x - i_p)) +
      AddMonoidAlgebra.single 0 (b * c) * (x - i_p) * AddMonoidAlgebra.single 0 b
    simp only [i_p, mul_sub, sub_mul, neg_sub]
    rw [mul_assoc (AddMonoidAlgebra.single 0 (b * c)) x (AddMonoidAlgebra.single 0 b),
      (AddMonoidAlgebra.centralX_commute 0 (AddMonoidAlgebra.single 0 b)).eq,
      ← mul_assoc (AddMonoidAlgebra.single 0 (b * c)) (AddMonoidAlgebra.single 0 b) x]
    simp only [AddMonoidAlgebra.single_mul_single, zero_add]
    rw [sub_add_sub_cancel, ← AddMonoidAlgebra.single_sub]
    refine congrArg (AddMonoidAlgebra.single 0) ?_
    calc b = b * (c * (b * Quaternion.basisI ℝ - Quaternion.basisI ℝ * b)) := by rw [hcb, mul_one]
      _ = b * c * b * Quaternion.basisI ℝ - b * c * Quaternion.basisI ℝ * b := by noncomm_ring
  have hgen : x - i_p ∈ exampleXSubIIdeal := Ideal.subset_span (Set.mem_singleton (x - i_p))
  exact ⟨hident, mem_rightPowerSum_one_of_eq
    (exampleXSubIIdeal.neg_mem (smul_mem_ideal (b * c * b) hgen))
    (smul_mem_ideal (b * c) hgen) hident⟩

/-- At the excluded roots `b = ±i`, no `N : ℕ` satisfies
`(b • 1) ^ N ∈ rightPowerSum exampleXSubIIdeal (b • 1) N`. -/
theorem not_pow_mem_rightPowerSum_exampleXSubIIdeal {b : ℍ[ℝ]}
    (hb : b = Quaternion.basisI ℝ ∨ b = -Quaternion.basisI ℝ) (N : ℕ) :
    (b • (1 : AddMonoidAlgebra ℍ[ℝ] (Fin 1 →₀ ℕ))) ^ N ∉
      rightPowerSum exampleXSubIIdeal (b • 1) N := by
  intro hmem
  let p₀ : Fin 1 → ℍ[ℝ] := fun _ ↦ Quaternion.basisI ℝ
  have hp := mem_commPointSet_fin_one p₀
  have hcomm : ∀ s : Fin 1, Commute (b * AddMonoidAlgebra.commEval p₀ 1) (p₀ s) := fun _ ↦ by
    rw [AddMonoidAlgebra.commEval_one hp, mul_one]
    exact hb.elim (fun h ↦ h ▸ Commute.refl _) fun h ↦ h ▸ (Commute.refl _).neg_left
  have hb0 : b ≠ 0 := hb.elim
    (fun h ↦ h ▸ (Quaternion.isPureRootNegOne_basisI (R := ℝ)).ne_zero)
    fun h ↦ h ▸ (Quaternion.isPureRootNegOne_basisI (R := ℝ)).neg.ne_zero
  have h0 := commEval_eq_zero_of_mem_rightPowerSum_smul
    (by rw [commZeroLocus_exampleXSubIIdeal]; exact Set.mem_singleton p₀) hcomm hmem
  rw [← single_zero_mul_eq_smul b 1,
    AddMonoidAlgebra.commEval_single_zero_mul_pow_eq_of_commute hp 1 hcomm N,
    AddMonoidAlgebra.commEval_one hp, mul_one] at h0
  exact pow_ne_zero N hb0 h0

/-- Complete sharpness theorem for `I = exampleXSubIIdeal = ⟨x₁ - i⟩` and `F = 1`: `𝒱(I) = {i}`,
`1` does not vanish on `𝒱(I)`, and `(b • 1) ^ 1 ∈ rightPowerSum I (b • 1) 1` holds for every root
`b : ℍ[ℝ]` of `b ^ 2 = -1` except `b = ±i`, whereas at `b = ±i` no `N ≥ 1` satisfies
`(b • 1) ^ N ∈ rightPowerSum I (b • 1) N`. -/
theorem example_sharpness_x_sub_i :
    AddMonoidAlgebra.commZeroLocus ℍ[ℝ]
        (exampleXSubIIdeal : Set (AddMonoidAlgebra ℍ[ℝ] (Fin 1 →₀ ℕ))) =
        {fun _ ↦ Quaternion.basisI ℝ} ∧
      (¬ ∀ p ∈ AddMonoidAlgebra.commZeroLocus ℍ[ℝ]
        (exampleXSubIIdeal : Set (AddMonoidAlgebra ℍ[ℝ] (Fin 1 →₀ ℕ))),
        AddMonoidAlgebra.commEval p 1 = 0) ∧
      (∀ b : ℍ[ℝ], b ^ 2 = -1 → b ≠ Quaternion.basisI ℝ → b ≠ -Quaternion.basisI ℝ →
        (b • (1 : AddMonoidAlgebra ℍ[ℝ] (Fin 1 →₀ ℕ))) ^ 1 ∈
          rightPowerSum exampleXSubIIdeal (b • 1) 1) ∧
      ∀ b : ℍ[ℝ], (b = Quaternion.basisI ℝ ∨ b = -Quaternion.basisI ℝ) → ∀ N : ℕ, 1 ≤ N →
        (b • (1 : AddMonoidAlgebra ℍ[ℝ] (Fin 1 →₀ ℕ))) ^ N ∉
          rightPowerSum exampleXSubIIdeal (b • 1) N :=
  ⟨commZeroLocus_exampleXSubIIdeal, one_not_vanishes_exampleXSubIIdeal,
    fun b hb hbi hbni ↦ by rw [pow_one]; exact (example_x_sub_i_decomposition hb hbi hbni).2,
    fun _ hb N _ ↦ not_pow_mem_rightPowerSum_exampleXSubIIdeal hb N⟩

end SharpnessExample

/-! ### Non-Vacuity and Noncommutative Separating Witnesses -/

section SeparatingWitnesses

private lemma basisI_sub_basisJ_ne_zero : Quaternion.basisI ℝ - Quaternion.basisJ ℝ ≠ 0 :=
  fun h ↦ one_ne_zero (by simpa using congrArg QuaternionAlgebra.imI h : (1 : ℝ) = 0)
private lemma basisI_add_basisJ_ne_zero : Quaternion.basisI ℝ + Quaternion.basisJ ℝ ≠ 0 :=
  fun h ↦ one_ne_zero (by simpa using congrArg QuaternionAlgebra.imI h : (1 : ℝ) = 0)
private lemma basisJ_ne_basisI : Quaternion.basisJ ℝ ≠ Quaternion.basisI ℝ :=
  fun h ↦ zero_ne_one (by simpa using congrArg QuaternionAlgebra.imI h : (0 : ℝ) = 1)
private lemma basisJ_ne_neg_basisI : Quaternion.basisJ ℝ ≠ -Quaternion.basisI ℝ :=
  fun h ↦ one_ne_zero (by simpa using congrArg QuaternionAlgebra.imJ h : (1 : ℝ) = 0)
private lemma neg_two_basisJ_ne_zero : -Quaternion.basisJ ℝ - Quaternion.basisJ ℝ ≠ 0 := by
  intro h; have himJ := congrArg QuaternionAlgebra.imJ h; simp at himJ; linarith

private lemma commConj_basisI_by_sub_basisJ :
    AddMonoidAlgebra.commConj (fun _ : Fin 1 ↦ Quaternion.basisI ℝ)
      (Quaternion.basisI ℝ - Quaternion.basisJ ℝ) = fun _ : Fin 1 ↦ -Quaternion.basisJ ℝ := by
  funext s; rw [AddMonoidAlgebra.commConj_apply]
  have hrel : (Quaternion.basisI ℝ - Quaternion.basisJ ℝ) * Quaternion.basisI ℝ =
      (-Quaternion.basisJ ℝ) * (Quaternion.basisI ℝ - Quaternion.basisJ ℝ) := by ext <;> simp
  rw [hrel, mul_assoc, mul_inv_cancel₀ basisI_sub_basisJ_ne_zero, mul_one]

private lemma eq_basisJ_of_conj_eq_basisI {q : ℍ[ℝ]} (hqj : q - Quaternion.basisJ ℝ ≠ 0)
    (hconj : (q - Quaternion.basisJ ℝ) * q * (q - Quaternion.basisJ ℝ)⁻¹ =
      Quaternion.basisI ℝ) : False := by
  let u : ℍ[ℝ] := q - Quaternion.basisJ ℝ
  have hrel : u * q = Quaternion.basisI ℝ * u := by
    rw [← hconj, mul_assoc, inv_mul_cancel₀ hqj, mul_one]
  have hsq : q * q = -1 := mul_left_cancel₀ hqj <| by
    calc u * (q * q) = (u * q) * q := (mul_assoc u q q).symm
      _ = Quaternion.basisI ℝ * (u * q) := by conv_lhs => rw [hrel, mul_assoc]
      _ = (Quaternion.basisI ℝ ^ 2) * u := by rw [hrel, sq, ← mul_assoc]
      _ = u * (-1) := by rw [Quaternion.isPureRootNegOne_basisI.sq_eq_neg_one]; simp
  have hexp : -1 - Quaternion.basisJ ℝ * q =
      Quaternion.basisI ℝ * q - Quaternion.basisI ℝ * Quaternion.basisJ ℝ := by
    have h0 : q * q - Quaternion.basisJ ℝ * q =
        Quaternion.basisI ℝ * q - Quaternion.basisI ℝ * Quaternion.basisJ ℝ := by
      simpa [u, sub_mul, mul_sub] using hrel
    rwa [hsq] at h0
  have hjj : Quaternion.basisJ ℝ * Quaternion.basisJ ℝ = -1 := by
    rw [← sq]; exact Quaternion.isPureRootNegOne_basisJ.sq_eq_neg_one
  have hsum : (Quaternion.basisI ℝ + Quaternion.basisJ ℝ) * q =
      (Quaternion.basisI ℝ + Quaternion.basisJ ℝ) * Quaternion.basisJ ℝ := by
    rw [add_mul, add_mul, hjj]
    calc Quaternion.basisI ℝ * q + Quaternion.basisJ ℝ * q
        = (Quaternion.basisI ℝ * q - Quaternion.basisI ℝ * Quaternion.basisJ ℝ) +
            Quaternion.basisI ℝ * Quaternion.basisJ ℝ + Quaternion.basisJ ℝ * q := by abel
      _ = Quaternion.basisI ℝ * Quaternion.basisJ ℝ + -1 := by rw [← hexp]; abel
  exact hqj (sub_eq_zero.mpr (mul_left_cancel₀ basisI_add_basisJ_ne_zero hsum))

/-- Explicit separating behavior for `I = ⟨(x₁ - i)(x₁ - j)⟩` and `F = x₁ - j` in `ℍ[x₁]`:
`𝒱(I) = {j}`, `I ≠ ⊤`, `F` vanishes on `𝒱(I)` and lies in `I.leftRadical`, and
`F ^ 1 ∈ rightPowerSum I F 1`, whereas `F ^ N ∉ I` for every `N ≥ 1`. -/
theorem separating_x_sub_i_mul_x_sub_j :
    let x : AddMonoidAlgebra ℍ[ℝ] (Fin 1 →₀ ℕ) := AddMonoidAlgebra.centralX ℍ[ℝ] 0
    let i_p : AddMonoidAlgebra ℍ[ℝ] (Fin 1 →₀ ℕ) :=
      AddMonoidAlgebra.single 0 (Quaternion.basisI ℝ)
    let j_p : AddMonoidAlgebra ℍ[ℝ] (Fin 1 →₀ ℕ) :=
      AddMonoidAlgebra.single 0 (Quaternion.basisJ ℝ)
    let I : Ideal (AddMonoidAlgebra ℍ[ℝ] (Fin 1 →₀ ℕ)) := Ideal.span {(x - i_p) * (x - j_p)}
    let F : AddMonoidAlgebra ℍ[ℝ] (Fin 1 →₀ ℕ) := x - j_p
    AddMonoidAlgebra.commZeroLocus ℍ[ℝ]
        (I : Set (AddMonoidAlgebra ℍ[ℝ] (Fin 1 →₀ ℕ))) = {fun _ ↦ Quaternion.basisJ ℝ} ∧
      I ≠ ⊤ ∧ (∀ p ∈ AddMonoidAlgebra.commZeroLocus ℍ[ℝ]
        (I : Set (AddMonoidAlgebra ℍ[ℝ] (Fin 1 →₀ ℕ))), AddMonoidAlgebra.commEval p F = 0) ∧
      F ∈ I.leftRadical ∧ F ^ 1 ∈ rightPowerSum I F 1 ∧ ∀ N : ℕ, 1 ≤ N → F ^ N ∉ I := by
  intro x i_p j_p I F
  let g : QuatPoly1 := (x - i_p) * F
  have hzl : AddMonoidAlgebra.commZeroLocus ℍ[ℝ] (I : Set QuatPoly1) =
      {fun _ ↦ Quaternion.basisJ ℝ} := by
    ext p; rw [mem_commZeroLocus_span_singleton_fin_one, Set.mem_singleton_iff]
    refine ⟨fun hg0 ↦ ?_, fun h ↦ h ▸ AddMonoidAlgebra.commEval_mul_centralX_sub_single_zero
      (mem_commPointSet_fin_one _) (x - i_p) 0⟩
    have hFp_val := commEval_linear_fin_one p (Quaternion.basisJ ℝ)
    by_cases hFp : AddMonoidAlgebra.commEval p F = 0
    · rw [hFp_val, sub_eq_zero] at hFp; exact funext fun s ↦ by rw [Subsingleton.elim s 0, hFp]
    · exfalso
      rw [AddMonoidAlgebra.commEval_mul_of_ne_zero (mem_commPointSet_fin_one p) (x - i_p) hFp,
        mul_eq_zero] at hg0
      have hl := hg0.resolve_right hFp
      rw [commEval_linear_fin_one, AddMonoidAlgebra.commConj_apply, hFp_val, sub_eq_zero] at hl
      exact eq_basisJ_of_conj_eq_basisI (hFp_val ▸ hFp) hl
  have hvanF : ∀ p ∈ AddMonoidAlgebra.commZeroLocus ℍ[ℝ] (I : Set QuatPoly1),
      AddMonoidAlgebra.commEval p F = 0 := fun p hpI ↦ by
    rw [hzl, Set.mem_singleton_iff] at hpI; subst hpI
    exact (commEval_linear_fin_one _ _).trans (sub_self _)
  have hradF : F ∈ I.leftRadical := by
    rwa [AddMonoidAlgebra.leftRadical_eq_commVanishingIdeal,
      mem_commVanishingIdeal_commZeroLocus_iff]
  have hrps : F ^ 1 ∈ rightPowerSum I F 1 := by
    rw [pow_one]
    let jb : ℍ[ℝ] := Quaternion.basisJ ℝ
    have hdecomp := (example_x_sub_i_decomposition
      (Quaternion.isPureRootNegOne_basisJ (R := ℝ)).sq_eq_neg_one
      basisJ_ne_basisI basisJ_ne_neg_basisI).1
    let c : ℍ[ℝ] := (jb * Quaternion.basisI ℝ - Quaternion.basisI ℝ * jb)⁻¹
    let nj : QuatPoly1 := AddMonoidAlgebra.single 0 (-jb)
    let u₀ : QuatPoly1 := nj * (-(AddMonoidAlgebra.single 0 (jb * c * jb)))
    let u₁ : QuatPoly1 := nj * AddMonoidAlgebra.single 0 (jb * c)
    have hjb_eq : j_p = -((jb * c * jb) • (x - i_p)) + ((jb * c) • (x - i_p)) * j_p := by
      have hj1 : jb • (1 : QuatPoly1) = j_p := by
        change jb • (1 : QuatPoly1) = AddMonoidAlgebra.single 0 jb
        rw [← single_zero_mul_eq_smul, mul_one]
      simpa [hj1, c, jb] using hdecomp
    have hnj : nj * j_p = 1 := by
      change AddMonoidAlgebra.single 0 (-jb) * AddMonoidAlgebra.single 0 jb = 1
      rw [AddMonoidAlgebra.single_mul_single, zero_add, neg_mul, ← sq,
        (Quaternion.isPureRootNegOne_basisJ (R := ℝ)).sq_eq_neg_one, neg_neg]; rfl
    have h1_eq : (1 : QuatPoly1) = u₀ * (x - i_p) + u₁ * (x - i_p) * j_p := by
      calc (1 : QuatPoly1) = nj * j_p := hnj.symm
        _ = nj * (-((jb * c * jb) • (x - i_p)) + ((jb * c) • (x - i_p)) * j_p) :=
            congrArg (nj * ·) hjb_eq
        _ = u₀ * (x - i_p) + u₁ * (x - i_p) * j_p := by
            rw [mul_add, ← single_zero_mul_eq_smul, ← single_zero_mul_eq_smul]
            simp only [u₀, u₁, neg_mul, mul_assoc]
    have hxf : (x - i_p) * (x - F) = x * (x - i_p) - g := by
      rw [mul_sub (x - i_p) x F, ← (AddMonoidAlgebra.centralX_commute 0 (x - i_p)).eq]
    have hF_eq : F = ((u₀ + u₁ * x) * g) + (-(u₁ * g)) * F := by
      calc F = (u₀ * (x - i_p) + u₁ * (x - i_p) * (x - F)) * F := by
            conv_lhs => rw [← one_mul F, h1_eq, (sub_sub_cancel x j_p).symm]
        _ = (u₀ * g) + u₁ * ((x - i_p) * (x - F)) * F := by simp only [g, add_mul, mul_assoc]
        _ = ((u₀ + u₁ * x) * g) + (-(u₁ * g)) * F := by
            rw [hxf]; simp only [g, add_mul, mul_sub, sub_mul, mul_assoc, neg_mul]; abel
    have hgI : g ∈ I := Ideal.subset_span (Set.mem_singleton g)
    exact mem_rightPowerSum_one_of_eq (I.mul_mem_left (u₀ + u₁ * x) hgI)
      (I.neg_mem (I.mul_mem_left u₁ hgI)) hF_eq
  have hnot_pow : ∀ N : ℕ, 1 ≤ N → F ^ N ∉ I := by
    intro N hN hmem
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 1 := ⟨N - 1, (Nat.sub_add_cancel hN).symm⟩
    obtain ⟨Q, hQ⟩ := Submodule.mem_span_singleton.mp hmem
    rw [smul_eq_mul, show (x - i_p) * (x - j_p) = (x - i_p) * F from rfl,
      ← mul_assoc, pow_succ] at hQ
    let p_i : Fin 1 → ℍ[ℝ] := fun _ ↦ Quaternion.basisI ℝ
    have hFi : AddMonoidAlgebra.commEval p_i F = Quaternion.basisI ℝ - Quaternion.basisJ ℝ :=
      commEval_linear_fin_one p_i (Quaternion.basisJ ℝ)
    have hF_ne : F ≠ 0 := fun h0 ↦ basisI_sub_basisJ_ne_zero
      (by rw [h0, AddMonoidAlgebra.commEval_zero] at hFi; exact hFi.symm)
    have hlhs : AddMonoidAlgebra.commEval p_i (F ^ m) = 0 :=
      (mul_right_cancel₀ hF_ne hQ) ▸ AddMonoidAlgebra.commEval_mul_centralX_sub_single_zero
        (mem_commPointSet_fin_one p_i) Q 0
    rcases m with _ | k
    · rw [pow_zero, AddMonoidAlgebra.commEval_one (mem_commPointSet_fin_one p_i)] at hlhs
      exact one_ne_zero hlhs
    · rw [pow_succ, AddMonoidAlgebra.commEval_mul_of_ne_zero (mem_commPointSet_fin_one p_i)
        (F ^ k) (hFi ▸ basisI_sub_basisJ_ne_zero), hFi, commConj_basisI_by_sub_basisJ] at hlhs
      let p_nj : Fin 1 → ℍ[ℝ] := fun _ ↦ -Quaternion.basisJ ℝ
      have hFnj : AddMonoidAlgebra.commEval p_nj F =
          -Quaternion.basisJ ℝ - Quaternion.basisJ ℝ := commEval_linear_fin_one p_nj _
      have hcomm_nj : ∀ s : Fin 1,
          Commute ((1 : ℍ[ℝ]) * AddMonoidAlgebra.commEval p_nj F) (p_nj s) := fun _ ↦ by
        rw [one_mul, hFnj]
        exact Commute.sub_left (Commute.refl _) (Commute.refl (Quaternion.basisJ ℝ)).neg_right
      have hpow_nj : AddMonoidAlgebra.commEval p_nj (F ^ k) =
          (-Quaternion.basisJ ℝ - Quaternion.basisJ ℝ) ^ k := by
        conv_lhs => rw [← one_smul ℍ[ℝ] F, ← single_zero_mul_eq_smul]
        rw [AddMonoidAlgebra.commEval_single_zero_mul_pow_eq_of_commute
          (mem_commPointSet_fin_one p_nj) F hcomm_nj k, one_mul, hFnj]
      change AddMonoidAlgebra.commEval p_nj (F ^ k) * _ = 0 at hlhs; rw [hpow_nj] at hlhs
      exact mul_ne_zero (pow_ne_zero k neg_two_basisJ_ne_zero) basisI_sub_basisJ_ne_zero hlhs
  exact ⟨hzl, fun htop ↦ hnot_pow 1 le_rfl (htop.symm ▸ Submodule.mem_top), hvanF, hradF,
    hrps, hnot_pow⟩

/-- Non-vacuity and separating theorem in `ℍ[x₁]`: there exist a proper left ideal `I ≠ ⊤` and a
polynomial `F` such that `F` vanishes on `𝒱(I)`, belongs to `I.leftRadical`, and satisfies
`F ^ 1 ∈ rightPowerSum I F 1`, while `F ^ N ∉ I` for every `N ≥ 1`. -/
theorem exists_leftRadical_rightPowerSum_and_not_pow_mem :
    ∃ (I : Ideal (AddMonoidAlgebra ℍ[ℝ] (Fin 1 →₀ ℕ)))
      (F : AddMonoidAlgebra ℍ[ℝ] (Fin 1 →₀ ℕ)), I ≠ ⊤ ∧
        (∀ p ∈ AddMonoidAlgebra.commZeroLocus ℍ[ℝ]
          (I : Set (AddMonoidAlgebra ℍ[ℝ] (Fin 1 →₀ ℕ))), AddMonoidAlgebra.commEval p F = 0) ∧
        F ∈ I.leftRadical ∧ F ^ 1 ∈ rightPowerSum I F 1 ∧ ∀ N : ℕ, 1 ≤ N → F ^ N ∉ I :=
  let ⟨_, hne_top, hvan, hrad, hrps, hnot_pow⟩ := separating_x_sub_i_mul_x_sub_j
  ⟨_, _, hne_top, hvan, hrad, hrps, hnot_pow⟩

end SeparatingWitnesses

end Papers.arxiv_2312_10799
