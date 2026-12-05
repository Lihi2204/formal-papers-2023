module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Drouot, Xiaowen Zhu, "Topological
   Edge Spectrum Along Curved Interfaces", arXiv:2311.00918, https://arxiv.org/abs/2311.00918,
   DOI: https://doi.org/10.1093/imrn/rnae212. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00918.HaldaneBlochProj
public import Papers.arxiv_2311_00918.Estimates
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Haldane Trace-Class Bulk Conductance and Berry Curvature Formula

This module proves trace-class membership of `bulkConductanceOp (haldaneHPos s) 0`, evaluates
its trace via discrete switch cancellation and 2D Parseval on the Brillouin torus, and expresses
$\sigma(H_+, 0)$ as the Berry curvature integral of `haldaneUnitVec` under standard Lean axioms.

## Main declarations

- `mem_traceClass_bulkConductanceOp_haldaneHPos`: trace-class membership of the bulk conductance
  commutator operator.
- `blochProjDeriv`, `discreteSwitchBracket`, `tsum_discreteSwitchBracket`,
  `bulkConductance_haldaneHPos_eq_blochProj_integral`: discrete switch cancellation and Parseval
  Bloch-projector representation for $\sigma(H_+, 0)$.
- `haldaneD`, `haldaneUnitVec`, `haldaneUnitVecDeriv`, `bulkConductance_haldaneHPos_eq_berry`:
  Pauli-matrix trace reduction to the Berry curvature integral.

## Source correspondence

Corresponds to `main2.tex` (`arXiv:2311.00918`, Section 5,
`\label{thm:3}` bulk conductance verification).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_00918

open Filter MeasureTheory Set Topology ContinuousLinearMap UnitAddTorus
open TauCeti.UnitAddTorus (smoothFunctions mem_smoothFunctions)
open scoped ComplexConjugate ENNReal InnerProductSpace lp Matrix

private abbrev T2 := UnitAddTorus (Fin 2)
private abbrev Z2 := ℤ × ℤ
private abbrev R2 := Fin 2 → ℝ
private abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ
private abbrev mCLM := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
private abbrev sfn := smoothFunctions (Fin 2)
private abbrev LL2 := LatticeL2 2 →L[ℂ] LatticeL2 2
private abbrev bFun := EuclideanSpace.basisFun (Fin 2) ℂ
private abbrev ptT2 (x : R2) : T2 := fun k ↦ (x k : UnitAddCircle)

/-! ### 1. Trace-Class Membership of `bulkConductanceOp (haldaneHPos s) 0` -/

private def zWeight (m : ℤ) : ℝ := 1 + |(m : ℝ)|
private lemma zWeight_ge_one (m : ℤ) : 1 ≤ zWeight m := le_add_of_nonneg_right (abs_nonneg (m : ℝ))
private lemma zWeight_pos (m : ℤ) : 0 < zWeight m := lt_of_lt_of_le zero_lt_one (zWeight_ge_one m)
private lemma zWeight_nonneg (m : ℤ) : 0 ≤ zWeight m := (zWeight_pos m).le
private def zwProd (p : Z2) (k : ℕ) : ℝ := zWeight p.1 ^ k * zWeight p.2 ^ k
private lemma zwProd_pos (p : Z2) (k : ℕ) : 0 < zwProd p k :=
  mul_pos (pow_pos (zWeight_pos _) k) (pow_pos (zWeight_pos _) k)
private lemma zwProd_nonneg (p : Z2) (k : ℕ) : 0 ≤ zwProd p k := (zwProd_pos p k).le
private lemma zwProd_ge_one (p : Z2) (k : ℕ) : 1 ≤ zwProd p k :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (zWeight_ge_one _)) (one_le_pow₀ (zWeight_ge_one _))
private lemma zwProd_inv_le (p : Z2) {a b : ℕ} (hab : a ≤ b) : (zwProd p b)⁻¹ ≤ (zwProd p a)⁻¹ :=
  inv_anti₀ (zwProd_pos p a) <| mul_le_mul (pow_le_pow_right₀ (zWeight_ge_one _) hab)
    (pow_le_pow_right₀ (zWeight_ge_one _) hab) (pow_nonneg (zWeight_nonneg _) _)
    (pow_nonneg (zWeight_nonneg _) _)
private def W2 (x y : Z2) : ℝ := zwProd x 3 * zwProd y 2
private lemma abs_int_le_zwProd (a b : ℤ) : |(a : ℝ)| ≤ zwProd (a, b) 1 := by
  rw [zwProd, pow_one, pow_one]
  exact (by rw [zWeight]; linarith : |(a : ℝ)| ≤ zWeight a).trans
    (le_mul_of_one_le_right (zWeight_nonneg _) (zWeight_ge_one b))

private lemma zWeight_sub_le (a b : ℤ) : zWeight a ≤ zWeight (a - b) * zWeight b := by
  have h := abs_add_le ((a - b : ℤ) : ℝ) (b : ℝ); simp only [← Int.cast_add, sub_add_cancel] at h
  rw [zWeight, zWeight, zWeight]; nlinarith [abs_nonneg ((a - b : ℤ) : ℝ), abs_nonneg (b : ℝ)]

private lemma zWeight_switch_le {a b : ℤ} (h : (0 ≤ a) ≠ (0 ≤ b)) :
    zWeight a ≤ zWeight (a - b) ∧ zWeight b ≤ zWeight (a - b) := by
  have hnat : a.natAbs ≤ (a - b).natAbs ∧ b.natAbs ≤ (a - b).natAbs := by
    rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb <;> simp_all <;> omega
  simp only [zWeight, ← Int.cast_abs, Int.abs_eq_natAbs]
  exact ⟨by exact_mod_cast Nat.add_le_add_left hnat.1 1,
    by exact_mod_cast Nat.add_le_add_left hnat.2 1⟩

private lemma summable_zWeight_inv_sq : Summable fun m : ℤ ↦ (zWeight m ^ 2)⁻¹ := by
  have hpos (n : ℕ) : zWeight (n : ℤ) = (n : ℝ) + 1 := by
    rw [zWeight]; simp [abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n), add_comm]
  have hnat : Summable fun n : ℕ ↦ (zWeight n ^ 2)⁻¹ := by
    simpa [hpos, one_div] using
      (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  refine Summable.of_nat_of_neg_add_one hnat <| Summable.of_nonneg_of_le
    (fun _ ↦ inv_nonneg.2 (sq_nonneg _)) (fun n ↦ ?_) hnat
  rw [inv_le_inv₀ (pow_pos (zWeight_pos _) 2) (pow_pos (zWeight_pos _) 2), hpos, zWeight]
  simp only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
    abs_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) n] : -((n : ℝ) + 1) < 0)]
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

private lemma summable_zwProd_inv_sq : Summable fun p : Z2 ↦ (zwProd p 2)⁻¹ :=
  (summable_mul_of_summable_norm summable_zWeight_inv_sq.norm
    summable_zWeight_inv_sq.norm).congr fun _ ↦ by rw [zwProd, mul_inv]

private lemma summable_zwProd_double_inv_sq :
    Summable fun p : Z2 × Z2 ↦ (zwProd p.1 2)⁻¹ * (zwProd p.2 2)⁻¹ :=
  summable_mul_of_summable_norm summable_zwProd_inv_sq.norm summable_zwProd_inv_sq.norm

private lemma zWeight_chain_le {a b c : ℤ} (h : (0 ≤ a) ≠ (0 ≤ b) ∨ (0 ≤ b) ≠ (0 ≤ c)) :
    (zWeight a ^ 3 * zWeight c ^ 2) * zWeight (a - b) ^ 2 ≤
      zWeight (a - b) ^ 8 * zWeight (b - c) ^ 8 := by
  have ha0 := zWeight_nonneg (a - b); have hc0 := zWeight_nonneg (b - c)
  have hp {k : ℤ} {m n : ℕ} (hmn : m ≤ n) := pow_le_pow_right₀ (zWeight_ge_one k) hmn
  have hmul {x y : ℝ} (hx : 0 ≤ x) (h1 : zWeight a ≤ x) (h2 : zWeight c ≤ y) :
      (zWeight a ^ 3 * zWeight c ^ 2) * zWeight (a - b) ^ 2 ≤
        (x ^ 3 * y ^ 2) * zWeight (a - b) ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (zWeight_nonneg _) h1 3)
      (pow_le_pow_left₀ (zWeight_nonneg _) h2 2) (pow_nonneg (zWeight_nonneg _) _)
      (pow_nonneg hx _)) (sq_nonneg _)
  rcases h with hab | hbc
  · obtain ⟨ha, hb⟩ := zWeight_switch_le hab
    have hc : zWeight c ≤ zWeight (b - c) * zWeight (a - b) :=
      (zWeight_sub_le c b).trans_eq (by simp [zWeight, Int.cast_sub, abs_sub_comm,
        mul_comm]) |>.trans (mul_le_mul_of_nonneg_left hb hc0)
    exact (hmul ha0 ha hc).trans <| (le_of_eq (by ring)).trans <| mul_le_mul
      (hp (m := 7) (by decide)) (hp (m := 2) (by decide)) (pow_nonneg hc0 _) (pow_nonneg ha0 _)
  · obtain ⟨hb, hc⟩ := zWeight_switch_le hbc
    exact (hmul (mul_nonneg ha0 hc0) ((zWeight_sub_le a b).trans (mul_le_mul_of_nonneg_left hb ha0))
      hc).trans <| (le_of_eq (by ring)).trans <| mul_le_mul
      (hp (m := 5) (by decide)) (hp (m := 5) (by decide)) (pow_nonneg hc0 _) (pow_nonneg ha0 _)

private lemma zWeight_switch_prod_le {x1 z1 y1 x2 z2 y2 : ℤ}
    (h1 : (0 ≤ x1) ≠ (0 ≤ z1)) (h2 : (0 ≤ z2) ≠ (0 ≤ y2)) :
    W2 (x1, x2) (y1, y2) * zwProd (x1 - z1, x2 - z2) 2 ≤
      zwProd (x1 - z1, x2 - z2) 8 * zwProd (z1 - y1, z2 - y2) 8 := by
  have h0 (k : ℤ) (m : ℕ) : 0 ≤ zWeight k ^ m := pow_nonneg (zWeight_nonneg k) m
  simp only [W2, zwProd]
  exact (le_of_eq (by ring)).trans <| (mul_le_mul (zWeight_chain_le (c := y1) (.inl h1))
    (zWeight_chain_le (a := x2) (.inr h2)) (mul_nonneg (mul_nonneg (h0 _ 3) (h0 _ 2)) (h0 _ 2))
    (mul_nonneg (h0 _ 8) (h0 _ 8))).trans_eq (by ring)

private lemma opBlock_opComm_indOp_haldane {s : ℝ} (hs : s ∈ Set.Ioc 0 1) (S : Set Z2) (a b : Z2) :
    opBlock (opComm (spectralProj (haldaneHPos s) 0) (indOp 2 S)) a b =
      (S.indicator (1 : Z2 → ℂ) b - S.indicator (1 : Z2 → ℂ) a) • blochKernel s (a - b) := by
  rw [opBlock_opComm_indOp, opBlock_spectralProj_haldaneHPos hs]

private lemma norm_opBlock_opComm_indOp_le {s C : ℝ} (hs : s ∈ Set.Ioc 0 1)
    (hC : ∀ n : Z2, ‖blochKernel s n‖ ≤ C / zwProd n 8) (S : Set Z2) (a b : Z2) :
    ‖opBlock (opComm (spectralProj (haldaneHPos s) 0) (indOp 2 S)) a b‖ ≤ C / zwProd (a - b) 8 := by
  rw [opBlock_opComm_indOp_haldane hs S a b, norm_smul]
  have h1 : ‖S.indicator (1 : Z2 → ℂ) b - S.indicator (1 : Z2 → ℂ) a‖ ≤ 1 := by
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb]
  exact ((mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (one_mul _).le).trans (hC (a - b))

private lemma norm_opBlock_switch_comp_le {s : ℝ} (hs : s ∈ Set.Ioc 0 1) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ n : Z2, ‖blochKernel s n‖ ≤ C / zwProd n 8) (S₁ S₂ : Set Z2) (p₁ p₂ : Z2 → ℤ)
    (hp₁ : ∀ a, a ∈ S₁ ↔ 0 ≤ p₁ a) (hp₂ : ∀ a, a ∈ S₂ ↔ 0 ≤ p₂ a)
    (hW_bound : ∀ x z y : Z2, (0 ≤ p₁ x) ≠ (0 ≤ p₁ z) → (0 ≤ p₂ z) ≠ (0 ≤ p₂ y) →
      W2 x y * zwProd (x - z) 2 ≤ zwProd (x - z) 8 * zwProd (z - y) 8) (x y : Z2) :
    ‖opBlock (opComm (spectralProj (haldaneHPos s) 0) (indOp 2 S₁) *
        opComm (spectralProj (haldaneHPos s) 0) (indOp 2 S₂)) x y‖ ≤
      (C ^ 2 * ∑' d : Z2, (zwProd d 2)⁻¹) / W2 x y := by
  let P := spectralProj (haldaneHPos s) 0
  let A := opComm P (indOp 2 S₁); let B := opComm P (indOp 2 S₂)
  have hWpos : 0 < W2 x y := mul_pos (zwProd_pos x 3) (zwProd_pos y 2)
  have hts0 : 0 ≤ ∑' d : Z2, (zwProd d 2)⁻¹ := tsum_nonneg fun _ ↦ inv_nonneg.2 (zwProd_nonneg _ 2)
  have hzero (S : Set Z2) (p : Z2 → ℤ) (hp : ∀ a, a ∈ S ↔ 0 ≤ p a) {a b : Z2}
      (he : (0 ≤ p a) = (0 ≤ p b)) : opBlock (opComm P (indOp 2 S)) a b = 0 := by
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
      simp_all [P, opBlock_opComm_indOp_haldane hs, hp a, hp b]
  have ht (z : Z2) : ‖opBlock A x z‖ * ‖opBlock B z y‖ ≤ C ^ 2 / W2 x y * (zwProd (x - z) 2)⁻¹ := by
    have hnn : 0 ≤ C ^ 2 / W2 x y * (zwProd (x - z) 2)⁻¹ :=
      mul_nonneg (div_nonneg (sq_nonneg C) hWpos.le) (inv_nonneg.2 (zwProd_nonneg _ 2))
    by_cases h1 : (0 ≤ p₁ x) = (0 ≤ p₁ z)
    · simpa [A, hzero S₁ p₁ hp₁ h1] using hnn
    · by_cases h2 : (0 ≤ p₂ z) = (0 ≤ p₂ y)
      · simpa [B, hzero S₂ p₂ hp₂ h2] using hnn
      · refine (mul_le_mul (norm_opBlock_opComm_indOp_le hs hC S₁ x z)
          (norm_opBlock_opComm_indOp_le hs hC S₂ z y) (norm_nonneg _)
          (div_nonneg hC0 (zwProd_nonneg _ 8))).trans ?_
        rw [div_mul_div_comm, ← sq]
        exact (div_le_div_of_nonneg_left (sq_nonneg C) (mul_pos hWpos (zwProd_pos _ 2))
          (hW_bound x z y h1 h2)).trans_eq (by rw [div_mul_eq_div_div, div_eq_mul_inv])
  have hdom : Summable fun z : Z2 ↦ C ^ 2 / W2 x y * (zwProd (x - z) 2)⁻¹ :=
    (((Equiv.subLeft x).summable_iff.2 summable_zwProd_inv_sq).congr fun _ ↦ rfl).mul_left _
  have hs_norm := Summable.of_nonneg_of_le (fun _ ↦ by positivity) ht hdom
  refine opNorm_le_bound _ (div_nonneg (mul_nonneg (sq_nonneg C) hts0) hWpos.le) fun v ↦ ?_
  have hle_z (z : Z2) : ‖opBlock A x z (opBlock B z y v)‖ ≤
      (‖opBlock A x z‖ * ‖opBlock B z y‖) * ‖v‖ :=
    ((le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _))).trans_eq
      (by ring)
  have hs_n := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_z (hs_norm.mul_right ‖v‖)
  refine ((hasSum_opBlock_comp_apply A B x y v).tsum_eq ▸ norm_tsum_le_tsum_norm hs_n).trans
    ((hs_n.tsum_le_tsum hle_z (hs_norm.mul_right ‖v‖)).trans ?_)
  rw [tsum_mul_right]
  exact (mul_le_mul_of_nonneg_right (hs_norm.tsum_le_tsum ht hdom) (norm_nonneg _)).trans_eq <| by
    rw [tsum_mul_left, ← (Equiv.subLeft x).tsum_eq fun d : Z2 ↦ (zwProd d 2)⁻¹]
    simp only [Equiv.subLeft_apply]; ring

private lemma norm_opBlock_switch_prod_le {s : ℝ} (hs : s ∈ Set.Ioc 0 1) :
    ∃ C ≥ 0, ∀ x y : Z2,
      ‖opBlock (opComm (spectralProj (haldaneHPos s) 0) (switchOp₁ 2 0) *
          opComm (spectralProj (haldaneHPos s) 0) (switchOp₂ 2 0)) x y‖ ≤ C / W2 x y ∧
      ‖opBlock (opComm (spectralProj (haldaneHPos s) 0) (switchOp₂ 2 0) *
          opComm (spectralProj (haldaneHPos s) 0) (switchOp₁ 2 0)) x y‖ ≤ C / W2 x y := by
  obtain ⟨C, hC0, hC⟩ := norm_blochKernel_le_pow hs 8
  refine ⟨C ^ 2 * ∑' d : Z2, (zwProd d 2)⁻¹,
    mul_nonneg (sq_nonneg C) (tsum_nonneg fun _ ↦ inv_nonneg.2 (zwProd_nonneg _ 2)),
    fun x y ↦ ⟨?_, ?_⟩⟩ <;> rw [switchOp₁_def, switchOp₂_def]
  · exact norm_opBlock_switch_comp_le hs hC0 hC _ _ Prod.fst Prod.snd
      (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (fun _ _ _ ↦ zWeight_switch_prod_le) x y
  · exact norm_opBlock_switch_comp_le hs hC0 hC _ _ Prod.snd Prod.fst
      (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (fun a b c h1 h2 ↦ by
        have h := zWeight_switch_prod_le (y1 := c.2) (x2 := a.1) h1 h2
        simp only [W2, zwProd, Prod.fst_sub, Prod.snd_sub] at h ⊢
        exact (le_of_eq (by ring)).trans (h.trans_eq (by ring))) x y

/-- Trace-class membership of the bulk Hall conductance operator
`bulkConductanceOp (haldaneHPos s) 0` for $s \in (0, 1]$. -/
theorem mem_traceClass_bulkConductanceOp_haldaneHPos {s : ℝ} (hs : s ∈ Set.Ioc 0 1) :
    bulkConductanceOp (haldaneHPos s) 0 ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (LatticeL2 2) (LatticeL2 2)).finiteSubmodule := by
  obtain ⟨C, hC0, hC⟩ := norm_opBlock_switch_prod_le hs
  let P := spectralProj (haldaneHPos s) 0
  let A := opComm (opComm P (switchOp₁ 2 0)) (opComm P (switchOp₂ 2 0))
  let w (x : Z2) : ℝ := (zwProd x 2)⁻¹; let fD (x : Z2) : ℂ := ((zwProd x 1 : ℝ) : ℂ)⁻¹
  have hw0 (x : Z2) : 0 ≤ w x := inv_nonneg.2 (zwProd_nonneg x 2)
  have hw_le1 (x : Z2) : w x ≤ 1 :=
    (zwProd_inv_le x (by decide : 0 ≤ 2)).trans_eq (by simp [zwProd])
  have hfD (x : Z2) : ‖fD x‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (zwProd_nonneg x 1)]
    exact inv_le_one_of_one_le₀ (zwProd_ge_one x 1)
  let D : LL2 := mulOp 2 fD zero_le_one hfD
  have hD_hs : D.IsHilbertSchmidt := by
    have h0 {x y : Z2} (hxy : x ≠ y) : ‖opBlock D x y‖ ^ 2 = 0 := by
      rw [opBlock_mulOp_of_ne fD zero_le_one hfD hxy, norm_zero, sq, mul_zero]
    refine isHilbertSchmidt_of_summable_opBlock_sq D <| (summable_prod_of_nonneg fun _ ↦
      sq_nonneg _).2 ⟨fun x ↦ (hasSum_single x fun _ hy ↦ h0 hy.symm).summable,
      Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) (fun x ↦ by
        rw [tsum_eq_single x fun _ hy ↦ h0 hy.symm, opBlock_mulOp_self, norm_smul, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg (zwProd_nonneg x 1)]
        exact (pow_le_pow_left₀ (mul_nonneg (inv_nonneg.2 (zwProd_nonneg x 1)) (norm_nonneg _))
          (mul_le_of_le_one_right (inv_nonneg.2 (zwProd_nonneg x 1)) norm_id_le) 2).trans_eq
          (by simp only [zwProd, pow_one]; ring)) summable_zwProd_inv_sq⟩
  let KM (x y : Z2) : FiberSpace 2 →L[ℂ] FiberSpace 2 := ((zwProd x 1 : ℝ) : ℂ) • opBlock A x y
  have hKM_le (x y : Z2) : ‖KM x y‖ ≤ (2 * C) * w x * w y := by
    have hAxy : ‖opBlock A x y‖ ≤ (2 * C) / W2 x y := by
      rw [show opBlock A x y = opBlock (opComm P (switchOp₁ 2 0) * opComm P (switchOp₂ 2 0)) x y -
          opBlock (opComm P (switchOp₂ 2 0) * opComm P (switchOp₁ 2 0)) x y by
        simp only [A, opComm_def, opBlock_sub]]
      exact (norm_sub_le _ _).trans <| by
        linarith [(hC x y).1, (hC x y).2, show 2 * C / W2 x y = C / W2 x y + C / W2 x y by ring]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (zwProd_nonneg x 1)]
    refine (mul_le_mul_of_nonneg_left hAxy (zwProd_nonneg x 1)).trans_eq ?_
    have hz := fun k : ℤ ↦ (zWeight_pos k).ne'
    dsimp only [w]; rw [W2, zwProd, zwProd, zwProd, zwProd]; field_simp [hz]
  let B : ℝ := 2 * C * ∑' d : Z2, w d
  have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg zero_le_two hC0) (tsum_nonneg hw0)
  have hsum (u : Z2) : Summable (fun v ↦ (2 * C) * w u * w v) ∧ ∑' v, (2 * C) * w u * w v ≤ B :=
    ⟨summable_zwProd_inv_sq.mul_left _, by
      rw [tsum_mul_left, mul_assoc (2 * C) (w u)]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (tsum_nonneg hw0) (hw_le1 u))
        (by positivity)⟩
  let M : LL2 := mkOfBlockKernel KM hB0 hB0
    (fun x ↦ let hy := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hKM_le x) (hsum x).1
      ⟨hy, (hy.tsum_le_tsum (hKM_le x) (hsum x).1).trans (hsum x).2⟩)
    (fun y ↦ let hpt (x : Z2) := (hKM_le x y).trans_eq (by ring : (2 * C) * w x * w y = _)
      let hx := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt (hsum y).1
      ⟨hx, (hx.tsum_le_tsum hpt (hsum y).1).trans (hsum y).2⟩)
  have hM_hs : M.IsHilbertSchmidt := isHilbertSchmidt_of_summable_opBlock_sq M <|
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun ⟨x, y⟩ ↦ by
      rw [opBlock_mkOfBlockKernel]
      have hsq (d : Z2) : w d ^ 2 ≤ w d := by nlinarith [hw_le1 d, hw0 d]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hKM_le x y) 2).trans <| (le_of_eq (by ring)).trans <|
        mul_le_mul_of_nonneg_left (mul_le_mul (hsq x) (hsq y) (sq_nonneg _) (hw0 x)) (sq_nonneg _))
      (summable_zwProd_double_inv_sq.mul_left ((2 * C) ^ 2))
  have hfac : P * A = (P ∘L D) ∘L M := by
    have hAM : A = D ∘L M := by
      rw [← ContinuousLinearMap.mul_def]; refine ext_opBlock fun x y ↦ ?_
      rw [opBlock_mulOp_mul, opBlock_mkOfBlockKernel]
      simp only [KM, fD, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
      rw [inv_mul_cancel₀ (zwProd_pos x 1).ne', Complex.ofReal_one, one_smul]
    rw [hAM]; simp only [← ContinuousLinearMap.mul_def, mul_assoc]
  rw [bulkConductanceOp_def, hfac]; exact (hD_hs.comp_left P).comp_mem_traceClass hM_hs

/-! ### 2. Discrete Switch Cancellation, Parseval Identity, and Bloch Integral -/

/-- Partial derivative $\partial_{t_a} \hat{P}_s(2\pi \mathbf{t})$ with respect to torus
coordinate $t_a$ ($a \in \{0, 1\}$). -/
def blochProjDeriv (s : ℝ) (a : Fin 2) (t : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fun x : Fin 2 → ℝ ↦ blochProjMatrix s ((2 * Real.pi) • x) i j) t (Pi.single a 1)

theorem blochProjDeriv_def (s : ℝ) (a : Fin 2) (t : Fin 2 → ℝ) :
    blochProjDeriv s a t = Matrix.of fun i j ↦
      fderiv ℝ (fun x : Fin 2 → ℝ ↦ blochProjMatrix s ((2 * Real.pi) • x) i j) t
        (Pi.single a 1) := by rfl

/-- Discrete switch-commutator indicator bracket summed in the bulk Hall conductance trace. -/
def discreteSwitchBracket (y u v : ℤ × ℤ) : ℂ :=
  ((if 0 ≤ y.1 + v.1 then (1 : ℂ) else 0) - (if 0 ≤ y.1 + u.1 + v.1 then 1 else 0)) *
      ((if 0 ≤ y.2 then 1 else 0) - (if 0 ≤ y.2 + v.2 then 1 else 0)) -
    ((if 0 ≤ y.2 + v.2 then 1 else 0) - (if 0 ≤ y.2 + u.2 + v.2 then 1 else 0)) *
      ((if 0 ≤ y.1 then 1 else 0) - (if 0 ≤ y.1 + v.1 then 1 else 0))

theorem discreteSwitchBracket_def (y u v : ℤ × ℤ) :
    discreteSwitchBracket y u v =
      ((if 0 ≤ y.1 + v.1 then (1 : ℂ) else 0) - (if 0 ≤ y.1 + u.1 + v.1 then 1 else 0)) *
          ((if 0 ≤ y.2 then 1 else 0) - (if 0 ≤ y.2 + v.2 then 1 else 0)) -
        ((if 0 ≤ y.2 + v.2 then 1 else 0) - (if 0 ≤ y.2 + u.2 + v.2 then 1 else 0)) *
          ((if 0 ≤ y.1 then 1 else 0) - (if 0 ≤ y.1 + v.1 then 1 else 0)) := by rfl

private def switchInd (k : ℤ) : ℂ := if 0 ≤ k then 1 else 0

private lemma hasSum_switchInd_diff_of_le {a b : ℤ} (h : b ≤ a) :
    HasSum (fun y : ℤ ↦ switchInd (y + a) - switchInd (y + b)) ((a - b : ℤ) : ℂ) ∧
      HasSum (fun y : ℤ ↦ ‖switchInd (y + a) - switchInd (y + b)‖) |(a - b : ℝ)| := by
  let s : Finset ℤ := Finset.Ico (-a) (-b)
  have heq (y : ℤ) : switchInd (y + a) - switchInd (y + b) = if y ∈ s then 1 else 0 := by
    simp only [switchInd, s, Finset.mem_Ico]; split_ifs <;> first | omega | norm_num
  have hcard : (s.card : ℤ) = a - b := by simp [s]; omega
  refine ⟨?_, ?_⟩
  · have h1 : ∑ y ∈ s, (switchInd (y + a) - switchInd (y + b)) = ((a - b : ℤ) : ℂ) := by
      rw [Finset.sum_eq_card_nsmul (b := (1 : ℂ)) fun y hy ↦ by simp [heq y, hy],
        nsmul_eq_mul, mul_one]; exact_mod_cast hcard
    exact h1 ▸ hasSum_sum_of_ne_finset_zero fun y hy ↦ by simp [heq y, hy]
  · have h2 : ∑ y ∈ s, ‖switchInd (y + a) - switchInd (y + b)‖ = |(a - b : ℝ)| := by
      rw [Finset.sum_eq_card_nsmul (b := (1 : ℝ)) fun y hy ↦ by simp [heq y, hy], nsmul_eq_mul,
        mul_one, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast h))]; exact_mod_cast hcard
    exact h2 ▸ hasSum_sum_of_ne_finset_zero fun y hy ↦ by simp [heq y, hy]

private lemma hasSum_switchInd_diff (a b : ℤ) :
    HasSum (fun y : ℤ ↦ switchInd (y + a) - switchInd (y + b)) ((a - b : ℤ) : ℂ) ∧
      HasSum (fun y : ℤ ↦ ‖switchInd (y + a) - switchInd (y + b)‖) |(a - b : ℝ)| := by
  rcases le_total b a with h | h
  · exact hasSum_switchInd_diff_of_le h
  · obtain ⟨hs, ht⟩ := hasSum_switchInd_diff_of_le h
    exact ⟨by simpa [neg_sub] using hs.neg, by simpa [norm_sub_rev, abs_sub_comm] using ht⟩

private lemma hasSum_switchInd_prod (a₁ b₁ a₂ b₂ : ℤ) :
    HasSum (fun y : Z2 ↦ (switchInd (y.1 + a₁) - switchInd (y.1 + b₁)) *
        (switchInd (y.2 + a₂) - switchInd (y.2 + b₂)))
      (((a₁ - b₁ : ℤ) : ℂ) * ((a₂ - b₂ : ℤ) : ℂ)) ∧
    HasSum (fun y : Z2 ↦ ‖switchInd (y.1 + a₁) - switchInd (y.1 + b₁)‖ *
        ‖switchInd (y.2 + a₂) - switchInd (y.2 + b₂)‖)
      (|((a₁ - b₁ : ℤ) : ℝ)| * |((a₂ - b₂ : ℤ) : ℝ)|) := by
  have h1 := hasSum_switchInd_diff a₁ b₁; have h2 := hasSum_switchInd_diff a₂ b₂
  have hn := summable_mul_of_summable_norm h1.2.summable.norm h2.2.summable.norm
  exact ⟨h1.1.mul h2.1 (Summable.of_norm (hn.congr fun _ ↦ (norm_mul _ _).symm)),
    by simpa only [Int.cast_sub] using h1.2.mul h2.2 (Summable.of_norm (hn.congr fun _ ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]))⟩

private lemma discreteSwitchBracket_eq (y u v : Z2) : discreteSwitchBracket y u v =
    (switchInd (y.1 + v.1) - switchInd (y.1 + (u.1 + v.1))) *
        (switchInd (y.2 + 0) - switchInd (y.2 + v.2)) -
      (switchInd (y.2 + v.2) - switchInd (y.2 + (u.2 + v.2))) *
        (switchInd (y.1 + 0) - switchInd (y.1 + v.1)) := by
  simp only [discreteSwitchBracket_def, switchInd, add_assoc, add_zero]

private lemma discreteSwitch_norm_summable_and_tsum_le (u v : Z2) :
    Summable (fun y : Z2 ↦ ‖discreteSwitchBracket y u v‖) ∧
      ∑' y : Z2, ‖discreteSwitchBracket y u v‖ ≤ 2 * (zwProd u 1 * zwProd v 1) := by
  have h1 := (hasSum_switchInd_prod v.1 (u.1 + v.1) 0 v.2).2
  have h2 : HasSum (fun y : Z2 ↦ ‖switchInd (y.2 + v.2) - switchInd (y.2 + (u.2 + v.2))‖ *
      ‖switchInd (y.1 + 0) - switchInd (y.1 + v.1)‖)
      (|((v.2 - (u.2 + v.2) : ℤ) : ℝ)| * |((0 - v.1 : ℤ) : ℝ)|) :=
    ((Equiv.prodComm ℤ ℤ).hasSum_iff.2
      (hasSum_switchInd_prod v.2 (u.2 + v.2) 0 v.1).2).congr_fun fun _ ↦ rfl
  have hle (y : Z2) : ‖discreteSwitchBracket y u v‖ ≤
      ‖switchInd (y.1 + v.1) - switchInd (y.1 + (u.1 + v.1))‖ *
          ‖switchInd (y.2 + 0) - switchInd (y.2 + v.2)‖ +
        ‖switchInd (y.2 + v.2) - switchInd (y.2 + (u.2 + v.2))‖ *
          ‖switchInd (y.1 + 0) - switchInd (y.1 + v.1)‖ := by
    rw [discreteSwitchBracket_eq]; exact (norm_sub_le _ _).trans_eq (by simp)
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle (h1.summable.add h2.summable)
  refine ⟨hsum, (hsum.tsum_le_tsum hle (h1.summable.add h2.summable)).trans ?_⟩
  rw [h1.summable.tsum_add h2.summable, h1.tsum_eq, h2.tsum_eq]
  have hbd (a₁ a₂ b₁ b₂ : ℤ) : |((b₁ - (a₁ + b₁) : ℤ) : ℝ)| * |((0 - b₂ : ℤ) : ℝ)| ≤
      (zWeight a₁ * zWeight a₂) * (zWeight b₁ * zWeight b₂) := by
    rw [show b₁ - (a₁ + b₁) = -a₁ by ring, show 0 - b₂ = -b₂ by ring]
    simpa only [Int.cast_neg, abs_neg, mul_comm (zWeight b₂) (zWeight b₁), zwProd, pow_one] using
      mul_le_mul (abs_int_le_zwProd a₁ a₂) (abs_int_le_zwProd b₂ b₁) (abs_nonneg _)
        (zwProd_nonneg _ 1)
  simp only [zwProd, pow_one]; linarith [hbd u.1 u.2 v.1 v.2, hbd u.2 u.1 v.2 v.1]

/-- Discrete switch-cancellation identity: summing `discreteSwitchBracket y u v` over
$\mathbf{y} \in \mathbb{Z}^2$ yields $u_1 v_2 - u_2 v_1$. -/
theorem tsum_discreteSwitchBracket (u v : ℤ × ℤ) :
    ∑' y : ℤ × ℤ, discreteSwitchBracket y u v = (u.1 : ℂ) * v.2 - u.2 * v.1 := by
  have h1 := (hasSum_switchInd_prod v.1 (u.1 + v.1) 0 v.2).1
  have h2 := ((Equiv.prodComm ℤ ℤ).hasSum_iff.2
    (hasSum_switchInd_prod v.2 (u.2 + v.2) 0 v.1).1).congr_fun fun _ ↦ rfl
  rw [show ((v.1 - (u.1 + v.1) : ℤ) : ℂ) * ((0 - v.2 : ℤ) : ℂ) = (u.1 : ℂ) * v.2 by push_cast; ring]
    at h1
  rw [show ((v.2 - (u.2 + v.2) : ℤ) : ℂ) * ((0 - v.1 : ℤ) : ℂ) = (u.2 : ℂ) * v.1 by push_cast; ring]
    at h2
  rw [funext fun y ↦ discreteSwitchBracket_eq y u v]; exact (h1.sub h2).tsum_eq

private abbrev K3 (s : ℝ) (p : Z2 × Z2) : M2 :=
  blochKernelMatrix s (-(p.1 + p.2)) * blochKernelMatrix s p.1 * blochKernelMatrix s p.2

private lemma hasSum_opBlock_triple_switch {s : ℝ} (hs : s ∈ Set.Ioc 0 1)
    (S₁ S₂ : Set Z2) (y : Z2) (v : FiberSpace 2) :
    HasSum (fun p : Z2 × Z2 ↦ ((S₁.indicator (1 : Z2 → ℂ) (y + p.2) -
          S₁.indicator (1 : Z2 → ℂ) (y + p.1 + p.2)) *
        (S₂.indicator (1 : Z2 → ℂ) y - S₂.indicator (1 : Z2 → ℂ) (y + p.2))) • mCLM (K3 s p) v)
      (opBlock (spectralProj (haldaneHPos s) 0 *
        opComm (spectralProj (haldaneHPos s) 0) (indOp 2 S₁) *
        opComm (spectralProj (haldaneHPos s) 0) (indOp 2 S₂)) y y v) := by
  let P := spectralProj (haldaneHPos s) 0
  let A := opComm P (indOp 2 S₁); let B := opComm P (indOp 2 S₂)
  obtain ⟨C, hC0, hC⟩ := norm_blochKernel_le_pow hs 8
  let F (z w : Z2) : FiberSpace 2 := opBlock P y z (opBlock A z w (opBlock B w y v))
  let e : Z2 × Z2 ≃ Z2 × Z2 :=
    { toFun := fun p ↦ (y + p.1 + p.2, y + p.2), invFun := fun q ↦ (q.1 - q.2, q.2 - y),
      left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp, right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp <;> ring }
  have hF_sum : Summable (Function.uncurry F) := by
    refine Summable.of_norm_bounded ((e.symm.summable_iff.2 summable_zwProd_double_inv_sq).mul_left
      (C ^ 3 * ‖v‖)) fun ⟨z, w⟩ ↦ ?_
    have hP_le : ‖opBlock P y z‖ ≤ C := by
      rw [show P = spectralProj (haldaneHPos s) 0 from rfl, opBlock_spectralProj_haldaneHPos hs]
      exact (hC (y - z)).trans (div_le_self hC0 (zwProd_ge_one _ 8))
    have hAB_le := mul_le_mul (norm_opBlock_opComm_indOp_le hs hC S₁ z w)
      (mul_le_mul_of_nonneg_right (norm_opBlock_opComm_indOp_le hs hC S₂ w y) (norm_nonneg _))
      (mul_nonneg (norm_nonneg (opBlock B w y)) (norm_nonneg v))
      (div_nonneg hC0 (zwProd_nonneg _ 8))
    have hinv := mul_le_mul (zwProd_inv_le (z - w) (by decide : 2 ≤ 8))
      (zwProd_inv_le (w - y) (by decide : 2 ≤ 8)) (inv_nonneg.2 (zwProd_nonneg _ 8))
      (inv_nonneg.2 (zwProd_nonneg _ 2))
    exact ((le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ((le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _))) (norm_nonneg _))).trans <|
      (mul_le_mul hP_le hAB_le (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _)
        (norm_nonneg _))) hC0).trans <| (le_of_eq (by simp only [div_eq_mul_inv]; ring)).trans
        (mul_le_mul_of_nonneg_left hinv (mul_nonneg (pow_nonneg hC0 3) (norm_nonneg _)))
  obtain ⟨_, hS_sum⟩ := hF_sum
  rw [mul_assoc, ← (hS_sum.prod_fiberwise fun z ↦ (hasSum_opBlock_comp_apply A B z y v).map
    (opBlock P y z) (opBlock P y z).continuous).unique (hasSum_opBlock_comp_apply P (A * B) y y v)]
  refine (e.hasSum_iff.2 hS_sum).congr_fun fun p ↦ ?_
  change _ = opBlock (spectralProj (haldaneHPos s) 0) y (y + p.1 + p.2)
    (opBlock A (y + p.1 + p.2) (y + p.2) (opBlock B (y + p.2) y v))
  rw [opBlock_spectralProj_haldaneHPos hs, opBlock_opComm_indOp_haldane hs S₁,
    opBlock_opComm_indOp_haldane hs S₂, show y - (y + p.1 + p.2) = -(p.1 + p.2) by abel,
    show y + p.1 + p.2 - (y + p.2) = p.1 by abel, show y + p.2 - y = p.2 by abel]
  simp only [smul_apply, map_smul, smul_smul, blochKernel_def, map_mul,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, mul_comm (S₂.indicator _ _ - _)]

private lemma trace_toEuclideanCLM (M : M2) :
    ∑ j : Fin 2, ⟪bFun j, mCLM M (bFun j)⟫_ℂ = M.trace := by
  have h (j : Fin 2) : (mCLM M (bFun j)) j = M j j := by
    rw [show bFun j = WithLp.toLp 2 (Pi.single j (1 : ℂ)) from by ext k; simp [Pi.single_apply],
      Matrix.toEuclideanCLM_toLp, WithLp.ofLp_toLp, Matrix.mulVec_single]; simp [Matrix.col_apply]
  rw [Fin.sum_univ_two, Matrix.trace_fin_two, EuclideanSpace.basisFun_inner,
    EuclideanSpace.basisFun_inner, h 0, h 1]

private lemma norm_trace_blochKernelTriple_le {s C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ n : Z2, ‖blochKernel s n‖ ≤ C / zwProd n 8) (p : Z2 × Z2) :
    ‖Matrix.trace (K3 s p)‖ ≤ 2 * C ^ 3 / (zwProd p.1 8 * zwProd p.2 8) := by
  have htr : ‖(K3 s p).trace‖ ≤ 2 * ‖mCLM (K3 s p)‖ := by
    rw [← trace_toEuclideanCLM]; refine (norm_sum_le _ _).trans ?_; rw [Fin.sum_univ_two]
    have hle (j : Fin 2) : ‖⟪bFun j, mCLM (K3 s p) (bFun j)⟫_ℂ‖ ≤ ‖mCLM (K3 s p)‖ :=
      ((norm_inner_le_norm _ _).trans_eq (by rw [bFun.orthonormal.norm_eq_one j, one_mul])).trans
        (((mCLM (K3 s p)).le_opNorm_of_le (bFun.orthonormal.norm_eq_one j).le).trans_eq (mul_one _))
    linarith [hle 0, hle 1]
  have hM : ‖mCLM (K3 s p)‖ ≤
      ‖blochKernel s (-(p.1 + p.2))‖ * (‖blochKernel s p.1‖ * ‖blochKernel s p.2‖) := by
    simp only [K3, map_mul, blochKernel_def, mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
  have h12 : ‖blochKernel s p.1‖ * ‖blochKernel s p.2‖ ≤ C ^ 2 / (zwProd p.1 8 * zwProd p.2 8) := by
    simpa only [div_mul_div_comm, sq] using
      mul_le_mul (hC p.1) (hC p.2) (norm_nonneg _) (div_nonneg hC0 (zwProd_nonneg _ 8))
  exact (htr.trans (mul_le_mul_of_nonneg_left hM zero_le_two)).trans <|
    (mul_le_mul_of_nonneg_left (mul_le_mul ((hC _).trans (div_le_self hC0 (zwProd_ge_one _ 8)))
      h12 (by positivity) hC0) zero_le_two).trans_eq (by ring)

private lemma summable_zwProd_triple_bound {s C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ n : Z2, ‖blochKernel s n‖ ≤ C / zwProd n 8) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (a : Z2 × Z2 → ℝ) (ha0 : ∀ p, 0 ≤ a p) (ha : ∀ p, a p ≤ zwProd p.1 1 * zwProd p.2 1) :
    Summable fun p : Z2 × Z2 ↦ C₀ * a p * ‖Matrix.trace (K3 s p)‖ := by
  refine Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (mul_nonneg hC₀ (ha0 p)) (norm_nonneg _))
    (fun p ↦ ?_) (summable_zwProd_double_inv_sq.mul_left (C₀ * (2 * C ^ 3)))
  have hz := fun k : ℤ ↦ (zWeight_pos k).ne'
  have hinv := mul_le_mul (zwProd_inv_le p.1 (by decide : 2 ≤ 7))
    (zwProd_inv_le p.2 (by decide : 2 ≤ 7)) (inv_nonneg.2 (zwProd_nonneg _ 7))
    (inv_nonneg.2 (zwProd_nonneg _ 2))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (ha p) hC₀)
    (norm_trace_blochKernelTriple_le hC0 hC p) (norm_nonneg _)
    (mul_nonneg hC₀ (mul_nonneg (zwProd_nonneg _ 1) (zwProd_nonneg _ 1)))).trans ?_
  exact (le_of_eq (by simp only [zwProd]; field_simp [hz])).trans
    (mul_le_mul_of_nonneg_left hinv (mul_nonneg hC₀ (mul_nonneg zero_le_two (pow_nonneg hC0 3))))

private lemma summable_zWeight_triple_trace {s : ℝ} (hs : s ∈ Set.Ioc 0 1) (c : ℂ)
    (i j : Z2 → ℤ) (hi : ∀ q : Z2, |(i q : ℝ)| ≤ zwProd q 1)
    (hj : ∀ q : Z2, |(j q : ℝ)| ≤ zwProd q 1) :
    Summable fun p : Z2 × Z2 ↦ c * ((i p.1 : ℂ) * (j p.2 : ℂ)) * Matrix.trace (K3 s p) := by
  obtain ⟨C, hC0, hC⟩ := norm_blochKernel_le_pow hs 8
  refine Summable.of_norm <| (summable_zwProd_triple_bound hC0 hC (norm_nonneg c)
    (fun p ↦ |(i p.1 : ℝ)| * |(j p.2 : ℝ)|) (fun _ ↦ by positivity)
    (fun p ↦ mul_le_mul (hi p.1) (hj p.2) (abs_nonneg _)
      (zwProd_nonneg _ 1))).congr fun p ↦ by simp only [norm_mul, Complex.norm_intCast]

private lemma operatorTrace_bulkConductanceOp_haldaneHPos {s : ℝ} (hs : s ∈ Set.Ioc 0 1) :
    (bulkConductanceOp (haldaneHPos s) 0).operatorTrace =
      ∑' p : Z2 × Z2, ((p.1.1 : ℂ) * p.2.2 - p.1.2 * p.2.1) * Matrix.trace (K3 s p) := by
  let T := bulkConductanceOp (haldaneHPos s) 0; let P := spectralProj (haldaneHPos s) 0
  have hTc := mem_traceClass_bulkConductanceOp_haldaneHPos hs
  have htr : T.operatorTrace = ∑' y : Z2, ∑ j : Fin 2, ⟪bFun j, opBlock T y y (bFun j)⟫_ℂ := by
    rw [← tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hTc (latticeBasis 2),
      (Summable.of_norm (summable_norm_inner_apply_of_mem_traceClass hTc
        (latticeBasis 2))).tsum_prod]
    refine tsum_congr fun y ↦ (tsum_fintype _).trans <| Finset.sum_congr rfl fun j _ ↦ ?_
    rw [latticeBasis_apply, lp.inner_eq_tsum, tsum_eq_single y fun z hz ↦ by
      rw [lp.single_apply_ne (E := fun _ : Z2 ↦ FiberSpace 2) 2 y _ hz, inner_zero_left]]
    simp [T, opBlock_apply]
  have hy_eq (y : Z2) : (∑ j : Fin 2, ⟪bFun j, opBlock T y y (bFun j)⟫_ℂ) =
      ∑' p : Z2 × Z2, discreteSwitchBracket y p.1 p.2 * (K3 s p).trace := by
    have hT_blk : opBlock T y y =
        opBlock (P * opComm P (switchOp₁ 2 0) * opComm P (switchOp₂ 2 0) -
          P * opComm P (switchOp₂ 2 0) * opComm P (switchOp₁ 2 0)) y y := by
      congr 1; simp only [T, P, bulkConductanceOp_def, opComm_def (opComm _ _), mul_sub, mul_assoc]
    have hterm (j : Fin 2) : HasSum (fun p : Z2 × Z2 ↦ discreteSwitchBracket y p.1 p.2 *
        ⟪bFun j, mCLM (K3 s p) (bFun j)⟫_ℂ) ⟪bFun j, opBlock T y y (bFun j)⟫_ℂ := by
      have hdiff := ((hasSum_opBlock_triple_switch hs {x : Z2 | 0 ≤ x.1} {x : Z2 | 0 ≤ x.2} y
        (bFun j)).sub (hasSum_opBlock_triple_switch hs {x : Z2 | 0 ≤ x.2} {x : Z2 | 0 ≤ x.1} y
        (bFun j))).map (innerSL ℂ (bFun j)) (innerSL ℂ (bFun j)).continuous
      rw [show (innerSL ℂ (bFun j)) _ = ⟪bFun j, opBlock T y y (bFun j)⟫_ℂ by
        simp [hT_blk, P, switchOp₁_def, switchOp₂_def, mul_assoc]] at hdiff
      refine hdiff.congr_fun fun p ↦ ?_
      simp only [Function.comp_apply, innerSL_apply_apply, map_sub, inner_smul_right, K3, ← sub_mul]
      congr 1; simp only [discreteSwitchBracket_def, add_assoc, Set.indicator_apply,
        Set.mem_ofPred_eq, Pi.one_apply, Prod.fst_add, Prod.snd_add]
    rw [Fin.sum_univ_two]
    exact (((hterm 0).add (hterm 1)).congr_fun fun p ↦ by
      rw [← mul_add, ← (Fin.sum_univ_two _).symm.trans
        (trace_toEuclideanCLM (K3 s p))]).tsum_eq.symm
  obtain ⟨C, hC0, hC⟩ := norm_blochKernel_le_pow hs 8
  have hs_all : Summable (Function.uncurry fun p : Z2 × Z2 ↦ fun y : Z2 ↦
      discreteSwitchBracket y p.1 p.2 * (K3 s p).trace) :=
    Summable.of_norm <| (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).2
      ⟨fun p ↦ ((discreteSwitch_norm_summable_and_tsum_le p.1 p.2).1.mul_right
        ‖(K3 s p).trace‖).congr fun y ↦ (norm_mul _ _).symm,
      Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun p ↦ by
        simpa [norm_mul, tsum_mul_right] using (mul_le_mul_of_nonneg_right
          (discreteSwitch_norm_summable_and_tsum_le p.1 p.2).2 (norm_nonneg _)).trans_eq (by ring))
        (summable_zwProd_triple_bound hC0 hC zero_le_two (fun p ↦ zwProd p.1 1 * zwProd p.2 1)
          (fun p ↦ mul_nonneg (zwProd_nonneg p.1 1) (zwProd_nonneg p.2 1)) (fun _ ↦ le_rfl))⟩
  rw [htr]; simp_rw [hy_eq]; rw [hs_all.tsum_comm]
  exact tsum_congr fun p ↦ by simp only [tsum_mul_right, tsum_discreteSwitchBracket]

private def siteModeEquiv : Z2 ≃ (Fin 2 → ℤ) where
  toFun n := ![-n.1, -n.2]; invFun k := (-k 0, -k 1)
  left_inv n := by rcases n with ⟨_, _⟩; simp
  right_inv k := by ext i; fin_cases i <;> simp

private lemma siteModeEquiv_apply (n : Z2) : siteModeEquiv n = ![-n.1, -n.2] := rfl
private lemma smooth_mul {f g : T2 → ℂ} (hf : f ∈ sfn) (hg : g ∈ sfn) :
    (fun z ↦ f z * g z) ∈ sfn :=
  mem_smoothFunctions.2 ((mem_smoothFunctions.1 hf).mul (mem_smoothFunctions.1 hg))

private lemma blochProjDeriv_eq_lineDeriv {s : ℝ} (hs : s ∈ Set.Ioc 0 1) (a i j : Fin 2) (t : R2) :
    blochProjDeriv s a t i j = lineDeriv (blochProjEntry s i j) (Pi.single a 1) (ptT2 t) := by
  have hdiff : DifferentiableAt ℝ (fun x : R2 ↦ blochProjEntry s i j (ptT2 x)) t :=
    (mem_smoothFunctions.1 (blochProjEntry_mem_smoothFunctions hs i j)).differentiable (by simp) t
  rw [lineDeriv_coe t (Pi.single a 1) hdiff, blochProjDeriv_def, Matrix.of_apply]
  congr 2; ext x; exact (blochProjEntry_apply_coe hs i j x).symm

private lemma mFourierCoeff_lineDeriv_blochProjEntry {s : ℝ} (hs : s ∈ Set.Ioc 0 1)
    (a i j : Fin 2) (n : Z2) :
    mFourierCoeff (lineDeriv (blochProjEntry s i j) (Pi.single a 1)) (siteModeEquiv n) =
      (-2 * Real.pi * Complex.I * (if a = 0 then (n.1 : ℂ) else (n.2 : ℂ))) *
        blochKernelMatrix s n i j := by
  rw [siteModeEquiv_apply, mFourierCoeff_lineDeriv (blochProjEntry_mem_smoothFunctions hs i j),
    blochKernelMatrix_eq_mFourierCoeff hs n i j]
  congr 1; fin_cases a <;> simp [Fin.sum_univ_two]

private lemma integral_torus_eq_integral_torusUnitBox (f : T2 → ℂ) :
    ∫ z : T2, f z = ∫ t in torusUnitBox, f (ptT2 t) := by
  have h1 := TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume f 0
  have h2 := UnitAddTorus.mFourierCoeff_eq_integral f 0 (fun _ ↦ (-1 / 2 : ℝ))
  simp only [neg_zero, UnitAddTorus.mFourier_zero, ContinuousMap.coe_one, Pi.one_apply,
    smul_eq_mul, one_mul] at h1 h2
  rw [← h1, h2, show {x : R2 | ∀ k : Fin 2, x k ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)} =
    torusUnitBox by ext x; simp [torusUnitBox_def, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]]

private lemma summable_norm_mFourierCoeff_prod {f : T2 → ℂ} (hf : f ∈ sfn) :
    Summable fun n : Z2 ↦ ‖mFourierCoeff f (siteModeEquiv n)‖ :=
  (siteModeEquiv.summable_iff (f := fun k ↦ ‖mFourierCoeff f k‖)).2 <| by
    simpa using TauCeti.UnitAddTorus.summable_norm_mFourierCoeff_mul_pow hf le_rfl 0

private lemma summable_triple_mFourierCoeff {f g h : T2 → ℂ}
    (hf : f ∈ sfn) (hg : g ∈ sfn) (hh : h ∈ sfn) :
    Summable fun p : Z2 × Z2 ↦ mFourierCoeff f (siteModeEquiv (-(p.1 + p.2))) *
      mFourierCoeff g (siteModeEquiv p.1) * mFourierCoeff h (siteModeEquiv p.2) :=
  Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ by
    simpa only [norm_mul, mul_assoc] using mul_le_mul_of_nonneg_right
      ((summable_norm_mFourierCoeff_prod hf).le_tsum _ fun _ _ ↦ norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    ((summable_mul_of_summable_norm (summable_norm_mFourierCoeff_prod hg).norm
      (summable_norm_mFourierCoeff_prod hh).norm).mul_left
      (∑' q : Z2, ‖mFourierCoeff f (siteModeEquiv q)‖))

private lemma integral_torus_triple_smooth {f g h : T2 → ℂ} (hf : f ∈ sfn) (hg : g ∈ sfn)
    (hh : h ∈ sfn) :
    ∫ z : T2, f z * (g z * h z) = ∑' p : Z2 × Z2, mFourierCoeff f (siteModeEquiv (-(p.1 + p.2))) *
      mFourierCoeff g (siteModeEquiv p.1) * mFourierCoeff h (siteModeEquiv p.2) := by
  let sM := siteModeEquiv; let c (φ : T2 → ℂ) (n : Z2) := mFourierCoeff φ (sM n)
  have hsf := summable_norm_mFourierCoeff_prod hf
  have hsgh := summable_mul_of_summable_norm (summable_norm_mFourierCoeff_prod hg).norm
    (summable_norm_mFourierCoeff_prod hh).norm
  have hsq : Summable fun q : (Z2 × Z2) × Z2 ↦ ‖c f q.2‖ * (‖c g q.1.1‖ * ‖c h q.1.2‖) :=
    (summable_mul_of_summable_norm hsgh.norm hsf.norm).congr fun _ ↦ mul_comm _ _
  let F (q : (Z2 × Z2) × Z2) (z : T2) : ℂ := (c f q.2 * c g q.1.1 * c h q.1.2) *
    UnitAddTorus.mFourier (d := Fin 2) (sM (q.2 + (q.1.1 + q.1.2))) z
  have hmode (a b : Z2) (z : T2) : UnitAddTorus.mFourier (d := Fin 2) (sM a) z *
      UnitAddTorus.mFourier (d := Fin 2) (sM b) z =
      UnitAddTorus.mFourier (d := Fin 2) (sM (a + b)) z := by
    rw [← UnitAddTorus.mFourier_add (x := z), show sM a + sM b = sM (a + b) by
      ext i; fin_cases i <;> simp [sM, siteModeEquiv_apply] <;> ring]
  have hs_fn {φ : T2 → ℂ} (hφ : φ ∈ sfn) (z : T2) :
      HasSum (fun n ↦ c φ n * UnitAddTorus.mFourier (d := Fin 2) (sM n) z) (φ z) :=
    (sM.hasSum_iff.2 (Pi.hasSum.1 (TauCeti.UnitAddTorus.hasSum_mFourierCoeff_smul_mFourier hφ)
      z)).congr_fun fun _ ↦ rfl
  have hF_sum (z : T2) : HasSum (fun q ↦ F q z) (f z * (g z * h z)) := by
    have hgh : HasSum (fun p : Z2 × Z2 ↦ (c g p.1 * c h p.2) *
        UnitAddTorus.mFourier (d := Fin 2) (sM (p.1 + p.2)) z) (g z * h z) :=
      ((hs_fn hg z).mul (hs_fn hh z) <| Summable.of_norm <| hsgh.congr fun p ↦ by
        simp [sM, c, UnitAddTorus.norm_mFourier_apply]).congr_fun fun p ↦ by
          dsimp [c]; rw [← hmode]; ring
    simpa only [mul_comm (g z * h z) (f z)] using (hgh.mul (hs_fn hf z) <| Summable.of_norm <|
      (summable_mul_of_summable_norm hsgh.norm hsf.norm).congr fun p ↦ by
        simp [sM, c, UnitAddTorus.norm_mFourier_apply, mul_assoc]).congr_fun fun q ↦ by
      dsimp [F, c]; rw [← hmode]; ring
  have hinter (q : (Z2 × Z2) × Z2) : ∫ z : T2, F q z =
      if q.2 = -(q.1.1 + q.1.2) then c f q.2 * c g q.1.1 * c h q.1.2 else 0 := by
    have h0 := TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume
      (⇑(UnitAddTorus.mFourier (d := Fin 2) (sM (q.2 + (q.1.1 + q.1.2))))) 0
    have heq : (0 : Fin 2 → ℤ) = sM (q.2 + (q.1.1 + q.1.2)) ↔ q.2 = -(q.1.1 + q.1.2) := by
      rw [eq_comm, show (0 : Fin 2 → ℤ) = sM 0 from by ext i; fin_cases i <;> simp [sM,
        siteModeEquiv_apply], sM.apply_eq_iff_eq, add_eq_zero_iff_eq_neg]
    simp only [neg_zero, UnitAddTorus.mFourier_zero, ContinuousMap.coe_one, Pi.one_apply,
      smul_eq_mul, one_mul] at h0
    simp [F, integral_const_mul, ← h0, TauCeti.UnitAddTorus.mFourierCoeff_mFourier,
      Pi.single_apply, heq]
  have hs_ite : Summable fun q : (Z2 × Z2) × Z2 ↦
      if q.2 = -(q.1.1 + q.1.2) then c f q.2 * c g q.1.1 * c h q.1.2 else 0 :=
    Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ by
      split_ifs <;> [exact le_of_eq (by simp [mul_assoc]); (rw [norm_zero]; positivity)]) hsq
  have hint_tsum : ∑' q, ∫ z : T2, F q z = ∫ z : T2, ∑' q, F q z :=
    integral_tsum_of_summable_integral_norm (fun q ↦
      TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions (Submodule.smul_mem _ _
        (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions _)))
      (hsq.congr fun q ↦ by simp [F, UnitAddTorus.norm_mFourier_apply, mul_assoc])
  rw [integral_congr_ae (.of_forall fun z ↦ (hF_sum z).tsum_eq.symm), ← hint_tsum]
  simp_rw [hinter]; rw [hs_ite.tsum_prod]
  exact tsum_congr fun p ↦ by
    rw [tsum_eq_single (-(p.1 + p.2)) fun r hr ↦ ite_eq_right_iff.2 fun h ↦ (hr h).elim,
      ite_eq_left_iff.2 fun h ↦ (h rfl).elim]

private def trEntry (s : ℝ) (a b : Fin 2) (q : Fin 2 × Fin 2 × Fin 2) (z : T2) : ℂ :=
  blochProjEntry s q.1 q.2.1 z * (lineDeriv (blochProjEntry s q.2.1 q.2.2) (Pi.single a 1) z *
    lineDeriv (blochProjEntry s q.2.2 q.1) (Pi.single b 1) z)

private def trTerm (s : ℝ) (a b : Fin 2) (q : Fin 2 × Fin 2 × Fin 2) (p : Z2 × Z2) : ℂ :=
  (-2 * Real.pi * Complex.I) ^ 2 *
    ((if a = 0 then (p.1.1 : ℂ) else p.1.2) * (if b = 0 then (p.2.1 : ℂ) else p.2.2)) *
    (blochKernelMatrix s (-(p.1 + p.2)) q.1 q.2.1 * blochKernelMatrix s p.1 q.2.1 q.2.2 *
      blochKernelMatrix s p.2 q.2.2 q.1)

private lemma trTerm_sum_eq (s : ℝ) (a b : Fin 2) (p : Z2 × Z2) :
    (∑ q : Fin 2 × Fin 2 × Fin 2, trTerm s a b q p) = (-2 * Real.pi * Complex.I) ^ 2 *
      ((if a = 0 then (p.1.1 : ℂ) else p.1.2) * (if b = 0 then (p.2.1 : ℂ) else p.2.2)) *
      Matrix.trace (K3 s p) := by
  simp only [trTerm, K3, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two]; ring

private lemma trace_blochProj_deriv_eq_trEntry_sum {s : ℝ} (hs : s ∈ Set.Ioc 0 1) (a b : Fin 2)
    (t : R2) :
    Matrix.trace (blochProjMatrix s ((2 * Real.pi) • t) *
        (blochProjDeriv s a t * blochProjDeriv s b t)) =
      ∑ q : Fin 2 × Fin 2 × Fin 2, trEntry s a b q (ptT2 t) := by
  simp only [trEntry, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    blochProjEntry_apply_coe hs, blochProjDeriv_eq_lineDeriv hs, Fintype.sum_prod_type,
    Fin.sum_univ_two]; ring

private lemma integral_torusUnitBox_blochProj_deriv_prod {s : ℝ} (hs : s ∈ Set.Ioc 0 1)
    (a b : Fin 2) :
    (∫ t in torusUnitBox, Matrix.trace (blochProjMatrix s ((2 * Real.pi) • t) *
        (blochProjDeriv s a t * blochProjDeriv s b t))) =
      ∑' p : Z2 × Z2, (-2 * Real.pi * Complex.I) ^ 2 *
        ((if a = 0 then (p.1.1 : ℂ) else p.1.2) * (if b = 0 then (p.2.1 : ℂ) else p.2.2)) *
        Matrix.trace (K3 s p) := by
  have hsm := blochProjEntry_mem_smoothFunctions hs
  have hl (c i j : Fin 2) := lineDeriv_mem_smoothFunctions (hsm i j) (Pi.single c 1)
  have hint (q : Fin 2 × Fin 2 × Fin 2) : Integrable (trEntry s a b q) :=
    TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions <|
      smooth_mul (hsm q.1 q.2.1) (smooth_mul (hl a q.2.1 q.2.2) (hl b q.2.2 q.1))
  have hconv (q : Fin 2 × Fin 2 × Fin 2) (p : Z2 × Z2) :
      mFourierCoeff (blochProjEntry s q.1 q.2.1) (siteModeEquiv (-(p.1 + p.2))) *
        mFourierCoeff (lineDeriv (blochProjEntry s q.2.1 q.2.2) (Pi.single a 1))
          (siteModeEquiv p.1) *
        mFourierCoeff (lineDeriv (blochProjEntry s q.2.2 q.1) (Pi.single b 1))
          (siteModeEquiv p.2) = trTerm s a b q p := by
    rw [siteModeEquiv_apply (-(p.1 + p.2)),
      ← blochKernelMatrix_eq_mFourierCoeff hs (-(p.1 + p.2)) q.1 q.2.1,
      mFourierCoeff_lineDeriv_blochProjEntry hs a q.2.1 q.2.2 p.1,
      mFourierCoeff_lineDeriv_blochProjEntry hs b q.2.2 q.1 p.2]
    dsimp only [trTerm]; ring
  have hT_eq : (∫ t in torusUnitBox, Matrix.trace (blochProjMatrix s ((2 * Real.pi) • t) *
      (blochProjDeriv s a t * blochProjDeriv s b t))) =
      ∫ z : T2, ∑ q : Fin 2 × Fin 2 × Fin 2, trEntry s a b q z := by
    rw [integral_torus_eq_integral_torusUnitBox, torusUnitBox_def]
    exact setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun t _ ↦
      trace_blochProj_deriv_eq_trEntry_sum hs a b t
  rw [hT_eq, integral_finsetSum Finset.univ fun q _ ↦ hint q]
  simp_rw [trEntry, fun q ↦ (integral_torus_triple_smooth (hsm q.1 q.2.1)
    (hl a q.2.1 q.2.2) (hl b q.2.2 q.1)).trans (tsum_congr (hconv q))]
  rw [← Summable.tsum_finsetSum fun q _ ↦ (summable_triple_mFourierCoeff (hsm q.1 q.2.1)
    (hl a q.2.1 q.2.2) (hl b q.2.2 q.1)).congr (hconv q)]
  exact tsum_congr (trTerm_sum_eq s a b)

/-- Parseval Bloch-projector formula for the bulk Hall conductance of `haldaneHPos s`:
$$\sigma(H_+, 0) = \frac{i}{2\pi} \int_{[-1/2, 1/2]^2}
\mathrm{Tr}\big(\hat{P}_s(2\pi \mathbf{t}) [\partial_{t_1}\hat{P}_s(2\pi \mathbf{t}),
\partial_{t_2}\hat{P}_s(2\pi \mathbf{t})]\big)\, d\mathbf{t}.$$ -/
theorem bulkConductance_haldaneHPos_eq_blochProj_integral {s : ℝ} (hs : s ∈ Set.Ioc 0 1) :
    bulkConductance (haldaneHPos s) 0 = (Complex.I / (2 * Real.pi)) *
      ∫ t in torusUnitBox, Matrix.trace (blochProjMatrix s ((2 * Real.pi) • t) *
        (blochProjDeriv s 0 t * blochProjDeriv s 1 t -
          blochProjDeriv s 1 t * blochProjDeriv s 0 t)) := by
  let f (a b : Fin 2) (t : R2) := Matrix.trace (blochProjMatrix s ((2 * Real.pi) • t) *
    (blochProjDeriv s a t * blochProjDeriv s b t))
  have hi (a b : Fin 2) : IntegrableOn (f a b) torusUnitBox := by
    have hP (i j : Fin 2) := (contDiff_blochProjMatrix_entry hs i j).continuous
    have hD (c i j : Fin 2) : Continuous (fun t : R2 ↦ blochProjDeriv s c t i j) :=
      ((contDiff_blochProjMatrix_entry hs i j).continuous_fderiv (by simp)).clm_apply
        continuous_const
    have hcont : Continuous (f a b) := by
      simp_rw [f, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]; fun_prop
    rw [torusUnitBox_def]
    exact (hcont.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦
      isCompact_Icc)).mono_set (Set.pi_mono fun _ _ ↦ Set.Ioc_subset_Icc_self)
  have hint_sub : (∫ t in torusUnitBox, Matrix.trace (blochProjMatrix s ((2 * Real.pi) • t) *
        (blochProjDeriv s 0 t * blochProjDeriv s 1 t -
          blochProjDeriv s 1 t * blochProjDeriv s 0 t))) =
      (∫ t in torusUnitBox, f 0 1 t) - ∫ t in torusUnitBox, f 1 0 t := by
    rw [← integral_sub (hi 0 1) (hi 1 0), torusUnitBox_def]
    exact setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun _ _ ↦ by
      simp only [f, mul_sub, Matrix.trace_sub]
  have hs01 := summable_zWeight_triple_trace hs ((-2 * Real.pi * Complex.I) ^ 2) Prod.fst Prod.snd
    (fun q ↦ abs_int_le_zwProd q.1 q.2)
    (fun q ↦ (abs_int_le_zwProd q.2 q.1).trans_eq (by simp [zwProd, mul_comm]))
  have hs10 := summable_zWeight_triple_trace hs ((-2 * Real.pi * Complex.I) ^ 2) Prod.snd Prod.fst
    (fun q ↦ (abs_int_le_zwProd q.2 q.1).trans_eq (by simp [zwProd, mul_comm]))
    (fun q ↦ abs_int_le_zwProd q.1 q.2)
  rw [hint_sub, integral_torusUnitBox_blochProj_deriv_prod hs 0 1,
    integral_torusUnitBox_blochProj_deriv_prod hs 1 0]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero] at *
  rw [← hs01.tsum_sub hs10, show (∑' p : Z2 × Z2, ((-2 * Real.pi * Complex.I) ^ 2 *
        ((p.1.1 : ℂ) * p.2.2) * Matrix.trace (K3 s p) -
        (-2 * Real.pi * Complex.I) ^ 2 * ((p.1.2 : ℂ) * p.2.1) * Matrix.trace (K3 s p))) =
      (-2 * Real.pi * Complex.I) ^ 2 * (bulkConductanceOp (haldaneHPos s) 0).operatorTrace by
    rw [operatorTrace_bulkConductanceOp_haldaneHPos hs, ← tsum_mul_left]
    exact tsum_congr fun p ↦ by ring, bulkConductance_def, ← mul_assoc]
  congr 1; rw [show (Complex.I / (2 * Real.pi)) * (-2 * (Real.pi : ℂ) * Complex.I) ^ 2 =
      2 * (Real.pi : ℂ) * Complex.I ^ 2 * Complex.I by field_simp [Real.pi_ne_zero],
    Complex.I_sq]; ring

/-! ### 3. Haldane Vector Field `d`, Unit Vector `n`, and Berry Curvature Formula -/

/-- Three-component Bloch vector $\mathbf{d}_s(\xi) = (\mathrm{Re}\,\omega(\xi),
\mathrm{Im}\,\omega(\xi), -2 s\,\eta(\xi)) \in \mathbb{R}^3$. -/
def haldaneD (s : ℝ) (ξ : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![(haldaneOmega ξ).re, (haldaneOmega ξ).im, -2 * s * haldaneEta ξ]

theorem haldaneD_def (s : ℝ) (ξ : Fin 2 → ℝ) : haldaneD s ξ =
    ![(haldaneOmega ξ).re, (haldaneOmega ξ).im, -2 * s * haldaneEta ξ] := by rfl

/-- Unit Bloch vector $\mathbf{n}_s(\mathbf{t}) = \lambda_s(2\pi \mathbf{t})^{-1}
\mathbf{d}_s(2\pi \mathbf{t}) \in S^2$ on $\mathbb{R}^2$. -/
def haldaneUnitVec (s : ℝ) (t : Fin 2 → ℝ) : Fin 3 → ℝ :=
  (haldaneLambda s ((2 * Real.pi) • t))⁻¹ • haldaneD s ((2 * Real.pi) • t)

theorem haldaneUnitVec_def (s : ℝ) (t : Fin 2 → ℝ) : haldaneUnitVec s t =
    (haldaneLambda s ((2 * Real.pi) • t))⁻¹ • haldaneD s ((2 * Real.pi) • t) := by rfl

/-- Partial derivative $\partial_{t_a} \mathbf{n}_s(\mathbf{t})$ for $a \in \{0, 1\}$. -/
def haldaneUnitVecDeriv (s : ℝ) (a : Fin 2) (t : Fin 2 → ℝ) : Fin 3 → ℝ :=
  fderiv ℝ (haldaneUnitVec s) t (Pi.single a 1)

theorem haldaneUnitVecDeriv_def (s : ℝ) (a : Fin 2) (t : Fin 2 → ℝ) :
    haldaneUnitVecDeriv s a t = fderiv ℝ (haldaneUnitVec s) t (Pi.single a 1) := by rfl

theorem haldaneD_comp_add_int (s : ℝ) (x : Fin 2 → ℝ) (m : Fin 2 → ℤ) :
    haldaneD s ((2 * Real.pi) • (x + fun i ↦ (m i : ℝ))) = haldaneD s ((2 * Real.pi) • x) := by
  simp only [haldaneD_def, haldaneOmega_comp_add_int, haldaneEta_comp_add_int]

theorem haldaneUnitVec_add_int (s : ℝ) (x : Fin 2 → ℝ) (m : Fin 2 → ℤ) :
    haldaneUnitVec s (x + fun i ↦ (m i : ℝ)) = haldaneUnitVec s x := by
  simp only [haldaneUnitVec_def, haldaneLambda_comp_add_int, haldaneD_comp_add_int]

theorem contDiff_haldaneD_comp (s : ℝ) :
    ContDiff ℝ ⊤ (fun t : Fin 2 → ℝ ↦ haldaneD s ((2 * Real.pi) • t)) := by
  refine contDiff_pi.2 fun k ↦ ?_; fin_cases k
  · exact Complex.reCLM.contDiff.comp contDiff_haldaneOmega_comp
  · exact Complex.imCLM.contDiff.comp contDiff_haldaneOmega_comp
  · exact contDiff_const.mul contDiff_haldaneEta_comp

theorem contDiff_haldaneUnitVec {s : ℝ} (hs : s ∈ Set.Ioc 0 1) :
    ContDiff ℝ ⊤ (haldaneUnitVec s) := by
  simp only [funext (haldaneUnitVec_def s)]
  exact ((contDiff_haldaneLambda_comp_of_mem hs).inv fun t ↦
    (haldaneLambda_pos_of_mem hs _).ne').smul (contDiff_haldaneD_comp s)

theorem dotProduct_haldaneD_self (s : ℝ) (ξ : Fin 2 → ℝ) :
    haldaneD s ξ ⬝ᵥ haldaneD s ξ = haldaneLambda s ξ ^ 2 := by
  rw [haldaneD_def, haldaneLambda_def, Real.sq_sqrt (by positivity), dotProduct, Fin.sum_univ_three]
  simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

theorem dotProduct_haldaneUnitVec_self {s : ℝ} (hs : s ∈ Set.Ioc 0 1) (t : Fin 2 → ℝ) :
    haldaneUnitVec s t ⬝ᵥ haldaneUnitVec s t = 1 := by
  rw [haldaneUnitVec_def, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    dotProduct_haldaneD_self]
  field_simp [(haldaneLambda_pos_of_mem hs _).ne']

private def pauliMat (v : Fin 3 → ℝ) : M2 :=
  !![(v 2 : ℂ), (v 0 : ℂ) - Complex.I * v 1; (v 0 : ℂ) + Complex.I * v 1, -(v 2 : ℂ)]

private def pauliEntryCLM (i j : Fin 2) : (Fin 3 → ℝ) →L[ℝ] ℂ :=
  let p (k : Fin 3) := Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) k)
  match i, j with
  | 0, 0 => p 2 | 0, 1 => p 0 - Complex.I • p 1 | 1, 0 => p 0 + Complex.I • p 1 | 1, 1 => -p 2

private lemma pauliEntryCLM_apply (i j : Fin 2) (v : Fin 3 → ℝ) :
    pauliEntryCLM i j v = pauliMat v i j := by
  fin_cases i <;> fin_cases j <;> simp [pauliEntryCLM, pauliMat]

private lemma blochProjMatrix_eq_pauliMat (s : ℝ) (t : R2) :
    blochProjMatrix s ((2 * Real.pi) • t) = (1 / 2 : ℂ) • (1 - pauliMat (haldaneUnitVec s t)) := by
  have hsym : haldaneSymbolMatrix s 1 ((2 * Real.pi) • t) =
      pauliMat (haldaneD s ((2 * Real.pi) • t)) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliMat, haldaneD_def, haldaneSymbolMatrix_def, Complex.ext_iff]
  rw [blochProjMatrix_def, hsym]
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, haldaneUnitVec_def] <;> ring

private lemma blochProjDeriv_eq_pauliMat {s : ℝ} (hs : s ∈ Set.Ioc 0 1) (a : Fin 2) (t : R2) :
    blochProjDeriv s a t = -(1 / 2 : ℂ) • pauliMat (haldaneUnitVecDeriv s a t) := by
  ext i j
  rw [blochProjDeriv_def, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ← pauliEntryCLM_apply]
  have hder : HasFDerivAt (fun x : R2 ↦ blochProjMatrix s ((2 * Real.pi) • x) i j)
      (0 + (-(1 / 2 : ℂ) • pauliEntryCLM i j).comp (fderiv ℝ (haldaneUnitVec s) t)) t := by
    rw [show (fun x : R2 ↦ blochProjMatrix s ((2 * Real.pi) • x) i j) = fun x ↦
        (1 / 2 : ℂ) * (1 : M2) i j + ((-(1 / 2 : ℂ) • pauliEntryCLM i j) (haldaneUnitVec s x)) by
      ext x; rw [blochProjMatrix_eq_pauliMat, Matrix.smul_apply, Matrix.sub_apply, smul_apply,
        pauliEntryCLM_apply, smul_eq_mul]; ring]
    exact (hasFDerivAt_const _ t).add ((-(1 / 2 : ℂ) • pauliEntryCLM i j).hasFDerivAt.comp t
      ((contDiff_haldaneUnitVec hs).differentiable (by simp) t).hasFDerivAt)
  rw [zero_add] at hder; rw [hder.fderiv]; rfl

private lemma trace_pauliMat_comm_sub (n a b : Fin 3 → ℝ) :
    Matrix.trace ((1 / 2 : ℂ) • (1 - pauliMat n) *
        ((-(1 / 2 : ℂ) • pauliMat a) * (-(1 / 2 : ℂ) • pauliMat b) -
          (-(1 / 2 : ℂ) • pauliMat b) * (-(1 / 2 : ℂ) • pauliMat a))) =
      -(Complex.I / 2) * ((n ⬝ᵥ (a ⨯₃ b) : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [pauliMat, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    dotProduct, Fin.sum_univ_three, cross_apply] <;> ring

/-- Berry curvature integral formula for the bulk Hall conductance of `haldaneHPos s`:
$$\sigma(H_+, 0) = \frac{1}{4\pi} \int_{[-1/2, 1/2]^2}
\mathbf{n}_s(\mathbf{t}) \cdot (\partial_{t_1}\mathbf{n}_s(\mathbf{t}) \times
\partial_{t_2}\mathbf{n}_s(\mathbf{t}))\, d\mathbf{t}.$$ -/
theorem bulkConductance_haldaneHPos_eq_berry {s : ℝ} (hs : s ∈ Set.Ioc 0 1) :
    bulkConductance (haldaneHPos s) 0 = ((1 / (4 * Real.pi) : ℝ) : ℂ) *
      (((∫ t in torusUnitBox, (haldaneUnitVec s t ⬝ᵥ
        (haldaneUnitVecDeriv s 0 t ⨯₃ haldaneUnitVecDeriv s 1 t) : ℝ)) : ℝ) : ℂ) := by
  rw [bulkConductance_haldaneHPos_eq_blochProj_integral hs]
  have heq (t : R2) : Matrix.trace (blochProjMatrix s ((2 * Real.pi) • t) *
        (blochProjDeriv s 0 t * blochProjDeriv s 1 t -
          blochProjDeriv s 1 t * blochProjDeriv s 0 t)) = -(Complex.I / 2) *
      ((haldaneUnitVec s t ⬝ᵥ (haldaneUnitVecDeriv s 0 t ⨯₃ haldaneUnitVecDeriv s 1 t) : ℝ) :
        ℂ) := by
    rw [blochProjMatrix_eq_pauliMat, blochProjDeriv_eq_pauliMat hs 0,
      blochProjDeriv_eq_pauliMat hs 1, trace_pauliMat_comm_sub]
  simp_rw [heq, integral_const_mul, integral_complex_ofReal, ← mul_assoc]
  congr 1; push_cast; rw [mul_neg, div_mul_div_comm, Complex.I_mul_I]; ring

end Papers.arxiv_2311_00918
