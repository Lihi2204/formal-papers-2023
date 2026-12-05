module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. del Carmen Listán-García, María Pilar
   Romero de la Rosa, "Korovkin-type approximation results through summability methods in the
   Applied Science", arXiv:2307.02515, https://arxiv.org/abs/2307.02515v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02515.SummabilityPreservers
public import Papers.arxiv_2307_02515.KorovkinAlgebraic
public import Papers.arxiv_2307_02515.KorovkinPeriodic
public import PaperLib.Analysis.SequenceSpace.Summability.ModulusFunction
public import PaperLib.Analysis.SequenceSpace.Summability.ModulusCesaro

import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Modulus Statistical and Modulus Strong Cesàro Convergence for Korovkin Theorems

This module formalizes Corollary 3.7 of `main.tex`
(`arXiv:2307.02515v1`, Section 3, lines 467–501):

* `f`-strong Cesàro summability and `f`-statistical convergence on real normed spaces for an
  unbounded modulus function `f : ℝ → ℝ`;
* Preservation of strict norm inequalities by `f`-strong Cesàro convergence for every unbounded
  modulus function `f`, and preservation of relaxed norm inequalities when `f` is a compatible
  modulus function (León-Saavedra et al. 2019);
* Preservation of relaxed norm inequalities by `f`-statistical convergence for every unbounded
  modulus function `f`;
* Both algebraic (`C([0, 1], ℝ)`) and trigonometric (`C(AddCircle (2 * Real.pi), ℝ)`) Korovkin
  approximation theorems for `f`-statistical convergence and compatible `f`-strong Cesàro
  convergence.

## Main declarations

* `Papers.arxiv_2307_02515.fStrongCesaroSummabilityMethod`,
  `Papers.arxiv_2307_02515.fStatSummabilityMethod`: `f`-strong Cesàro and `f`-statistical
  linear summability methods on real normed spaces.
* `Papers.arxiv_2307_02515.fStrongCesaroSummabilityMethod_preservesInequalities`,
  `Papers.arxiv_2307_02515.fStrongCesaroSummabilityMethod_preservesRelaxedInequalities`,
  `Papers.arxiv_2307_02515.fStatSummabilityMethod_preservesRelaxedInequalities`,
  `Papers.arxiv_2307_02515.fStatSummabilityMethod_preservesInequalities`: inequality-preservation
  properties.
* `Papers.arxiv_2307_02515.korovkin_algebraic_fStat`,
  `Papers.arxiv_2307_02515.korovkin_periodic_fStat`,
  `Papers.arxiv_2307_02515.korovkin_algebraic_fStrongCesaro`,
  `Papers.arxiv_2307_02515.korovkin_periodic_fStrongCesaro`: Corollary 3.7.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.02515v1`, Section 3,
lines 467–501):
* Modulus functions and `f`-statistical / `f`-strong Cesàro convergence (lines 467–483):
  `fStrongCesaroSummabilityMethod`, `fStatSummabilityMethod`.
* Corollary 3.7 (lines 484–501): `fStrongCesaroSummabilityMethod_preservesInequalities`,
  `fStrongCesaroSummabilityMethod_preservesRelaxedInequalities`,
  `fStatSummabilityMethod_preservesRelaxedInequalities`, `korovkin_algebraic_fStat`,
  `korovkin_periodic_fStat`, `korovkin_algebraic_fStrongCesaro`,
  `korovkin_periodic_fStrongCesaro`.

## Formalization Notes

See `README.md#formalization-notes` (Section 3, Corollary 3.7, lines 484–501: `f`-strong
Cesàro convergence preserves strict norm inequalities for every unbounded modulus `f`, whereas
the `ε`-relaxed Korovkin bound additionally requires compatibility of `f`; a counterexample for
`f(x) = log(x + 1)` is formalized in `ErrataCounterexamples.lean`).
-/

public section

namespace Papers.arxiv_2307_02515

open Filter Set PaperLib
open scoped Topology unitInterval

local instance instFactPosTwoMulPi_modulusApps : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private lemma norm_add_sub_tri {X : Type*} [NormedAddCommGroup X] (x y L₁ L₂ : X) :
    ‖(x + y) - (L₁ + L₂)‖ ≤ ‖x - L₁‖ + ‖y - L₂‖ := by
  simpa only [add_sub_add_comm] using norm_add_le (x - L₁) (y - L₂)

/-! ### `f`-Statistical and `f`-Strong Cesàro Convergence (Corollary 3.7) -/

section ModulusMethods

section ModulusMethodsNormed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `f`-strong Cesàro summability on a real normed space `X` for an unbounded modulus function `f`:
`x_n →^{N^f} L` iff `f (∑ k ∈ Finset.Icc 1 n, ‖x k - L‖) / f n → 0` as `n → ∞`. -/
@[expose] noncomputable def fStrongCesaroSummabilityMethod {f : ℝ → ℝ}
    (hf : SequenceSpace.IsUnboundedModulus f) : SummabilityMethod X where
  ConvergesTo x L := SequenceSpace.TendstoModulusCesaro f x L
  unique_limit h₁ h₂ := h₁.unique hf.isModulusFunction h₂
  convergesTo_zero := SequenceSpace.tendstoModulusCesaro_const hf.isModulusFunction 0
  convergesTo_add {x y L₁ L₂} hx hy := by
    rw [SequenceSpace.tendstoModulusCesaro_def] at hx hy ⊢
    refine squeeze_zero (fun n ↦ div_nonneg
      (hf.isModulusFunction.nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
      (hf.isModulusFunction.nonneg (Nat.cast_nonneg n))) (fun n ↦ ?_)
      (by simpa using hx.add hy)
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (hf.isModulusFunction.nonneg (Nat.cast_nonneg n))
    have hsum_le : ∑ k ∈ Finset.Icc 1 n, ‖(x + y) k - (L₁ + L₂)‖ ≤
        (∑ k ∈ Finset.Icc 1 n, ‖x k - L₁‖) + (∑ k ∈ Finset.Icc 1 n, ‖y k - L₂‖) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ ↦ norm_add_sub_tri (x k) (y k) L₁ L₂
    exact (hf.isModulusFunction.mono (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hsum_le).trans
      (hf.isModulusFunction.add_le
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  convergesTo_smul c {x L} hx := by
    rw [SequenceSpace.tendstoModulusCesaro_def] at hx ⊢
    obtain ⟨m, hm⟩ := exists_nat_ge ‖c‖
    refine squeeze_zero (fun n ↦ div_nonneg
      (hf.isModulusFunction.nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
      (hf.isModulusFunction.nonneg (Nat.cast_nonneg n))) (fun n ↦ ?_)
      (by simpa using hx.const_mul (m : ℝ))
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (hf.isModulusFunction.nonneg (Nat.cast_nonneg n))
    have hsum_le : ∑ k ∈ Finset.Icc 1 n, ‖(c • x) k - c • L‖ ≤
        (m : ℝ) * ∑ k ∈ Finset.Icc 1 n, ‖x k - L‖ := by
      calc
        ∑ k ∈ Finset.Icc 1 n, ‖(c • x) k - c • L‖
          = ‖c‖ * ∑ k ∈ Finset.Icc 1 n, ‖x k - L‖ := by
            simp only [Pi.smul_apply, ← smul_sub, norm_smul, ← Finset.mul_sum]
        _ ≤ (m : ℝ) * ∑ k ∈ Finset.Icc 1 n, ‖x k - L‖ :=
            mul_le_mul_of_nonneg_right hm (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    exact (hf.isModulusFunction.mono (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hsum_le).trans
      (hf.isModulusFunction.natMul_le m (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))

/-- Definitional unfolding of `(fStrongCesaroSummabilityMethod hf).ConvergesTo`. -/
lemma fStrongCesaroSummabilityMethod_convergesTo_def {f : ℝ → ℝ}
    (hf : SequenceSpace.IsUnboundedModulus f) (x : ℕ → X) (L : X) :
    (fStrongCesaroSummabilityMethod hf).ConvergesTo x L =
      SequenceSpace.TendstoModulusCesaro f x L := rfl

/-- Characterization of `(fStrongCesaroSummabilityMethod hf).ConvergesTo`. -/
@[simp, grind =]
lemma fStrongCesaroSummabilityMethod_convergesTo_iff {f : ℝ → ℝ}
    {hf : SequenceSpace.IsUnboundedModulus f} {x : ℕ → X} {L : X} :
    (fStrongCesaroSummabilityMethod hf).ConvergesTo x L ↔
      SequenceSpace.TendstoModulusCesaro f x L := Iff.rfl

/-- `f`-statistical convergence on a real normed space `X` for an unbounded modulus function `f`:
`x_n →^{S^f} L` iff for every `ε > 0`,
`f (#{k ∈ [1, n] : ε < ‖x k - L‖}) / f n → 0` as `n → ∞`. -/
@[expose] noncomputable def fStatSummabilityMethod {f : ℝ → ℝ}
    (hf : SequenceSpace.IsUnboundedModulus f) : SummabilityMethod X where
  ConvergesTo x L := SequenceSpace.TendstoModulusStat f x L
  unique_limit h₁ h₂ := h₁.unique hf.isModulusFunction h₂
  convergesTo_zero := SequenceSpace.tendstoModulusStat_const hf.isModulusFunction 0
  convergesTo_add {x y L₁ L₂} hx hy := by
    rw [SequenceSpace.tendstoModulusStat_def] at hx hy ⊢
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    refine squeeze_zero (fun n ↦ div_nonneg (hf.isModulusFunction.nonneg (Nat.cast_nonneg _))
      (hf.isModulusFunction.nonneg (Nat.cast_nonneg n))) (fun n ↦ ?_)
      (by simpa using (hx (ε / 2) hε2).add (hy (ε / 2) hε2))
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (hf.isModulusFunction.nonneg (Nat.cast_nonneg n))
    have hsub :
        (Finset.Icc 1 n).filter (fun k ↦ ε < ‖(x + y) k - (L₁ + L₂)‖) ⊆
          (Finset.Icc 1 n).filter (fun k ↦ ε / 2 < ‖x k - L₁‖) ∪
            (Finset.Icc 1 n).filter (fun k ↦ ε / 2 < ‖y k - L₂‖) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_union] at hk ⊢
      by_cases h1 : ε / 2 < ‖x k - L₁‖
      · exact Or.inl ⟨hk.1, h1⟩
      · by_cases h2 : ε / 2 < ‖y k - L₂‖
        · exact Or.inr ⟨hk.1, h2⟩
        · exfalso; push Not at h1 h2; simp only [Pi.add_apply] at hk
          linarith [norm_add_sub_tri (x k) (y k) L₁ L₂, hk.2]
    have hcard :
        (((Finset.Icc 1 n).filter (fun k ↦ ε < ‖(x + y) k - (L₁ + L₂)‖)).card : ℝ) ≤
          (((Finset.Icc 1 n).filter (fun k ↦ ε / 2 < ‖x k - L₁‖)).card : ℝ) +
            (((Finset.Icc 1 n).filter (fun k ↦ ε / 2 < ‖y k - L₂‖)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    exact (hf.isModulusFunction.mono (Nat.cast_nonneg _) hcard).trans
      (hf.isModulusFunction.add_le (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  convergesTo_smul c {x L} hx := by
    rw [SequenceSpace.tendstoModulusStat_def] at hx ⊢
    intro ε hε
    by_cases hc : c = 0
    · subst hc; refine tendsto_const_nhds.congr fun n ↦ ?_
      simp [hε.not_gt, hf.isModulusFunction.map_zero]
    · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have hcond : ∀ k, (ε < ‖(c • x) k - c • L‖) ↔ (ε / ‖c‖ < ‖x k - L‖) := fun k ↦ by
        simp only [Pi.smul_apply, ← smul_sub, norm_smul, div_lt_iff₀ hcpos, mul_comm]
      simpa only [hcond] using hx (ε / ‖c‖) (div_pos hε hcpos)

/-- Definitional unfolding of `(fStatSummabilityMethod hf).ConvergesTo`. -/
lemma fStatSummabilityMethod_convergesTo_def {f : ℝ → ℝ}
    (hf : SequenceSpace.IsUnboundedModulus f) (x : ℕ → X) (L : X) :
    (fStatSummabilityMethod hf).ConvergesTo x L =
      SequenceSpace.TendstoModulusStat f x L := rfl

/-- Characterization of `(fStatSummabilityMethod hf).ConvergesTo`. -/
@[simp, grind =]
lemma fStatSummabilityMethod_convergesTo_iff {f : ℝ → ℝ}
    {hf : SequenceSpace.IsUnboundedModulus f} {x : ℕ → X} {L : X} :
    (fStatSummabilityMethod hf).ConvergesTo x L ↔
      SequenceSpace.TendstoModulusStat f x L := Iff.rfl

/-- For every unbounded modulus function `f`, `f`-strong Cesàro convergence preserves norm
inequalities (Corollary 3.7). -/
theorem fStrongCesaroSummabilityMethod_preservesInequalities {f : ℝ → ℝ}
    (hf : SequenceSpace.IsUnboundedModulus f) :
    (fStrongCesaroSummabilityMethod (X := X) hf).PreservesInequalities := by
  intro w_seq x_seq y_seq z_seq w x y z C hC hbound hx hy hz
  rw [fStrongCesaroSummabilityMethod_convergesTo_iff,
    SequenceSpace.tendstoModulusCesaro_def] at hx hy hz ⊢
  obtain ⟨m, hm⟩ := exists_nat_ge C
  refine squeeze_zero (fun n ↦ div_nonneg
    (hf.isModulusFunction.nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    (hf.isModulusFunction.nonneg (Nat.cast_nonneg n))) (fun n ↦ ?_)
    (by simpa using ((hx.add hy).add hz).const_mul (m : ℝ))
  rw [← add_div, ← add_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (hf.isModulusFunction.nonneg (Nat.cast_nonneg n))
  set Sx : ℝ := ∑ k ∈ Finset.Icc 1 n, ‖x_seq k - x‖
  set Sy : ℝ := ∑ k ∈ Finset.Icc 1 n, ‖y_seq k - y‖
  set Sz : ℝ := ∑ k ∈ Finset.Icc 1 n, ‖z_seq k - z‖
  have hSx : 0 ≤ Sx := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hSy : 0 ≤ Sy := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hSz : 0 ≤ Sz := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hsum_le :
      ∑ k ∈ Finset.Icc 1 n, ‖w_seq k - w‖ ≤ (m : ℝ) * Sx + (m : ℝ) * Sy + (m : ℝ) * Sz := by
    calc
      ∑ k ∈ Finset.Icc 1 n, ‖w_seq k - w‖
        ≤ ∑ k ∈ Finset.Icc 1 n, (m : ℝ) * (‖x_seq k - x‖ + ‖y_seq k - y‖ + ‖z_seq k - z‖) :=
          Finset.sum_le_sum fun k _ ↦ (hbound k).trans
            (mul_le_mul_of_nonneg_right hm
              (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)))
      _ = (m : ℝ) * Sx + (m : ℝ) * Sy + (m : ℝ) * Sz := by
          simp only [Sx, Sy, Sz, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
  calc
    f (∑ k ∈ Finset.Icc 1 n, ‖w_seq k - w‖)
      ≤ f ((m : ℝ) * Sx + (m : ℝ) * Sy + (m : ℝ) * Sz) :=
        hf.isModulusFunction.mono (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hsum_le
    _ ≤ f ((m : ℝ) * Sx + (m : ℝ) * Sy) + f ((m : ℝ) * Sz) :=
        hf.isModulusFunction.add_le
          (add_nonneg (mul_nonneg (Nat.cast_nonneg m) hSx) (mul_nonneg (Nat.cast_nonneg m) hSy))
          (mul_nonneg (Nat.cast_nonneg m) hSz)
    _ ≤ (f ((m : ℝ) * Sx) + f ((m : ℝ) * Sy)) + f ((m : ℝ) * Sz) :=
        add_le_add (hf.isModulusFunction.add_le
          (mul_nonneg (Nat.cast_nonneg m) hSx) (mul_nonneg (Nat.cast_nonneg m) hSy)) le_rfl
    _ ≤ ((m : ℝ) * f Sx + (m : ℝ) * f Sy) + (m : ℝ) * f Sz :=
        add_le_add
          (add_le_add (hf.isModulusFunction.natMul_le m hSx) (hf.isModulusFunction.natMul_le m hSy))
          (hf.isModulusFunction.natMul_le m hSz)
    _ = (m : ℝ) * (f Sx + f Sy + f Sz) := by ring

/-- For any compatible modulus function `f`, `f`-strong Cesàro convergence preserves relaxed norm
inequalities. -/
theorem fStrongCesaroSummabilityMethod_preservesRelaxedInequalities {f : ℝ → ℝ}
    (hf : SequenceSpace.IsModulusFunction f) (hcomp : SequenceSpace.IsCompatibleModulus f) :
    (fStrongCesaroSummabilityMethod (X := X)
      (hf.isUnboundedModulus_of_isCompatibleModulus hcomp)).PreservesRelaxedInequalities := by
  intro w_seq x_seq y_seq z_seq w x y z hrel hx hy hz
  rw [fStrongCesaroSummabilityMethod_convergesTo_iff,
    SequenceSpace.tendstoModulusCesaro_iff_tendstoStrongCesaro hf hcomp,
    SequenceSpace.tendstoStrongCesaro_def] at hx hy hz ⊢
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨C, hC, hbound⟩ := hrel (δ / 2) (half_pos hδ)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
    (by simpa using ((hx.add hy).add hz).const_mul C :
      Filter.Tendsto (fun n : ℕ ↦
        C * ((∑ k ∈ Finset.Icc 1 n, ‖x_seq k - x‖) / (n : ℝ) +
          (∑ k ∈ Finset.Icc 1 n, ‖y_seq k - y‖) / (n : ℝ) +
          (∑ k ∈ Finset.Icc 1 n, ‖z_seq k - z‖) / (n : ℝ)))
        Filter.atTop (nhds 0)) (δ / 2) (half_pos hδ)
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnn : 0 ≤ (∑ k ∈ Finset.Icc 1 n, ‖x_seq k - x‖) / (n : ℝ) +
      (∑ k ∈ Finset.Icc 1 n, ‖y_seq k - y‖) / (n : ℝ) +
      (∑ k ∈ Finset.Icc 1 n, ‖z_seq k - z‖) / (n : ℝ) := by positivity
  have hrhs_lt : C * ((∑ k ∈ Finset.Icc 1 n, ‖x_seq k - x‖) / (n : ℝ) +
      (∑ k ∈ Finset.Icc 1 n, ‖y_seq k - y‖) / (n : ℝ) +
      (∑ k ∈ Finset.Icc 1 n, ‖z_seq k - z‖) / (n : ℝ)) < δ / 2 := by
    simpa [Real.dist_eq, abs_of_pos hC, abs_of_nonneg hnn] using hN₀ n (le_of_max_le_left hn)
  have hcard : ((Finset.Icc 1 n).card : ℝ) = (n : ℝ) := by simp
  have hfin : ∑ k ∈ Finset.Icc 1 n, ‖w_seq k - w‖ ≤ (δ / 2) * (n : ℝ) +
      C * ((∑ k ∈ Finset.Icc 1 n, ‖x_seq k - x‖) +
        (∑ k ∈ Finset.Icc 1 n, ‖y_seq k - y‖) + (∑ k ∈ Finset.Icc 1 n, ‖z_seq k - z‖)) := by
    calc
      ∑ k ∈ Finset.Icc 1 n, ‖w_seq k - w‖
        ≤ ∑ k ∈ Finset.Icc 1 n,
            (δ / 2 + C * (‖x_seq k - x‖ + ‖y_seq k - y‖ + ‖z_seq k - z‖)) :=
          Finset.sum_le_sum fun k _ ↦ hbound k
      _ = (δ / 2) * (n : ℝ) +
            C * ((∑ k ∈ Finset.Icc 1 n, ‖x_seq k - x‖) +
              (∑ k ∈ Finset.Icc 1 n, ‖y_seq k - y‖) + (∑ k ∈ Finset.Icc 1 n, ‖z_seq k - z‖)) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            nsmul_eq_mul, hcard, mul_comm (n : ℝ) (δ / 2)]
  have hsum_le : (∑ k ∈ Finset.Icc 1 n, ‖w_seq k - w‖) / (n : ℝ) ≤ δ / 2 +
      C * ((∑ k ∈ Finset.Icc 1 n, ‖x_seq k - x‖) / (n : ℝ) +
        (∑ k ∈ Finset.Icc 1 n, ‖y_seq k - y‖) / (n : ℝ) +
        (∑ k ∈ Finset.Icc 1 n, ‖z_seq k - z‖) / (n : ℝ)) := by
    rw [div_le_iff₀ hnpos]; exact hfin.trans_eq (by field_simp)
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Nat.cast_nonneg n))]
  linarith

/-- For every unbounded modulus function `f`, `f`-statistical convergence preserves relaxed norm
inequalities (Corollary 3.7). -/
theorem fStatSummabilityMethod_preservesRelaxedInequalities {f : ℝ → ℝ}
    (hf : SequenceSpace.IsUnboundedModulus f) :
    (fStatSummabilityMethod (X := X) hf).PreservesRelaxedInequalities := by
  intro w_seq x_seq y_seq z_seq w x y z hrel hx hy hz
  rw [fStatSummabilityMethod_convergesTo_iff,
    SequenceSpace.tendstoModulusStat_def] at hx hy hz ⊢
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := hrel (ε / 2) (half_pos hε)
  set δ : ℝ := ε / (6 * C)
  have hδ : 0 < δ := by positivity
  refine squeeze_zero (fun n ↦ div_nonneg (hf.isModulusFunction.nonneg (Nat.cast_nonneg _))
    (hf.isModulusFunction.nonneg (Nat.cast_nonneg n))) (fun n ↦ ?_)
    (by simpa using ((hx δ hδ).add (hy δ hδ)).add (hz δ hδ))
  rw [← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (hf.isModulusFunction.nonneg (Nat.cast_nonneg n))
  have hsub :
      (Finset.Icc 1 n).filter (fun k ↦ ε < ‖w_seq k - w‖) ⊆
        ((Finset.Icc 1 n).filter (fun k ↦ δ < ‖x_seq k - x‖) ∪
          (Finset.Icc 1 n).filter (fun k ↦ δ < ‖y_seq k - y‖)) ∪
          (Finset.Icc 1 n).filter (fun k ↦ δ < ‖z_seq k - z‖) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_union] at hk ⊢
    by_cases h1 : δ < ‖x_seq k - x‖
    · exact Or.inl (Or.inl ⟨hk.1, h1⟩)
    · by_cases h2 : δ < ‖y_seq k - y‖
      · exact Or.inl (Or.inr ⟨hk.1, h2⟩)
      · by_cases h3 : δ < ‖z_seq k - z‖
        · exact Or.inr ⟨hk.1, h3⟩
        · exfalso; push Not at h1 h2 h3
          have hle : ‖w_seq k - w‖ ≤ ε := by
            calc
              ‖w_seq k - w‖ ≤ ε / 2 + C * (‖x_seq k - x‖ + ‖y_seq k - y‖ + ‖z_seq k - z‖) :=
                hbound k
              _ ≤ ε / 2 + C * (δ + δ + δ) := by gcongr
              _ = ε := by dsimp [δ]; field_simp; ring
          linarith [hk.2]
  have hcard :
      (((Finset.Icc 1 n).filter (fun k ↦ ε < ‖w_seq k - w‖)).card : ℝ) ≤
        (((Finset.Icc 1 n).filter (fun k ↦ δ < ‖x_seq k - x‖)).card : ℝ) +
          (((Finset.Icc 1 n).filter (fun k ↦ δ < ‖y_seq k - y‖)).card : ℝ) +
          (((Finset.Icc 1 n).filter (fun k ↦ δ < ‖z_seq k - z‖)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  exact (hf.isModulusFunction.mono (Nat.cast_nonneg _) hcard).trans
    ((hf.isModulusFunction.add_le (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)).trans
      (add_le_add (hf.isModulusFunction.add_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)) le_rfl))

/-- For every unbounded modulus function `f`, `f`-statistical convergence preserves norm
inequalities. -/
theorem fStatSummabilityMethod_preservesInequalities {f : ℝ → ℝ}
    (hf : SequenceSpace.IsUnboundedModulus f) :
    (fStatSummabilityMethod (X := X) hf).PreservesInequalities :=
  SummabilityMethod.PreservesRelaxedInequalities.preservesInequalities
    (fStatSummabilityMethod_preservesRelaxedInequalities hf)

end ModulusMethodsNormed

/-- Corollary 3.7 (algebraic Korovkin theorem for `f`-statistical convergence on `C([0, 1], ℝ)` for
every unbounded modulus function `f`). -/
theorem korovkin_algebraic_fStat {f : ℝ → ℝ} (hf : SequenceSpace.IsUnboundedModulus f)
    (L : ℕ → C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ)) :
    (∀ g : C(unitInterval, ℝ),
        (fStatSummabilityMethod hf).ConvergesTo (fun n ↦ L n g) g) ↔
      (fStatSummabilityMethod hf).ConvergesTo (fun n ↦ L n algTestZero) algTestZero ∧
        (fStatSummabilityMethod hf).ConvergesTo (fun n ↦ L n algTestOne) algTestOne ∧
        (fStatSummabilityMethod hf).ConvergesTo (fun n ↦ L n algTestTwo) algTestTwo :=
  korovkin_algebraic_iff (fStatSummabilityMethod hf)
    (Or.inl (fStatSummabilityMethod_preservesRelaxedInequalities hf)) L

/-- Corollary 3.7 (periodic Korovkin theorem for `f`-statistical convergence on
`C(AddCircle (2 * Real.pi), ℝ)` for every unbounded modulus function `f`). -/
theorem korovkin_periodic_fStat {f : ℝ → ℝ} (hf : SequenceSpace.IsUnboundedModulus f)
    (L : ℕ → C(AddCircle (2 * Real.pi), ℝ) →ₚ[ℝ] C(AddCircle (2 * Real.pi), ℝ)) :
    (∀ g : C(AddCircle (2 * Real.pi), ℝ),
        (fStatSummabilityMethod hf).ConvergesTo (fun n ↦ L n g) g) ↔
      (fStatSummabilityMethod hf).ConvergesTo (fun n ↦ L n 1) 1 ∧
        (fStatSummabilityMethod hf).ConvergesTo (fun n ↦ L n periodicSin) periodicSin ∧
        (fStatSummabilityMethod hf).ConvergesTo (fun n ↦ L n periodicCos) periodicCos :=
  korovkin_periodic_iff (Or.inl (fStatSummabilityMethod_preservesRelaxedInequalities hf)) L

/-- Corollary 3.7 (algebraic Korovkin theorem for `f`-strong Cesàro convergence on `C([0, 1], ℝ)`
for any compatible modulus function `f`). -/
theorem korovkin_algebraic_fStrongCesaro {f : ℝ → ℝ} (hf : SequenceSpace.IsModulusFunction f)
    (hcomp : SequenceSpace.IsCompatibleModulus f)
    (L : ℕ → C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ)) :
    (∀ g : C(unitInterval, ℝ),
        (fStrongCesaroSummabilityMethod
          (hf.isUnboundedModulus_of_isCompatibleModulus hcomp)).ConvergesTo (fun n ↦ L n g) g) ↔
      (fStrongCesaroSummabilityMethod
          (hf.isUnboundedModulus_of_isCompatibleModulus hcomp)).ConvergesTo
            (fun n ↦ L n algTestZero) algTestZero ∧
        (fStrongCesaroSummabilityMethod
          (hf.isUnboundedModulus_of_isCompatibleModulus hcomp)).ConvergesTo
            (fun n ↦ L n algTestOne) algTestOne ∧
        (fStrongCesaroSummabilityMethod
          (hf.isUnboundedModulus_of_isCompatibleModulus hcomp)).ConvergesTo
            (fun n ↦ L n algTestTwo) algTestTwo :=
  korovkin_algebraic_iff
    (fStrongCesaroSummabilityMethod (hf.isUnboundedModulus_of_isCompatibleModulus hcomp))
    (Or.inl (fStrongCesaroSummabilityMethod_preservesRelaxedInequalities hf hcomp)) L

/-- Corollary 3.7 (periodic Korovkin theorem for `f`-strong Cesàro convergence on
`C(AddCircle (2 * Real.pi), ℝ)` for any compatible modulus function `f`). -/
theorem korovkin_periodic_fStrongCesaro {f : ℝ → ℝ} (hf : SequenceSpace.IsModulusFunction f)
    (hcomp : SequenceSpace.IsCompatibleModulus f)
    (L : ℕ → C(AddCircle (2 * Real.pi), ℝ) →ₚ[ℝ] C(AddCircle (2 * Real.pi), ℝ)) :
    (∀ g : C(AddCircle (2 * Real.pi), ℝ),
        (fStrongCesaroSummabilityMethod
          (hf.isUnboundedModulus_of_isCompatibleModulus hcomp)).ConvergesTo (fun n ↦ L n g) g) ↔
      (fStrongCesaroSummabilityMethod
          (hf.isUnboundedModulus_of_isCompatibleModulus hcomp)).ConvergesTo
            (fun n ↦ L n 1) 1 ∧
        (fStrongCesaroSummabilityMethod
          (hf.isUnboundedModulus_of_isCompatibleModulus hcomp)).ConvergesTo
            (fun n ↦ L n periodicSin) periodicSin ∧
        (fStrongCesaroSummabilityMethod
          (hf.isUnboundedModulus_of_isCompatibleModulus hcomp)).ConvergesTo
            (fun n ↦ L n periodicCos) periodicCos :=
  korovkin_periodic_iff
    (Or.inl (fStrongCesaroSummabilityMethod_preservesRelaxedInequalities hf hcomp)) L

end ModulusMethods

end Papers.arxiv_2307_02515
