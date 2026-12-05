module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Florian Chudigiewitsch,
   Sabrina Alexandra Gaube, "Logical Characterization of Algebraic Circuit Classes over Integral
   Domains", arXiv:2302.13764, https://arxiv.org/abs/2302.13764. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13764.CircuitCombinators

import Cslib.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.FanIn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Data.Fintype.Pi

/-!
# Constant-Depth Algebraic Circuits and First-Order Logic (`AC^0_R = FO_R[Arb_R] + SUM_R + PROD_R`)

This module formalizes Section 3 (`\label{section:AC^0_R-equals-FO_R}`, Theorem 3.3,
`\label{theorem:FOArb}`) of Timon Barlag, Florian Chudigiewitsch, and Sabrina Alexandra Gaube,
*"Logical Characterization of Algebraic Circuit Classes over Integral Domains"*
(`arXiv:2302.13764`).

## Main results

* `ac0_eq_foArb_sum_prod`: Theorem 3.3 (`\label{theorem:FOArb}`, `arxiv_ringcircs.tex:953-981`)
  for every infinite integral domain `R` equipped with a translation-invariant linear order
  `[LinearOrder R] [IsOrderedAddMonoid R]` (covering `ℤ`, `ℚ`, `ℝ`, lexicographically ordered `ℂ`,
  and polynomial/root-of-unity extensions):
  `ACRing R 0 = FORingExt R (Arb R) foSumProdFlags`.
* `ac0_eq_foArb_sum_prod_cmp`: Theorem 3.3 for an arbitrary strict total order `[LinearOrder R]`
  (without translation invariance) when binary `<`-comparison indicator terms `χ[t₁ < t₂]`
  (`foSumProdCmpFlags`) are included in number terms:
  `ACRing R 0 = FORingExt R (Arb R) foSumProdCmpFlags`.
* `ac0_eq_foArb_sum_prod_lexComplex`: non-degenerate joint witness on lexicographically ordered
  `ℂ = AdjoinElemTwo ℝ (-1)`, demonstrating that all hypotheses of `ac0_eq_foArb_sum_prod` hold on
  an infinite integral domain that is not a multiplicatively ordered ring.
-/

public section

namespace Papers.arxiv_2302_13764

open PaperLib PaperLib.OrderedRingCircuit Cslib Cslib.Circuits

universe u

/-! ## Direction 1: `FO_R[Arb_R] + SUM_R + PROD_R (+ CMP) ⊆ AC^0_R` -/

section LogicToAC0

/-- Evaluation of an `IndexTerm` over `circuitSig` depends only on the skeleton assignment `env`,
not on the input ring vector `x`. -/
def circuitIndexEval {n v : ℕ} (env : Fin v → Fin n) : IndexTerm circuitSig v → Fin n
  | .var i => env i
  | .app f _ => nomatch f

theorem indexTerm_eval_circuitStructure {R : Type u} {n v : ℕ} (x : Fin n → R)
    (env : Fin v → Fin n) (h : IndexTerm circuitSig v) :
    h.eval (circuitStructure x) env = circuitIndexEval env h := by
  cases h with
  | var i => simp [circuitIndexEval]
  | app f _ => exact nomatch f

private theorem prod_indicator_eq {R : Type u} [CommRing R] {ι : Type} [Fintype ι]
    (P : ι → Prop) :
    (∏ i : ι, @ite R (P i) (Classical.propDecidable _) 1 0) =
      @ite R (∀ i, P i) (Classical.propDecidable _) 1 0 := by
  by_cases h : ∀ i, P i
  · have h1 : ∀ i : ι, @ite R (P i) (Classical.propDecidable _) 1 0 = 1 :=
      fun i => by simp [h i]
    rw [Finset.prod_eq_one fun i _ => h1 i]
    simp [h]
  · have h0 : @ite R (∀ i, P i) (Classical.propDecidable _) 1 0 = 0 := by simp [h]
    rw [h0]
    push Not at h
    obtain ⟨i₀, hi₀⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

private theorem one_sub_prod_one_sub_indicator_eq {R : Type u} [CommRing R] {ι : Type} [Fintype ι]
    (P : ι → Prop) :
    1 - (∏ i : ι, (1 - @ite R (P i) (Classical.propDecidable _) 1 0)) =
      @ite R (∃ i, P i) (Classical.propDecidable _) 1 0 := by
  by_cases h : ∃ i, P i
  · have h1 : @ite R (∃ i, P i) (Classical.propDecidable _) 1 0 = 1 := by simp [h]
    rw [h1]
    obtain ⟨i₀, hi₀⟩ := h
    have hzero : ∏ i : ι, (1 - @ite R (P i) (Classical.propDecidable _) 1 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    rw [hzero, sub_zero]
  · have h0 : @ite R (∃ i, P i) (Classical.propDecidable _) 1 0 = 0 := by simp [h]
    rw [h0]
    push Not at h
    have hone : ∏ i : ι, (1 - @ite R (P i) (Classical.propDecidable _) 1 0) = 1 :=
      Finset.prod_eq_one fun i _ => by simp [h i]
    rw [hone, sub_self]

/-- Structural compilation of any `max`-free `NumTerm` into constant-depth, polynomial-size,
polynomial-fan-in algebraic circuits uniform in `n`, `aux`, and `env`. -/
private theorem numTerm_to_constDepth_circuit {R : Type u} [CommRing R] [LinearOrder R]
    {L_a : ℕ → Type} {flags : TermFlags} (hnoMax : flags.hasMax = false) :
    ∀ {v : ℕ} (t : NumTerm R circuitSig L_a flags v),
      ∃ (D : ℕ) (s B : ℕ → ℕ), PolynomiallyBounded s ∧ PolynomiallyBounded B ∧
        ∀ (n : ℕ) (aux : AuxInterp R (Fin n) L_a) (env : Fin v → Fin n),
          ∃ C : AlgebraicCircuit R n 1,
            (∀ x : Fin n → R, C.eval (algInterpretation R) x 0 =
              t.eval (circuitStructure x) aux env) ∧
            C.depth ≤ D ∧ C.size ≤ s n ∧ C.FanInAtMost (B n)
  | _, .const c =>
    ⟨1, fun _ => 1, fun _ => 0, by fun_prop, by fun_prop, fun n _ _ =>
      ⟨constCirc n c, fun x => by simp [eval_constCirc], by rw [depth_constCirc],
        by rw [size_constCirc], fanIn_constCirc n c 0⟩⟩
  | _, @NumTerm.weightApp _ _ _ _ _ k X args =>
    match k, X with
    | 1, () =>
      ⟨0, fun _ => 0, fun _ => 0, by fun_prop, by fun_prop, fun n _ env =>
        ⟨inputCirc R n (circuitIndexEval env (args 0)), fun x => by
          simp [eval_inputCirc, circuitStructure, indexTerm_eval_circuitStructure],
          by rw [depth_inputCirc], by rw [size_inputCirc], fanIn_inputCirc R n _ 0⟩⟩
  | _, .auxApp g args =>
    ⟨1, fun _ => 1, fun _ => 0, by fun_prop, by fun_prop, fun n aux env =>
      ⟨constCirc n (aux g (fun j => circuitIndexEval env (args j))), fun x => by
        simp [eval_constCirc, indexTerm_eval_circuitStructure],
        by rw [depth_constCirc], by rw [size_constCirc], fanIn_constCirc n _ 0⟩⟩
  | _, .add t₁ t₂ => by
    obtain ⟨D₁, s₁, B₁, hs₁, hB₁, ih₁⟩ := numTerm_to_constDepth_circuit hnoMax t₁
    obtain ⟨D₂, s₂, B₂, hs₂, hB₂, ih₂⟩ := numTerm_to_constDepth_circuit hnoMax t₂
    refine ⟨max D₁ D₂ + 1, fun n => s₁ n + s₂ n + 1, fun n => max (max (B₁ n) (B₂ n)) 2,
      by fun_prop, by fun_prop, fun n aux env => ?_⟩
    obtain ⟨C₁, he₁, hd₁, hsz₁, hfb₁⟩ := ih₁ n aux env
    obtain ⟨C₂, he₂, hd₂, hsz₂, hfb₂⟩ := ih₂ n aux env
    refine ⟨addCirc C₁ C₂, fun x => by simp [eval_addCirc, he₁, he₂],
      depth_addCirc_le C₁ C₂ (hd₁.trans (le_max_left _ _)) (hd₂.trans (le_max_right _ _)),
      ?_, fanIn_addCirc C₁ C₂ (hfb₁.mono (le_trans (le_max_left _ _) (le_max_left _ _)))
        (hfb₂.mono (le_trans (le_max_right _ _) (le_max_left _ _))) (le_max_right _ _)⟩
    dsimp only
    rw [size_addCirc]
    omega
  | _, .mul t₁ t₂ => by
    obtain ⟨D₁, s₁, B₁, hs₁, hB₁, ih₁⟩ := numTerm_to_constDepth_circuit hnoMax t₁
    obtain ⟨D₂, s₂, B₂, hs₂, hB₂, ih₂⟩ := numTerm_to_constDepth_circuit hnoMax t₂
    refine ⟨max D₁ D₂ + 1, fun n => s₁ n + s₂ n + 1, fun n => max (max (B₁ n) (B₂ n)) 2,
      by fun_prop, by fun_prop, fun n aux env => ?_⟩
    obtain ⟨C₁, he₁, hd₁, hsz₁, hfb₁⟩ := ih₁ n aux env
    obtain ⟨C₂, he₂, hd₂, hsz₂, hfb₂⟩ := ih₂ n aux env
    refine ⟨mulCirc C₁ C₂, fun x => by simp [eval_mulCirc, he₁, he₂],
      depth_mulCirc_le C₁ C₂ (hd₁.trans (le_max_left _ _)) (hd₂.trans (le_max_right _ _)),
      ?_, fanIn_mulCirc C₁ C₂ (hfb₁.mono (le_trans (le_max_left _ _) (le_max_left _ _)))
        (hfb₂.mono (le_trans (le_max_right _ _) (le_max_left _ _))) (le_max_right _ _)⟩
    dsimp only
    rw [size_mulCirc]
    omega
  | _, .sign t => by
    obtain ⟨D, s, B, hs, hB, ih⟩ := numTerm_to_constDepth_circuit hnoMax t
    refine ⟨max 1 D + 1, fun n => s n + 2, fun n => max (B n) 2,
      by fun_prop, by fun_prop, fun n aux env => ?_⟩
    obtain ⟨C, he, hd, hsz, hfb⟩ := ih n aux env
    refine ⟨signCirc C, fun x => by simp [eval_signCirc, he],
      depth_signCirc_le C hd, ?_,
      fanIn_signCirc C (hfb.mono (le_max_left _ _)) (le_max_right _ _)⟩
    dsimp only
    rw [size_signCirc]
    omega
  | _, .cmpLt _ t₁ t₂ => by
    obtain ⟨D₁, s₁, B₁, hs₁, hB₁, ih₁⟩ := numTerm_to_constDepth_circuit hnoMax t₁
    obtain ⟨D₂, s₂, B₂, hs₂, hB₂, ih₂⟩ := numTerm_to_constDepth_circuit hnoMax t₂
    refine ⟨max D₁ D₂ + 1, fun n => s₁ n + s₂ n + 1, fun n => max (max (B₁ n) (B₂ n)) 2,
      by fun_prop, by fun_prop, fun n aux env => ?_⟩
    obtain ⟨C₁, he₁, hd₁, hsz₁, hfb₁⟩ := ih₁ n aux env
    obtain ⟨C₂, he₂, hd₂, hsz₂, hfb₂⟩ := ih₂ n aux env
    refine ⟨ltCirc C₁ C₂, fun x => by simp [eval_ltCirc, he₁, he₂],
      depth_ltCirc_le C₁ C₂ (hd₁.trans (le_max_left _ _)) (hd₂.trans (le_max_right _ _)),
      ?_, fanIn_ltCirc C₁ C₂ (hfb₁.mono (le_trans (le_max_left _ _) (le_max_left _ _)))
        (hfb₂.mono (le_trans (le_max_right _ _) (le_max_left _ _))) (le_max_right _ _)⟩
    dsimp only
    rw [size_ltCirc]
    omega
  | _, .sum _ k body => by
    obtain ⟨D, s, B, hs, hB, ih⟩ := numTerm_to_constDepth_circuit hnoMax body
    refine ⟨D + 1, fun n => n ^ k * s n + 1, fun n => max (B n) (n ^ k),
      by fun_prop, by fun_prop, fun n aux env => ?_⟩
    choose cs hce hcd hcsz hcfb using fun tup : Fin k → Fin n => ih n aux (Fin.append env tup)
    refine ⟨bigSumCirc cs, fun x => by simp [eval_bigSumCirc, hce],
      depth_bigSumCirc_le cs hcd, ?_,
      fanIn_bigSumCirc cs (fun tup => (hcfb tup).mono (le_max_left _ _)) (by simp)⟩
    have hcard : Fintype.card (Fin k → Fin n) = n ^ k := by simp
    exact (size_bigSumCirc_le cs hcsz).trans (by rw [hcard])
  | _, .prod _ k body => by
    obtain ⟨D, s, B, hs, hB, ih⟩ := numTerm_to_constDepth_circuit hnoMax body
    refine ⟨D + 1, fun n => n ^ k * s n + 1, fun n => max (B n) (n ^ k),
      by fun_prop, by fun_prop, fun n aux env => ?_⟩
    choose cs hce hcd hcsz hcfb using fun tup : Fin k → Fin n => ih n aux (Fin.append env tup)
    refine ⟨bigProdCirc cs, fun x => by simp [eval_bigProdCirc, hce],
      depth_bigProdCirc_le cs hcd, ?_,
      fanIn_bigProdCirc cs (fun tup => (hcfb tup).mono (le_max_left _ _)) (by simp)⟩
    have hcard : Fintype.card (Fin k → Fin n) = n ^ k := by simp
    exact (size_bigProdCirc_le cs hcsz).trans (by rw [hcard])
  | _, .max hmax _ _ => by simp [hnoMax] at hmax

/-- Structural compilation of any `max`-free `FOFormula` into constant-depth, polynomial-size,
polynomial-fan-in `{0, 1}`-valued algebraic circuits uniform in `n`, `aux`, and `env`. -/
private theorem foFormula_to_constDepth_circuit {R : Type u} [CommRing R] [LinearOrder R]
    {L_a : ℕ → Type} {flags : TermFlags} (hnoMax : flags.hasMax = false) :
    ∀ {v : ℕ} (φ : FOFormula R circuitSig L_a flags v),
      ∃ (D : ℕ) (s B : ℕ → ℕ), PolynomiallyBounded s ∧ PolynomiallyBounded B ∧
        ∀ (n : ℕ) (aux : AuxInterp R (Fin n) L_a) (env : Fin v → Fin n),
          ∃ C : AlgebraicCircuit R n 1,
            (∀ x : Fin n → R, C.eval (algInterpretation R) x 0 =
              @ite R (φ.Realize (circuitStructure x) aux env)
                (Classical.propDecidable _) 1 0) ∧
            C.depth ≤ D ∧ C.size ≤ s n ∧ C.FanInAtMost (B n)
  | _, .idxEq h₁ h₂ =>
    ⟨1, fun _ => 1, fun _ => 0, by fun_prop, by fun_prop, fun n _ env =>
      ⟨constCirc n (if circuitIndexEval env h₁ = circuitIndexEval env h₂ then 1 else 0),
        fun x => by
          simp [eval_constCirc, indexTerm_eval_circuitStructure],
        by rw [depth_constCirc], by rw [size_constCirc], fanIn_constCirc n _ 0⟩⟩
  | _, .idxLt h₁ h₂ =>
    ⟨1, fun _ => 1, fun _ => 0, by fun_prop, by fun_prop, fun n _ env =>
      ⟨constCirc n (if circuitIndexEval env h₁ < circuitIndexEval env h₂ then 1 else 0),
        fun x => by
          simp [eval_constCirc, indexTerm_eval_circuitStructure],
        by rw [depth_constCirc], by rw [size_constCirc], fanIn_constCirc n _ 0⟩⟩
  | _, .relApp P _ => nomatch P
  | _, .numEq t₁ t₂ => by
    obtain ⟨D₁, s₁, B₁, hs₁, hB₁, ih₁⟩ := numTerm_to_constDepth_circuit hnoMax t₁
    obtain ⟨D₂, s₂, B₂, hs₂, hB₂, ih₂⟩ := numTerm_to_constDepth_circuit hnoMax t₂
    refine ⟨max D₁ D₂ + 5, fun n => 2 * (s₁ n + s₂ n + 5) + 1,
      fun n => max (max (B₁ n) (B₂ n)) 2, by fun_prop, by fun_prop, fun n aux env => ?_⟩
    obtain ⟨C₁, he₁, hd₁, hsz₁, hfb₁⟩ := ih₁ n aux env
    obtain ⟨C₂, he₂, hd₂, hsz₂, hfb₂⟩ := ih₂ n aux env
    let C := mulCirc (notCirc (ltCirc C₁ C₂)) (notCirc (ltCirc C₂ C₁))
    have hr₁ : C₁.FanInAtMost (max (max (B₁ n) (B₂ n)) 2) :=
      hfb₁.mono (le_trans (le_max_left _ _) (le_max_left _ _))
    have hr₂ : C₂.FanInAtMost (max (max (B₁ n) (B₂ n)) 2) :=
      hfb₂.mono (le_trans (le_max_right _ _) (le_max_left _ _))
    have h2 : 2 ≤ max (max (B₁ n) (B₂ n)) 2 := le_max_right _ _
    refine ⟨C, fun x => ?_, ?_, ?_, ?_⟩
    · simp only [C, eval_mulCirc, eval_notCirc, eval_ltCirc, he₁, he₂, FOFormula.realize_numEq]
      set a := t₁.eval (circuitStructure x) aux env
      set b := t₂.eval (circuitStructure x) aux env
      rcases lt_trichotomy a b with hab | heq | hba
      · have hne : a ≠ b := ne_of_lt hab
        have hnot : ¬ b < a := not_lt.mpr (le_of_lt hab)
        simp [hab, hne, hnot]
      · simp [heq]
      · have hne : a ≠ b := ne_of_gt hba
        have hnot : ¬ a < b := not_lt.mpr (le_of_lt hba)
        simp [hba, hne, hnot]
    · refine depth_mulCirc_le _ _
        (depth_notCirc_le _ (depth_ltCirc_le C₁ C₂ (hd₁.trans (le_max_left _ _))
          (hd₂.trans (le_max_right _ _))))
        (depth_notCirc_le _ (depth_ltCirc_le C₂ C₁ (hd₂.trans (le_max_right _ _))
          (hd₁.trans (le_max_left _ _))))
    · dsimp only
      simp only [C, size_mulCirc, size_notCirc, size_ltCirc]
      omega
    · exact fanIn_mulCirc _ _ (fanIn_notCirc _ (fanIn_ltCirc _ _ hr₁ hr₂ h2) h2)
        (fanIn_notCirc _ (fanIn_ltCirc _ _ hr₂ hr₁ h2) h2) h2
  | _, .numLt t₁ t₂ => by
    obtain ⟨D₁, s₁, B₁, hs₁, hB₁, ih₁⟩ := numTerm_to_constDepth_circuit hnoMax t₁
    obtain ⟨D₂, s₂, B₂, hs₂, hB₂, ih₂⟩ := numTerm_to_constDepth_circuit hnoMax t₂
    refine ⟨max D₁ D₂ + 1, fun n => s₁ n + s₂ n + 1, fun n => max (max (B₁ n) (B₂ n)) 2,
      by fun_prop, by fun_prop, fun n aux env => ?_⟩
    obtain ⟨C₁, he₁, hd₁, hsz₁, hfb₁⟩ := ih₁ n aux env
    obtain ⟨C₂, he₂, hd₂, hsz₂, hfb₂⟩ := ih₂ n aux env
    refine ⟨ltCirc C₁ C₂, fun x => by simp [eval_ltCirc, he₁, he₂],
      depth_ltCirc_le C₁ C₂ (hd₁.trans (le_max_left _ _)) (hd₂.trans (le_max_right _ _)),
      ?_, fanIn_ltCirc C₁ C₂ (hfb₁.mono (le_trans (le_max_left _ _) (le_max_left _ _)))
        (hfb₂.mono (le_trans (le_max_right _ _) (le_max_left _ _))) (le_max_right _ _)⟩
    dsimp only
    rw [size_ltCirc]
    omega
  | _, .not φ => by
    obtain ⟨D, s, B, hs, hB, ih⟩ := foFormula_to_constDepth_circuit hnoMax φ
    refine ⟨D + 3, fun n => s n + 4, fun n => max (B n) 2,
      by fun_prop, by fun_prop, fun n aux env => ?_⟩
    obtain ⟨C, he, hd, hsz, hfb⟩ := ih n aux env
    refine ⟨notCirc C, fun x => ?_, depth_notCirc_le C hd, ?_,
      fanIn_notCirc C (hfb.mono (le_max_left _ _)) (le_max_right _ _)⟩
    · simp only [eval_notCirc, he, FOFormula.realize_not]
      by_cases hφ : φ.Realize (circuitStructure x) aux env <;> simp [hφ]
    · dsimp only
      rw [size_notCirc]
      omega
  | _, .and φ ψ => by
    obtain ⟨D₁, s₁, B₁, hs₁, hB₁, ih₁⟩ := foFormula_to_constDepth_circuit hnoMax φ
    obtain ⟨D₂, s₂, B₂, hs₂, hB₂, ih₂⟩ := foFormula_to_constDepth_circuit hnoMax ψ
    refine ⟨max D₁ D₂ + 1, fun n => s₁ n + s₂ n + 1, fun n => max (max (B₁ n) (B₂ n)) 2,
      by fun_prop, by fun_prop, fun n aux env => ?_⟩
    obtain ⟨C₁, he₁, hd₁, hsz₁, hfb₁⟩ := ih₁ n aux env
    obtain ⟨C₂, he₂, hd₂, hsz₂, hfb₂⟩ := ih₂ n aux env
    refine ⟨mulCirc C₁ C₂, fun x => ?_,
      depth_mulCirc_le C₁ C₂ (hd₁.trans (le_max_left _ _)) (hd₂.trans (le_max_right _ _)),
      ?_, fanIn_mulCirc C₁ C₂ (hfb₁.mono (le_trans (le_max_left _ _) (le_max_left _ _)))
        (hfb₂.mono (le_trans (le_max_right _ _) (le_max_left _ _))) (le_max_right _ _)⟩
    · simp only [eval_mulCirc, he₁, he₂]
      rw [FOFormula.realize_and]
      by_cases h₁ : φ.Realize (circuitStructure x) aux env <;>
        by_cases h₂ : ψ.Realize (circuitStructure x) aux env <;> simp [h₁, h₂]
    · dsimp only
      rw [size_mulCirc]
      omega
  | _, .or φ ψ => by
    obtain ⟨D₁, s₁, B₁, hs₁, hB₁, ih₁⟩ := foFormula_to_constDepth_circuit hnoMax φ
    obtain ⟨D₂, s₂, B₂, hs₂, hB₂, ih₂⟩ := foFormula_to_constDepth_circuit hnoMax ψ
    refine ⟨max D₁ D₂ + 7, fun n => s₁ n + s₂ n + 13, fun n => max (max (B₁ n) (B₂ n)) 2,
      by fun_prop, by fun_prop, fun n aux env => ?_⟩
    obtain ⟨C₁, he₁, hd₁, hsz₁, hfb₁⟩ := ih₁ n aux env
    obtain ⟨C₂, he₂, hd₂, hsz₂, hfb₂⟩ := ih₂ n aux env
    let C := notCirc (mulCirc (notCirc C₁) (notCirc C₂))
    have h2 : 2 ≤ max (max (B₁ n) (B₂ n)) 2 := le_max_right _ _
    refine ⟨C, fun x => ?_, ?_, ?_, ?_⟩
    · simp only [C, eval_notCirc, eval_mulCirc, he₁, he₂]
      rw [FOFormula.realize_or]
      by_cases h₁ : φ.Realize (circuitStructure x) aux env <;>
        by_cases h₂ : ψ.Realize (circuitStructure x) aux env <;> simp [h₁, h₂]
    · exact depth_notCirc_le _ (depth_mulCirc_le _ _
        (depth_notCirc_le C₁ (hd₁.trans (le_max_left _ _)))
        (depth_notCirc_le C₂ (hd₂.trans (le_max_right _ _))))
    · dsimp only
      simp only [C, size_notCirc, size_mulCirc]
      omega
    · exact fanIn_notCirc _ (fanIn_mulCirc _ _
        (fanIn_notCirc C₁ (hfb₁.mono (le_trans (le_max_left _ _) (le_max_left _ _))) h2)
        (fanIn_notCirc C₂ (hfb₂.mono (le_trans (le_max_right _ _) (le_max_left _ _))) h2) h2) h2
  | _, .imp φ ψ => by
    obtain ⟨D₁, s₁, B₁, hs₁, hB₁, ih₁⟩ := foFormula_to_constDepth_circuit hnoMax φ
    obtain ⟨D₂, s₂, B₂, hs₂, hB₂, ih₂⟩ := foFormula_to_constDepth_circuit hnoMax ψ
    refine ⟨max D₁ D₂ + 7, fun n => s₁ n + s₂ n + 9, fun n => max (max (B₁ n) (B₂ n)) 2,
      by fun_prop, by fun_prop, fun n aux env => ?_⟩
    obtain ⟨C₁, he₁, hd₁, hsz₁, hfb₁⟩ := ih₁ n aux env
    obtain ⟨C₂, he₂, hd₂, hsz₂, hfb₂⟩ := ih₂ n aux env
    let C := notCirc (mulCirc C₁ (notCirc C₂))
    have h2 : 2 ≤ max (max (B₁ n) (B₂ n)) 2 := le_max_right _ _
    refine ⟨C, fun x => ?_, ?_, ?_, ?_⟩
    · simp only [C, eval_notCirc, eval_mulCirc, he₁, he₂]
      rw [FOFormula.realize_imp]
      by_cases h₁ : φ.Realize (circuitStructure x) aux env <;>
        by_cases h₂ : ψ.Realize (circuitStructure x) aux env <;> simp [h₁, h₂]
    · exact depth_notCirc_le _ (depth_mulCirc_le _ _
        (hd₁.trans (le_trans (le_max_left _ _) (Nat.le_add_right _ 3)))
        (depth_notCirc_le C₂ (hd₂.trans (le_max_right _ _))))
    · dsimp only
      simp only [C, size_notCirc, size_mulCirc]
      omega
    · exact fanIn_notCirc _ (fanIn_mulCirc _ _
        (hfb₁.mono (le_trans (le_max_left _ _) (le_max_left _ _)))
        (fanIn_notCirc C₂ (hfb₂.mono (le_trans (le_max_right _ _) (le_max_left _ _))) h2) h2) h2
  | _, .iff φ ψ => by
    obtain ⟨D₁, s₁, B₁, hs₁, hB₁, ih₁⟩ := foFormula_to_constDepth_circuit hnoMax φ
    obtain ⟨D₂, s₂, B₂, hs₂, hB₂, ih₂⟩ := foFormula_to_constDepth_circuit hnoMax ψ
    refine ⟨max D₁ D₂ + 8, fun n => 2 * (s₁ n + s₂ n + 9) + 1,
      fun n => max (max (B₁ n) (B₂ n)) 2, by fun_prop, by fun_prop, fun n aux env => ?_⟩
    obtain ⟨C₁, he₁, hd₁, hsz₁, hfb₁⟩ := ih₁ n aux env
    obtain ⟨C₂, he₂, hd₂, hsz₂, hfb₂⟩ := ih₂ n aux env
    let C := mulCirc (notCirc (mulCirc C₁ (notCirc C₂))) (notCirc (mulCirc C₂ (notCirc C₁)))
    have hr₁ : C₁.FanInAtMost (max (max (B₁ n) (B₂ n)) 2) :=
      hfb₁.mono (le_trans (le_max_left _ _) (le_max_left _ _))
    have hr₂ : C₂.FanInAtMost (max (max (B₁ n) (B₂ n)) 2) :=
      hfb₂.mono (le_trans (le_max_right _ _) (le_max_left _ _))
    have h2 : 2 ≤ max (max (B₁ n) (B₂ n)) 2 := le_max_right _ _
    refine ⟨C, fun x => ?_, ?_, ?_, ?_⟩
    · simp only [C, eval_mulCirc, eval_notCirc, he₁, he₂]
      rw [FOFormula.realize_iff]
      by_cases h₁ : φ.Realize (circuitStructure x) aux env <;>
        by_cases h₂ : ψ.Realize (circuitStructure x) aux env <;> simp [h₁, h₂]
    · exact depth_mulCirc_le _ _
        (depth_notCirc_le _ (depth_mulCirc_le _ _
          (hd₁.trans (le_trans (le_max_left _ _) (Nat.le_add_right _ 3)))
          (depth_notCirc_le C₂ (hd₂.trans (le_max_right _ _)))))
        (depth_notCirc_le _ (depth_mulCirc_le _ _
          (hd₂.trans (le_trans (le_max_right _ _) (Nat.le_add_right _ 3)))
          (depth_notCirc_le C₁ (hd₁.trans (le_max_left _ _)))))
    · dsimp only
      simp only [C, size_mulCirc, size_notCirc]
      omega
    · exact fanIn_mulCirc _ _
        (fanIn_notCirc _ (fanIn_mulCirc _ _ hr₁ (fanIn_notCirc _ hr₂ h2) h2) h2)
        (fanIn_notCirc _ (fanIn_mulCirc _ _ hr₂ (fanIn_notCirc _ hr₁ h2) h2) h2) h2
  | _, .all φ => by
    obtain ⟨D, s, B, hs, hB, ih⟩ := foFormula_to_constDepth_circuit hnoMax φ
    refine ⟨D + 1, fun n => n * s n + 1, fun n => max (B n) n,
      by fun_prop, by fun_prop, fun n aux env => ?_⟩
    choose cs hce hcd hcsz hcfb using fun a : Fin n => ih n aux (Fin.snoc env a)
    refine ⟨bigProdCirc cs, fun x => ?_, depth_bigProdCirc_le cs hcd, ?_,
      fanIn_bigProdCirc cs (fun a => (hcfb a).mono (le_max_left _ _)) (by simp)⟩
    · simp only [eval_bigProdCirc, hce]
      rw [FOFormula.realize_all]
      exact prod_indicator_eq (fun a => φ.Realize (circuitStructure x) aux (Fin.snoc env a))
    · exact (size_bigProdCirc_le cs hcsz).trans (by simp)
  | _, .ex φ => by
    obtain ⟨D, s, B, hs, hB, ih⟩ := foFormula_to_constDepth_circuit hnoMax φ
    refine ⟨D + 7, fun n => n * (s n + 4) + 5, fun n => max (max (B n) n) 2,
      by fun_prop, by fun_prop, fun n aux env => ?_⟩
    choose cs hce hcd hcsz hcfb using fun a : Fin n => ih n aux (Fin.snoc env a)
    let C := notCirc (bigProdCirc (fun a => notCirc (cs a)))
    have h2 : 2 ≤ max (max (B n) n) 2 := le_max_right _ _
    refine ⟨C, fun x => ?_, ?_, ?_, ?_⟩
    · simp only [C, eval_notCirc, eval_bigProdCirc, hce]
      rw [FOFormula.realize_ex]
      exact one_sub_prod_one_sub_indicator_eq
        (fun a => φ.Realize (circuitStructure x) aux (Fin.snoc env a))
    · exact depth_notCirc_le _ (depth_bigProdCirc_le _ (fun a => depth_notCirc_le _ (hcd a)))
    · dsimp only
      have h1 := size_bigProdCirc_le (fun a => notCirc (cs a))
        (fun a => by rw [size_notCirc]; exact Nat.add_le_add_right (hcsz a) 4)
      simp only [C, size_notCirc, Fintype.card_fin] at h1 ⊢
      omega
    · refine fanIn_notCirc _ (fanIn_bigProdCirc _ (fun a =>
        fanIn_notCirc _ ((hcfb a).mono (le_trans (le_max_left _ _) (le_max_left _ _))) h2) ?_) h2
      simp

/-- First inclusion of Theorem 3.3 (`\label{theorem:FOArb}`): every language definable in
`FO_R[F]` with `SUM_R`, `PROD_R` (and optionally binary `<`-comparisons) lies in `AC^0_R`. -/
theorem foRingExt_subset_ac0 {R : Type u} [CommRing R] [LinearOrder R]
    (F : Set (FinFunc R)) {flags : TermFlags} (hnoMax : flags.hasMax = false) :
    FORingExt R F flags ⊆ ACRing R 0 := by
  intro S hS
  rw [mem_foringExt_iff] at hS
  obtain ⟨L_a, _, _, _, φ, hφ⟩ := hS
  obtain ⟨D, s, B, hs, hB, hcomp⟩ := foFormula_to_constDepth_circuit hnoMax φ
  let s' : ℕ → ℕ := fun n => s n * (B n * (2 * s n + 1) + 1)
  have hs' : PolynomiallyBounded s' := by
    dsimp only [s']
    fun_prop
  rw [ACRing_eq_AC, mem_AC_iff]
  refine ⟨2 * D, s', hs', fun n => ?_⟩
  obtain ⟨idx, interp, _, hx⟩ := hφ n
  let aux : AuxInterp R (Fin n) L_a := fun {_} g args => interp g (fun j => idx (args j))
  obtain ⟨C, heval, hd, hsz, hfb⟩ := hcomp n aux Fin.elim0
  obtain ⟨C', hsimp', _, _, heq', hd', hsz', _⟩ := exists_simple_balanced_circuit C hfb
  refine ⟨C', hsimp', decidesSlice_iff.mpr fun x => ?_, ?_, ?_⟩
  · rw [congrFun (congrFun heq' x) 0, heval x]
    have hmem : S.slice n x = true ↔ φ.Realize (circuitStructure x) aux Fin.elim0 := by
      rw [Language.slice_eq_true_iff]
      exact hx x
    by_cases hsat : φ.Realize (circuitStructure x) aux Fin.elim0
    · simp [hsat, hmem.mpr hsat]
    · have hfalse : S.slice n x = false := by
        cases hb : S.slice n x
        · rfl
        · exact absurd (hmem.mp hb) hsat
      simp [hsat, hfalse]
  · simpa [pow_zero, mul_one] using hd'.trans (Nat.mul_le_mul_left 2 hd)
  · have hpdepth : C.program.depth ≤ C.size := Program.depth_le_gateCount C.program
    have hmul1 : B n * (2 * C.program.depth + 1) + 1 ≤ B n * (2 * s n + 1) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left (B n) (by omega)) 1
    exact hsz'.trans (Nat.mul_le_mul hsz hmul1)

end LogicToAC0

/-! ## Direction 2: `AC^0_R ⊆ FO_R[Arb_R] + SUM_R + PROD_R` -/

section AC0ToLogic

/-- Auxiliary vocabulary for simulating a constant-depth `AC^0_R` circuit family whose gates are
indexed by `k`-tuples of skeleton elements (`n ≥ 2`), plus a `0`-ary symbol for `n = 0`. -/
private inductive SimAuxSym (k : ℕ) : ℕ → Type where
  | acceptEmpty : SimAuxSym k 0
  | isInput : SimAuxSym k (k + 1)
  | constVal : SimAuxSym k k
  | isAdd : SimAuxSym k k
  | addPred : SimAuxSym k (k + k)
  | isMul : SimAuxSym k k
  | mulPred : SimAuxSym k (k + k)
  | isLt : SimAuxSym k k
  | ltLeft : SimAuxSym k (k + k)
  | ltRight : SimAuxSym k (k + k)
  | isOut : SimAuxSym k k

private def simAuxSymSigmaToFin11 {k : ℕ} : (Σ a : ℕ, SimAuxSym k a) → Fin 11
  | ⟨_, .acceptEmpty⟩ => 0
  | ⟨_, .isInput⟩ => 1
  | ⟨_, .constVal⟩ => 2
  | ⟨_, .isAdd⟩ => 3
  | ⟨_, .addPred⟩ => 4
  | ⟨_, .isMul⟩ => 5
  | ⟨_, .mulPred⟩ => 6
  | ⟨_, .isLt⟩ => 7
  | ⟨_, .ltLeft⟩ => 8
  | ⟨_, .ltRight⟩ => 9
  | ⟨_, .isOut⟩ => 10

private theorem simAuxSymSigmaToFin11_injective {k : ℕ} :
    Function.Injective (simAuxSymSigmaToFin11 (k := k)) := by
  rintro ⟨_, x⟩ ⟨_, y⟩ h
  cases x <;> cases y <;> first | rfl | cases h

private noncomputable instance instFintypeSimAuxSym (k a : ℕ) : Fintype (SimAuxSym k a) :=
  have : Finite (SimAuxSym k a) := Finite.of_injective
    (fun s : SimAuxSym k a => simAuxSymSigmaToFin11 ⟨a, s⟩)
    (fun _ _ h => eq_of_heq (Sigma.mk.inj (simAuxSymSigmaToFin11_injective h)).2)
  Fintype.ofFinite (SimAuxSym k a)

private theorem isEmpty_simAuxSym_of_ge (k a : ℕ) (ha : k + k + 2 ≤ a) :
    IsEmpty (SimAuxSym k a) :=
  ⟨fun s => by cases s <;> omega⟩

/-- Comparison indicator `χ[t₁ < t₂]` expressed either directly via `cmpLt` or via
`sign(t₂ + (-1) * t₁)`. -/
private def mkLtTerm {R : Type u} [CommRing R] {L_a : ℕ → Type} {flags : TermFlags} {v : ℕ}
    (t₁ t₂ : NumTerm R circuitSig L_a flags v) : NumTerm R circuitSig L_a flags v :=
  if h : flags.hasCmp = true then
    .cmpLt h t₁ t₂
  else
    .sign (.add t₂ (.mul (.const (-1)) t₁))

private theorem eval_mkLtTerm {R : Type u} [CommRing R] [LinearOrder R]
    {L_a : ℕ → Type} {flags : TermFlags} {v : ℕ}
    (hcmp : flags.hasCmp = true ∨ IsOrderedAddMonoid R)
    (D : RankedRStructure R circuitSig) (aux : AuxInterp R D.Carrier L_a)
    (env : Fin v → D.Carrier) (t₁ t₂ : NumTerm R circuitSig L_a flags v) :
    (mkLtTerm t₁ t₂).eval D aux env =
      @ite R (t₁.eval D aux env < t₂.eval D aux env) (Classical.propDecidable _) 1 0 := by
  by_cases h : flags.hasCmp = true
  · simp [mkLtTerm, h]
  · have hmk : mkLtTerm t₁ t₂ = .sign (.add t₂ (.mul (.const (-1)) t₁)) := by
      unfold mkLtTerm
      exact dite_eq_right_of_eq_false (eq_false h)
    rw [hmk]
    simp only [NumTerm.eval_sign, NumTerm.eval_add, NumTerm.eval_mul,
      NumTerm.eval_const, signFromOrder_eq_orderSign]
    rcases hcmp with hc | hord
    · exact absurd hc h
    · have hiff : (0 : R) < t₂.eval D aux env + (-1) * t₁.eval D aux env ↔
          t₁.eval D aux env < t₂.eval D aux env := by
        have hsub : t₂.eval D aux env + (-1) * t₁.eval D aux env =
            t₂.eval D aux env - t₁.eval D aux env := by ring
        rw [hsub, sub_pos]
      by_cases hlt : t₁.eval D aux env < t₂.eval D aux env
      · rw [orderSign_of_pos (hiff.mpr hlt)]
        simp [hlt]
      · rw [orderSign_of_not_pos (fun hp => hlt (hiff.mp hp))]
        simp [hlt]

/-- Direct syntactic encoding of a fixed `1`-input circuit `C₁` as a `NumTerm` in `1` free variable,
used to handle input length `n = 1` exactly without relying on `1^k` gate indices. -/
private def singleInputWireTerm {R : Type u} [CommRing R] {L_a : ℕ → Type} {flags : TermFlags} :
    ∀ {g : ℕ}, Program (algSignature R) 1 g → Wire 1 g → NumTerm R circuitSig L_a flags 1
  | _, _, .input _ => .weightApp (k := 1) () (fun _ => .var 0)
  | 0, _, .gate j => j.elim0
  | _ + 1, .gate q line, .gate j =>
    Fin.lastCases
      (match line.op, line.wires with
      | .const c, _ => .const c
      | .add m, ws =>
        Fin.foldl (m + 1) (fun acc a => .add acc (singleInputWireTerm q (ws a))) (.const 0)
      | .mul m, ws =>
        Fin.foldl (m + 1) (fun acc a => .mul acc (singleInputWireTerm q (ws a))) (.const 1)
      | .lt, ws =>
        mkLtTerm (singleInputWireTerm q (ws 0)) (singleInputWireTerm q (ws 1)))
      (fun j' => singleInputWireTerm q (.gate j'))
      j

private theorem eval_foldl_add {R : Type u} [CommRing R] [LinearOrder R]
    {L_a : ℕ → Type} {flags : TermFlags} {v : ℕ}
    (D : RankedRStructure R circuitSig) (aux : AuxInterp R D.Carrier L_a)
    (env : Fin v → D.Carrier) :
    ∀ (m : ℕ) (ts : Fin m → NumTerm R circuitSig L_a flags v)
      (init : NumTerm R circuitSig L_a flags v),
      (Fin.foldl m (fun acc a => .add acc (ts a)) init).eval D aux env =
        init.eval D aux env + ∑ a : Fin m, (ts a).eval D aux env
  | 0, _, init => by simp [Fin.foldl_zero]
  | m + 1, ts, init => by
    rw [Fin.foldl_succ_last, NumTerm.eval_add, eval_foldl_add D aux env m, Fin.sum_univ_castSucc,
      add_assoc]

private theorem eval_foldl_mul {R : Type u} [CommRing R] [LinearOrder R]
    {L_a : ℕ → Type} {flags : TermFlags} {v : ℕ}
    (D : RankedRStructure R circuitSig) (aux : AuxInterp R D.Carrier L_a)
    (env : Fin v → D.Carrier) :
    ∀ (m : ℕ) (ts : Fin m → NumTerm R circuitSig L_a flags v)
      (init : NumTerm R circuitSig L_a flags v),
      (Fin.foldl m (fun acc a => .mul acc (ts a)) init).eval D aux env =
        init.eval D aux env * ∏ a : Fin m, (ts a).eval D aux env
  | 0, _, init => by simp [Fin.foldl_zero]
  | m + 1, ts, init => by
    rw [Fin.foldl_succ_last, NumTerm.eval_mul, eval_foldl_mul D aux env m, Fin.prod_univ_castSucc,
      mul_assoc]

private theorem eval_singleInputWireTerm {R : Type u} [CommRing R] [LinearOrder R]
    {L_a : ℕ → Type} {flags : TermFlags} (hcmp : flags.hasCmp = true ∨ IsOrderedAddMonoid R)
    (x : Fin 1 → R) (aux : AuxInterp R (Fin 1) L_a) (env : Fin 1 → Fin 1) :
    ∀ {g : ℕ} (p : Program (algSignature R) 1 g) (w : Wire 1 g),
      (singleInputWireTerm (flags := flags) p w).eval (circuitStructure x) aux env =
        p.trace (algInterpretation R) x w
  | _, _, .input i => by
    have hi : i = 0 := Subsingleton.elim i 0
    have he : env 0 = 0 := Subsingleton.elim (env 0) 0
    subst hi
    simp [singleInputWireTerm, he]
  | 0, _, .gate j => j.elim0
  | _ + 1, .gate q line, .gate j => by
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp only [singleInputWireTerm, Fin.lastCases_last, Program.trace_gate_last]
      rcases line with ⟨op, ws⟩
      cases op with
      | const c => simp
      | add m =>
        dsimp only
        simp only [eval_foldl_add, NumTerm.eval_const, zero_add, algInterpretation_add]
        refine Finset.sum_congr rfl fun a _ => eval_singleInputWireTerm hcmp x aux env q (ws a)
      | mul m =>
        dsimp only
        simp only [eval_foldl_mul, NumTerm.eval_const, one_mul, algInterpretation_mul]
        refine Finset.prod_congr rfl fun a _ => eval_singleInputWireTerm hcmp x aux env q (ws a)
      | lt =>
        dsimp only
        rw [eval_mkLtTerm hcmp, eval_singleInputWireTerm hcmp x aux env q (ws 0),
          eval_singleInputWireTerm hcmp x aux env q (ws 1), algInterpretation_lt]
    · simp only [singleInputWireTerm, Fin.lastCases_castSucc]
      rw [show (Wire.gate j'.castSucc : Wire 1 _) = (Wire.gate j').castSucc from rfl,
        Program.trace_gate_castSucc]
      exact eval_singleInputWireTerm hcmp x aux env q (.gate j')

/-- Level-`d` gate-evaluation number term `valTerm k d` in `k` free variables, computing the value
of every wire of depth `≤ d` in a simple-DAG `R`-circuit encoded over `Fin k → Fin n`. -/
private def valTerm {R : Type u} [CommRing R] {flags : TermFlags}
    (hsum : flags.hasSum = true) (hprod : flags.hasProd = true) (k : ℕ) :
    ∀ (_d : ℕ), NumTerm R circuitSig (SimAuxSym k) flags k
  | 0 =>
    let idxArgs : Fin (k + 1) → IndexTerm circuitSig (k + 1) := fun i => .var i
    .sum hsum 1
      (.mul (.auxApp SimAuxSym.isInput idxArgs)
        (.weightApp (k := 1) () (fun _ => .var (Fin.last k))))
  | d + 1 =>
    let gVars : Fin k → IndexTerm circuitSig k := fun i => .var i
    let idxArgs : Fin (k + 1) → IndexTerm circuitSig (k + 1) := fun i => .var i
    let inputPart : NumTerm R circuitSig (SimAuxSym k) flags k :=
      .sum hsum 1
        (.mul (.auxApp SimAuxSym.isInput idxArgs)
          (.weightApp (k := 1) () (fun _ => .var (Fin.last k))))
    let constPart : NumTerm R circuitSig (SimAuxSym k) flags k :=
      .auxApp SimAuxSym.constVal gVars
    let guArgs : Fin (k + k) → IndexTerm circuitSig (k + k) := fun i => .var i
    let valPrevAtU : NumTerm R circuitSig (SimAuxSym k) flags (k + k) :=
      (valTerm hsum hprod k d).rename (Fin.natAdd k)
    let addPart : NumTerm R circuitSig (SimAuxSym k) flags k :=
      .mul (.auxApp SimAuxSym.isAdd gVars)
        (.sum hsum k (.mul (.auxApp SimAuxSym.addPred guArgs) valPrevAtU))
    let mulPart : NumTerm R circuitSig (SimAuxSym k) flags k :=
      .mul (.auxApp SimAuxSym.isMul gVars)
        (.prod hprod k
          (.add (.const 1)
            (.mul (.auxApp SimAuxSym.mulPred guArgs) (.add valPrevAtU (.const (-1))))))
    let ltLeftVal : NumTerm R circuitSig (SimAuxSym k) flags k :=
      .sum hsum k (.mul (.auxApp SimAuxSym.ltLeft guArgs) valPrevAtU)
    let ltRightVal : NumTerm R circuitSig (SimAuxSym k) flags k :=
      .sum hsum k (.mul (.auxApp SimAuxSym.ltRight guArgs) valPrevAtU)
    let ltPart : NumTerm R circuitSig (SimAuxSym k) flags k :=
      .mul (.auxApp SimAuxSym.isLt gVars) (mkLtTerm ltLeftVal ltRightVal)
    .add inputPart (.add constPart (.add addPart (.add mulPart ltPart)))

/-- Auxiliary table encoding a simple-DAG circuit `C` on `n` inputs into `(Fin k → Fin n)` via an
injection `enc : Wire n C.size ↪ (Fin k → Fin n)`. -/
private noncomputable def circuitAuxTable {R : Type u} [CommRing R] {n k : ℕ}
    (acceptZero : Bool) (C : AlgebraicCircuit R n 1)
    (enc : Wire n C.size ↪ (Fin k → Fin n)) : AuxInterp R (Fin n) (SimAuxSym k) :=
  fun {_} sym args =>
    match sym with
    | .acceptEmpty => if acceptZero then 1 else 0
    | .isInput =>
      let g : Fin k → Fin n := fun i => args i.castSucc
      let j : Fin n := args (Fin.last k)
      if g = enc (.input j) then 1 else 0
    | .constVal =>
      if h : ∃ m : Fin C.size, args = enc (.gate m) then
        match (C.program.lines (Classical.choose h)).op with
        | .const c => c
        | _ => 0
      else 0
    | .isAdd =>
      if h : ∃ m : Fin C.size, args = enc (.gate m) then
        match (C.program.lines (Classical.choose h)).op with
        | .add _ => 1
        | _ => 0
      else 0
    | .addPred =>
      let g : Fin k → Fin n := fun i => args (Fin.castAdd k i)
      let u : Fin k → Fin n := fun i => args (Fin.natAdd k i)
      if h : ∃ m : Fin C.size, g = enc (.gate m) then
        let line := C.program.lines (Classical.choose h)
        match line.op, line.wires with
        | .add _, ws => @ite R (∃ a, u = enc (ws a)) (Classical.propDecidable _) 1 0
        | _, _ => 0
      else 0
    | .isMul =>
      if h : ∃ m : Fin C.size, args = enc (.gate m) then
        match (C.program.lines (Classical.choose h)).op with
        | .mul _ => 1
        | _ => 0
      else 0
    | .mulPred =>
      let g : Fin k → Fin n := fun i => args (Fin.castAdd k i)
      let u : Fin k → Fin n := fun i => args (Fin.natAdd k i)
      if h : ∃ m : Fin C.size, g = enc (.gate m) then
        let line := C.program.lines (Classical.choose h)
        match line.op, line.wires with
        | .mul _, ws => @ite R (∃ a, u = enc (ws a)) (Classical.propDecidable _) 1 0
        | _, _ => 0
      else 0
    | .isLt =>
      if h : ∃ m : Fin C.size, args = enc (.gate m) then
        match (C.program.lines (Classical.choose h)).op with
        | .lt => 1
        | _ => 0
      else 0
    | .ltLeft =>
      let g : Fin k → Fin n := fun i => args (Fin.castAdd k i)
      let u : Fin k → Fin n := fun i => args (Fin.natAdd k i)
      if h : ∃ m : Fin C.size, g = enc (.gate m) then
        let line := C.program.lines (Classical.choose h)
        match line.op, line.wires with
        | .lt, ws => if u = enc (ws 0) then 1 else 0
        | _, _ => 0
      else 0
    | .ltRight =>
      let g : Fin k → Fin n := fun i => args (Fin.castAdd k i)
      let u : Fin k → Fin n := fun i => args (Fin.natAdd k i)
      if h : ∃ m : Fin C.size, g = enc (.gate m) then
        let line := C.program.lines (Classical.choose h)
        match line.op, line.wires with
        | .lt, ws => if u = enc (ws 1) then 1 else 0
        | _, _ => 0
      else 0
    | .isOut =>
      if args = enc (C.outputs 0) then 1 else 0

private theorem choose_gate_eq {n k g : ℕ} (enc : Wire n g ↪ (Fin k → Fin n))
    (m : Fin g) (h : ∃ m' : Fin g, enc (.gate m) = enc (.gate m')) :
    Classical.choose h = m :=
  Wire.gate.inj (enc.injective (Classical.choose_spec h).symm)

private theorem eval_inputPart_wire {R : Type u} [CommRing R] [LinearOrder R]
    {flags : TermFlags} (hsum : flags.hasSum = true)
    {n k : ℕ} (acceptZero : Bool) (C : AlgebraicCircuit R n 1)
    (enc : Wire n C.size ↪ (Fin k → Fin n)) (x : Fin n → R) (w : Wire n C.size) :
    (NumTerm.sum (flags := flags) hsum 1
      (.mul (.auxApp SimAuxSym.isInput (fun i => .var i))
        (.weightApp (k := 1) () (fun _ => .var (Fin.last k))))).eval
      (circuitStructure x) (circuitAuxTable acceptZero C enc) (enc w) =
      match w with
      | .input i => x i
      | .gate _ => 0 := by
  simp only [NumTerm.eval_sum, NumTerm.eval_mul, NumTerm.eval_auxApp, NumTerm.eval_weightApp,
    IndexTerm.eval_var, circuitAuxTable]
  have hlast : ∀ tup : Fin 1 → Fin n, Fin.append (enc w) tup (Fin.last k) = tup 0 := by
    intro tup
    have h1 : Fin.last k = Fin.natAdd k (0 : Fin 1) := by ext; simp
    rw [h1, Fin.append_right]
  have hterm : ∀ tup : Fin 1 → Fin n,
      (if (fun i : Fin k => Fin.append (enc w) tup i.castSucc) = enc (.input (tup 0))
        then (1 : R) else 0) * x (tup 0) =
      (if enc w = enc (.input (tup 0)) then (1 : R) else 0) * x (tup 0) := by
    intro tup
    have heq : (fun i : Fin k => Fin.append (enc w) tup i.castSucc) = enc w := by
      funext i
      exact Fin.append_left (enc w) tup i
    rw [heq]
  simp only [hlast]
  rw [Finset.sum_congr rfl fun tup _ => hterm tup]
  let e : (Fin 1 → Fin n) ≃ Fin n := Equiv.funUnique (Fin 1) (Fin n)
  rw [← Equiv.sum_comp e.symm]
  cases w with
  | input i =>
    simp only [e, Equiv.funUnique_symm_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : enc (.input i) ≠ enc (.input j) :=
        fun h => hji (Wire.input.inj (enc.injective h)).symm
      simp [hne]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  | gate m =>
    simp only [e, Equiv.funUnique_symm_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : enc (.gate m) ≠ enc (.input j) := fun h => by
      have h' := enc.injective h
      cases h'
    simp [hne]

private theorem program_depths_pos {σ : Signature.{u}} {n : ℕ} :
    ∀ {g : ℕ} (p : Program σ n g) (m : Fin g), 0 < p.depths m
  | 0, _, m => m.elim0
  | _ + 1, .gate q line, m =>
    Fin.lastCases
      (by rw [Program.depths_gate_last]; exact Line.depth_pos line q.wireDepths)
      (fun j => by rw [Program.depths_gate_castSucc]; exact program_depths_pos q j)
      m

private theorem wire_renaming_castSucc_apply {n g : ℕ} (w : Wire n g) :
    (Wire.Renaming.castSucc : Wire n g → Wire n (g + 1)) w = w.castSucc := by
  cases w <;> rfl

private theorem program_wireDepths_pred_lt {σ : Signature.{u}} {n : ℕ} :
    ∀ {g : ℕ} (p : Program σ n g) (m : Fin g) (a : Fin (σ.Arity (p.lines m).op)),
      p.wireDepths ((p.lines m).wires a) + 1 ≤ p.depths m
  | 0, _, m, _ => m.elim0
  | _ + 1, .gate q line, m, a => by
    revert a
    refine Fin.lastCases ?_ (fun j => ?_) m
    · rw [Program.lines_gate_last, Program.depths_gate_last]
      dsimp only [Line.mapWires_op]
      intro a
      rw [Line.mapWires_wires, wire_renaming_castSucc_apply, Program.wireDepths_gate_castSucc]
      have hpos : 0 < line.depth q.wireDepths := Line.depth_pos line q.wireDepths
      have hle := (Line.depth_le_add_one_iff line q.wireDepths
        (d := line.depth q.wireDepths - 1)).mp (by omega) a
      omega
    · rw [Program.lines_gate_castSucc, Program.depths_gate_castSucc]
      dsimp only [Line.mapWires_op]
      intro a
      rw [Line.mapWires_wires, wire_renaming_castSucc_apply, Program.wireDepths_gate_castSucc]
      exact program_wireDepths_pred_lt q j a

private theorem program_trace_gateWire_eq {σ : Signature.{u}} {U : Type*}
    (I : Interpretation σ U) {n : ℕ} (x : Fin n → U) :
    ∀ {g : ℕ} (p : Program σ n g) (m : Fin g),
      p.trace I x (.gate m) = I (p.lines m).op (fun a => p.trace I x ((p.lines m).wires a))
  | 0, _, m => m.elim0
  | _ + 1, .gate q line, m => by
    refine Fin.lastCases ?_ (fun j => ?_) m
    · rw [Program.lines_gate_last, Program.trace_gate_last]
      dsimp only [Line.mapWires_op]
      congr 1
      funext a
      rw [Line.mapWires_wires, wire_renaming_castSucc_apply, Program.trace_gate_castSucc]
    · rw [Program.lines_gate_castSucc]
      dsimp only [Line.mapWires_op]
      rw [show (Wire.gate j.castSucc : Wire n _) = (Wire.gate j).castSucc from rfl,
        Program.trace_gate_castSucc, program_trace_gateWire_eq I x q j]
      congr 1
      funext a
      rw [Line.mapWires_wires, wire_renaming_castSucc_apply, Program.trace_gate_castSucc]

/-- Correctness of `valTerm`: for every simple-DAG circuit `C`, every depth `d`, and every wire `w`
with `C.program.wireDepths w ≤ d`, `valTerm` evaluates at `enc w` to `C.program.trace ... w`. -/
private theorem eval_valTerm {R : Type u} [CommRing R] [LinearOrder R]
    {flags : TermFlags} (hsum : flags.hasSum = true) (hprod : flags.hasProd = true)
    (hcmp : flags.hasCmp = true ∨ IsOrderedAddMonoid R)
    {n k : ℕ} (acceptZero : Bool) (C : AlgebraicCircuit R n 1)
    (hsimp : IsSimpleDAG C) (enc : Wire n C.size ↪ (Fin k → Fin n)) (x : Fin n → R) :
    ∀ (d : ℕ) (w : Wire n C.size), C.program.wireDepths w ≤ d →
      (valTerm hsum hprod k d).eval (circuitStructure x) (circuitAuxTable acceptZero C enc)
        (enc w) = C.program.trace (algInterpretation R) x w
  | 0, w, hw => by
    cases w with
    | input i =>
      simpa [valTerm] using eval_inputPart_wire hsum acceptZero C enc x (.input i)
    | gate m =>
      have hpos : 0 < C.program.depths m := program_depths_pos C.program m
      rw [Program.wireDepths_gateWire] at hw
      omega
  | d + 1, w, hw => by
    have hvalPrev : ∀ u : Wire n C.size, C.program.wireDepths u ≤ d →
        ((valTerm (R := R) (flags := flags) hsum hprod k d).rename (Fin.natAdd k)).eval
          (circuitStructure x) (circuitAuxTable acceptZero C enc) (Fin.append (enc w) (enc u)) =
        C.program.trace (algInterpretation R) x u := by
      intro u hu
      rw [NumTerm.eval_rename]
      have hcomp : Fin.append (enc w) (enc u) ∘ Fin.natAdd k = enc u :=
        Fin.append_comp_natAdd (enc w) (enc u)
      rw [hcomp]
      exact eval_valTerm hsum hprod hcmp acceptZero C hsimp enc x d u hu
    have hpredDepth : ∀ (m : Fin C.size) (a : Fin (C.program.lines m).op.arity),
        w = .gate m → C.program.wireDepths ((C.program.lines m).wires a) ≤ d := by
      intro m a rfl
      rw [Program.wireDepths_gateWire] at hw
      have hlt := program_wireDepths_pred_lt C.program m a
      omega
    have hinput := eval_inputPart_wire (flags := flags) hsum acceptZero C enc x w
    cases w with
    | input i =>
      have hconst0 : circuitAuxTable acceptZero C enc SimAuxSym.constVal (enc (.input i)) = 0 := by
        simp [circuitAuxTable]
      have hadd0 : circuitAuxTable acceptZero C enc SimAuxSym.isAdd (enc (.input i)) = 0 := by
        simp [circuitAuxTable]
      have hmul0 : circuitAuxTable acceptZero C enc SimAuxSym.isMul (enc (.input i)) = 0 := by
        simp [circuitAuxTable]
      have hlt0 : circuitAuxTable acceptZero C enc SimAuxSym.isLt (enc (.input i)) = 0 := by
        simp [circuitAuxTable]
      simp only [valTerm, NumTerm.eval_add, NumTerm.eval_mul, NumTerm.eval_auxApp,
        IndexTerm.eval_var]
      have heta : (fun j : Fin k => enc (.input i) j) = enc (.input i) := rfl
      rw [hinput, heta, hconst0, hadd0, hmul0, hlt0]
      simp
    | gate m =>
      have hex : ∃ m' : Fin C.size, enc (.gate m) = enc (.gate m') := ⟨m, rfl⟩
      have htrace := program_trace_gateWire_eq (algInterpretation R) x C.program m
      have hinjW : Function.Injective (C.program.lines m).wires := isSimpleDAG_iff.mp hsimp m
      have hpredM : ∀ a : Fin (C.program.lines m).op.arity,
          C.program.wireDepths ((C.program.lines m).wires a) ≤ d := fun a => hpredDepth m a rfl
      generalize hline : C.program.lines m = line at htrace hinjW hpredM
      rcases line with ⟨op, ws⟩
      rw [htrace]
      simp only [valTerm, NumTerm.eval_add, NumTerm.eval_mul, NumTerm.eval_auxApp,
        IndexTerm.eval_var]
      have heta : (fun j : Fin k => enc (.gate m) j) = enc (.gate m) := rfl
      rw [hinput, zero_add, heta]
      cases op with
      | const c =>
        have hconst : circuitAuxTable acceptZero C enc SimAuxSym.constVal (enc (.gate m)) = c := by
          simp [circuitAuxTable, hline]
        have hadd0 : circuitAuxTable acceptZero C enc SimAuxSym.isAdd (enc (.gate m)) = 0 := by
          simp [circuitAuxTable, hline]
        have hmul0 : circuitAuxTable acceptZero C enc SimAuxSym.isMul (enc (.gate m)) = 0 := by
          simp [circuitAuxTable, hline]
        have hlt0 : circuitAuxTable acceptZero C enc SimAuxSym.isLt (enc (.gate m)) = 0 := by
          simp [circuitAuxTable, hline]
        rw [hconst, hadd0, hmul0, hlt0]
        simp
      | add r =>
        have hconst0 : circuitAuxTable acceptZero C enc SimAuxSym.constVal (enc (.gate m)) = 0 := by
          simp [circuitAuxTable, hline]
        have hadd1 : circuitAuxTable acceptZero C enc SimAuxSym.isAdd (enc (.gate m)) = 1 := by
          simp [circuitAuxTable, hline]
        have hmul0 : circuitAuxTable acceptZero C enc SimAuxSym.isMul (enc (.gate m)) = 0 := by
          simp [circuitAuxTable, hline]
        have hlt0 : circuitAuxTable acceptZero C enc SimAuxSym.isLt (enc (.gate m)) = 0 := by
          simp [circuitAuxTable, hline]
        rw [hconst0, hadd1, hmul0, hlt0, zero_add, one_mul, zero_mul, zero_mul, add_zero, add_zero]
        simp only [NumTerm.eval_sum, NumTerm.eval_mul, NumTerm.eval_auxApp, IndexTerm.eval_var]
        have hwsInj : Function.Injective (fun a : Fin (r + 1) => enc (ws a)) :=
          enc.injective.comp hinjW
        have haddPredEq : ∀ u : Fin k → Fin n,
            circuitAuxTable acceptZero C enc SimAuxSym.addPred (Fin.append (enc (.gate m)) u) =
              @ite R (∃ a : Fin (r + 1), u = enc (ws a)) (Classical.propDecidable _) 1 0 := by
          intro u
          dsimp only [circuitAuxTable]
          have hL : (fun i : Fin k => Fin.append (enc (.gate m)) u (Fin.castAdd k i)) =
              enc (.gate m) := by funext i; exact Fin.append_left _ _ i
          have hR : (fun i : Fin k => Fin.append (enc (.gate m)) u (Fin.natAdd k i)) = u := by
            funext i; exact Fin.append_right _ _ i
          simp only [hL, hR, hex, ↓reduceDIte]
          generalize_proofs hp
          have hch : Classical.choose hp = m :=
            Wire.gate.inj (enc.injective (hL.symm.trans (Classical.choose_spec hp)).symm)
          rw [show C.program.lines (Classical.choose hp) = { op := .add r, wires := ws } by
            rw [hch, hline]]
          simp
        rw [Finset.sum_congr rfl fun u _ => by rw [show (fun i => Fin.append (enc (.gate m)) u i) =
            Fin.append (enc (.gate m)) u from rfl, haddPredEq u]]
        have hfilter : ∑ u : Fin k → Fin n,
            (@ite R (∃ a : Fin (r + 1), u = enc (ws a)) (Classical.propDecidable _) 1 0) *
              ((valTerm (R := R) (flags := flags) hsum hprod k d).rename (Fin.natAdd k)).eval
                (circuitStructure x) (circuitAuxTable acceptZero C enc)
                (Fin.append (enc (.gate m)) u) =
            ∑ u ∈ Finset.univ.image (fun a : Fin (r + 1) => enc (ws a)),
              ((valTerm (R := R) (flags := flags) hsum hprod k d).rename (Fin.natAdd k)).eval
                (circuitStructure x) (circuitAuxTable acceptZero C enc)
                (Fin.append (enc (.gate m)) u) := by
          have hset : Finset.univ.filter (fun u : Fin k → Fin n =>
              ∃ a : Fin (r + 1), u = enc (ws a)) =
              Finset.univ.image (fun a : Fin (r + 1) => enc (ws a)) := by
            ext u
            simp [eq_comm]
          rw [← hset]
          refine (Finset.sum_subset (Finset.filter_subset
              (fun u : Fin k → Fin n => ∃ a : Fin (r + 1), u = enc (ws a)) Finset.univ)
              fun u _ hu => ?_).symm.trans ?_
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            simp [hu]
          · refine Finset.sum_congr rfl fun u hu => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            simp [hu]
        rw [hfilter, Finset.sum_image (fun a _ b _ h => hwsInj h), algInterpretation_add]
        refine Finset.sum_congr rfl fun a _ => hvalPrev (ws a) (hpredM a)
      | mul r =>
        have hconst0 : circuitAuxTable acceptZero C enc SimAuxSym.constVal (enc (.gate m)) = 0 := by
          simp [circuitAuxTable, hline]
        have hadd0 : circuitAuxTable acceptZero C enc SimAuxSym.isAdd (enc (.gate m)) = 0 := by
          simp [circuitAuxTable, hline]
        have hmul1 : circuitAuxTable acceptZero C enc SimAuxSym.isMul (enc (.gate m)) = 1 := by
          simp [circuitAuxTable, hline]
        have hlt0 : circuitAuxTable acceptZero C enc SimAuxSym.isLt (enc (.gate m)) = 0 := by
          simp [circuitAuxTable, hline]
        rw [hconst0, hadd0, hmul1, hlt0, zero_add, zero_mul, zero_add, one_mul, zero_mul, add_zero]
        simp only [NumTerm.eval_prod, NumTerm.eval_add, NumTerm.eval_mul, NumTerm.eval_const,
          NumTerm.eval_auxApp, IndexTerm.eval_var]
        have hwsInj : Function.Injective (fun a : Fin (r + 1) => enc (ws a)) :=
          enc.injective.comp hinjW
        have hmulPredEq : ∀ u : Fin k → Fin n,
            circuitAuxTable acceptZero C enc SimAuxSym.mulPred (Fin.append (enc (.gate m)) u) =
              @ite R (∃ a : Fin (r + 1), u = enc (ws a)) (Classical.propDecidable _) 1 0 := by
          intro u
          dsimp only [circuitAuxTable]
          have hL : (fun i : Fin k => Fin.append (enc (.gate m)) u (Fin.castAdd k i)) =
              enc (.gate m) := by funext i; exact Fin.append_left _ _ i
          have hR : (fun i : Fin k => Fin.append (enc (.gate m)) u (Fin.natAdd k i)) = u := by
            funext i; exact Fin.append_right _ _ i
          simp only [hL, hR, hex, ↓reduceDIte]
          generalize_proofs hp
          have hch : Classical.choose hp = m :=
            Wire.gate.inj (enc.injective (hL.symm.trans (Classical.choose_spec hp)).symm)
          rw [show C.program.lines (Classical.choose hp) = { op := .mul r, wires := ws } by
            rw [hch, hline]]
          simp
        rw [Finset.prod_congr rfl fun u _ => by rw [show (fun i => Fin.append (enc (.gate m)) u i) =
            Fin.append (enc (.gate m)) u from rfl, hmulPredEq u]]
        have hfilter : ∏ u : Fin k → Fin n,
            (1 + (@ite R (∃ a : Fin (r + 1), u = enc (ws a)) (Classical.propDecidable _) 1 0) *
              (((valTerm (R := R) (flags := flags) hsum hprod k d).rename (Fin.natAdd k)).eval
                (circuitStructure x) (circuitAuxTable acceptZero C enc)
                (Fin.append (enc (.gate m)) u) + (-1))) =
            ∏ u ∈ Finset.univ.image (fun a : Fin (r + 1) => enc (ws a)),
              ((valTerm (R := R) (flags := flags) hsum hprod k d).rename (Fin.natAdd k)).eval
                (circuitStructure x) (circuitAuxTable acceptZero C enc)
                (Fin.append (enc (.gate m)) u) := by
          have hset : Finset.univ.filter (fun u : Fin k → Fin n =>
              ∃ a : Fin (r + 1), u = enc (ws a)) =
              Finset.univ.image (fun a : Fin (r + 1) => enc (ws a)) := by
            ext u
            simp [eq_comm]
          rw [← hset]
          refine (Finset.prod_subset (Finset.filter_subset
              (fun u : Fin k → Fin n => ∃ a : Fin (r + 1), u = enc (ws a)) Finset.univ)
              fun u _ hu => ?_).symm.trans ?_
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            simp [hu]
          · refine Finset.prod_congr rfl fun u hu => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            simp [hu]
        rw [hfilter, Finset.prod_image (fun a _ b _ h => hwsInj h), algInterpretation_mul]
        refine Finset.prod_congr rfl fun a _ => hvalPrev (ws a) (hpredM a)
      | lt =>
        have hconst0 : circuitAuxTable acceptZero C enc SimAuxSym.constVal (enc (.gate m)) = 0 := by
          simp [circuitAuxTable, hline]
        have hadd0 : circuitAuxTable acceptZero C enc SimAuxSym.isAdd (enc (.gate m)) = 0 := by
          simp [circuitAuxTable, hline]
        have hmul0 : circuitAuxTable acceptZero C enc SimAuxSym.isMul (enc (.gate m)) = 0 := by
          simp [circuitAuxTable, hline]
        have hlt1 : circuitAuxTable acceptZero C enc SimAuxSym.isLt (enc (.gate m)) = 1 := by
          simp [circuitAuxTable, hline]
        rw [hconst0, hadd0, hmul0, hlt1, zero_add, zero_mul, zero_add, zero_mul, zero_add, one_mul]
        rw [eval_mkLtTerm hcmp, algInterpretation_lt]
        have hleftSum : (NumTerm.sum (flags := flags) hsum k
            (.mul (.auxApp SimAuxSym.ltLeft (fun i => .var i))
              ((valTerm hsum hprod k d).rename (Fin.natAdd k)))).eval
            (circuitStructure x) (circuitAuxTable acceptZero C enc) (enc (.gate m)) =
            C.program.trace (algInterpretation R) x (ws 0) := by
          simp only [NumTerm.eval_sum, NumTerm.eval_mul, NumTerm.eval_auxApp, IndexTerm.eval_var]
          have hltL : ∀ u : Fin k → Fin n,
              circuitAuxTable acceptZero C enc SimAuxSym.ltLeft (Fin.append (enc (.gate m)) u) =
                if u = enc (ws 0) then 1 else 0 := by
            intro u
            dsimp only [circuitAuxTable]
            have hL : (fun i : Fin k => Fin.append (enc (.gate m)) u (Fin.castAdd k i)) =
                enc (.gate m) := by funext i; exact Fin.append_left _ _ i
            have hR : (fun i : Fin k => Fin.append (enc (.gate m)) u (Fin.natAdd k i)) = u := by
              funext i; exact Fin.append_right _ _ i
            simp only [hL, hR, hex, ↓reduceDIte]
            generalize_proofs hp
            have hch : Classical.choose hp = m :=
              Wire.gate.inj (enc.injective (hL.symm.trans (Classical.choose_spec hp)).symm)
            rw [show C.program.lines (Classical.choose hp) = { op := .lt, wires := ws } by
              rw [hch, hline]]
          rw [Finset.sum_congr rfl fun u _ => by
            rw [show (fun i => Fin.append (enc (.gate m)) u i) =
              Fin.append (enc (.gate m)) u from rfl, hltL u]]
          rw [Finset.sum_eq_single (enc (ws 0))]
          · simp [hvalPrev (ws 0) (hpredM 0)]
          · intro u _ hne
            simp [hne]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        have hrightSum : (NumTerm.sum (flags := flags) hsum k
            (.mul (.auxApp SimAuxSym.ltRight (fun i => .var i))
              ((valTerm hsum hprod k d).rename (Fin.natAdd k)))).eval
            (circuitStructure x) (circuitAuxTable acceptZero C enc) (enc (.gate m)) =
            C.program.trace (algInterpretation R) x (ws 1) := by
          simp only [NumTerm.eval_sum, NumTerm.eval_mul, NumTerm.eval_auxApp, IndexTerm.eval_var]
          have hltR : ∀ u : Fin k → Fin n,
              circuitAuxTable acceptZero C enc SimAuxSym.ltRight (Fin.append (enc (.gate m)) u) =
                if u = enc (ws 1) then 1 else 0 := by
            intro u
            dsimp only [circuitAuxTable]
            have hL : (fun i : Fin k => Fin.append (enc (.gate m)) u (Fin.castAdd k i)) =
                enc (.gate m) := by funext i; exact Fin.append_left _ _ i
            have hR : (fun i : Fin k => Fin.append (enc (.gate m)) u (Fin.natAdd k i)) = u := by
              funext i; exact Fin.append_right _ _ i
            simp only [hL, hR, hex, ↓reduceDIte]
            generalize_proofs hp
            have hch : Classical.choose hp = m :=
              Wire.gate.inj (enc.injective (hL.symm.trans (Classical.choose_spec hp)).symm)
            rw [show C.program.lines (Classical.choose hp) = { op := .lt, wires := ws } by
              rw [hch, hline]]
          rw [Finset.sum_congr rfl fun u _ => by
            rw [show (fun i => Fin.append (enc (.gate m)) u i) =
              Fin.append (enc (.gate m)) u from rfl, hltR u]]
          rw [Finset.sum_eq_single (enc (ws 1))]
          · simp [hvalPrev (ws 1) (hpredM 1)]
          · intro u _ hne
            simp [hne]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        rw [hleftSum, hrightSum]

/-- Any polynomially bounded size function `s` satisfies `n + s n ≤ n ^ k` for all `n ≥ 2` and
some fixed constant `k ≥ 1`. -/
theorem exists_pow_ge_add_of_poly {s : ℕ → ℕ} (hs : PolynomiallyBounded s) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ n : ℕ, 2 ≤ n → n + s n ≤ n ^ k := by
  obtain ⟨c, d, hcd⟩ := Cslib.polynomiallyBounded_iff_le.mp hs
  refine ⟨c + 2 * d + 2, by omega, fun n hn => ?_⟩
  have hnp1 : n + 1 ≤ n ^ 2 := by nlinarith
  have hc : c + 1 ≤ n ^ (c + 1) := by
    calc c + 1 ≤ 2 ^ (c + 1) := le_of_lt Nat.lt_two_pow_self
      _ ≤ n ^ (c + 1) := Nat.pow_le_pow_left hn (c + 1)
  have hpow : (n + 1) ^ d ≤ n ^ (2 * d) := by
    calc (n + 1) ^ d ≤ (n ^ 2) ^ d := Nat.pow_le_pow_left hnp1 d
      _ = n ^ (2 * d) := by rw [← pow_mul]
  have hnle : n ≤ (n + 1) ^ d * n := by
    have h1 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (by omega)
    nlinarith
  calc n + s n
      ≤ n + c * (n + 1) ^ d := Nat.add_le_add_left (hcd n) n
    _ ≤ (n + 1) ^ d * n + c * (n + 1) ^ d * n := by
        have hcn : c * (n + 1) ^ d ≤ c * (n + 1) ^ d * n :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
    _ = (c + 1) * (n + 1) ^ d * n := by ring
    _ ≤ n ^ (c + 1) * n ^ (2 * d) * n :=
        Nat.mul_le_mul_right n (Nat.mul_le_mul hc hpow)
    _ = n ^ (c + 2 * d + 2) := by
        rw [← pow_add, ← pow_succ]
        congr 1
        omega

/-- Extend any function `T : (Fin a → Fin n) → R` along an injection `idx : Fin n ↪ R` to a total
function `(Fin a → R) → R` agreeing with `T` on the image of `idx`. -/
noncomputable def extendTable {R : Type u} [Zero R] {n a : ℕ} (idx : Fin n ↪ R)
    (T : (Fin a → Fin n) → R) : (Fin a → R) → R :=
  fun r =>
    @dite R (∃ args : Fin a → Fin n, (fun j => idx (args j)) = r)
      (Classical.propDecidable _) (fun h => T (Classical.choose h)) (fun _ => 0)

theorem extendTable_comp {R : Type u} [Zero R] {n a : ℕ} (idx : Fin n ↪ R)
    (T : (Fin a → Fin n) → R) (args : Fin a → Fin n) :
    extendTable idx T (fun j => idx (args j)) = T args := by
  have hex : ∃ args' : Fin a → Fin n, (fun j => idx (args' j)) = (fun j => idx (args j)) :=
    ⟨args, rfl⟩
  simp only [extendTable, hex, ↓reduceDIte]
  have hch : Classical.choose hex = args := by
    funext j
    exact idx.injective (congrFun (Classical.choose_spec hex) j)
  rw [hch]

/-- Second inclusion of Theorem 3.3 (`\label{theorem:FOArb}`): over an infinite integral domain `R`
with either translation-invariant `<` or binary `<`-comparison terms,
`AC^0_R ⊆ FO_R[Arb_R] + SUM_R + PROD_R`. -/
theorem ac0_subset_foArb_sum_prod {R : Type u} [CommRing R] [IsDomain R] [Infinite R]
    [LinearOrder R] {flags : TermFlags}
    (hsum : flags.hasSum = true) (hprod : flags.hasProd = true)
    (hcmp : flags.hasCmp = true ∨ IsOrderedAddMonoid R) :
    ACRing R 0 ⊆ FORingExt R (Arb R) flags := by
  intro S hS
  rw [ACRing_eq_AC, mem_AC_iff] at hS
  obtain ⟨D, s, hs, hC⟩ := hS
  obtain ⟨k, _, hk⟩ := exists_pow_ge_add_of_poly hs
  obtain ⟨C₁, _, hdec₁, _, _⟩ := hC 1
  let isEmpty : FOSentence R circuitSig (SimAuxSym k) flags :=
    .not (.ex (.idxEq (.var 0) (.var 0)))
  let isOne : FOSentence R circuitSig (SimAuxSym k) flags :=
    .and (.ex (.idxEq (.var 0) (.var 0))) (.not (.ex (.ex (.idxLt (.var 0) (.var 1)))))
  let emptyClause : FOSentence R circuitSig (SimAuxSym k) flags :=
    .numEq (.auxApp SimAuxSym.acceptEmpty Fin.elim0) (.const 1)
  let oneClause : FOSentence R circuitSig (SimAuxSym k) flags :=
    .ex (.numEq (singleInputWireTerm C₁.program (C₁.outputs 0)) (.const 1))
  let cast0k : Fin k → Fin (0 + k) := Fin.cast (Nat.zero_add k).symm
  let geTwoOutTerm : NumTerm R circuitSig (SimAuxSym k) flags 0 :=
    .sum hsum k
      (.mul (.auxApp SimAuxSym.isOut (fun i => .var (cast0k i)))
        ((valTerm hsum hprod k D).rename cast0k))
  let geTwoClause : FOSentence R circuitSig (SimAuxSym k) flags :=
    .numEq geTwoOutTerm (.const 1)
  let φ : FOSentence R circuitSig (SimAuxSym k) flags :=
    .or (.and isEmpty emptyClause)
      (.or (.and isOne oneClause)
        (.and (.and (.not isEmpty) (.not isOne)) geTwoClause))
  rw [mem_foringExt_iff]
  refine ⟨SimAuxSym k, fun _ => inferInstance, k + k + 2,
    fun a ha => isEmpty_simAuxSym_of_ge k a ha, φ, fun n => ?_⟩
  let idxEmb : Fin n ↪ R :=
    ⟨fun i => Infinite.natEmbedding R i.1, fun _ _ hij =>
      Fin.ext ((Infinite.natEmbedding R).injective hij)⟩
  obtain ⟨C, hsimp, hdec, hd, hsz⟩ := hC n
  let accept0 : Bool := @decide (([] : List R) ∈ S) (Classical.propDecidable _)
  by_cases hn0 : n = 0
  · subst hn0
    let tbl : AuxInterp R (Fin 0) (SimAuxSym k) := fun {_} sym _ =>
      match sym with
      | .acceptEmpty => if accept0 then 1 else 0
      | _ => 0
    refine ⟨idxEmb, fun {_} g => extendTable idxEmb (tbl g), fun _ => mem_arb _, fun x => ?_⟩
    have hauxEq : (fun {a} (g : SimAuxSym k a) (args : Fin a → Fin 0) =>
        extendTable idxEmb (tbl g) (fun j => idxEmb (args j))) =
        fun {a} g args => tbl (k := a) g args := by
      funext a g args
      exact extendTable_comp idxEmb (tbl g) args
    rw [hauxEq]
    have hxNil : List.ofFn x = [] := by simp
    have hEmptyTrue : isEmpty.Realize (circuitStructure x) tbl Fin.elim0 := by
      simp [isEmpty, FOFormula.realize_ex]
    have hOneFalse : ¬ isOne.Realize (circuitStructure x) tbl Fin.elim0 := by
      simp [isOne, FOFormula.realize_and, FOFormula.realize_ex]
    simp only [φ, FOFormula.realize_or, FOFormula.realize_and, FOFormula.realize_not, hEmptyTrue,
      hOneFalse, true_and, false_and, not_true_eq_false, or_false, emptyClause,
      FOFormula.realize_numEq, NumTerm.eval_auxApp, NumTerm.eval_const, tbl, hxNil, accept0]
    by_cases hmem : ([] : List R) ∈ S
    · simp [hmem]
    · simp [hmem, zero_ne_one]
  · by_cases hn1 : n = 1
    · subst hn1
      let tbl : AuxInterp R (Fin 1) (SimAuxSym k) := fun {_} _ _ => 0
      refine ⟨idxEmb, fun {_} g => extendTable idxEmb (tbl g), fun _ => mem_arb _, fun x => ?_⟩
      have hauxEq : (fun {a} (g : SimAuxSym k a) (args : Fin a → Fin 1) =>
          extendTable idxEmb (tbl g) (fun j => idxEmb (args j))) =
          fun {a} g args => tbl (k := a) g args := by
        funext a g args
        exact extendTable_comp idxEmb (tbl g) args
      rw [hauxEq]
      have hEmptyFalse : ¬ isEmpty.Realize (circuitStructure x) tbl Fin.elim0 := by
        simp only [isEmpty, FOFormula.realize_not, FOFormula.realize_ex, FOFormula.realize_idxEq,
          not_not]
        exact ⟨0, trivial⟩
      have hOneTrue : isOne.Realize (circuitStructure x) tbl Fin.elim0 := by
        rw [FOFormula.realize_and, FOFormula.realize_ex, FOFormula.realize_not,
          FOFormula.realize_ex]
        refine ⟨⟨0, by simp⟩, ?_⟩
        rintro ⟨a, ha⟩
        rw [FOFormula.realize_ex] at ha
        obtain ⟨b, hab⟩ := ha
        have ha0 : a = 0 := Subsingleton.elim a 0
        have hb0 : b = 0 := Subsingleton.elim b 0
        simp only [FOFormula.realize_idxLt, IndexTerm.eval_var, ha0, hb0] at hab
        exact lt_irrefl 0 hab
      simp only [φ, FOFormula.realize_or, FOFormula.realize_and, FOFormula.realize_not, hEmptyFalse,
        hOneTrue, false_and, true_and, not_true_eq_false, and_false, or_false, false_or, oneClause,
        FOFormula.realize_ex, FOFormula.realize_numEq, NumTerm.eval_const]
      have hEval1 : ∀ a : Fin 1,
          (singleInputWireTerm (L_a := SimAuxSym k) (flags := flags)
            C₁.program (C₁.outputs 0)).eval (circuitStructure x) tbl (Fin.snoc Fin.elim0 a) =
          C₁.eval (algInterpretation R) x 0 :=
        fun a => eval_singleInputWireTerm hcmp x tbl (Fin.snoc Fin.elim0 a)
          C₁.program (C₁.outputs 0)
      simp only [hEval1, exists_const]
      have hdecX := decidesSlice_iff.mp hdec₁ x
      rw [← Language.slice_eq_true_iff]
      cases hslice : S.slice 1 x
      · rw [hslice] at hdecX
        simp only [Bool.false_eq_true, false_iff, ne_eq] at hdecX ⊢
        rw [hdecX]
        exact zero_ne_one
      · rw [hslice] at hdecX
        simpa only [true_iff, ↓reduceIte] using hdecX
    · have hn2 : 2 ≤ n := by omega
      have hcardLe : Fintype.card (Wire n C.size) ≤ Fintype.card (Fin k → Fin n) := by
        have hwireCard : Fintype.card (Wire n C.size) = n + C.size := by
          let e : Wire n C.size ≃ Fin n ⊕ Fin C.size :=
            { toFun := fun | .input i => .inl i | .gate j => .inr j
              invFun := fun | .inl i => .input i | .inr j => .gate j
              left_inv := fun w => by cases w <;> rfl
              right_inv := fun w => by cases w <;> rfl }
          rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
        rw [hwireCard, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Fintype.card_fin]
        exact (Nat.add_le_add_left hsz n).trans (hk n hn2)
      obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le hcardLe
      let tbl : ∀ {a : ℕ}, SimAuxSym k a → (Fin a → Fin n) → R :=
        fun {_} g => circuitAuxTable (R := R) accept0 C enc g
      refine ⟨idxEmb, fun {_} g => extendTable idxEmb (tbl g), fun _ => mem_arb _, fun x => ?_⟩
      have hauxEq : (fun {a} (g : SimAuxSym k a) (args : Fin a → Fin n) =>
          extendTable idxEmb (tbl g) (fun j => idxEmb (args j))) =
          fun {a} g args => tbl (a := a) g args := by
        funext a g args
        exact extendTable_comp idxEmb (tbl g) args
      rw [hauxEq]
      let h0 : Fin n := ⟨0, by omega⟩
      let h1 : Fin n := ⟨1, by omega⟩
      have hEmptyFalse : ¬ isEmpty.Realize (circuitStructure x) tbl Fin.elim0 := by
        simp only [isEmpty, FOFormula.realize_not, FOFormula.realize_ex, FOFormula.realize_idxEq,
          not_not]
        exact ⟨h0, trivial⟩
      have hOneFalse : ¬ isOne.Realize (circuitStructure x) tbl Fin.elim0 := by
        rw [FOFormula.realize_and, FOFormula.realize_not]
        rintro ⟨-, hnotLt⟩
        apply hnotLt
        rw [FOFormula.realize_ex]
        refine ⟨h0, ?_⟩
        rw [FOFormula.realize_ex]
        refine ⟨h1, ?_⟩
        simp only [FOFormula.realize_idxLt, IndexTerm.eval_var]
        exact Fin.mk_lt_mk.mpr (by omega)
      simp only [φ, FOFormula.realize_or, FOFormula.realize_and, FOFormula.realize_not, hEmptyFalse,
        hOneFalse, false_and, not_false_eq_true, and_self, true_and, false_or, geTwoClause,
        geTwoOutTerm, FOFormula.realize_numEq, NumTerm.eval_sum, NumTerm.eval_mul,
        NumTerm.eval_auxApp, NumTerm.eval_const, NumTerm.eval_rename, IndexTerm.eval_var]
      have hsumOut : (∑ tup : Fin k → Fin n,
          tbl SimAuxSym.isOut (fun i => Fin.append Fin.elim0 tup (cast0k i)) *
            (valTerm hsum hprod k D).eval (circuitStructure x) tbl
              (Fin.append Fin.elim0 tup ∘ cast0k)) =
          C.eval (algInterpretation R) x 0 := by
        have happ : ∀ tup : Fin k → Fin n, Fin.append Fin.elim0 tup ∘ cast0k = tup := by
          intro tup
          funext i
          have hc : cast0k i = Fin.natAdd 0 i := by ext; simp [cast0k]
          simp only [Function.comp_apply, hc, Fin.append_right]
        have happ' : ∀ tup : Fin k → Fin n,
            (fun i => Fin.append Fin.elim0 tup (cast0k i)) = tup := happ
        simp only [happ, happ']
        rw [Finset.sum_eq_single (enc (C.outputs 0))]
        · have hisOut : tbl SimAuxSym.isOut (enc (C.outputs 0)) = 1 := by
            simp [tbl, circuitAuxTable]
          rw [hisOut, one_mul]
          have hdep : C.program.wireDepths (C.outputs 0) ≤ D := by
            have hd' : C.depth ≤ D := by simpa [pow_zero, mul_one] using hd
            exact (C.outputDepths_le_depth 0).trans hd'
          exact eval_valTerm hsum hprod hcmp accept0 C hsimp enc x D (C.outputs 0) hdep
        · intro tup _ hne
          have hisOut : tbl SimAuxSym.isOut tup = 0 := by
            simp [tbl, circuitAuxTable, hne]
          rw [hisOut, zero_mul]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [hsumOut]
      have hdecX := decidesSlice_iff.mp hdec x
      rw [← Language.slice_eq_true_iff]
      cases hslice : S.slice n x
      · rw [hslice] at hdecX
        simp only [Bool.false_eq_true, false_iff, ne_eq] at hdecX ⊢
        rw [hdecX]
        exact zero_ne_one
      · rw [hslice] at hdecX
        simpa only [true_iff, ↓reduceIte] using hdecX

/-- **Theorem 3.3** (`\label{theorem:FOArb}`, `arxiv_ringcircs.tex:953-981`): for every infinite
integral domain `R` with a translation-invariant linear order (`[IsOrderedAddMonoid R]`, covering
`ℤ`, `ℚ`, `ℝ`, lexicographic `ℂ`, and root-of-unity extensions),
`AC^0_R = FO_R[Arb_R] + SUM_R + PROD_R`. -/
theorem ac0_eq_foArb_sum_prod (R : Type u) [CommRing R] [IsDomain R] [Infinite R]
    [LinearOrder R] [IsOrderedAddMonoid R] :
    ACRing R 0 = FORingExt R (Arb R) foSumProdFlags :=
  Set.Subset.antisymm
    (ac0_subset_foArb_sum_prod rfl rfl (Or.inr inferInstance))
    (foRingExt_subset_ac0 (Arb R) rfl)

/-- **Theorem 3.3 (general strict total order variant)**: over any infinite integral domain `R` with
an arbitrary strict total order `[LinearOrder R]` (not required to be translation-invariant),
`AC^0_R = FO_{R, <}[Arb_R] + SUM_R + PROD_R` with binary `<`-comparison number terms. -/
theorem ac0_eq_foArb_sum_prod_cmp (R : Type u) [CommRing R] [IsDomain R] [Infinite R]
    [LinearOrder R] :
    ACRing R 0 = FORingExt R (Arb R) foSumProdCmpFlags :=
  Set.Subset.antisymm
    (ac0_subset_foArb_sum_prod rfl rfl (Or.inl rfl))
    (foRingExt_subset_ac0 (Arb R) rfl)

end AC0ToLogic

end Papers.arxiv_2302_13764
