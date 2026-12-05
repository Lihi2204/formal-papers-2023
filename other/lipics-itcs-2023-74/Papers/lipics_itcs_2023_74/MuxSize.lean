module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ikenmeyer, Balagopal Komarath, and
   Nitin Saurabh, "Karchmer-Wigderson Games for Hazard-Free Computation", lipics-itcs-2023-74,
   DOI: https://doi.org/10.4230/LIPIcs.ITCS.2023.74. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_74.MuxBasic
public import CslibFrontier.Computability.Communication.Rank
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Optimal Hazard-Free Formula Size for the Multiplexer Function

This module formalizes Section 5.2 and Section 1.2 of the paper:
* **Proposition 17**: optimal hazard-free formula for `MUX_1` of size `5` and depth `3`.
* **Theorem 19**: hazard-free formulas for `MUX_n` of size `2 * 3 ^ n - 1` and depth `3 * n`.
* **Universal Upper Bound** (Section 1.2): every `n`-bit Boolean function has a hazard-free
  De Morgan formula of size at most `2 * 3 ^ n - 1` and depth at most `3 * n`.
* **Lemma 21**: reduction from `subcube-intersect_n` to `KW_{MUX_n}^u`.
* **Lemma 22**: the communication matrix of `subcube-intersect_n` over `ℝ` has full rank `3 ^ n`.
* **Theorem 23**: matching lower bound `size^u(MUX_n) = 2 * 3 ^ n - 1`.
* **Corollary 24**: `depth^u(MUX_n) ≥ ⌈log_2(2 * 3 ^ n - 1)⌉`.
-/

public section

namespace Papers.lipics_itcs_2023_74

open Cslib Cslib.Circuits Cslib.Communication

/-! ### Theorem 19 & Proposition 17: Recursive Size-Optimal Formula Construction -/

/-- Recursive size-optimal hazard-free De Morgan formula for `mux n` (`size = 2 * 3^n - 1`,
`depth = 3 * n`). For `n = 1`, this yields the 5-leaf, depth-3 formula `((s ∧ x₁) ∨ x₀) ∧ (¬s ∨ x₁)`
from Figure 1(c) / Proposition 17. -/
@[expose] public def muxFormula : (n : ℕ) → Formula Boolean.signature (n + 2 ^ n)
  | 0 => Formula.input (dataIdx 0 ⟨0, by decide⟩)
  | n + 1 =>
    let s₁ : Formula Boolean.signature ((n + 1) + 2 ^ (n + 1)) :=
      Formula.input (selIdx (n + 1) 0)
    let F₀ := (muxFormula n).rename (leftMuxIdx n)
    let F₁ := (muxFormula n).rename (rightMuxIdx n)
    ((s₁.and F₁).or F₀).and (s₁.not.or F₁)

private theorem deMorganLeafCount_rename {m k : ℕ} (r : Fin m → Fin k)
    (F : Formula Boolean.signature m) :
    deMorganLeafCount (F.rename r) = deMorganLeafCount F := by
  induction F with
  | input i => rfl
  | gate op args ih =>
    simp only [Formula.rename] at ih ⊢
    cases op with
    | const _ => rfl
    | not =>
      simp only [Formula.bind]
      rw [deMorganLeafCount_gate_not, deMorganLeafCount_gate_not, ih 0]
    | and =>
      simp only [Formula.bind]
      rw [deMorganLeafCount_gate_and, deMorganLeafCount_gate_and, ih 0, ih 1]
    | or =>
      simp only [Formula.bind]
      rw [deMorganLeafCount_gate_or, deMorganLeafCount_gate_or, ih 0, ih 1]

private theorem deMorganDepth_rename {m k : ℕ} (r : Fin m → Fin k)
    (F : Formula Boolean.signature m) :
    deMorganDepth (F.rename r) = deMorganDepth F := by
  induction F with
  | input i => rfl
  | gate op args ih =>
    simp only [Formula.rename] at ih ⊢
    cases op with
    | const _ => rfl
    | not =>
      change deMorganDepth (.gate Boolean.Op.not
          (fun a => (args a).bind fun i => Formula.input (r i))) =
        deMorganDepth (.gate Boolean.Op.not args)
      rw [deMorganDepth_gate_not, deMorganDepth_gate_not, ih 0]
    | and =>
      change deMorganDepth (.gate Boolean.Op.and
          (fun a => (args a).bind fun i => Formula.input (r i))) =
        deMorganDepth (.gate Boolean.Op.and args)
      rw [deMorganDepth_gate_and, deMorganDepth_gate_and, ih 0, ih 1]
    | or =>
      change deMorganDepth (.gate Boolean.Op.or
          (fun a => (args a).bind fun i => Formula.input (r i))) =
        deMorganDepth (.gate Boolean.Op.or args)
      rw [deMorganDepth_gate_or, deMorganDepth_gate_or, ih 0, ih 1]

private theorem eval_kleene_rename {m k : ℕ} (r : Fin m → Fin k)
    (F : Formula Boolean.signature m) (α : TernaryString k) :
    (F.rename r).eval kleeneInterpretation α = F.eval kleeneInterpretation (α ∘ r) := by
  induction F with
  | input i => rfl
  | gate op args ih =>
    simp only [Formula.rename] at ih ⊢
    cases op with
    | const _ => rfl
    | not => simp only [Formula.bind]; rw [eval_kleene_gate_not, eval_kleene_gate_not, ih 0]
    | and => simp only [Formula.bind]; rw [eval_kleene_gate_and, eval_kleene_gate_and, ih 0, ih 1]
    | or => simp only [Formula.bind]; rw [eval_kleene_gate_or, eval_kleene_gate_or, ih 0, ih 1]

public theorem deMorganLeafCount_muxFormula (n : ℕ) :
    deMorganLeafCount (muxFormula n) = 2 * 3 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [muxFormula, deMorganLeafCount_and, deMorganLeafCount_or,
      deMorganLeafCount_not, deMorganLeafCount_input, deMorganLeafCount_rename, ih]
    have hpow : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
    rw [pow_succ']
    omega

public theorem deMorganDepth_muxFormula (n : ℕ) :
    deMorganDepth (muxFormula n) = 3 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [muxFormula, deMorganDepth_and, deMorganDepth_or, deMorganDepth_and, deMorganDepth_or,
      deMorganDepth_not, deMorganDepth_input, deMorganDepth_rename, deMorganDepth_rename, ih]
    omega

private theorem muxPrimeImp_comp_leftMuxIdx {n : ℕ} {a : Option Bool}
    (ha : BitInstabLe a (some false)) (α : TernaryString n) :
    muxPrimeImp (Fin.cons a α) ∘ leftMuxIdx n = muxPrimeImp α := by
  classical
  funext k
  by_cases hkn : k.1 < n
  · have hki : k = selIdx n ⟨k.1, hkn⟩ := by ext; rfl
    rw [hki, Function.comp_apply, leftMuxIdx_selIdx]
    change selPart (muxPrimeImp (Fin.cons a α)) (⟨k.1, hkn⟩ : Fin n).succ =
      selPart (muxPrimeImp α) ⟨k.1, hkn⟩
    simp only [selPart_muxPrimeImp]
    exact Fin.cons_succ (α := fun _ => Option Bool) a α ⟨k.1, hkn⟩
  · let j : Fin (2 ^ n) := ⟨k.1 - n, by have := k.isLt; omega⟩
    have hkj : k = dataIdx n j := Fin.ext (by rw [dataIdx_val]; dsimp [j]; omega)
    rw [hkj, Function.comp_apply, leftMuxIdx_dataIdx]
    change dataPart (muxPrimeImp (Fin.cons a α)) ⟨j.1, _⟩ = dataPart (muxPrimeImp α) j
    rw [dataPart_muxPrimeImp, dataPart_muxPrimeImp]
    have hiff : IsResolution (Fin.cons a α) (bitsOfFin (n + 1) ⟨j.1, by
        have := j.isLt; rw [pow_succ']; omega⟩) ↔ IsResolution α (bitsOfFin n j) := by
      rw [bitsOfFin_succ_cast j (by rw [pow_succ']; omega)]
      constructor
      · intro h i c hc; exact h i.succ c (by simpa using hc)
      · intro h i c hc
        cases i using Fin.cases with
        | zero => exact Option.some.inj (ha c (by simpa using hc))
        | succ i' => exact h i' c (by simpa using hc)
    by_cases h2 : IsResolution α (bitsOfFin n j)
    · have h1 := hiff.mpr h2; simp [h1, h2]
    · have h1 := mt hiff.mp h2; simp [h1, h2]

private theorem muxPrimeImp_comp_rightMuxIdx {n : ℕ} {a : Option Bool}
    (ha : BitInstabLe a (some true)) (α : TernaryString n) :
    muxPrimeImp (Fin.cons a α) ∘ rightMuxIdx n = muxPrimeImp α := by
  classical
  funext k
  by_cases hkn : k.1 < n
  · have hki : k = selIdx n ⟨k.1, hkn⟩ := by ext; rfl
    rw [hki, Function.comp_apply, rightMuxIdx_selIdx]
    change selPart (muxPrimeImp (Fin.cons a α)) (⟨k.1, hkn⟩ : Fin n).succ =
      selPart (muxPrimeImp α) ⟨k.1, hkn⟩
    simp only [selPart_muxPrimeImp]
    exact Fin.cons_succ (α := fun _ => Option Bool) a α ⟨k.1, hkn⟩
  · let j : Fin (2 ^ n) := ⟨k.1 - n, by have := k.isLt; omega⟩
    have hkj : k = dataIdx n j := Fin.ext (by rw [dataIdx_val]; dsimp [j]; omega)
    rw [hkj, Function.comp_apply, rightMuxIdx_dataIdx]
    change dataPart (muxPrimeImp (Fin.cons a α)) ⟨2 ^ n + j.1, _⟩ = dataPart (muxPrimeImp α) j
    rw [dataPart_muxPrimeImp, dataPart_muxPrimeImp]
    have hiff : IsResolution (Fin.cons a α) (bitsOfFin (n + 1) ⟨2 ^ n + j.1, by
        have := j.isLt; rw [pow_succ']; omega⟩) ↔ IsResolution α (bitsOfFin n j) := by
      rw [bitsOfFin_succ_add j (by rw [pow_succ']; omega)]
      constructor
      · intro h i c hc; exact h i.succ c (by simpa using hc)
      · intro h i c hc
        cases i using Fin.cases with
        | zero => exact Option.some.inj (ha c (by simpa using hc))
        | succ i' => exact h i' c (by simpa using hc)
    by_cases h2 : IsResolution α (bitsOfFin n j)
    · have h1 := hiff.mpr h2; simp [h1, h2]
    · have h1 := mt hiff.mp h2; simp [h1, h2]

private theorem muxPrimeImp0_comp_leftMuxIdx {n : ℕ} {a : Option Bool}
    (ha : BitInstabLe a (some false)) (α : TernaryString n) :
    muxPrimeImp0 (Fin.cons a α) ∘ leftMuxIdx n = muxPrimeImp0 α := by
  classical
  funext k
  by_cases hkn : k.1 < n
  · have hki : k = selIdx n ⟨k.1, hkn⟩ := by ext; rfl
    rw [hki, Function.comp_apply, leftMuxIdx_selIdx]
    change selPart (muxPrimeImp0 (Fin.cons a α)) (⟨k.1, hkn⟩ : Fin n).succ =
      selPart (muxPrimeImp0 α) ⟨k.1, hkn⟩
    simp only [selPart_muxPrimeImp0]
    exact Fin.cons_succ (α := fun _ => Option Bool) a α ⟨k.1, hkn⟩
  · let j : Fin (2 ^ n) := ⟨k.1 - n, by have := k.isLt; omega⟩
    have hkj : k = dataIdx n j := Fin.ext (by rw [dataIdx_val]; dsimp [j]; omega)
    rw [hkj, Function.comp_apply, leftMuxIdx_dataIdx]
    change dataPart (muxPrimeImp0 (Fin.cons a α)) ⟨j.1, _⟩ = dataPart (muxPrimeImp0 α) j
    rw [dataPart_muxPrimeImp0, dataPart_muxPrimeImp0]
    have hiff : IsResolution (Fin.cons a α) (bitsOfFin (n + 1) ⟨j.1, by
        have := j.isLt; rw [pow_succ']; omega⟩) ↔ IsResolution α (bitsOfFin n j) := by
      rw [bitsOfFin_succ_cast j (by rw [pow_succ']; omega)]
      constructor
      · intro h i c hc; exact h i.succ c (by simpa using hc)
      · intro h i c hc
        cases i using Fin.cases with
        | zero => exact Option.some.inj (ha c (by simpa using hc))
        | succ i' => exact h i' c (by simpa using hc)
    by_cases h2 : IsResolution α (bitsOfFin n j)
    · have h1 := hiff.mpr h2; simp [h1, h2]
    · have h1 := mt hiff.mp h2; simp [h1, h2]

private theorem muxPrimeImp0_comp_rightMuxIdx {n : ℕ} {a : Option Bool}
    (ha : BitInstabLe a (some true)) (α : TernaryString n) :
    muxPrimeImp0 (Fin.cons a α) ∘ rightMuxIdx n = muxPrimeImp0 α := by
  classical
  funext k
  by_cases hkn : k.1 < n
  · have hki : k = selIdx n ⟨k.1, hkn⟩ := by ext; rfl
    rw [hki, Function.comp_apply, rightMuxIdx_selIdx]
    change selPart (muxPrimeImp0 (Fin.cons a α)) (⟨k.1, hkn⟩ : Fin n).succ =
      selPart (muxPrimeImp0 α) ⟨k.1, hkn⟩
    simp only [selPart_muxPrimeImp0]
    exact Fin.cons_succ (α := fun _ => Option Bool) a α ⟨k.1, hkn⟩
  · let j : Fin (2 ^ n) := ⟨k.1 - n, by have := k.isLt; omega⟩
    have hkj : k = dataIdx n j := Fin.ext (by rw [dataIdx_val]; dsimp [j]; omega)
    rw [hkj, Function.comp_apply, rightMuxIdx_dataIdx]
    change dataPart (muxPrimeImp0 (Fin.cons a α)) ⟨2 ^ n + j.1, _⟩ = dataPart (muxPrimeImp0 α) j
    rw [dataPart_muxPrimeImp0, dataPart_muxPrimeImp0]
    have hiff : IsResolution (Fin.cons a α) (bitsOfFin (n + 1) ⟨2 ^ n + j.1, by
        have := j.isLt; rw [pow_succ']; omega⟩) ↔ IsResolution α (bitsOfFin n j) := by
      rw [bitsOfFin_succ_add j (by rw [pow_succ']; omega)]
      constructor
      · intro h i c hc; exact h i.succ c (by simpa using hc)
      · intro h i c hc
        cases i using Fin.cases with
        | zero => exact Option.some.inj (ha c (by simpa using hc))
        | succ i' => exact h i' c (by simpa using hc)
    by_cases h2 : IsResolution α (bitsOfFin n j)
    · have h1 := hiff.mpr h2; simp [h1, h2]
    · have h1 := mt hiff.mp h2; simp [h1, h2]

public theorem isHazardFree_muxFormula (n : ℕ) :
    IsHazardFree (muxFormula n) (mux n) := by
  induction n with
  | zero =>
    intro α
    rw [muxFormula, Formula.eval_input]
    cases h0 : α (dataIdx 0 ⟨0, by decide⟩) with
    | some b =>
      symm
      rw [hazardFreeExt_eq_some_iff]
      intro v hv
      have hres := hv (dataIdx 0 ⟨0, by decide⟩) b h0
      simpa [mux_apply, dataPart_apply, bin_zero] using hres
    | none =>
      symm
      rw [hazardFreeExt_eq_none_iff]
      refine ⟨⟨fun _ => true, ?_, ?_⟩, ⟨fun _ => false, ?_, ?_⟩⟩
      · intro i b hb
        have hi : i = dataIdx 0 ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega)
        rw [hi, h0] at hb
        cases hb
      · simp [mux_apply, dataPart_apply]
      · intro i b hb
        have hi : i = dataIdx 0 ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega)
        rw [hi, h0] at hb
        cases hb
      · simp [mux_apply, dataPart_apply]
  | succ n ih =>
    rw [isHazardFree_iff_implicants_implicates]
    constructor
    · intro γ hγ
      have hle := muxPrimeImp_instabLe_of_isImplicant hγ
      suffices hprime : (muxFormula (n + 1)).eval kleeneInterpretation
          (muxPrimeImp (selPart γ)) = some true from
        eval_kleene_mono (muxFormula (n + 1)) hle true hprime
      set σ := selPart γ
      rw [← Fin.cons_self_tail σ]
      set a := σ 0
      set α := Fin.tail σ
      have hs₁ : (Formula.input (selIdx (n + 1) 0)).eval kleeneInterpretation
          (muxPrimeImp (Fin.cons a α)) = a := by
        rw [Formula.eval_input, muxPrimeImp_selIdx, Fin.cons_zero]
      simp only [muxFormula, eval_kleene_and, eval_kleene_or, eval_kleene_not, hs₁,
        eval_kleene_rename]
      rcases ha : a with _ | (_ | _)
      · have h0 : (muxFormula n).eval kleeneInterpretation
            (muxPrimeImp (Fin.cons none α) ∘ leftMuxIdx n) = some true := by
          rw [muxPrimeImp_comp_leftMuxIdx (bitInstabLe_none _) α]
          exact (ih (muxPrimeImp α)).trans (isImplicant_muxPrimeImp α)
        have h1 : (muxFormula n).eval kleeneInterpretation
            (muxPrimeImp (Fin.cons none α) ∘ rightMuxIdx n) = some true := by
          rw [muxPrimeImp_comp_rightMuxIdx (bitInstabLe_none _) α]
          exact (ih (muxPrimeImp α)).trans (isImplicant_muxPrimeImp α)
        rw [h0, h1, kleeneOr_true_right, kleeneOr_true_right, kleeneAnd_true_left]
      · have h0 : (muxFormula n).eval kleeneInterpretation
            (muxPrimeImp (Fin.cons (some false) α) ∘ leftMuxIdx n) = some true := by
          rw [muxPrimeImp_comp_leftMuxIdx (bitInstabLe_refl _) α]
          exact (ih (muxPrimeImp α)).trans (isImplicant_muxPrimeImp α)
        rw [h0, kleeneNot_some, Bool.not_false, kleeneOr_true_right, kleeneOr_true_left,
          kleeneAnd_true_left]
      · have h1 : (muxFormula n).eval kleeneInterpretation
            (muxPrimeImp (Fin.cons (some true) α) ∘ rightMuxIdx n) = some true := by
          rw [muxPrimeImp_comp_rightMuxIdx (bitInstabLe_refl _) α]
          exact (ih (muxPrimeImp α)).trans (isImplicant_muxPrimeImp α)
        rw [h1, kleeneAnd_true_right, kleeneOr_true_left, kleeneOr_true_right, kleeneAnd_true_left]
    · intro γ hγ
      have hle := muxPrimeImp0_instabLe_of_isImplicate hγ
      suffices hprime : (muxFormula (n + 1)).eval kleeneInterpretation
          (muxPrimeImp0 (selPart γ)) = some false from
        eval_kleene_mono (muxFormula (n + 1)) hle false hprime
      set σ := selPart γ
      rw [← Fin.cons_self_tail σ]
      set a := σ 0
      set α := Fin.tail σ
      have hs₁ : (Formula.input (selIdx (n + 1) 0)).eval kleeneInterpretation
          (muxPrimeImp0 (Fin.cons a α)) = a := by
        rw [Formula.eval_input, muxPrimeImp0_selIdx, Fin.cons_zero]
      simp only [muxFormula, eval_kleene_and, eval_kleene_or, eval_kleene_not, hs₁,
        eval_kleene_rename]
      rcases ha : a with _ | (_ | _)
      · have h0 : (muxFormula n).eval kleeneInterpretation
            (muxPrimeImp0 (Fin.cons none α) ∘ leftMuxIdx n) = some false := by
          rw [muxPrimeImp0_comp_leftMuxIdx (bitInstabLe_none _) α]
          exact (ih (muxPrimeImp0 α)).trans (isImplicate_muxPrimeImp0 α)
        have h1 : (muxFormula n).eval kleeneInterpretation
            (muxPrimeImp0 (Fin.cons none α) ∘ rightMuxIdx n) = some false := by
          rw [muxPrimeImp0_comp_rightMuxIdx (bitInstabLe_none _) α]
          exact (ih (muxPrimeImp0 α)).trans (isImplicate_muxPrimeImp0 α)
        rw [h0, h1, kleeneNot_none, kleeneAnd_false_right, kleeneOr_false_left,
          kleeneOr_false_right]
        rfl
      · have h0 : (muxFormula n).eval kleeneInterpretation
            (muxPrimeImp0 (Fin.cons (some false) α) ∘ leftMuxIdx n) = some false := by
          rw [muxPrimeImp0_comp_leftMuxIdx (bitInstabLe_refl _) α]
          exact (ih (muxPrimeImp0 α)).trans (isImplicate_muxPrimeImp0 α)
        rw [h0, kleeneAnd_false_left, kleeneOr_false_left, kleeneAnd_false_left]
      · have h1 : (muxFormula n).eval kleeneInterpretation
            (muxPrimeImp0 (Fin.cons (some true) α) ∘ rightMuxIdx n) = some false := by
          rw [muxPrimeImp0_comp_rightMuxIdx (bitInstabLe_refl _) α]
          exact (ih (muxPrimeImp0 α)).trans (isImplicate_muxPrimeImp0 α)
        rw [h1, kleeneNot_some, Bool.not_true, kleeneAnd_true_left, kleeneOr_false_left,
          kleeneOr_false_left, kleeneAnd_false_right]

/-- **Theorem 19**: For all `n ≥ 1`, `MUX_n` has a hazard-free De Morgan formula of leaf size
`2 * 3 ^ n - 1` and depth `3 * n`. -/
public theorem thm19_mux_size_depth_upper (n : ℕ) (_hn : 1 ≤ n) :
    ∃ F : Formula Boolean.signature (n + 2 ^ n),
      IsHazardFree F (mux n) ∧
      deMorganLeafCount F = 2 * 3 ^ n - 1 ∧
      deMorganDepth F = 3 * n :=
  ⟨muxFormula n, isHazardFree_muxFormula n,
    deMorganLeafCount_muxFormula n, deMorganDepth_muxFormula n⟩

/-! ### Section 1.2: Universal Worst-Case Hazard-Free Formula Upper Bound -/

private theorem deMorganLeafCount_bind_const_or_input {m k : ℕ}
    (F : Formula Boolean.signature m) (g : Fin m → Formula Boolean.signature k)
    (hg : ∀ i, deMorganLeafCount (g i) = 1) :
    deMorganLeafCount (F.bind g) = deMorganLeafCount F := by
  induction F with
  | input i => exact hg i
  | gate op args ih =>
    cases op with
    | const _ => rfl
    | not =>
      simp only [Formula.bind]
      rw [deMorganLeafCount_gate_not, deMorganLeafCount_gate_not, ih 0]
    | and =>
      simp only [Formula.bind]
      rw [deMorganLeafCount_gate_and, deMorganLeafCount_gate_and, ih 0, ih 1]
    | or =>
      simp only [Formula.bind]
      rw [deMorganLeafCount_gate_or, deMorganLeafCount_gate_or, ih 0, ih 1]

private theorem deMorganDepth_bind_zero {m k : ℕ}
    (F : Formula Boolean.signature m) (g : Fin m → Formula Boolean.signature k)
    (hg : ∀ i, deMorganDepth (g i) = 0) :
    deMorganDepth (F.bind g) = deMorganDepth F := by
  induction F with
  | input i => exact hg i
  | gate op args ih =>
    cases op with
    | const _ => rfl
    | not =>
      change deMorganDepth (.gate Boolean.Op.not (fun a => (args a).bind g)) =
        deMorganDepth (.gate Boolean.Op.not args)
      rw [deMorganDepth_gate_not, deMorganDepth_gate_not, ih 0]
    | and =>
      change deMorganDepth (.gate Boolean.Op.and (fun a => (args a).bind g)) =
        deMorganDepth (.gate Boolean.Op.and args)
      rw [deMorganDepth_gate_and, deMorganDepth_gate_and, ih 0, ih 1]
    | or =>
      change deMorganDepth (.gate Boolean.Op.or (fun a => (args a).bind g)) =
        deMorganDepth (.gate Boolean.Op.or args)
      rw [deMorganDepth_gate_or, deMorganDepth_gate_or, ih 0, ih 1]

private theorem eval_kleene_bind {m k : ℕ}
    (F : Formula Boolean.signature m) (g : Fin m → Formula Boolean.signature k)
    (α : TernaryString k) :
    (F.bind g).eval kleeneInterpretation α =
      F.eval kleeneInterpretation (fun i => (g i).eval kleeneInterpretation α) := by
  induction F with
  | input i => rfl
  | gate op args ih =>
    cases op with
    | const _ => rfl
    | not => simp only [Formula.bind]; rw [eval_kleene_gate_not, eval_kleene_gate_not, ih 0]
    | and => simp only [Formula.bind]; rw [eval_kleene_gate_and, eval_kleene_gate_and, ih 0, ih 1]
    | or => simp only [Formula.bind]; rw [eval_kleene_gate_or, eval_kleene_gate_or, ih 0, ih 1]

/-- **Universal Upper Bound (Section 1.2)**: Every `n`-bit Boolean function `f` has a hazard-free
De Morgan formula of leaf size at most `2 * 3 ^ n - 1` and depth at most `3 * n`. -/
public theorem universal_hf_size_depth_upper {n : ℕ} (f : BooleanFunction n) :
    ∃ F : Formula Boolean.signature n,
      IsHazardFree F f ∧
      deMorganLeafCount F ≤ 2 * 3 ^ n - 1 ∧
      deMorganDepth F ≤ 3 * n := by
  let g : Fin (n + 2 ^ n) → Formula Boolean.signature n := fun k =>
    if hk : k.1 < n then Formula.input ⟨k.1, hk⟩
    else Formula.const (f (bitsOfFin n ⟨k.1 - n, by omega⟩))
  let F := (muxFormula n).bind g
  refine ⟨F, fun α => ?_, ?_, ?_⟩
  · have hg_eval : (fun k => (g k).eval kleeneInterpretation α) =
        joinMux n α (fun j => some (f (bitsOfFin n j))) := by
      ext k
      by_cases hk : k.1 < n
      · rw [joinMux_apply_lt _ _ _ _ hk]
        simp [g, hk]
      · rw [joinMux_apply_ge _ _ _ _ hk]
        simp [g, hk]
    rw [eval_kleene_bind, hg_eval, isHazardFree_muxFormula n]
    have hiff : ∀ b : Bool,
        hazardFreeExt (mux n) (joinMux n α (fun j => some (f (bitsOfFin n j)))) = some b ↔
          hazardFreeExt f α = some b := by
      intro b
      rw [hazardFreeExt_eq_some_iff, hazardFreeExt_eq_some_iff]
      constructor
      · intro h a ha
        have hres : IsResolution (joinMux n α (fun j => some (f (bitsOfFin n j))))
            (joinMux n a (fun j => f (bitsOfFin n j))) :=
          (isResolution_joinMux_iff ..).mpr ⟨ha, fun j c hc => Option.some.inj hc⟩
        simpa [bitsOfFin_bin] using h _ hres
      · intro h v hv
        rw [← joinMux_selPart_dataPart n v] at hv ⊢
        rw [isResolution_joinMux_iff] at hv
        rw [mux_joinMux]
        have hd : dataPart v (bin (selPart v)) = f (bitsOfFin n (bin (selPart v))) :=
          hv.2 (bin (selPart v)) (f (bitsOfFin n (bin (selPart v)))) rfl
        rw [hd, bitsOfFin_bin]
        exact h (selPart v) hv.1
    cases h1 : hazardFreeExt (mux n) (joinMux n α (fun j => some (f (bitsOfFin n j)))) with
    | some b => exact ((hiff b).mp h1).symm
    | none =>
      cases h2 : hazardFreeExt f α with
      | none => rfl
      | some b =>
        have := (hiff b).mpr h2
        rw [h1] at this
        cases this
  · rw [deMorganLeafCount_bind_const_or_input _ _ (fun k => by simp only [g]; split_ifs <;> rfl),
      deMorganLeafCount_muxFormula]
  · rw [deMorganDepth_bind_zero _ _ (fun k => by
        simp only [g]
        split_ifs
        · rfl
        · exact deMorganDepth_const _),
      deMorganDepth_muxFormula]

/-! ### Lemma 21, Lemma 22, Eq. (4), Theorem 23, and Corollary 24 -/

/-- The subcube intersection Boolean function `subcube-intersect_n(α, β) = 1` iff `α` and `β`
have a common Boolean resolution (equivalently, `∀ i, ¬DiffersStableAt α β i`). -/
@[expose] public noncomputable def subcubeIntersect (n : ℕ) (α β : TernaryString n) : Bool :=
  @decide (∀ i : Fin n, ¬DiffersStableAt α β i) (Classical.propDecidable _)

public theorem subcubeIntersect_eq_true_forall {n : ℕ} (α β : TernaryString n) :
    subcubeIntersect n α β = true ↔ ∀ i : Fin n, ¬DiffersStableAt α β i := by
  rw [subcubeIntersect, @decide_eq_true_eq _ (Classical.propDecidable _)]

public theorem subcubeIntersect_eq_true_iff {n : ℕ} (α β : TernaryString n) :
    subcubeIntersect n α β = true ↔ ∃ a : BitString n, IsResolution α a ∧ IsResolution β a := by
  rw [subcubeIntersect_eq_true_forall]
  constructor
  · intro h
    refine ⟨fun i => (α i).getD ((β i).getD false), fun i b hb => ?_, fun i b hb => ?_⟩
    · simp [hb]
    · cases hα : α i with
      | none => simp [hα, hb]
      | some a =>
        by_contra hne
        dsimp only at hne
        rw [hα, Option.getD_some] at hne
        exact h i ⟨by simp [hα, hb, hne], by simp [hα], by simp [hb]⟩
  · rintro ⟨a, ha, hb⟩ i hi
    rcases differsStableAt_iff.mp hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := (ha i true h1).symm.trans (hb i false h2); cases this
    · have := (ha i false h1).symm.trans (hb i true h2); cases this

private def mapProtocol {X Y Z W : Type*} (g : Z → W) : Protocol X Y Z → Protocol X Y W
  | .output z => .output (g z)
  | .alice s k₀ k₁ => .alice s (mapProtocol g k₀) (mapProtocol g k₁)
  | .bob s k₀ k₁ => .bob s (mapProtocol g k₀) (mapProtocol g k₁)

private theorem run_mapProtocol {X Y Z W : Type*} (g : Z → W)
    (p : Protocol X Y Z) (x : X) (y : Y) :
    (mapProtocol g p).run x y = g (p.run x y) := by
  induction p with
  | output _ => rfl
  | alice s k₀ k₁ ih₀ ih₁ =>
    simp only [mapProtocol, Protocol.run]
    cases s x <;> simp [ih₀, ih₁]
  | bob s k₀ k₁ ih₀ ih₁ =>
    simp only [mapProtocol, Protocol.run]
    cases s y <;> simp [ih₀, ih₁]

@[simp] private theorem depth_mapProtocol {X Y Z W : Type*} (g : Z → W) (p : Protocol X Y Z) :
    (mapProtocol g p).depth = p.depth := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ => simp [mapProtocol, Protocol.depth, ih₀, ih₁]

@[simp] private theorem leafCount_mapProtocol {X Y Z W : Type*} (g : Z → W)
    (p : Protocol X Y Z) :
    (mapProtocol g p).leafCount = p.leafCount := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ => simp [mapProtocol, Protocol.leafCount, ih₀, ih₁]

/-- **Lemma 21**: `subcube-intersect_n` reduces to `KW_{MUX_n}^u` (on prime implicants and
prime implicates) with zero extra communication and the same number of monochromatic rectangles. -/
public theorem lemma21_subcubeIntersect_reduces_to_mux (n : ℕ) :
    Protocol.ecomplexityFun (subcubeIntersect n) ≤
        Protocol.ecomplexity DiffersStableAt
          {γ | IsPrimeImplicant (mux n) γ} {δ | IsPrimeImplicate (mux n) δ} ∧
    emonorectFun (subcubeIntersect n) ≤
        emonorect DiffersStableAt
          {γ | IsPrimeImplicant (mux n) γ} {δ | IsPrimeImplicate (mux n) δ} := by
  have hred : ∀ p : HFKWProtocol (n + 2 ^ n),
      p.Solves DiffersStableAt
        {γ | IsPrimeImplicant (mux n) γ} {δ | IsPrimeImplicate (mux n) δ} →
      ∃ q : Protocol (TernaryString n) (TernaryString n) Bool,
        q.run = subcubeIntersect n ∧ q.depth ≤ p.depth ∧ q.leafCount ≤ p.leafCount := by
    intro p hp
    refine ⟨mapProtocol (fun k => decide (n ≤ k.1)) (p.comap muxPrimeImp muxPrimeImp0),
      funext₂ fun α β => ?_, by simp, by simp [Protocol.leafCount_comap]⟩
    rw [run_mapProtocol, Protocol.run_comap]
    have hsol := hp (muxPrimeImp α) ((prop14_isPrimeImplicant_mux_iff _).mpr ⟨α, rfl⟩)
      (muxPrimeImp0 β) ((prop14_isPrimeImplicate_mux_iff _).mpr ⟨β, rfl⟩)
    set k := p.run (muxPrimeImp α) (muxPrimeImp0 β)
    change decide (n ≤ k.1) = subcubeIntersect n α β
    apply Bool.eq_iff_iff.mpr
    rw [subcubeIntersect_eq_true_iff, decide_eq_true_eq]
    by_cases hk : n ≤ k.1
    · let j : Fin (2 ^ n) := ⟨k.1 - n, by have := k.isLt; omega⟩
      have hkj : k = dataIdx n j := Fin.ext (by rw [dataIdx_val]; dsimp [j]; omega)
      rw [hkj] at hsol
      have hres := (muxKWRel_dataIdx α β j).mp hsol
      exact iff_of_true hk ⟨bitsOfFin n j, hres⟩
    · have hkn : k.1 < n := Nat.lt_of_not_le hk
      let i : Fin n := ⟨k.1, hkn⟩
      have hki : k = selIdx n i := by ext; rfl
      rw [hki] at hsol
      have hdiff := (muxKWRel_selIdx α β i).mp hsol
      refine iff_of_false hk ?_
      rintro ⟨a, ha, hb⟩
      have hsi : subcubeIntersect n α β = true :=
        (subcubeIntersect_eq_true_iff α β).mpr ⟨a, ha, hb⟩
      rw [subcubeIntersect_eq_true_forall] at hsi
      exact hsi i hdiff
  constructor
  · refine Protocol.le_ecomplexity_iff.mpr fun p hp => ?_
    obtain ⟨q, hq, hd, _⟩ := hred p hp
    exact (Protocol.ecomplexityFun_le_depth hq).trans (by exact_mod_cast hd)
  · refine le_emonorect_iff.mpr fun p hp => ?_
    obtain ⟨q, hq, _, hs⟩ := hred p hp
    exact (emonorect_le_leafCount (Protocol.solves_univ_iff.mpr hq)).trans (by exact_mod_cast hs)

/-- **Equation (4)**: For any Boolean function `f : X → Y → Bool`,
`monorect(f) ≥ 2 * rank(M_f) - 1`. -/
public theorem eq4_two_mul_rank_sub_one_le_emonorect {X Y : Type*} [Fintype Y]
    (f : X → Y → Bool) :
    (2 * (communicationMatrix ℝ f).rank - 1 : ℕ∞) ≤ emonorectFun f := by
  refine le_emonorect_iff.mpr fun p hp => ?_
  have hrun : p.run = f := Protocol.solves_univ_iff.mp hp
  have hadd := Protocol.rank_add_rank_not_le_leafCount (R := ℝ) hrun
  let A : Matrix X Y ℝ := Matrix.of (fun (_ : X) (_ : Y) => (1 : ℝ))
  let B : Matrix X Y ℝ := communicationMatrix ℝ (fun x y => !f x y)
  have hmat : communicationMatrix ℝ f + B = A := by
    ext x y
    cases h : f x y <;> simp [B, A, h]
  have hrank1 : A.rank ≤ 1 := by
    simpa [A, Matrix.vecMulVec] using
      Matrix.rank_vecMulVec_le (fun _ : X => (1 : ℝ)) fun _ : Y => 1
  have hle : LinearMap.range (communicationMatrix ℝ f).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro v ⟨y, rfl⟩
    have hmul : (communicationMatrix ℝ f).mulVec y = A.mulVec y - B.mulVec y := by
      ext x
      have hx := congrFun (congrArg (fun M : Matrix X Y ℝ => M.mulVec y) hmat) x
      simp only [Matrix.add_mulVec, Pi.add_apply] at hx
      exact eq_sub_of_add_eq hx
    change (communicationMatrix ℝ f).mulVec y ∈ _
    rw [hmul]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨y, rfl⟩) (Submodule.mem_sup_right ⟨y, rfl⟩)
  have hfin1 : Module.Finite ℝ (LinearMap.range A.mulVecLin) := Module.Finite.range _
  have hfin2 : Module.Finite ℝ (LinearMap.range B.mulVecLin) := Module.Finite.range _
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  have hmono : (communicationMatrix ℝ f).rank ≤
      Module.finrank ℝ ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) :=
    Submodule.finrank_mono hle
  have hsub : (communicationMatrix ℝ f).rank ≤
      A.rank + (communicationMatrix ℝ fun x y => !f x y).rank := by
    change _ ≤ Module.finrank ℝ (LinearMap.range A.mulVecLin) +
      Module.finrank ℝ (LinearMap.range B.mulVecLin)
    omega
  exact_mod_cast (by omega : 2 * (communicationMatrix ℝ f).rank - 1 ≤ p.leafCount)

/-- Explicit 1-variable inverse matrix `N₁` over `ℤ` for `M_{subcube-intersect_1}`. -/
private def subcubeInv1 : Option Bool → Option Bool → ℤ
  | some false, some false => 0
  | some false, none => 1
  | some false, some true => -1
  | none, some false => 1
  | none, none => -1
  | none, some true => 1
  | some true, some false => -1
  | some true, none => 1
  | some true, some true => 0

private def subcubeMat1 : Option Bool → Option Bool → ℤ
  | some false, some true => 0
  | some true, some false => 0
  | _, _ => 1

private theorem subcubeMat1_mul_inv1 (a c : Option Bool) :
    ∑ b : Option Bool, subcubeMat1 a b * subcubeInv1 b c = if a = c then 1 else 0 := by
  rcases a with _ | (_ | _) <;> rcases c with _ | (_ | _) <;> decide

private theorem subcubeIntersect_eq_prod (n : ℕ) (α β : TernaryString n) :
    ((if subcubeIntersect n α β = true then (1 : ℝ) else 0)) =
      ∏ i : Fin n, (subcubeMat1 (α i) (β i) : ℝ) := by
  by_cases h : subcubeIntersect n α β = true
  · simp only [h, ↓reduceIte]
    rw [subcubeIntersect_eq_true_forall] at h
    symm
    refine Finset.prod_eq_one fun i _ => ?_
    have hi := h i
    rw [differsStableAt_iff] at hi
    rcases hα : α i with _ | (_ | _) <;> rcases hβ : β i with _ | (_ | _) <;>
      simp_all [subcubeMat1]
  · have hf : subcubeIntersect n α β = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    rw [subcubeIntersect_eq_true_forall] at h
    classical
    push Not at h
    obtain ⟨i, hi⟩ := h
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [differsStableAt_iff] at hi
    rcases hi with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb, subcubeMat1]

/-- **Lemma 22**: The communication matrix of `subcube-intersect_n` over `ℝ` has full rank `3 ^ n`
for all `n : ℕ`. -/
public theorem lemma22_subcubeIntersect_rank (n : ℕ) :
    (communicationMatrix ℝ (subcubeIntersect n)).rank = 3 ^ n := by
  let M : Matrix (TernaryString n) (TernaryString n) ℝ :=
    communicationMatrix ℝ (subcubeIntersect n)
  let N : Matrix (TernaryString n) (TernaryString n) ℝ :=
    Matrix.of fun β γ => ∏ i : Fin n, (subcubeInv1 (β i) (γ i) : ℝ)
  have hMN : M * N = 1 := by
    ext α γ
    simp only [Matrix.mul_apply, M, N, communicationMatrix_apply, Matrix.of_apply,
      subcubeIntersect_eq_prod]
    have hprod : (∑ β : TernaryString n,
        (∏ i : Fin n, (subcubeMat1 (α i) (β i) : ℝ)) *
          (∏ i : Fin n, (subcubeInv1 (β i) (γ i) : ℝ))) =
        ∑ β : TernaryString n, ∏ i : Fin n,
          (subcubeMat1 (α i) (β i) : ℝ) * (subcubeInv1 (β i) (γ i) : ℝ) := by
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [← Finset.prod_mul_distrib]
    rw [hprod, ← Fintype.prod_sum fun i b =>
      (subcubeMat1 (α i) b : ℝ) * (subcubeInv1 b (γ i) : ℝ)]
    have hcoord : ∀ i : Fin n,
        (∑ b : Option Bool, (subcubeMat1 (α i) b : ℝ) * (subcubeInv1 b (γ i) : ℝ)) =
          if α i = γ i then 1 else 0 := fun i => by
      have hz := congrArg (Int.cast (R := ℝ)) (subcubeMat1_mul_inv1 (α i) (γ i))
      push_cast at hz
      simpa using hz
    simp_rw [hcoord]
    by_cases hαγ : α = γ
    · subst hαγ
      simp
    · have hne : ∃ i, α i ≠ γ i := by
        by_contra hall
        push Not at hall
        exact hαγ (funext hall)
      obtain ⟨i, hi⟩ := hne
      rw [Matrix.one_apply_ne hαγ]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  have hcard : Fintype.card (TernaryString n) = 3 ^ n := by
    simp [Fintype.card_option, Fintype.card_bool]
  have hle : M.rank ≤ 3 ^ n := (Matrix.rank_le_card_width M).trans_eq hcard
  have hge : 3 ^ n ≤ M.rank := by
    calc
      3 ^ n = Fintype.card (TernaryString n) := hcard.symm
      _ = (1 : Matrix (TernaryString n) (TernaryString n) ℝ).rank := Matrix.rank_one.symm
      _ = (M * N).rank := by rw [hMN]
      _ ≤ M.rank := Matrix.rank_mul_le_left M N
  exact le_antisymm hle hge

/-- **Theorem 23**: Any hazard-free De Morgan formula for `MUX_n` requires at least `2 * 3 ^ n - 1`
leaves for all `n ≥ 1`, and hence `size^u(MUX_n) = 2 * 3 ^ n - 1`. -/
public theorem thm23_mux_size_lower (n : ℕ) :
    (2 * 3 ^ n - 1 : ℕ∞) ≤ hazardFreeSize (mux n) := by
  have h1 : (2 * 3 ^ n - 1 : ℕ∞) ≤ emonorectFun (subcubeIntersect n) := by
    have hr := eq4_two_mul_rank_sub_one_le_emonorect (subcubeIntersect n)
    rwa [lemma22_subcubeIntersect_rank n] at hr
  have h2 := (lemma21_subcubeIntersect_reduces_to_mux n).2
  have h3 := (thm10_prime_restriction (mux n)).2
  have : NeZero (n + 2 ^ n) := ⟨by have := Nat.one_le_pow n 2 (by decide); omega⟩
  have h4 := (thm7_hazardFree_kw (mux n)).2
  exact h1.trans (h2.trans (h3.le.trans h4.symm.le))

public theorem thm23_mux_size_exact (n : ℕ) (hn : 1 ≤ n) :
    hazardFreeSize (mux n) = (2 * 3 ^ n - 1 : ℕ∞) := by
  obtain ⟨F, hF, hleaf, _⟩ := thm19_mux_size_depth_upper n hn
  refine le_antisymm ?_ (thm23_mux_size_lower n)
  exact (hazardFreeSize_le hF).trans (by exact_mod_cast hleaf.le)

/-- **Proposition 17**: The optimal hazard-free De Morgan formula for `MUX_1` has size `5` and
depth `3`. -/
public theorem prop17_mux1_optimal :
    hazardFreeSize (mux 1) = 5 ∧ hazardFreeDepth (mux 1) = 3 := by
  have h5 : (2 * 3 ^ 1 - 1 : ℕ∞) = 5 := by decide
  refine ⟨(thm23_mux_size_exact 1 le_rfl).trans h5, ?_⟩
  obtain ⟨F, hF, _, hdepth⟩ := thm19_mux_size_depth_upper 1 le_rfl
  refine le_antisymm ((hazardFreeDepth_le hF).trans (by exact_mod_cast hdepth.le)) ?_
  refine le_hazardFreeDepth_iff.mpr fun G hG => ?_
  have hsz : (5 : ℕ∞) ≤ deMorganLeafCount G :=
    (h5 ▸ thm23_mux_size_lower 1).trans (hazardFreeSize_le hG)
  have hsz' : 5 ≤ deMorganLeafCount G := by exact_mod_cast hsz
  have hpow := hsz'.trans (deMorganLeafCount_le_two_pow_depth G)
  have hd : 3 ≤ deMorganDepth G := by
    by_contra hlt
    have hle : deMorganDepth G ≤ 2 := by omega
    have : 2 ^ deMorganDepth G ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hle
    omega
  exact_mod_cast hd

/-- **Corollary 24**: For all `n ≥ 1`, `depth^u(MUX_n) ≥ ⌈log_2(2 * 3 ^ n - 1)⌉`. -/
public theorem cor24_mux_depth_lower (n : ℕ) (_hn : 1 ≤ n) :
    (Nat.clog 2 (2 * 3 ^ n - 1) : ℕ∞) ≤ hazardFreeDepth (mux n) := by
  refine le_hazardFreeDepth_iff.mpr fun F hF => ?_
  have hsz : (2 * 3 ^ n - 1 : ℕ∞) ≤ deMorganLeafCount F :=
    (thm23_mux_size_lower n).trans (hazardFreeSize_le hF)
  have hsz' : 2 * 3 ^ n - 1 ≤ deMorganLeafCount F := by exact_mod_cast hsz
  exact_mod_cast Nat.clog_le_of_le_pow (hsz'.trans (deMorganLeafCount_le_two_pow_depth F))

end Papers.lipics_itcs_2023_74

end
