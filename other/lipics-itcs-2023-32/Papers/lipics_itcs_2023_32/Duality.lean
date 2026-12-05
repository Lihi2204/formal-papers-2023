module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Chakraborty, Anna Gál, Sophie
   Laplante, Rajat Mittal, and Anupa Sunny, "Certificate Games", lipics-itcs-2023-32, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.32. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_32.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import CslibFrontier.Probability.Minimax.Value
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certificate Games: Model Hierarchy and Linear Programming Duality

This module formalizes Propositions 7, 8, and 9 from Section 2.3 of *Certificate Games*
(Chakraborty, Gál, Laplante, Mittal, Sunny, ITCS 2023):

- **Proposition 7**: Dual LP formulation of `publicWinProb` (`publicWinProb_eq_dual`), proved via
  von Neumann minimax (`Cslib.Probability.exists_isMinimaxValue`).
- **Proposition 8**: Dual LP formulation of `nonSignalingWinProb` (`nonSignalingWinProb_eq_dual`),
  proved via strong LP duality (`Matrix.exists_dual_eq_of_bddAbove`).
- **Proposition 9**: Model hierarchy `CG^ns(f) ≤ CG*(f) ≤ CG^pub(f) ≤ CG(f)` (`cg_hierarchy`),
  including `isNonSignaling_quantumStrategy`, `publicWinProb_le_quantumWinProb`,
  `quantumWinProb_le_nonSignalingWinProb`, and `privateWinProb_le_publicWinProb`.
-/

public section

namespace Papers.lipics_itcs_2023_32

open Cslib Cslib.BitString Finset Function Matrix
open scoped BigOperators Kronecker ComplexOrder

/-! ## Hierarchy of certificate game models (Proposition 9) -/

/-- Every private-coin strategy induces a public-coin strategy (the product distribution over
deterministic strategy pairs) with identical pair winning probabilities. -/
theorem privateWinProb_le_publicWinProb {n : ℕ} {f : PartialBooleanFunction n}
    (hf : IsNonconstant f) :
    privateWinProb f ≤ publicWinProb f := by
  obtain ⟨x₀⟩ := nonempty_zeroInputs hf
  obtain ⟨y₀⟩ := nonempty_oneInputs hf
  have hne : {ω : ℝ | ∃ p, IsPrivateStrategy f p ∧ ∀ x y, ω ≤ privatePairWin p x y}.Nonempty := by
    have hpos := privateWinProb_pos hf
    rw [privateWinProb_eq_sSup] at hpos
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.1 hempty, Real.sSup_empty] at hpos
    exact lt_irrefl 0 hpos
  have hbdd_pub : BddAbove
      {ω : ℝ | ∃ p, IsPublicStrategy f p ∧ ∀ x y, ω ≤ publicPairWin p x y} := by
    refine ⟨1, ?_⟩
    rintro ω ⟨q, hq, hle⟩
    calc ω ≤ publicPairWin q x₀ y₀ := hle x₀ y₀
      _ ≤ ∑ S : DetStrategy f, q S :=
          Finset.sum_le_sum fun S _ => by split_ifs <;> [exact le_rfl; exact hq.1 S]
      _ = 1 := hq.2
  refine csSup_le hne ?_
  rintro ω ⟨p, hp, hω⟩
  let qA : (ZeroInputs f → Fin n) → ℝ := fun A => ∏ x : ZeroInputs f, p (zeroToDefined x) (A x)
  let qB : (OneInputs f → Fin n) → ℝ := fun B => ∏ y : OneInputs f, p (oneToDefined y) (B y)
  let q : DetStrategy f → ℝ := fun S => qA S.1 * qB S.2
  have hqA_nn : ∀ A, 0 ≤ qA A := fun A => Finset.prod_nonneg fun x _ => hp.1 _ _
  have hqB_nn : ∀ B, 0 ≤ qB B := fun B => Finset.prod_nonneg fun y _ => hp.1 _ _
  have hqA_sum : ∑ A : ZeroInputs f → Fin n, qA A = 1 := by
    have := Fintype.prod_sum (fun (x : ZeroInputs f) (i : Fin n) => p (zeroToDefined x) i)
    simpa [qA, hp.2] using this.symm
  have hqB_sum : ∑ B : OneInputs f → Fin n, qB B = 1 := by
    have := Fintype.prod_sum (fun (y : OneInputs f) (i : Fin n) => p (oneToDefined y) i)
    simpa [qB, hp.2] using this.symm
  have hq_valid : IsPublicStrategy f q := by
    refine ⟨fun S => mul_nonneg (hqA_nn S.1) (hqB_nn S.2), ?_⟩
    rw [Fintype.sum_prod_type]
    simp_rw [q, ← Finset.mul_sum, hqB_sum, mul_one, hqA_sum]
  have hmargA : ∀ (x : ZeroInputs f) (i : Fin n),
      (∑ A : ZeroInputs f → Fin n, if A x = i then qA A else 0) = p (zeroToDefined x) i := by
    intro x i
    have h1 := Fintype.prod_sum (fun (x' : ZeroInputs f) (j : Fin n) =>
      if x' = x then (if j = i then p (zeroToDefined x') j else 0)
      else p (zeroToDefined x') j)
    have hL : (∏ x' : ZeroInputs f, ∑ j : Fin n,
        if x' = x then (if j = i then p (zeroToDefined x') j else 0)
        else p (zeroToDefined x') j) = p (zeroToDefined x) i := by
      rw [Finset.prod_eq_single x]
      · simp
      · intro x' _ hne; simp [hne, hp.2]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR : (∑ A : ZeroInputs f → Fin n, ∏ x' : ZeroInputs f,
        if x' = x then (if A x' = i then p (zeroToDefined x') (A x') else 0)
        else p (zeroToDefined x') (A x')) =
        ∑ A : ZeroInputs f → Fin n, if A x = i then qA A else 0 := by
      refine Finset.sum_congr rfl fun A _ => ?_
      by_cases hAx : A x = i
      · rw [ite_eq_left hAx]
        refine Finset.prod_congr rfl fun x' _ => ?_
        by_cases hx' : x' = x
        · subst hx'; simp [hAx]
        · simp [hx']
      · rw [ite_eq_right hAx]
        exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hAx])
    linarith
  have hmargB : ∀ (y : OneInputs f) (i : Fin n),
      (∑ B : OneInputs f → Fin n, if B y = i then qB B else 0) = p (oneToDefined y) i := by
    intro y i
    have h1 := Fintype.prod_sum (fun (y' : OneInputs f) (j : Fin n) =>
      if y' = y then (if j = i then p (oneToDefined y') j else 0)
      else p (oneToDefined y') j)
    have hL : (∏ y' : OneInputs f, ∑ j : Fin n,
        if y' = y then (if j = i then p (oneToDefined y') j else 0)
        else p (oneToDefined y') j) = p (oneToDefined y) i := by
      rw [Finset.prod_eq_single y]
      · simp
      · intro y' _ hne; simp [hne, hp.2]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR : (∑ B : OneInputs f → Fin n, ∏ y' : OneInputs f,
        if y' = y then (if B y' = i then p (oneToDefined y') (B y') else 0)
        else p (oneToDefined y') (B y')) =
        ∑ B : OneInputs f → Fin n, if B y = i then qB B else 0 := by
      refine Finset.sum_congr rfl fun B _ => ?_
      by_cases hBy : B y = i
      · rw [ite_eq_left hBy]
        refine Finset.prod_congr rfl fun y' _ => ?_
        by_cases hy' : y' = y
        · subst hy'; simp [hBy]
        · simp [hy']
      · rw [ite_eq_right hBy]
        exact Finset.prod_eq_zero (Finset.mem_univ y) (by simp [hBy])
    linarith
  have hwin : ∀ x y, publicPairWin q x y = privatePairWin p x y := by
    intro x y
    change nonSignalingPairWin q x y = privatePairWin p x y
    rw [nonSignalingPairWin_eq_sum_affineCorr]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rw [affineCorr_eq_sum]
      rw [Fintype.sum_prod_type]
      calc ∑ A : ZeroInputs f → Fin n, ∑ B : OneInputs f → Fin n,
              (if A x = i ∧ B y = i then qA A * qB B else 0)
          = (∑ A : ZeroInputs f → Fin n, if A x = i then qA A else 0) *
              (∑ B : OneInputs f → Fin n, if B y = i then qB B else 0) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun A _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun B _ => by
              by_cases hA : A x = i <;> by_cases hB : B y = i <;> simp [hA, hB]
        _ = p (zeroToDefined x) i * p (oneToDefined y) i := by rw [hmargA, hmargB]
    · rfl
  exact le_csSup hbdd_pub ⟨q, hq_valid, fun x y => (hω x y).trans_eq (hwin x y).symm⟩

/-- Every quantum strategy in `Cslib.PCP.QuantumStrategy` produces a non-signaling correlation. -/
theorem isNonSignaling_quantumStrategy {X Y A B ι κ : Type*}
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Q : PCP.QuantumStrategy X Y A B ι κ) :
    IsNonSignaling Q.prob := by
  refine ⟨Q.prob_nonneg, Q.sum_prob, ?_, ?_⟩
  · intro x y y' a
    have hsum : ∀ y₀ : Y, ∑ b, Q.prob x y₀ a b =
        (star Q.state.ofLp ⬝ᵥ (((Q.alice x).effect a ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ
          Q.state.ofLp)).re := by
      intro y₀
      have hre : ((∑ b, Q.prob x y₀ a b : ℝ) : ℂ) =
          star Q.state.ofLp ⬝ᵥ (((Q.alice x).effect a ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ
            Q.state.ofLp) := by
        push_cast
        have hp : ∀ b, (Q.prob x y₀ a b : ℂ) =
            star Q.state.ofLp ⬝ᵥ ((((Q.alice x).effect a) ⊗ₖ ((Q.bob y₀).effect b)) *ᵥ
              Q.state.ofLp) := fun b =>
          ((Q.alice x).kronecker (Q.bob y₀)).ofReal_prob Q.state (a, b)
        simp_rw [hp]
        rw [← dotProduct_sum, ← sum_mulVec]
        have hkron : ∑ b, (Q.alice x).effect a ⊗ₖ (Q.bob y₀).effect b =
            (Q.alice x).effect a ⊗ₖ (1 : Matrix κ κ ℂ) := by
          ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
          rw [Matrix.sum_apply]
          simp only [kroneckerMap_apply, ← Finset.mul_sum]
          have h1 : ∑ b, (Q.bob y₀).effect b j₁ j₂ = (1 : Matrix κ κ ℂ) j₁ j₂ := by
            rw [← Matrix.sum_apply, (Q.bob y₀).sum_effect]
          rw [h1]
        rw [hkron]
      exact congr_arg Complex.re hre
    rw [hsum y, hsum y']
  · intro x x' y b
    have hsum : ∀ x₀ : X, ∑ a, Q.prob x₀ y a b =
        (star Q.state.ofLp ⬝ᵥ (((1 : Matrix ι ι ℂ) ⊗ₖ (Q.bob y).effect b) *ᵥ
          Q.state.ofLp)).re := by
      intro x₀
      have hre : ((∑ a, Q.prob x₀ y a b : ℝ) : ℂ) =
          star Q.state.ofLp ⬝ᵥ (((1 : Matrix ι ι ℂ) ⊗ₖ (Q.bob y).effect b) *ᵥ
            Q.state.ofLp) := by
        push_cast
        have hp : ∀ a, (Q.prob x₀ y a b : ℂ) =
            star Q.state.ofLp ⬝ᵥ ((((Q.alice x₀).effect a) ⊗ₖ ((Q.bob y).effect b)) *ᵥ
              Q.state.ofLp) := fun a =>
          ((Q.alice x₀).kronecker (Q.bob y)).ofReal_prob Q.state (a, b)
        simp_rw [hp]
        rw [← dotProduct_sum, ← sum_mulVec]
        have hkron : ∑ a, (Q.alice x₀).effect a ⊗ₖ (Q.bob y).effect b =
            (1 : Matrix ι ι ℂ) ⊗ₖ (Q.bob y).effect b := by
          ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
          rw [Matrix.sum_apply]
          simp only [kroneckerMap_apply, ← Finset.sum_mul]
          have h1 : ∑ a, (Q.alice x₀).effect a i₁ i₂ = (1 : Matrix ι ι ℂ) i₁ i₂ := by
            rw [← Matrix.sum_apply, (Q.alice x₀).sum_effect]
          rw [h1]
        rw [hkron]
      exact congr_arg Complex.re hre
    rw [hsum x, hsum x']

/-- Construct a diagonal projector POVM on `ℂ^ι` from a deterministic function `g : ι → A`. -/
private noncomputable def diagPOVM {A ι : Type*} [Fintype A] [DecidableEq A]
    [Fintype ι] [DecidableEq ι] (g : ι → A) : Quantum.POVM A ι where
  effect a := Matrix.diagonal fun k => if g k = a then (1 : ℂ) else 0
  posSemidef a := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro k
    split_ifs <;> simp
  sum_effect := by
    ext k₁ k₂
    rw [Matrix.sum_apply]
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : k₁ = k₂
    · subst h; simp
    · simp [h]

/-- Every public-coin strategy can be realized as a shared-entanglement quantum strategy using
a shared state `|ψ⟩ = ∑_S √(p_S) |S⟩ ⊗ |S⟩` and computational-basis measurements. -/
theorem publicWinProb_le_quantumWinProb {n : ℕ} {f : PartialBooleanFunction n}
    (hf : IsNonconstant f) :
    publicWinProb f ≤ quantumWinProb f := by
  obtain ⟨x₀⟩ := nonempty_zeroInputs hf
  obtain ⟨y₀⟩ := nonempty_oneInputs hf
  have hne : {ω : ℝ | ∃ p, IsPublicStrategy f p ∧ ∀ x y, ω ≤ publicPairWin p x y}.Nonempty := by
    have hpos := lt_of_lt_of_le (privateWinProb_pos hf) (privateWinProb_le_publicWinProb hf)
    rw [publicWinProb_eq_sSup] at hpos
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.1 hempty, Real.sSup_empty] at hpos
    exact lt_irrefl 0 hpos
  have hbdd_q : BddAbove {ω : ℝ | ∃ (d₁ d₂ : ℕ)
      (Q : PCP.QuantumStrategy (ZeroInputs f) (OneInputs f) (Fin n) (Fin n) (Fin d₁) (Fin d₂)),
      ∀ x y, ω ≤ quantumPairWin Q x y} := by
    refine ⟨1, ?_⟩
    rintro ω ⟨d₁, d₂, Q, hle⟩
    calc ω ≤ quantumPairWin Q x₀ y₀ := hle x₀ y₀
      _ ≤ ∑ i : Fin n, Q.prob x₀ y₀ i i :=
          Finset.sum_le_sum fun i _ => by
            split_ifs
            · exact le_rfl
            · exact Q.prob_nonneg x₀ y₀ i i
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, Q.prob x₀ y₀ i j :=
          Finset.sum_le_sum fun i _ =>
            Finset.single_le_sum (fun j _ => Q.prob_nonneg x₀ y₀ i j) (Finset.mem_univ i)
      _ = 1 := Q.sum_prob x₀ y₀
  refine csSup_le hne ?_
  rintro ω ⟨p, hp, hω⟩
  let d := Fintype.card (DetStrategy f)
  let e : Fin d ≃ DetStrategy f := (Fintype.equivFin (DetStrategy f)).symm
  let ψ : EuclideanSpace ℂ (Fin d × Fin d) :=
    WithLp.toLp 2 fun k => if k.1 = k.2 then (Real.sqrt (p (e k.1)) : ℂ) else 0
  have hψ_apply : ∀ k₁ k₂, ψ.ofLp (k₁, k₂) =
      if k₁ = k₂ then (Real.sqrt (p (e k₁)) : ℂ) else 0 := fun _ _ => rfl
  have hψ : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have hterm : ∀ k₁ : Fin d, ∑ k₂ : Fin d, ‖ψ.ofLp (k₁, k₂)‖ ^ 2 = p (e k₁) := by
        intro k₁
        rw [Finset.sum_eq_single k₁]
        · rw [hψ_apply, ite_eq_left rfl, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hp.1 _)]
        · intro k₂ _ hne
          rw [hψ_apply, ite_eq_right hne.symm]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hterm]
      rw [Equiv.sum_comp e p]
      exact hp.2
    nlinarith [norm_nonneg ψ]
  let Q : PCP.QuantumStrategy (ZeroInputs f) (OneInputs f) (Fin n) (Fin n) (Fin d) (Fin d) :=
    { state := ψ
      norm_state := hψ
      alice := fun x => diagPOVM (fun k : Fin d => (e k).1 x)
      bob := fun y => diagPOVM (fun k : Fin d => (e k).2 y) }
  have hprob : ∀ x y a b, Q.prob x y a b = affineCorr p x y a b := by
    intro x y a b
    rw [Q.prob_eq]
    have hmul : (star ψ.ofLp ⬝ᵥ
        (((Q.alice x).effect a ⊗ₖ (Q.bob y).effect b) *ᵥ ψ.ofLp)) =
        ∑ k : Fin d, if (e k).1 x = a ∧ (e k).2 y = b then (p (e k) : ℂ) else 0 := by
      simp only [dotProduct, mulVec, Fintype.sum_prod_type, Pi.star_apply, kroneckerMap_apply]
      calc ∑ k₁ : Fin d, ∑ k₂ : Fin d,
              star (ψ.ofLp (k₁, k₂)) *
                ∑ j₁ : Fin d, ∑ j₂ : Fin d,
                  ((Q.alice x).effect a k₁ j₁ * (Q.bob y).effect b k₂ j₂) * ψ.ofLp (j₁, j₂)
          = ∑ k₁ : Fin d,
              star (Real.sqrt (p (e k₁)) : ℂ) *
                (((if (e k₁).1 x = a then (1 : ℂ) else 0) *
                  (if (e k₁).2 y = b then (1 : ℂ) else 0)) * (Real.sqrt (p (e k₁)) : ℂ)) := by
            refine Finset.sum_congr rfl fun k₁ _ => ?_
            rw [Finset.sum_eq_single k₁]
            · rw [hψ_apply k₁ k₁, ite_eq_left rfl]
              congr 1
              rw [Finset.sum_eq_single k₁]
              · rw [Finset.sum_eq_single k₁]
                · rw [hψ_apply k₁ k₁, ite_eq_left rfl]; simp [Q, diagPOVM]
                · intro j₂ _ hj₂; rw [hψ_apply k₁ j₂, ite_eq_right hj₂.symm]; simp
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro j₁ _ hj₁
                refine Finset.sum_eq_zero fun j₂ _ => ?_
                simp [Q, diagPOVM, hj₁.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro k₂ _ hk₂
              rw [hψ_apply k₁ k₂, ite_eq_right hk₂.symm]; simp
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = ∑ k : Fin d, if (e k).1 x = a ∧ (e k).2 y = b then (p (e k) : ℂ) else 0 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Complex.star_def, Complex.conj_ofReal]
            by_cases h1 : (e k).1 x = a <;> by_cases h2 : (e k).2 y = b
            · simp only [h1, h2, and_self, ↓reduceIte, mul_one, one_mul]
              norm_cast
              exact Real.mul_self_sqrt (hp.1 _)
            · simp [h1, h2]
            · simp [h1, h2]
            · simp [h1, h2]
    rw [hmul, Complex.re_sum]
    have hre : (∑ k : Fin d,
        (if (e k).1 x = a ∧ (e k).2 y = b then (p (e k) : ℂ) else 0).re) =
        ∑ k : Fin d, if (e k).1 x = a ∧ (e k).2 y = b then p (e k) else 0 := by
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    rw [hre]
    rw [affineCorr_eq_sum]
    exact Equiv.sum_comp e (fun S => if S.1 x = a ∧ S.2 y = b then p S else 0)
  have hqwin : ∀ x y, quantumPairWin Q x y = publicPairWin p x y := by
    intro x y
    change quantumPairWin Q x y = nonSignalingPairWin p x y
    rw [nonSignalingPairWin_eq_sum_affineCorr]
    rw [quantumPairWin_eq_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [hprob]
  exact le_csSup hbdd_q ⟨d, d, Q, fun x y => (hω x y).trans_eq (hqwin x y).symm⟩

/-- Every quantum strategy is non-signaling, hence `ω*(f) ≤ ω^ns(f)`. -/
theorem quantumWinProb_le_nonSignalingWinProb {n : ℕ} {f : PartialBooleanFunction n}
    (hf : IsNonconstant f) :
    quantumWinProb f ≤ nonSignalingWinProb f := by
  have hn : 0 < n := pos_of_isNonconstant hf
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨x₀⟩ := nonempty_zeroInputs hf
  obtain ⟨y₀⟩ := nonempty_oneInputs hf
  have hne : {ω : ℝ | ∃ (d₁ d₂ : ℕ)
      (Q : PCP.QuantumStrategy (ZeroInputs f) (OneInputs f) (Fin n) (Fin n) (Fin d₁) (Fin d₂)),
      ∀ x y, ω ≤ quantumPairWin Q x y}.Nonempty := by
    have hpos := lt_of_lt_of_le (privateWinProb_pos hf)
      ((privateWinProb_le_publicWinProb hf).trans (publicWinProb_le_quantumWinProb hf))
    rw [quantumWinProb_eq_sSup] at hpos
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.1 hempty, Real.sSup_empty] at hpos
    exact lt_irrefl 0 hpos
  have hbdd_ns : BddAbove {ω : ℝ | ∃ lam, IsNonSignalingAffine f lam ∧
      ∀ x y, ω ≤ nonSignalingPairWin lam x y} :=
    ⟨1, fun _ ⟨lam, hlam, hle⟩ => (hle x₀ y₀).trans (nonSignalingPairWin_le_one hlam x₀ y₀)⟩
  refine csSup_le hne ?_
  rintro ω ⟨d₁, d₂, Q, hω⟩
  obtain ⟨lam, hsum, hnn, heq⟩ :=
    (isNonSignaling_iff_exists_affine Q.prob).1 (isNonSignaling_quantumStrategy Q)
  refine le_csSup hbdd_ns ⟨lam, ⟨hsum, hnn⟩, fun x y => ?_⟩
  rw [nonSignalingPairWin_eq_sum_affineCorr]
  exact (hω x y).trans_eq (Finset.sum_congr rfl fun i _ => by rw [heq])

theorem publicWinProb_pos {n : ℕ} {f : PartialBooleanFunction n} (hf : IsNonconstant f) :
    0 < publicWinProb f :=
  lt_of_lt_of_le (privateWinProb_pos hf) (privateWinProb_le_publicWinProb hf)

theorem quantumWinProb_pos {n : ℕ} {f : PartialBooleanFunction n} (hf : IsNonconstant f) :
    0 < quantumWinProb f :=
  lt_of_lt_of_le (publicWinProb_pos hf) (publicWinProb_le_quantumWinProb hf)

theorem nonSignalingWinProb_pos {n : ℕ} {f : PartialBooleanFunction n} (hf : IsNonconstant f) :
    0 < nonSignalingWinProb f :=
  lt_of_lt_of_le (quantumWinProb_pos hf) (quantumWinProb_le_nonSignalingWinProb hf)

/-- **Proposition 9**: `CG^ns(f) ≤ CG*(f) ≤ CG^pub(f) ≤ CG(f)` for every nonconstant (possibly
partial) Boolean function `f`. -/
theorem cg_hierarchy {n : ℕ} {f : PartialBooleanFunction n} (hf : IsNonconstant f) :
    nonSignalingCG f ≤ quantumCG f ∧ quantumCG f ≤ publicCG f ∧ publicCG f ≤ privateCG f :=
  ⟨inv_anti₀ (quantumWinProb_pos hf) (quantumWinProb_le_nonSignalingWinProb hf),
   inv_anti₀ (publicWinProb_pos hf) (publicWinProb_le_quantumWinProb hf),
   inv_anti₀ (privateWinProb_pos hf) (privateWinProb_le_publicWinProb hf)⟩

theorem nonSignalingCG_le_publicCG {n : ℕ} {f : PartialBooleanFunction n} (hf : IsNonconstant f) :
    nonSignalingCG f ≤ publicCG f :=
  (cg_hierarchy hf).1.trans (cg_hierarchy hf).2.1

theorem publicCG_le_privateCG {n : ℕ} {f : PartialBooleanFunction n} (hf : IsNonconstant f) :
    publicCG f ≤ privateCG f :=
  (cg_hierarchy hf).2.2

theorem one_le_nonSignalingCG {n : ℕ} {f : PartialBooleanFunction n} (hf : IsNonconstant f) :
    1 ≤ nonSignalingCG f := by
  rw [nonSignalingCG_eq_inv, one_le_inv₀ (nonSignalingWinProb_pos hf)]
  exact nonSignalingWinProb_le_one hf

/-! ## Dual LP formulations (Propositions 7 and 8) -/

/-- Dual feasibility for `ω^pub(G_f)` (Proposition 7): `μ` is a probability distribution on
`f⁻¹(0) × f⁻¹(1)` such that every deterministic strategy pair `(A, B)` wins with `μ`-probability
at most `δ`. -/
@[expose] def IsPublicDual {n : ℕ} (f : PartialBooleanFunction n)
    (μ : ZeroInputs f × OneInputs f → ℝ) (δ : ℝ) : Prop :=
  (∀ xy, 0 ≤ μ xy) ∧
  (∑ xy, μ xy = 1) ∧
  (∀ S : DetStrategy f, (∑ xy : ZeroInputs f × OneInputs f,
    if IsCorrect S xy.1 xy.2 then μ xy else 0) ≤ δ)

/-- **Proposition 7 (Dual formulation of `CG^pub`)**: `ω^pub(G_f)` equals the minimum `δ` over all
hard distributions `μ` on `f⁻¹(0) × f⁻¹(1)` bounding every deterministic strategy's winning
probability by `δ`. -/
theorem publicWinProb_eq_dual {n : ℕ} {f : PartialBooleanFunction n} (hf : IsNonconstant f) :
    publicWinProb f = sInf {δ : ℝ | ∃ μ, IsPublicDual f μ δ} := by
  have : Nonempty (ZeroInputs f) := nonempty_zeroInputs hf
  have : Nonempty (OneInputs f) := nonempty_oneInputs hf
  have : Nonempty (Fin n) := ⟨⟨0, pos_of_isNonconstant hf⟩⟩
  have : Nonempty (DetStrategy f) := ⟨(fun _ => ⟨0, pos_of_isNonconstant hf⟩,
    fun _ => ⟨0, pos_of_isNonconstant hf⟩)⟩
  let M : DetStrategy f → ZeroInputs f × OneInputs f → ℝ :=
    fun S xy => if IsCorrect S xy.1 xy.2 then (-1 : ℝ) else 0
  obtain ⟨v, ⟨p, hp⟩, ⟨μ, hμ⟩⟩ := Cslib.Probability.exists_isMinimaxValue M
  have hp_valid : IsPublicStrategy f p.weights :=
    ⟨p.weights_nonneg, p.total_of_fintype⟩
  have hμ_valid : IsPublicDual f μ.weights (-v) := by
    refine ⟨μ.weights_nonneg, μ.total_of_fintype, fun S => ?_⟩
    have hS := hμ S
    have hrew : ∑ xy : ZeroInputs f × OneInputs f, μ.weights xy * M S xy =
        -(∑ xy : ZeroInputs f × OneInputs f,
          if IsCorrect S xy.1 xy.2 then μ.weights xy else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun xy _ => by simp only [M]; split_ifs <;> ring
    linarith
  have hp_win : ∀ x y, -v ≤ publicPairWin p.weights x y := by
    intro x y
    have hxy := hp (x, y)
    have hrew : ∑ S : DetStrategy f, p.weights S * M S (x, y) = -publicPairWin p.weights x y := by
      rw [publicPairWin_eq_sum]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun S _ => by simp only [M]; split_ifs <;> ring
    linarith
  have hweak : ∀ ω δ,
      (∃ q, IsPublicStrategy f q ∧ ∀ x y, ω ≤ publicPairWin q x y) →
      (∃ ν, IsPublicDual f ν δ) → ω ≤ δ := by
    rintro ω δ ⟨q, hq, hω⟩ ⟨ν, hν0, hν1, hνδ⟩
    calc ω = ∑ xy : ZeroInputs f × OneInputs f, ν xy * ω := by
          rw [← Finset.sum_mul, hν1, one_mul]
      _ ≤ ∑ xy : ZeroInputs f × OneInputs f, ν xy * publicPairWin q xy.1 xy.2 :=
          Finset.sum_le_sum fun xy _ => mul_le_mul_of_nonneg_left (hω xy.1 xy.2) (hν0 xy)
      _ = ∑ S : DetStrategy f, q S *
            ∑ xy : ZeroInputs f × OneInputs f, if IsCorrect S xy.1 xy.2 then ν xy else 0 := by
          simp only [publicPairWin_eq_sum, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun xy _ => by
            split_ifs <;> ring
      _ ≤ ∑ S : DetStrategy f, q S * δ :=
          Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hνδ S) (hq.1 S)
      _ = δ := by rw [← Finset.sum_mul, hq.2, one_mul]
  have hP_bdd : BddAbove {ω : ℝ | ∃ q, IsPublicStrategy f q ∧ ∀ x y, ω ≤ publicPairWin q x y} :=
    ⟨-v, fun ω hω => hweak ω (-v) hω ⟨μ.weights, hμ_valid⟩⟩
  have hD_bdd : BddBelow {δ : ℝ | ∃ ν, IsPublicDual f ν δ} :=
    ⟨-v, fun δ hδ => hweak (-v) δ ⟨p.weights, hp_valid, hp_win⟩ hδ⟩
  have hP_eq : publicWinProb f = -v :=
    le_antisymm (csSup_le ⟨-v, p.weights, hp_valid, hp_win⟩
      fun ω hω => hweak ω (-v) hω ⟨μ.weights, hμ_valid⟩)
      (le_csSup hP_bdd ⟨p.weights, hp_valid, hp_win⟩)
  have hD_eq : sInf {δ : ℝ | ∃ ν, IsPublicDual f ν δ} = -v :=
    le_antisymm (csInf_le hD_bdd ⟨μ.weights, hμ_valid⟩)
      (le_csInf ⟨-v, μ.weights, hμ_valid⟩
        fun δ hδ => hweak (-v) δ ⟨p.weights, hp_valid, hp_win⟩ hδ)
  rw [hP_eq, hD_eq]

/-- Dual feasibility for `ω^ns(G_f)` (Proposition 8). -/
@[expose] def IsNonSignalingDual {n : ℕ} (f : PartialBooleanFunction n)
    (μ : ZeroInputs f × OneInputs f → ℝ)
    (γ : Fin n × Fin n × ZeroInputs f × OneInputs f → ℝ) (δ : ℝ) : Prop :=
  (∀ xy, 0 ≤ μ xy) ∧
  (∑ xy, μ xy = 1) ∧
  (∀ t, 0 ≤ γ t) ∧
  (∀ S : DetStrategy f,
    (∑ xy : ZeroInputs f × OneInputs f, if IsCorrect S xy.1 xy.2 then μ xy else 0) +
    (∑ xy : ZeroInputs f × OneInputs f, γ (S.1 xy.1, S.2 xy.2, xy.1, xy.2)) = δ)

private theorem sum_gamma_rearrange {n : ℕ} {f : PartialBooleanFunction n}
    (γ : Fin n × Fin n × ZeroInputs f × OneInputs f → ℝ) (S : DetStrategy f) :
    (∑ t : Fin n × Fin n × ZeroInputs f × OneInputs f,
      if S.1 t.2.2.1 = t.1 ∧ S.2 t.2.2.2 = t.2.1 then γ t else 0) =
      ∑ xy : ZeroInputs f × OneInputs f, γ (S.1 xy.1, S.2 xy.2, xy.1, xy.2) := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have h1 : ∀ a b, (∑ x : ZeroInputs f, ∑ y : OneInputs f,
      if S.1 x = a ∧ S.2 y = b then γ (a, b, x, y) else 0) =
      ∑ x : ZeroInputs f, ∑ y : OneInputs f,
        if S.1 x = a ∧ S.2 y = b then γ (a, b, x, y) else 0 := fun _ _ => rfl
  -- Swap outer `(a, b)` with inner `(x, y)`.
  have hswap : (∑ a : Fin n, ∑ b : Fin n, ∑ x : ZeroInputs f, ∑ y : OneInputs f,
      if S.1 x = a ∧ S.2 y = b then γ (a, b, x, y) else 0) =
      ∑ x : ZeroInputs f, ∑ y : OneInputs f, ∑ a : Fin n, ∑ b : Fin n,
        if S.1 x = a ∧ S.2 y = b then γ (a, b, x, y) else 0 := by
    have hs1 : ∀ a : Fin n, (∑ b : Fin n, ∑ x : ZeroInputs f, ∑ y : OneInputs f,
        if S.1 x = a ∧ S.2 y = b then γ (a, b, x, y) else 0) =
        ∑ x : ZeroInputs f, ∑ y : OneInputs f, ∑ b : Fin n,
          if S.1 x = a ∧ S.2 y = b then γ (a, b, x, y) else 0 := by
      intro a
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
    simp_rw [hs1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (S.1 x)]
  · rw [Finset.sum_eq_single (S.2 y)]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => by simp [ha.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Proposition 8 (Dual formulation of `CG^ns`)**: `ω^ns(G_f)` equals the minimum `δ` over all
dual feasible `(μ, γ, δ)`. -/
theorem nonSignalingWinProb_eq_dual {n : ℕ} {f : PartialBooleanFunction n}
    (hf : IsNonconstant f) :
    nonSignalingWinProb f = sInf {δ : ℝ | ∃ μ γ, IsNonSignalingDual f μ γ δ} := by
  have : Nonempty (ZeroInputs f) := nonempty_zeroInputs hf
  have : Nonempty (OneInputs f) := nonempty_oneInputs hf
  have : Nonempty (Fin n) := ⟨⟨0, pos_of_isNonconstant hf⟩⟩
  have : Nonempty (DetStrategy f) := ⟨(fun _ => ⟨0, pos_of_isNonconstant hf⟩,
    fun _ => ⟨0, pos_of_isNonconstant hf⟩)⟩
  -- Weak duality.
  have hweak : ∀ ω δ,
      (∃ lam, IsNonSignalingAffine f lam ∧ ∀ x y, ω ≤ nonSignalingPairWin lam x y) →
      (∃ μ γ, IsNonSignalingDual f μ γ δ) → ω ≤ δ := by
    rintro ω δ ⟨lam, hlam, hω⟩ ⟨μ, γ, hμ0, hμ1, hγ0, heq⟩
    have hnonneg : 0 ≤ ∑ t : Fin n × Fin n × ZeroInputs f × OneInputs f,
        γ t * affineCorr lam t.2.2.1 t.2.2.2 t.1 t.2.1 :=
      Finset.sum_nonneg fun t _ => mul_nonneg (hγ0 t) (hlam.2 _ _ _ _)
    have hgamma_eq : ∑ S : DetStrategy f, lam S *
        ∑ xy : ZeroInputs f × OneInputs f, γ (S.1 xy.1, S.2 xy.2, xy.1, xy.2) =
        ∑ t : Fin n × Fin n × ZeroInputs f × OneInputs f,
          γ t * affineCorr lam t.2.2.1 t.2.2.2 t.1 t.2.1 := by
      simp_rw [← sum_gamma_rearrange γ, affineCorr_eq_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun S _ => by
        split_ifs <;> ring
    have hmu_eq : ∑ xy : ZeroInputs f × OneInputs f, μ xy * nonSignalingPairWin lam xy.1 xy.2 =
        ∑ S : DetStrategy f, lam S *
          ∑ xy : ZeroInputs f × OneInputs f, if IsCorrect S xy.1 xy.2 then μ xy else 0 := by
      simp only [nonSignalingPairWin_eq_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun xy _ => by
        split_ifs <;> ring
    calc ω = ∑ xy : ZeroInputs f × OneInputs f, μ xy * ω := by
          rw [← Finset.sum_mul, hμ1, one_mul]
      _ ≤ ∑ xy : ZeroInputs f × OneInputs f, μ xy * nonSignalingPairWin lam xy.1 xy.2 :=
          Finset.sum_le_sum fun xy _ => mul_le_mul_of_nonneg_left (hω xy.1 xy.2) (hμ0 xy)
      _ ≤ ∑ xy : ZeroInputs f × OneInputs f, μ xy * nonSignalingPairWin lam xy.1 xy.2 +
            ∑ t : Fin n × Fin n × ZeroInputs f × OneInputs f,
              γ t * affineCorr lam t.2.2.1 t.2.2.2 t.1 t.2.1 :=
          le_add_of_nonneg_right hnonneg
      _ = ∑ S : DetStrategy f, lam S *
            ((∑ xy : ZeroInputs f × OneInputs f, if IsCorrect S xy.1 xy.2 then μ xy else 0) +
              ∑ xy : ZeroInputs f × OneInputs f, γ (S.1 xy.1, S.2 xy.2, xy.1, xy.2)) := by
          rw [hmu_eq, ← hgamma_eq, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun S _ => by ring
      _ = ∑ S : DetStrategy f, lam S * δ :=
          Finset.sum_congr rfl fun S _ => by rw [heq S]
      _ = δ := by rw [← Finset.sum_mul, hlam.1, one_mul]
  -- Strong duality via `Matrix.exists_dual_eq_of_bddAbove`.
  let A : Matrix ((Unit ⊕ Unit) ⊕ ((ZeroInputs f × OneInputs f) ⊕
      (Fin n × Fin n × ZeroInputs f × OneInputs f))) (Unit ⊕ DetStrategy f) ℝ :=
    Matrix.of fun r c =>
      match r, c with
      | .inl (.inl ()), .inl () => 0
      | .inl (.inl ()), .inr _ => 1
      | .inl (.inr ()), .inl () => 0
      | .inl (.inr ()), .inr _ => -1
      | .inr (.inl _), .inl () => 1
      | .inr (.inl xy), .inr S => if IsCorrect S xy.1 xy.2 then -1 else 0
      | .inr (.inr _), .inl () => 0
      | .inr (.inr t), .inr S => if S.1 t.2.2.1 = t.1 ∧ S.2 t.2.2.2 = t.2.1 then -1 else 0
  let bvec : (Unit ⊕ Unit) ⊕ ((ZeroInputs f × OneInputs f) ⊕
      (Fin n × Fin n × ZeroInputs f × OneInputs f)) → ℝ := fun r =>
    match r with
    | .inl (.inl ()) => 1
    | .inl (.inr ()) => -1
    | .inr _ => 0
  let cvec : Unit ⊕ DetStrategy f → ℝ := fun k =>
    match k with
    | .inl () => 1
    | .inr _ => 0
  have hmulVec_eq : ∀ (z : Unit ⊕ DetStrategy f → ℝ),
      (A *ᵥ z) (.inl (.inl ())) = ∑ S : DetStrategy f, z (.inr S) ∧
      (A *ᵥ z) (.inl (.inr ())) = -(∑ S : DetStrategy f, z (.inr S)) ∧
      (∀ xy : ZeroInputs f × OneInputs f,
        (A *ᵥ z) (.inr (.inl xy)) =
          z (.inl ()) - nonSignalingPairWin (fun S => z (.inr S)) xy.1 xy.2) ∧
      (∀ t : Fin n × Fin n × ZeroInputs f × OneInputs f,
        (A *ᵥ z) (.inr (.inr t)) =
          -affineCorr (fun S => z (.inr S)) t.2.2.1 t.2.2.2 t.1 t.2.1) := by
    intro z
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A]
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, Finset.sum_neg_distrib]
    · intro xy
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
        Finset.sum_singleton, A, Matrix.of_apply, one_mul, nonSignalingPairWin_eq_sum]
      have heq : (∑ S : DetStrategy f,
          (if IsCorrect S xy.1 xy.2 then (-1 : ℝ) else 0) * z (.inr S)) =
          -(∑ S : DetStrategy f, if IsCorrect S xy.1 xy.2 then z (.inr S) else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
      linarith
    · intro t
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
        Finset.sum_singleton, A, Matrix.of_apply, zero_mul, zero_add, affineCorr_eq_sum]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
  have hprimal_iff : ∀ z : Unit ⊕ DetStrategy f → ℝ, A *ᵥ z ≤ bvec ↔
      IsNonSignalingAffine f (fun S => z (.inr S)) ∧
        ∀ x y, z (.inl ()) ≤ nonSignalingPairWin (fun S => z (.inr S)) x y := by
    intro z
    rcases hmulVec_eq z with ⟨h1, h2, h3, h4⟩
    constructor
    · intro hz
      have hz1 : (A *ᵥ z) (.inl (.inl ())) ≤ 1 := hz (.inl (.inl ()))
      have hz2 : (A *ᵥ z) (.inl (.inr ())) ≤ -1 := hz (.inl (.inr ()))
      refine ⟨⟨by linarith, fun x y a b' => ?_⟩, fun x y => ?_⟩
      · have hz4 : (A *ᵥ z) (.inr (.inr (a, b', x, y))) ≤ 0 := hz (.inr (.inr (a, b', x, y)))
        rw [h4] at hz4; linarith
      · have hz3 : (A *ᵥ z) (.inr (.inl (x, y))) ≤ 0 := hz (.inr (.inl (x, y)))
        rw [h3] at hz3; linarith
    · rintro ⟨⟨hsum, hnn⟩, hwin⟩ r
      rcases r with (⟨⟩ | ⟨⟩) | (xy | t)
      · dsimp only [bvec]; rw [h1]; exact hsum.le
      · dsimp only [bvec]; rw [h2]; linarith
      · dsimp only [bvec]; rw [h3]; linarith [hwin xy.1 xy.2]
      · dsimp only [bvec]; rw [h4]; linarith [hnn t.2.2.1 t.2.2.2 t.1 t.2.1]
  have hcdot : ∀ z : Unit ⊕ DetStrategy f → ℝ, cvec ⬝ᵥ z = z (.inl ()) := fun z => by
    simp [dotProduct, cvec, Fintype.sum_sum_type]
  obtain ⟨S₀⟩ := ‹Nonempty (DetStrategy f)›
  have hP : ∃ z, A *ᵥ z ≤ bvec := by
    refine ⟨Sum.elim (fun _ => 0) (fun S => if S = S₀ then 1 else 0), (hprimal_iff _).2 ?_⟩
    refine ⟨⟨by simp, fun x y a b' => ?_⟩, fun x y => ?_⟩
    · simp only [affineCorr_eq_sum, Sum.elim_inr]
      exact Finset.sum_nonneg fun S _ => by split_ifs <;> norm_num
    · simp only [nonSignalingPairWin_eq_sum, Sum.elim_inr]
      exact Finset.sum_nonneg fun S _ => by split_ifs <;> norm_num
  have hbdd : BddAbove ((cvec ⬝ᵥ ·) '' {z | A *ᵥ z ≤ bvec}) := by
    obtain ⟨x₀⟩ := ‹Nonempty (ZeroInputs f)›
    obtain ⟨y₀⟩ := ‹Nonempty (OneInputs f)›
    refine ⟨1, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    rw [hcdot z]
    obtain ⟨hlam, hwin⟩ := (hprimal_iff z).1 hz
    exact (hwin x₀ y₀).trans (nonSignalingPairWin_le_one hlam x₀ y₀)
  obtain ⟨z, y, hz, hy, hyA, hzy⟩ := Matrix.exists_dual_eq_of_bddAbove A bvec cvec hP hbdd
  obtain ⟨hlam_opt, hwin_opt⟩ := (hprimal_iff z).1 hz
  let δ_opt : ℝ := y (.inl (.inl ())) - y (.inl (.inr ()))
  let μ_opt : ZeroInputs f × OneInputs f → ℝ := fun xy => y (.inr (.inl xy))
  let γ_opt : Fin n × Fin n × ZeroInputs f × OneInputs f → ℝ := fun t => y (.inr (.inr t))
  have hy_val : y ⬝ᵥ bvec = δ_opt := by
    simp only [dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
      bvec, mul_one, mul_neg, mul_zero, Finset.sum_const_zero, add_zero, δ_opt]
    ring
  have hdual_opt : IsNonSignalingDual f μ_opt γ_opt δ_opt := by
    refine ⟨fun xy => hy _, ?_, fun t => hy _, fun S => ?_⟩
    · have h0 := congr_fun hyA (.inl ())
      simp only [vecMul, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
        A, Matrix.of_apply, cvec, mul_zero, mul_one, Finset.sum_const_zero,
        zero_add, add_zero] at h0
      exact h0
    · have hS := congr_fun hyA (.inr S)
      simp only [vecMul, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
        Finset.sum_singleton, A, Matrix.of_apply, cvec, mul_one, mul_neg] at hS
      have h1 : (∑ xy : ZeroInputs f × OneInputs f,
          y (.inr (.inl xy)) * if IsCorrect S xy.1 xy.2 then (-1 : ℝ) else 0) =
          -(∑ xy : ZeroInputs f × OneInputs f, if IsCorrect S xy.1 xy.2 then μ_opt xy else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun xy _ => by split_ifs <;> ring
      have h2 : (∑ t : Fin n × Fin n × ZeroInputs f × OneInputs f,
          y (.inr (.inr t)) * if S.1 t.2.2.1 = t.1 ∧ S.2 t.2.2.2 = t.2.1 then (-1 : ℝ) else 0) =
          -(∑ xy : ZeroInputs f × OneInputs f, γ_opt (S.1 xy.1, S.2 xy.2, xy.1, xy.2)) := by
        rw [← sum_gamma_rearrange γ_opt S, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun t _ => by simp only [γ_opt]; split_ifs <;> ring
      simp only [δ_opt]
      linarith
  have hval : z (.inl ()) = δ_opt := by
    rw [← hcdot z, ← hzy, hy_val]
  have hP_bdd : BddAbove {ω : ℝ | ∃ lam, IsNonSignalingAffine f lam ∧
      ∀ x y, ω ≤ nonSignalingPairWin lam x y} :=
    ⟨δ_opt, fun ω hω => hweak ω δ_opt hω ⟨μ_opt, γ_opt, hdual_opt⟩⟩
  have hD_bdd : BddBelow {δ : ℝ | ∃ μ γ, IsNonSignalingDual f μ γ δ} :=
    ⟨δ_opt, fun δ hδ => hweak δ_opt δ ⟨fun S => z (.inr S), hlam_opt, hval ▸ hwin_opt⟩ hδ⟩
  have hP_eq : nonSignalingWinProb f = δ_opt :=
    le_antisymm (csSup_le ⟨δ_opt, fun S => z (.inr S), hlam_opt, hval ▸ hwin_opt⟩
      fun ω hω => hweak ω δ_opt hω ⟨μ_opt, γ_opt, hdual_opt⟩)
      (le_csSup hP_bdd ⟨fun S => z (.inr S), hlam_opt, hval ▸ hwin_opt⟩)
  have hD_eq : sInf {δ : ℝ | ∃ μ γ, IsNonSignalingDual f μ γ δ} = δ_opt :=
    le_antisymm (csInf_le hD_bdd ⟨μ_opt, γ_opt, hdual_opt⟩)
      (le_csInf ⟨δ_opt, μ_opt, γ_opt, hdual_opt⟩
        fun δ hδ => hweak δ_opt δ ⟨fun S => z (.inr S), hlam_opt, hval ▸ hwin_opt⟩ hδ)
  rw [hP_eq, hD_eq]

end Papers.lipics_itcs_2023_32
