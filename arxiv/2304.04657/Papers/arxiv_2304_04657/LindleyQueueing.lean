module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: László Györfi, Attila Lovas, Miklós
   Rásonyi, "On the strong stability of ergodic iterations", arXiv:2304.04657,
   https://arxiv.org/abs/2304.04657, DOI: https://doi.org/10.1017/jpr.2024.70. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Queueing.StationaryLindley
public import Papers.arxiv_2304_04657.StrongStability

import Mathlib.Probability.ProductMeasure

/-!
# Lindley Process, Loynes Functional, and Ergodic $G/G/1$ Queueing

This module formalizes Section 4 (*Lindley process*) of Györfi, Lovas, and Rásonyi, *On the strong
stability of ergodic iterations* (`arXiv:2304.04657`), under standard Lean axioms:

- Pathwise nonnegativity, monotonicity, and max-representation of the forward Lindley iteration
  $X_{n+1} = (X_n + Z_{n+1})^+$, plus the explicit partial-maximum representation and monotonicity
  of the negative-start iteration $X_0^{(-n)}(0)$.
- Loynes' backward supremum functional $V^* = \sup_{j \le 0} (Z_j + \dots + Z_0)^+$ (`loynesTerm`,
  `loynesSup`, `loynesPathSup`), its measurability on $\mathbb{R}^{\mathbb{Z}}$, monotone
  approximation by $X_0^{(-n)}(0)$, and the guarded shift recursion $V^*(T Z) = (V^*(Z) + Z_1)^+$.
- Proposition 4 (Györfi–Morvai): for any two-sided stationary ergodic driving sequence $\{Z_i\}$
  with $\mathbb{E}[Z_1] < 0$, $X'_n = X_n(V^*)$ is stationary and ergodic, every nonnegative
  initialization is forward coupled with $\{X'_n\}$, and `lindleyOrthantStep` is strongly stable.
- Application to the generalized $G/G/1$ queue $X_{n+1} = (X_n - T_{n+1} + S_n)^+$ with
  $\mathbb{E}[S_0] < \mathbb{E}[T_1]$ and a concrete Bernoulli coin-flip $G/G/1$ witness.

## Main declarations

- `Papers.arxiv_2304_04657.forwardIter_lindleyStep_eq_max`,
  `Papers.arxiv_2304_04657.negIter_lindleyStep_zero`.
- `Papers.arxiv_2304_04657.loynesTerm`, `Papers.arxiv_2304_04657.loynesSup`,
  `Papers.arxiv_2304_04657.loynesPathSup`, `Papers.arxiv_2304_04657.loynesSup_shift`,
  `Papers.arxiv_2304_04657.measurable_loynesPathSup`.
- `Papers.arxiv_2304_04657.ae_bddAbove_loynesTerm`,
  `Papers.arxiv_2304_04657.isStrongIterSolution_loynes`,
  `Papers.arxiv_2304_04657.isForwardCoupled_lindley_of_ae_nonneg`,
  `Papers.arxiv_2304_04657.lindley_ergodic_and_isForwardCoupled`,
  `Papers.arxiv_2304_04657.lindleyOrthantStep`,
  `Papers.arxiv_2304_04657.isStronglyStable_lindleyOrthantStep`.
- `Papers.arxiv_2304_04657.gg1Step`,
  `Papers.arxiv_2304_04657.gg1Queue_ergodic_and_isForwardCoupled`,
  `Papers.arxiv_2304_04657.coinFlip_gg1Queue_ergodic_and_isForwardCoupled`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.04657`), Section 4:
- Lines 698–711: `forwardIter_lindleyStep_eq_max`, `negIter_lindleyStep_zero`.
- Proposition 4 (`\label{GyMo}`, lines 713–727): `loynesTerm`, `loynesSup`, `loynesPathSup`,
  `lindley_ergodic_and_isForwardCoupled`, `isStronglyStable_lindleyOrthantStep`.
- Generalized $G/G/1$ queue (lines 736–753): `gg1Step`, `gg1Queue_ergodic_and_isForwardCoupled`,
  `coinFlip_gg1Queue_ergodic_and_isForwardCoupled`.

## Formalization Notes

None in this module.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2304_04657

section PathwiseLindley

private lemma sum_Icc_int_succ_right (f : ℤ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.Icc (1 : ℤ) ((n + 1 : ℕ) : ℤ), f i =
      (∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), f i) + f ((n : ℤ) + 1) := by
  have hmem : ((n : ℤ) + 1) ∉ Finset.Icc (1 : ℤ) (n : ℤ) := by simp
  have hins : Finset.Icc (1 : ℤ) ((n + 1 : ℕ) : ℤ) =
      insert ((n : ℤ) + 1) (Finset.Icc (1 : ℤ) (n : ℤ)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hins, Finset.sum_insert hmem, add_comm]

/-- Nonnegativity of the forward Lindley iteration initialized at `w ≥ 0`. -/
theorem forwardIter_lindleyStep_nonneg {Ω : Type*} (Z : ℤ → Ω → ℝ) {w : ℝ} (hw : 0 ≤ w)
    (n : ℕ) (ω : Ω) : 0 ≤ forwardIter lindleyStep Z w n ω := by
  induction n with
  | zero => simpa using hw
  | succ _ _ => rw [forwardIter_succ]; exact lindleyStep_nonneg _ _

/-- Monotonicity of the forward Lindley iteration in the initial state `w`. -/
theorem forwardIter_lindleyStep_mono {Ω : Type*} (Z : ℤ → Ω → ℝ) {w₁ w₂ : ℝ} (hw : w₁ ≤ w₂)
    (n : ℕ) (ω : Ω) : forwardIter lindleyStep Z w₁ n ω ≤ forwardIter lindleyStep Z w₂ n ω := by
  induction n with
  | zero => simpa using hw
  | succ n ih => simp only [forwardIter_succ, lindleyStep_apply]; gcongr

/-- Pathwise max-representation of the forward Lindley iteration for `w ≥ 0`:
$X_n(w) = \max(w + \sum_{i=1}^n Z_i, X_n(0))$. -/
theorem forwardIter_lindleyStep_eq_max {Ω : Type*} (Z : ℤ → Ω → ℝ) {w : ℝ} (hw : 0 ≤ w)
    (n : ℕ) (ω : Ω) :
    forwardIter lindleyStep Z w n ω =
      max (w + ∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), Z i ω) (forwardIter lindleyStep Z 0 n ω) := by
  induction n with
  | zero => simp [max_eq_left hw]
  | succ n ih =>
    rw [forwardIter_succ, forwardIter_succ, ih, lindleyStep_apply, lindleyStep_apply,
      ← max_add_add_right, add_assoc, ← sum_Icc_int_succ_right (fun i ↦ Z i ω) n, max_left_comm]

private def backwardWalkSum (z : ℤ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => ∑ j ∈ Finset.Icc (-(m : ℤ)) 0, z j

private lemma backwardWalkSum_shift (z : ℤ → ℝ) (m : ℕ) :
    backwardWalkSum (fun i ↦ z (i + 1)) (m + 1) = backwardWalkSum z m + z 1 := by
  cases m with
  | zero => simp [backwardWalkSum]
  | succ d =>
    simp only [backwardWalkSum]
    let emb : ℤ ↪ ℤ := ⟨(· + 1), add_left_injective 1⟩
    have hmap : (Finset.Icc (-((d + 1 : ℕ) : ℤ)) 0).map emb = Finset.Icc (-(d : ℤ)) 1 := by
      ext k; simp only [Finset.mem_map, Finset.mem_Icc, emb, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨j, hj, hjk⟩ ↦ by omega, fun hk ↦ ⟨k - 1, by omega, by omega⟩⟩
    have hmem : (1 : ℤ) ∉ Finset.Icc (-(d : ℤ)) 0 := by simp
    have hins : Finset.Icc (-(d : ℤ)) 1 = insert (1 : ℤ) (Finset.Icc (-(d : ℤ)) 0) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    calc ∑ j ∈ Finset.Icc (-((d + 1 : ℕ) : ℤ)) 0, z (j + 1)
        = ∑ k ∈ (Finset.Icc (-((d + 1 : ℕ) : ℤ)) 0).map emb, z k := (Finset.sum_map _ emb z).symm
      _ = ∑ k ∈ insert (1 : ℤ) (Finset.Icc (-(d : ℤ)) 0), z k := by rw [hmap, hins]
      _ = (∑ k ∈ Finset.Icc (-(d : ℤ)) 0, z k) + z 1 := by rw [Finset.sum_insert hmem, add_comm]

private lemma backwardWalkSum_sub_one (z : ℤ → ℝ) (m : ℕ) :
    backwardWalkSum z (m + 1) = backwardWalkSum (fun i ↦ z (i - 1)) m + z 0 := by
  simpa only [add_sub_cancel_right, sub_self] using backwardWalkSum_shift (fun i ↦ z (i - 1)) m

private lemma negIter_lindleyStep_eq_sup'_backwardWalkSum {Ω : Type*} (Z : ℤ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    negIter lindleyStep Z (-(n : ℤ)) 0 0 ω =
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun m ↦ backwardWalkSum (fun i ↦ Z i ω) m) := by
  induction n generalizing Z with
  | zero => simp [backwardWalkSum]
  | succ n ih =>
    have hstep : negIter lindleyStep Z (-((n + 1 : ℕ) : ℤ)) 0 0 ω =
        lindleyStep (negIter lindleyStep Z (-((n + 1 : ℕ) : ℤ)) (-1) 0 ω) (Z 0 ω) := by
      simpa using negIter_succ_of_le lindleyStep Z (k := -((n + 1 : ℕ) : ℤ)) (n := -1)
        (by omega) 0 ω
    have hshift : negIter lindleyStep Z (-((n + 1 : ℕ) : ℤ)) (-1) 0 ω =
        negIter lindleyStep (fun i ω' ↦ Z (i - 1) ω') (-(n : ℤ)) 0 0 ω := by
      simpa only [sub_eq_add_neg, zero_add, Nat.cast_add, Nat.cast_one, neg_add_rev,
        add_comm (-1 : ℤ)] using (negIter_shift_int lindleyStep Z (-1) (-(n : ℤ)) 0 0 ω).symm
    rw [hstep, hshift, ih (fun i ω' ↦ Z (i - 1) ω'), lindleyStep_apply]
    refine le_antisymm (max_le ?_ ?_) (Finset.sup'_le Finset.nonempty_range_add_one _ fun k hk ↦ ?_)
    · exact Finset.le_sup' (f := fun m ↦ backwardWalkSum (fun i ↦ Z i ω) m)
        (Finset.mem_range.mpr (Nat.zero_lt_succ _))
    · rw [← le_sub_iff_add_le]
      refine Finset.sup'_le Finset.nonempty_range_add_one _ fun m hm ↦ ?_
      rw [le_sub_iff_add_le, ← backwardWalkSum_sub_one (fun i ↦ Z i ω) m]
      exact Finset.le_sup' (f := fun k ↦ backwardWalkSum (fun i ↦ Z i ω) k)
        (Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp hm)))
    · cases k with
      | zero => exact le_max_left 0 _
      | succ m =>
        have hm := Finset.mem_range.mpr (Nat.lt_of_succ_lt_succ (Finset.mem_range.mp hk))
        have hle := Finset.le_sup' (f := fun j ↦ backwardWalkSum (fun i ↦ Z (i - 1) ω) j) hm
        rw [backwardWalkSum_sub_one (fun i ↦ Z i ω) m]
        exact le_max_of_le_right (by linarith)

/-- Explicit partial-maximum representation of the negative-start Lindley iteration
$X_0^{(-n)}(0)$ (`\eqref{iLLrec}`). -/
theorem negIter_lindleyStep_zero {Ω : Type*} (Z : ℤ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    negIter lindleyStep Z (-(n : ℤ)) 0 0 ω = (Finset.range (n + 1)).sup'
      Finset.nonempty_range_add_one (fun m : ℕ ↦ if m = 0 then 0
        else max 0 (∑ j ∈ Finset.Icc (-(m - 1 : ℤ)) 0, Z j ω)) := by
  rw [negIter_lindleyStep_eq_sup'_backwardWalkSum]
  refine le_antisymm (Finset.sup'_le Finset.nonempty_range_add_one _ fun m hm ↦ ?_)
    (Finset.sup'_le Finset.nonempty_range_add_one _ fun m hm ↦ ?_)
  · refine (?_ : backwardWalkSum (fun i ↦ Z i ω) m ≤ _).trans
      (Finset.le_sup' (f := fun k : ℕ ↦ if k = 0 then 0
        else max 0 (∑ j ∈ Finset.Icc (-(k - 1 : ℤ)) 0, Z j ω)) hm)
    cases m with
    | zero => simp [backwardWalkSum]
    | succ d =>
      have hidx : -(((d + 1 : ℕ) : ℤ) - 1) = -(d : ℤ) := by omega
      dsimp only [backwardWalkSum, Nat.succ_ne_zero, ↓reduceIte]; rw [hidx]; exact le_max_right 0 _
  · cases m with
    | zero =>
      simp only [↓reduceIte]
      exact Finset.le_sup' (f := fun k ↦ backwardWalkSum (fun i ↦ Z i ω) k)
        (Finset.mem_range.mpr (Nat.zero_lt_succ n))
    | succ d =>
      have hidx : -(((d + 1 : ℕ) : ℤ) - 1) = -(d : ℤ) := by omega
      simp only [Nat.succ_ne_zero, ↓reduceIte, hidx]
      exact max_le (Finset.le_sup' (f := fun k ↦ backwardWalkSum (fun i ↦ Z i ω) k)
          (Finset.mem_range.mpr (Nat.zero_lt_succ n)))
        (Finset.le_sup' (f := fun k ↦ backwardWalkSum (fun i ↦ Z i ω) k) hm)

/-- Monotonicity of the negative-start Lindley iteration $n \mapsto X_0^{(-n)}(0)$. -/
theorem monotone_negIter_lindleyStep_zero {Ω : Type*} (Z : ℤ → Ω → ℝ) (ω : Ω) :
    Monotone (fun n : ℕ ↦ negIter lindleyStep Z (-(n : ℤ)) 0 0 ω) := fun _ _ hmn ↦ by
  dsimp only
  rw [negIter_lindleyStep_eq_sup'_backwardWalkSum, negIter_lindleyStep_eq_sup'_backwardWalkSum]
  exact Finset.sup'_mono _ (Finset.range_mono (Nat.add_le_add_right hmn 1))
    Finset.nonempty_range_add_one

end PathwiseLindley

section LoynesFunctional

/-- The $j$-th Loynes backward partial-sum positive part $(Z_{-j} + \dots + Z_0)^+$. -/
def loynesTerm {Ω : Type*} (Z : ℤ → Ω → ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  max 0 (∑ k ∈ Finset.Icc (-(j : ℤ)) 0, Z k ω)
/-- Definitional expansion of `loynesTerm`. -/
lemma loynesTerm_def {Ω : Type*} (Z : ℤ → Ω → ℝ) :
    loynesTerm Z = fun (j : ℕ) ω ↦ max 0 (∑ k ∈ Finset.Icc (-(j : ℤ)) 0, Z k ω) := by rfl
@[simp, grind =] lemma loynesTerm_apply {Ω : Type*} (Z : ℤ → Ω → ℝ) (j : ℕ) (ω : Ω) :
    loynesTerm Z j ω = max 0 (∑ k ∈ Finset.Icc (-(j : ℤ)) 0, Z k ω) := by rfl

/-- Nonnegativity of each `loynesTerm Z j ω`. -/
theorem loynesTerm_nonneg {Ω : Type*} (Z : ℤ → Ω → ℝ) (j : ℕ) (ω : Ω) : 0 ≤ loynesTerm Z j ω :=
  le_max_left 0 _
/-- Measurability of `loynesTerm Z j` when every coordinate `Z i` is measurable. -/
@[fun_prop] theorem measurable_loynesTerm {Ω : Type*} [MeasurableSpace Ω] {Z : ℤ → Ω → ℝ}
    (hZ : ∀ i : ℤ, Measurable (Z i)) (j : ℕ) : Measurable (loynesTerm Z j) :=
  measurable_const.max (Finset.measurable_sum _ fun k _ ↦ hZ k)

/-- For $n + 1$ backward steps, $X_0^{(-(n+1))}(0)$ equals the finite maximum of
`loynesTerm Z j ω` over $0 \le j \le n$. -/
theorem negIter_lindleyStep_succ_zero_eq_sup'_loynesTerm {Ω : Type*} (Z : ℤ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : negIter lindleyStep Z (-((n + 1 : ℕ) : ℤ)) 0 0 ω =
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ loynesTerm Z j ω) := by
  rw [negIter_lindleyStep_eq_sup'_backwardWalkSum]
  refine le_antisymm (Finset.sup'_le Finset.nonempty_range_add_one _ fun m hm ↦ ?_)
    (Finset.sup'_le Finset.nonempty_range_add_one _ fun j hj ↦ max_le
      (Finset.le_sup' (f := fun m ↦ backwardWalkSum (fun i ↦ Z i ω) m)
        (Finset.mem_range.mpr (Nat.zero_lt_succ _)))
      (Finset.le_sup' (f := fun m ↦ backwardWalkSum (fun i ↦ Z i ω) m)
        (Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp hj)))))
  cases m with
  | zero => exact (loynesTerm_nonneg Z 0 ω).trans (Finset.le_sup' (f := fun j ↦ loynesTerm Z j ω)
      (Finset.mem_range.mpr (Nat.zero_lt_succ n)))
  | succ j => exact (le_max_right 0 _).trans (Finset.le_sup' (f := fun k ↦ loynesTerm Z k ω)
      (Finset.mem_range.mpr (Nat.lt_of_succ_lt_succ (Finset.mem_range.mp hm))))

/-- Loynes' backward supremum functional $V^*(\omega) = \sup_{j \le 0} (Z_j(\omega) + \dots +
Z_0(\omega))^+$. -/
noncomputable def loynesSup {Ω : Type*} (Z : ℤ → Ω → ℝ) (ω : Ω) : ℝ := ⨆ j : ℕ, loynesTerm Z j ω
/-- Definitional expansion of `loynesSup`. -/
lemma loynesSup_def {Ω : Type*} (Z : ℤ → Ω → ℝ) :
    loynesSup Z = fun ω ↦ ⨆ j : ℕ, loynesTerm Z j ω := by rfl
@[simp, grind =] lemma loynesSup_apply {Ω : Type*} (Z : ℤ → Ω → ℝ) (ω : Ω) :
    loynesSup Z ω = ⨆ j : ℕ, loynesTerm Z j ω := by rfl

/-- Nonnegativity of `loynesSup Z ω`. -/
theorem loynesSup_nonneg {Ω : Type*} (Z : ℤ → Ω → ℝ) (ω : Ω) : 0 ≤ loynesSup Z ω :=
  Real.iSup_nonneg fun j ↦ loynesTerm_nonneg Z j ω
/-- Guarded upper-bound property `loynesTerm Z j ω ≤ loynesSup Z ω` under `BddAbove`. -/
theorem le_loynesSup {Ω : Type*} {Z : ℤ → Ω → ℝ} {ω : Ω}
    (hbdd : BddAbove (Set.range fun j : ℕ ↦ loynesTerm Z j ω)) (j : ℕ) :
    loynesTerm Z j ω ≤ loynesSup Z ω := le_ciSup hbdd j
/-- Nonnegativity of `loynesSup Z ω` deduced purely from `le_loynesSup` under `BddAbove`. -/
theorem loynesSup_nonneg_of_bddAbove {Ω : Type*} {Z : ℤ → Ω → ℝ} {ω : Ω}
    (hbdd : BddAbove (Set.range fun j : ℕ ↦ loynesTerm Z j ω)) : 0 ≤ loynesSup Z ω :=
  (loynesTerm_nonneg Z 0 ω).trans (le_loynesSup hbdd 0)

/-- When the Loynes terms at `ω` are bounded above, $X_0^{(-n)}(0) \to V^*(\omega)$
monotonically as $n \to \infty$. -/
theorem tendsto_negIter_lindleyStep_loynesSup {Ω : Type*} {Z : ℤ → Ω → ℝ} {ω : Ω}
    (hbdd : BddAbove (Set.range fun j : ℕ ↦ loynesTerm Z j ω)) :
    Tendsto (fun n : ℕ ↦ negIter lindleyStep Z (-(n : ℤ)) 0 0 ω) atTop (𝓝 (loynesSup Z ω)) := by
  have hle : ∀ n : ℕ, negIter lindleyStep Z (-(n : ℤ)) 0 0 ω ≤ loynesSup Z ω := fun n ↦ by
    cases n with
    | zero => simpa using loynesSup_nonneg_of_bddAbove hbdd
    | succ _ => rw [negIter_lindleyStep_succ_zero_eq_sup'_loynesTerm]
                exact Finset.sup'_le Finset.nonempty_range_add_one _ fun j _ ↦ le_loynesSup hbdd j
  have hbdd_neg : BddAbove (Set.range fun n : ℕ ↦ negIter lindleyStep Z (-(n : ℤ)) 0 0 ω) :=
    ⟨loynesSup Z ω, by rintro _ ⟨n, rfl⟩; exact hle n⟩
  have hsup_eq : (⨆ n : ℕ, negIter lindleyStep Z (-(n : ℤ)) 0 0 ω) = loynesSup Z ω := by
    refine le_antisymm (ciSup_le hle) (ciSup_le fun j ↦ ?_)
    refine (?_ : loynesTerm Z j ω ≤ negIter lindleyStep Z (-((j + 1 : ℕ) : ℤ)) 0 0 ω).trans
      (le_ciSup hbdd_neg (j + 1))
    rw [negIter_lindleyStep_succ_zero_eq_sup'_loynesTerm]
    exact Finset.le_sup' (f := fun k ↦ loynesTerm Z k ω) (Finset.mem_range.mpr (Nat.lt_succ_self j))
  exact hsup_eq ▸ tendsto_atTop_ciSup (monotone_negIter_lindleyStep_zero Z ω) hbdd_neg

private lemma bddAbove_backwardWalkSum_iff {Ω : Type*} (Z : ℤ → Ω → ℝ) (ω : Ω) :
    BddAbove (Set.range fun m : ℕ ↦ backwardWalkSum (fun i ↦ Z i ω) m) ↔
      BddAbove (Set.range fun j : ℕ ↦ loynesTerm Z j ω) := by
  constructor
  · rintro ⟨B, hB⟩; refine ⟨max 0 B, ?_⟩; rintro _ ⟨j, rfl⟩
    exact max_le (le_max_left 0 B) ((hB ⟨j + 1, rfl⟩).trans (le_max_right 0 B))
  · rintro ⟨B, hB⟩; refine ⟨max 0 B, ?_⟩; rintro _ ⟨m, rfl⟩
    cases m with
    | zero => exact le_max_left 0 B
    | succ j => exact ((le_max_right 0 _).trans (hB ⟨j, rfl⟩)).trans (le_max_right 0 B)
private lemma loynesSup_eq_iSup_backwardWalkSum {Ω : Type*} {Z : ℤ → Ω → ℝ} {ω : Ω}
    (hbdd : BddAbove (Set.range fun j : ℕ ↦ loynesTerm Z j ω)) :
    loynesSup Z ω = ⨆ m : ℕ, backwardWalkSum (fun i ↦ Z i ω) m := by
  have hbdd_S := (bddAbove_backwardWalkSum_iff Z ω).mpr hbdd
  refine le_antisymm (ciSup_le fun j ↦ max_le ?_ ?_) (ciSup_le fun m ↦ ?_)
  · simpa [backwardWalkSum] using le_ciSup hbdd_S 0
  · simpa [backwardWalkSum] using le_ciSup hbdd_S (j + 1)
  · cases m with
    | zero => exact loynesSup_nonneg_of_bddAbove hbdd
    | succ j => exact (le_max_right 0 _).trans (le_loynesSup hbdd j)

/-- Shifting `Z` forward by one time unit preserves `BddAbove` of the Loynes terms. -/
theorem bddAbove_loynesTerm_shift {Ω : Type*} {Z : ℤ → Ω → ℝ} {ω : Ω}
    (hbdd : BddAbove (Set.range fun j : ℕ ↦ loynesTerm Z j ω)) :
    BddAbove (Set.range fun j : ℕ ↦ loynesTerm (fun i ω' ↦ Z (i + 1) ω') j ω) := by
  rw [← bddAbove_backwardWalkSum_iff] at hbdd ⊢
  rcases hbdd with ⟨B, hB⟩; refine ⟨max 0 (B + Z 1 ω), ?_⟩; rintro _ ⟨m, rfl⟩
  cases m with
  | zero => exact le_max_left 0 _
  | succ k =>
    dsimp only; rw [backwardWalkSum_shift (fun i ↦ Z i ω) k]
    have hk := hB ⟨k, rfl⟩; exact le_max_of_le_right (by linarith)

/-- **Loynes shift recursion**: when the Loynes terms of `Z` at `ω` are bounded above, shifting
`Z` forward by `1` applies `lindleyStep` with increment `Z 1 ω`. -/
theorem loynesSup_shift {Ω : Type*} {Z : ℤ → Ω → ℝ} {ω : Ω}
    (hbdd : BddAbove (Set.range fun j : ℕ ↦ loynesTerm Z j ω)) :
    loynesSup (fun i ω' ↦ Z (i + 1) ω') ω = lindleyStep (loynesSup Z ω) (Z 1 ω) := by
  have hbdd' := bddAbove_loynesTerm_shift hbdd
  have hbdd_S := (bddAbove_backwardWalkSum_iff Z ω).mpr hbdd
  have hbdd_S' := (bddAbove_backwardWalkSum_iff (fun i ω' ↦ Z (i + 1) ω') ω).mpr hbdd'
  rw [loynesSup_eq_iSup_backwardWalkSum hbdd', loynesSup_eq_iSup_backwardWalkSum hbdd,
    lindleyStep_apply]
  refine le_antisymm (ciSup_le fun m ↦ ?_)
    (max_le (by simpa [backwardWalkSum] using le_ciSup hbdd_S' 0) ?_)
  · cases m with
    | zero => exact le_max_left 0 _
    | succ k =>
      have hk := le_ciSup hbdd_S k
      rw [backwardWalkSum_shift (fun i ↦ Z i ω) k]; exact le_max_of_le_right (by linarith)
  · rw [← le_sub_iff_add_le]; refine ciSup_le fun k ↦ ?_
    rw [le_sub_iff_add_le, ← backwardWalkSum_shift (fun i ↦ Z i ω) k]
    exact le_ciSup hbdd_S' (k + 1)

/-- Path-space Loynes functional on `ℤ → ℝ`, mapping `z` to $\sup_{j \le 0} (z_j + \dots +
z_0)^+$. -/
noncomputable def loynesPathSup (z : ℤ → ℝ) : ℝ := loynesSup (fun i (x : ℤ → ℝ) ↦ x i) z
/-- Definitional expansion of `loynesPathSup`. -/
lemma loynesPathSup_def : loynesPathSup = loynesSup (fun i (x : ℤ → ℝ) ↦ x i) := by rfl
@[simp, grind =] lemma loynesPathSup_apply (z : ℤ → ℝ) :
    loynesPathSup z = loynesSup (fun i (x : ℤ → ℝ) ↦ x i) z := by rfl

/-- Evaluating the two-sided sliding-block factor of `loynesPathSup` at time `i` yields
`loynesSup` of the `i`-shifted process. -/
theorem twoSidedSlidingFactor_loynesPathSup_apply {Ω : Type*} (Z : ℤ → Ω → ℝ) (i : ℤ) (ω : Ω) :
    twoSidedSlidingFactor loynesPathSup Z i ω = loynesSup (fun k ω' ↦ Z (k + i) ω') ω := by
  simp [loynesSup_apply, loynesTerm_apply]

/-- At time `0`, `twoSidedSlidingFactor loynesPathSup Z 0` coincides with `loynesSup Z`. -/
@[simp, grind =] theorem twoSidedSlidingFactor_loynesPathSup_zero {Ω : Type*} (Z : ℤ → Ω → ℝ) :
    twoSidedSlidingFactor loynesPathSup Z 0 = loynesSup Z := by ext ω; simp

/-- Measurability of `loynesPathSup : (ℤ → ℝ) → ℝ` on product path space. -/
@[fun_prop] theorem measurable_loynesPathSup : Measurable loynesPathSup := by
  let coord : ℤ → (ℤ → ℝ) → ℝ := fun i x ↦ x i
  have hcoord : ∀ i : ℤ, Measurable (coord i) := fun i ↦ measurable_pi_apply i
  let B : Set (ℤ → ℝ) := {z | BddAbove (Set.range fun j : ℕ ↦ loynesTerm coord j z)}
  have hB_eq : B = ⋃ K : ℕ, ⋂ j : ℕ, {z : ℤ → ℝ | loynesTerm coord j z ≤ (K : ℝ)} := by
    ext z; simp only [B, Set.mem_iUnion, Set.mem_iInter]
    change BddAbove (Set.range fun j : ℕ ↦ loynesTerm coord j z) ↔
      ∃ K : ℕ, ∀ j : ℕ, loynesTerm coord j z ≤ (K : ℝ)
    exact ⟨fun ⟨C, hC⟩ ↦ ⟨Nat.ceil (max 0 C), fun j ↦
        (hC ⟨j, rfl⟩).trans ((le_max_right 0 C).trans (Nat.le_ceil _))⟩,
      fun ⟨K, hK⟩ ↦ ⟨(K : ℝ), by rintro _ ⟨j, rfl⟩; exact hK j⟩⟩
  have hB_meas : MeasurableSet B := hB_eq ▸ MeasurableSet.iUnion fun K ↦
    MeasurableSet.iInter fun j ↦ measurableSet_le (measurable_loynesTerm hcoord j) measurable_const
  let M : ℕ → (ℤ → ℝ) → ℝ := fun N z ↦ negIter lindleyStep coord (-((N + 1 : ℕ) : ℤ)) 0 0 z
  have hg_meas : ∀ N : ℕ, Measurable (B.indicator (M N)) := fun N ↦
    (measurable_negIter measurable_lindleyStep hcoord (-((N + 1 : ℕ) : ℤ)) 0 0).indicator hB_meas
  refine measurable_of_tendsto_metrizable hg_meas (tendsto_pi_nhds.mpr fun z ↦ ?_)
  by_cases hz : z ∈ B
  · have hsimp : (fun N ↦ B.indicator (M N) z) = fun N ↦ M N z :=
      funext fun N ↦ Set.indicator_of_mem hz _
    rw [hsimp, loynesPathSup_apply]
    exact (tendsto_negIter_lindleyStep_loynesSup hz).comp (tendsto_add_atTop_nat 1)
  · have hsimp : (fun N ↦ B.indicator (M N) z) = fun _ ↦ (0 : ℝ) :=
      funext fun N ↦ Set.indicator_of_notMem hz _
    have hsup0 : loynesPathSup z = 0 := by
      rw [loynesPathSup_apply, loynesSup_apply, iSup, Real.sSup_of_not_bddAbove hz]
    rw [hsimp, hsup0]; exact tendsto_const_nhds

end LoynesFunctional

section Proposition4

private lemma tendsto_atBot_of_cesaro_neg {S : ℕ → ℝ} {c : ℝ} (hc : c < 0)
    (hces : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * S n) atTop (𝓝 c)) :
    Tendsto S atTop atBot := by
  have hc2 : c < c / 2 := by linarith
  have hev : ∀ᶠ n : ℕ in atTop, S n ≤ (n : ℝ) * (c / 2) := by
    filter_upwards [hces.eventually_le_const hc2, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hmul := mul_le_mul_of_nonneg_left hn hn_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul
  exact tendsto_atBot_mono' atTop hev
    (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (by linarith))

private lemma sum_Icc_neg_eq_add_sum_Icc_nat (f : ℤ → ℝ) (j : ℕ) :
    ∑ k ∈ Finset.Icc (-(j : ℤ)) 0, f k = f 0 + ∑ m ∈ Finset.Icc 1 j, f (-(m : ℤ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hmem_int : (-((j + 1 : ℕ) : ℤ)) ∉ Finset.Icc (-(j : ℤ)) 0 := by simp
    have hins_int : Finset.Icc (-((j + 1 : ℕ) : ℤ)) 0 =
        insert (-((j + 1 : ℕ) : ℤ)) (Finset.Icc (-(j : ℤ)) 0) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hmem_nat : j + 1 ∉ Finset.Icc 1 j := by simp
    have hins_nat : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins_int, Finset.sum_insert hmem_int, ih, hins_nat, Finset.sum_insert hmem_nat]; ring

private lemma sum_Icc_natCast_eq_sum_Icc_int (f : ℤ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, f (k : ℤ) = ∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), f i := by
  let emb : ℕ ↪ ℤ := ⟨Nat.cast, Nat.cast_injective⟩
  have hmap : (Finset.Icc 1 n).map emb = Finset.Icc (1 : ℤ) (n : ℤ) := by
    ext i; simp only [Finset.mem_map, Finset.mem_Icc, emb, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨k, hk, hki⟩ ↦ by omega,
      fun ⟨h1, hn⟩ ↦ ⟨i.toNat, by omega, Int.toNat_of_nonneg (by omega)⟩⟩
  rw [← hmap, Finset.sum_map]; rfl

/-- Under a two-sided stationary ergodic driving sequence `Z` with $\mathbb{E}[Z_1] < 0$, the
Loynes terms `j ↦ loynesTerm Z j ω` are bounded above `μ`-almost surely. -/
theorem ae_bddAbove_loynesTerm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : ℤ → Ω → ℝ} (hZ : IsTwoSidedErgodicProcess Z μ)
    (hInt : Integrable (Z 1) μ) (hNeg : ∫ ω, Z 1 ω ∂μ < 0) :
    ∀ᵐ ω ∂μ, BddAbove (Set.range fun j : ℕ ↦ loynesTerm Z j ω) := by
  have hInt0 := (hZ.isTwoSidedStationaryProcess.integrable_iff 0 1).mpr hInt
  have hNeg0 : ∫ ω, Z 0 ω ∂μ < 0 := by rwa [hZ.isTwoSidedStationaryProcess.integral_eq 0 1]
  filter_upwards [hZ.ae_tendsto_bochner_cesaro_neg_Icc hInt0] with ω hω
  have hbot : Tendsto (fun j : ℕ ↦ ∑ m ∈ Finset.Icc 1 j, Z (-(m : ℤ)) ω) atTop atBot :=
    tendsto_atBot_of_cesaro_neg hNeg0 (by simpa only [smul_eq_mul] using hω)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hbot.eventually_le_atBot (-Z 0 ω))
  let B₀ := (Finset.range (J + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ loynesTerm Z j ω)
  refine ⟨max 0 B₀, ?_⟩
  rintro _ ⟨j, rfl⟩; dsimp only
  by_cases hj : j ≤ J
  · exact (Finset.le_sup' (f := fun k ↦ loynesTerm Z k ω)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_max_right 0 B₀)
  · have hsum_nonpos : ∑ k ∈ Finset.Icc (-(j : ℤ)) 0, Z k ω ≤ 0 := by
      rw [sum_Icc_neg_eq_add_sum_Icc_nat (fun k ↦ Z k ω) j]
      linarith [hJ j (Nat.le_of_not_ge hj)]
    rw [loynesTerm_apply, max_eq_left hsum_nonpos]; exact le_max_left 0 B₀

/-- Two-sided ergodicity of `twoSidedSlidingFactor loynesPathSup Z`. -/
theorem isTwoSidedErgodicProcess_loynes {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : ℤ → Ω → ℝ} (hZ : IsTwoSidedErgodicProcess Z μ) :
    IsTwoSidedErgodicProcess (twoSidedSlidingFactor loynesPathSup Z) μ :=
  hZ.twoSidedSlidingFactor measurable_loynesPathSup

/-- Loynes' sliding-block process `twoSidedSlidingFactor loynesPathSup Z` is a strong stationary
solution of the Lindley recursion when $\mathbb{E}[Z_1] < 0$. -/
theorem isStrongIterSolution_loynes {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : ℤ → Ω → ℝ} (hZ : IsTwoSidedErgodicProcess Z μ)
    (hInt : Integrable (Z 1) μ) (hNeg : ∫ ω, Z 1 ω ∂μ < 0) :
    IsStrongIterSolution lindleyStep (twoSidedSlidingFactor loynesPathSup Z) Z μ := by
  refine isStrongIterSolution_iff.mpr
    ⟨(isTwoSidedErgodicProcess_loynes hZ).isTwoSidedStationaryProcess, fun i ↦ ?_⟩
  let Zi : ℤ → Ω → ℝ := fun k ω ↦ Z (k + i) ω
  have hZi_int : Integrable (Zi 1) μ :=
    (hZ.isTwoSidedStationaryProcess.integrable_iff (1 + i) 1).mpr hInt
  have hZi_neg : ∫ ω, Zi 1 ω ∂μ < 0 := by
    change ∫ ω, Z (1 + i) ω ∂μ < 0
    rwa [hZ.isTwoSidedStationaryProcess.integral_eq (1 + i) 1]
  filter_upwards [ae_bddAbove_loynesTerm (hZ.shift_int i) hZi_int hZi_neg] with ω hω
  rw [twoSidedSlidingFactor_loynesPathSup_apply, twoSidedSlidingFactor_loynesPathSup_apply]
  have hshift_eq : (fun k ω' ↦ Z (k + (i + 1)) ω') = fun k ω' ↦ Zi (k + 1) ω' := by
    ext k ω'; exact congrArg (fun m ↦ Z m ω') (by omega)
  rw [hshift_eq, loynesSup_shift hω]
  exact congrArg₂ lindleyStep rfl (congrArg (fun m ↦ Z m ω) (add_comm 1 i))

/-- Forward coupling of `forwardIterRand lindleyStep Z V` with Loynes' stationary ergodic Lindley
process for any random initialization `V` satisfying `0 ≤ V ω` `μ`-almost surely. -/
theorem isForwardCoupled_lindley_of_ae_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : ℤ → Ω → ℝ} (hZ : IsTwoSidedErgodicProcess Z μ)
    (hInt : Integrable (Z 1) μ) (hNeg : ∫ ω, Z 1 ω ∂μ < 0)
    {V : Ω → ℝ} (hV : ∀ᵐ ω ∂μ, 0 ≤ V ω) :
    IsForwardCoupled (forwardIterRand lindleyStep Z V)
      (forwardIterRand lindleyStep Z (loynesSup Z)) μ := by
  have hInt0 := (hZ.isTwoSidedStationaryProcess.integrable_iff 0 1).mpr hInt
  have hNeg0 : ∫ ω, Z 0 ω ∂μ < 0 := by rwa [hZ.isTwoSidedStationaryProcess.integral_eq 0 1]
  rw [isForwardCoupled_iff]
  filter_upwards [hV, hZ.ae_tendsto_bochner_cesaro_Icc hInt0] with ω hω_V hω_ces
  have hbot : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), Z i ω) atTop atBot :=
    (tendsto_atBot_of_cesaro_neg hNeg0 (by simpa only [smul_eq_mul] using hω_ces)).congr
      fun n ↦ sum_Icc_natCast_eq_sum_Icc_int (fun i ↦ Z i ω) n
  let B : ℝ := max (V ω) (loynesSup Z ω)
  obtain ⟨τ, hτ⟩ := eventually_atTop.mp (hbot.eventually_le_atBot (-B))
  refine ⟨τ, fun n hn ↦ ?_⟩
  have hsum_le : ∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), Z i ω ≤ -B := hτ n hn.le
  have h0_nn : 0 ≤ forwardIter lindleyStep Z 0 n ω := forwardIter_lindleyStep_nonneg Z le_rfl n ω
  have hV_le : V ω + ∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), Z i ω ≤ forwardIter lindleyStep Z 0 n ω := by
    linarith [le_max_left (V ω) (loynesSup Z ω)]
  have hVS_le : loynesSup Z ω + ∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), Z i ω ≤
      forwardIter lindleyStep Z 0 n ω := by
    linarith [le_max_right (V ω) (loynesSup Z ω)]
  rw [forwardIterRand_def, forwardIterRand_def,
    forwardIter_lindleyStep_eq_max Z (loynesSup_nonneg Z ω) n ω,
    forwardIter_lindleyStep_eq_max Z hω_V n ω, max_eq_right hVS_le, max_eq_right hV_le]

/-- **Proposition 4** (Györfi–Morvai): if $\{Z_i\}_{-\infty}^\infty$ is a two-sided stationary and
ergodic real-valued sequence with $\mathbb{E}[Z_1] < 0$ and
$V^* = \sup_{j \le 0} (Z_j + \dots + Z_0)^+$ (`loynesSup Z`), then $X'_n = X_n(V^*)$ is stationary
and ergodic, and for every deterministic initial value $v \ge 0$, $\{X_n(v)\}_{n=0}^\infty$ is
forward coupled with $\{X'_n\}_{n=0}^\infty$. -/
theorem lindley_ergodic_and_isForwardCoupled {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : ℤ → Ω → ℝ} (hZ : IsTwoSidedErgodicProcess Z μ)
    (hInt : Integrable (Z 1) μ) (hNeg : ∫ ω, Z 1 ω ∂μ < 0) :
    IsErgodicProcess (forwardIterRand lindleyStep Z (loynesSup Z)) μ ∧
      ∀ v : ℝ, 0 ≤ v →
        IsForwardCoupled (forwardIter lindleyStep Z v)
          (forwardIterRand lindleyStep Z (loynesSup Z)) μ := by
  refine ⟨?_, fun v hv ↦ ?_⟩
  · simpa only [twoSidedSlidingFactor_loynesPathSup_zero] using
      (isStrongIterSolution_loynes hZ hInt hNeg).isErgodicProcess_forwardIterRand
        (isTwoSidedErgodicProcess_loynes hZ)
  · have hconst : forwardIter lindleyStep Z v = forwardIterRand lindleyStep Z (fun _ ↦ v) := by
      ext n ω; rw [forwardIterRand_def]
    rw [hconst]
    exact isForwardCoupled_lindley_of_ae_nonneg hZ hInt hNeg (Eventually.of_forall fun _ ↦ hv)

/-- One-dimensional Lindley step map lifted to `NonnegOrthant 1` ($\mathbb{R}_+$), mapping $(x, z)$
to $(x_0 + z)^+$. -/
noncomputable def lindleyOrthantStep (x : NonnegOrthant 1) (z : ℝ) : NonnegOrthant 1 :=
  ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ lindleyStep (x.1 0) z), fun _ ↦ lindleyStep_nonneg (x.1 0) z⟩
/-- Definitional expansion of `lindleyOrthantStep`. -/
lemma lindleyOrthantStep_def (x : NonnegOrthant 1) (z : ℝ) :
    lindleyOrthantStep x z = ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ lindleyStep (x.1 0) z),
      fun _ ↦ lindleyStep_nonneg (x.1 0) z⟩ := by rfl
@[simp, grind =] lemma lindleyOrthantStep_apply (x : NonnegOrthant 1) (z : ℝ) (i : Fin 1) :
    (lindleyOrthantStep x z).1 i = lindleyStep (x.1 0) z := by rfl

private noncomputable def realToNonnegOrthantOne (r : ℝ) (hr : 0 ≤ r) : NonnegOrthant 1 :=
  ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ r), fun _ ↦ hr⟩
private lemma measurable_realToNonnegOrthantOne_max :
    Measurable (fun r : ℝ ↦ realToNonnegOrthantOne (max 0 r) (le_max_left 0 r)) := by
  rw [NonnegOrthant.measurable_iff]
  exact ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun _ ↦ continuous_const.max continuous_id)).measurable
private lemma forwardIter_lindleyOrthantStep_val {Ω : Type*} (Z : ℤ → Ω → ℝ)
    (x : NonnegOrthant 1) (n : ℕ) (ω : Ω) (i : Fin 1) :
    (forwardIter lindleyOrthantStep Z x n ω).1 i = forwardIter lindleyStep Z (x.1 0) n ω := by
  rw [Fin.eq_zero i]; induction n with
  | zero => simp [forwardIter_zero]
  | succ n ih => simp [forwardIter_succ, ih]

/-- Strong stability (`IsStronglyStable`) of the Lindley recursion on `NonnegOrthant 1`
($\mathbb{R}_+$) under any two-sided stationary ergodic driving sequence with
$\mathbb{E}[Z_1] < 0$. -/
theorem isStronglyStable_lindleyOrthantStep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : ℤ → Ω → ℝ} (hZ : IsTwoSidedErgodicProcess Z μ)
    (hInt : Integrable (Z 1) μ) (hNeg : ∫ ω, Z 1 ω ∂μ < 0) :
    IsStronglyStable lindleyOrthantStep Z μ := by
  let VStar : Ω → NonnegOrthant 1 :=
    fun ω ↦ realToNonnegOrthantOne (loynesSup Z ω) (loynesSup_nonneg Z ω)
  have hX'_erg_real := (lindley_ergodic_and_isForwardCoupled hZ hInt hNeg).1
  have hX'_eq : forwardIterRand lindleyOrthantStep Z VStar =
      fun n ω ↦ realToNonnegOrthantOne (max 0 (forwardIterRand lindleyStep Z (loynesSup Z) n ω))
        (le_max_left 0 _) := by
    ext n ω i; rw [forwardIterRand_def, forwardIter_lindleyOrthantStep_val]
    have hnn := forwardIter_lindleyStep_nonneg Z (loynesSup_nonneg Z ω) n ω
    change forwardIter lindleyStep Z (loynesSup Z ω) n ω =
      max 0 (forwardIterRand lindleyStep Z (loynesSup Z) n ω)
    rw [forwardIterRand_def, max_eq_right hnn]
  have hX'_erg : IsErgodicProcess (forwardIterRand lindleyOrthantStep Z VStar) μ :=
    hX'_eq ▸ hX'_erg_real.comp_measurable measurable_realToNonnegOrthantOne_max
  refine IsStronglyStable.of_forall_init VStar hX'_erg fun V ↦ ?_
  have hcpl_real := isForwardCoupled_lindley_of_ae_nonneg hZ hInt hNeg
    (V := fun ω ↦ (V ω).1 0) (Eventually.of_forall fun ω ↦ (V ω).2 0)
  refine ae_tendsto_dist_zero_of_isForwardCoupled (isForwardCoupled_iff.mpr ?_)
  filter_upwards [isForwardCoupled_iff.mp hcpl_real] with ω ⟨τ, hτ⟩
  refine ⟨τ, fun n hn ↦ ?_⟩; ext i
  rw [forwardIterRand_def, forwardIterRand_def, forwardIter_lindleyOrthantStep_val,
    forwardIter_lindleyOrthantStep_val, show (VStar ω).1 0 = loynesSup Z ω from rfl]
  simpa only [forwardIterRand_def] using hτ n hn

end Proposition4

section GeneralizedGG1Queue

/-- One-step waiting-time recursion map $X_{n+1} = (X_n - T_{n+1} + S_n)^+$ for the generalized
$G/G/1$ queue, taking waiting time `x : ℝ` and service/inter-arrival pair `st = (s, t) : ℝ × ℝ`. -/
def gg1Step (x : ℝ) (st : ℝ × ℝ) : ℝ := max 0 (x - st.2 + st.1)
/-- Definitional expansion of `gg1Step`. -/
lemma gg1Step_def : gg1Step = fun (x : ℝ) (st : ℝ × ℝ) ↦ max 0 (x - st.2 + st.1) := by rfl
@[simp, grind =] lemma gg1Step_apply (x : ℝ) (st : ℝ × ℝ) :
    gg1Step x st = max 0 (x - st.2 + st.1) := by rfl

/-- Reduction of `gg1Step` to `lindleyStep` via the net increment `st.1 - st.2`. -/
theorem gg1Step_eq_lindleyStep (x : ℝ) (st : ℝ × ℝ) :
    gg1Step x st = lindleyStep x (st.1 - st.2) := by
  rw [gg1Step_apply, lindleyStep_apply]; congr 1; ring

/-- Joint measurability of `gg1Step`. -/
@[fun_prop] theorem measurable_gg1Step : Measurable (Function.uncurry gg1Step) := by
  have h : Function.uncurry gg1Step = fun p : ℝ × (ℝ × ℝ) ↦ max 0 (p.1 - p.2.2 + p.2.1) :=
    funext fun _ ↦ rfl
  rw [h]; exact measurable_const.max
    ((measurable_fst.sub (measurable_snd.comp measurable_snd)).add
      (measurable_fst.comp measurable_snd))

/-- Pathwise identification of the generalized $G/G/1$ waiting-time sequence with the Lindley
forward iteration driven by $Z_i = S_{i-1} - T_i$. -/
theorem forwardIter_gg1Step_eq_lindleyStep {Ω : Type*} (S T : ℤ → Ω → ℝ) (v : ℝ)
    (n : ℕ) (ω : Ω) :
    forwardIter gg1Step (fun i ω' ↦ (S (i - 1) ω', T i ω')) v n ω =
      forwardIter lindleyStep (fun i ω' ↦ S (i - 1) ω' - T i ω') v n ω := by
  induction n with
  | zero => simp
  | succ n ih => rw [forwardIter_succ, forwardIter_succ, ih, gg1Step_eq_lindleyStep]

/-- Random-initialization version of `forwardIter_gg1Step_eq_lindleyStep`. -/
theorem forwardIterRand_gg1Step_eq_lindleyStep {Ω : Type*} (S T : ℤ → Ω → ℝ) (V : Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    forwardIterRand gg1Step (fun i ω' ↦ (S (i - 1) ω', T i ω')) V n ω =
      forwardIterRand lindleyStep (fun i ω' ↦ S (i - 1) ω' - T i ω') V n ω := by
  rw [forwardIterRand_def, forwardIterRand_def, forwardIter_gg1Step_eq_lindleyStep]

/-- **Generalized $G/G/1$ queueing corollary**: if $\{Z_i\} := \{S_{i-1} - T_i\}_{-\infty}^\infty$
is stationary and ergodic with integrable $S_0, T_1$ satisfying $\mathbb{E}[S_0] < \mathbb{E}[T_1]$,
then $X'_n = X_n(V^*)$ driven by $Z$ from $V^* = \mathrm{loynesSup}\ Z$ is stationary and ergodic,
and for every deterministic initial waiting time $v \ge 0$, the $G/G/1$ waiting-time process
coincides pathwise with `forwardIter lindleyStep Z v` and is forward coupled with $\{X'_n\}$. -/
theorem gg1Queue_ergodic_and_isForwardCoupled {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S T : ℤ → Ω → ℝ}
    (hZ : IsTwoSidedErgodicProcess (fun i ω ↦ S (i - 1) ω - T i ω) μ)
    (hS0 : Integrable (S 0) μ) (hT1 : Integrable (T 1) μ)
    (hMean : ∫ ω, S 0 ω ∂μ < ∫ ω, T 1 ω ∂μ) :
    IsErgodicProcess (forwardIterRand lindleyStep (fun i ω ↦ S (i - 1) ω - T i ω)
      (loynesSup fun i ω ↦ S (i - 1) ω - T i ω)) μ ∧
    ∀ v : ℝ, 0 ≤ v →
      (∀ n : ℕ, forwardIter gg1Step (fun i ω ↦ (S (i - 1) ω, T i ω)) v n =
        forwardIter lindleyStep (fun i ω ↦ S (i - 1) ω - T i ω) v n) ∧
      IsForwardCoupled (forwardIter gg1Step (fun i ω ↦ (S (i - 1) ω, T i ω)) v)
        (forwardIterRand lindleyStep (fun i ω ↦ S (i - 1) ω - T i ω)
          (loynesSup fun i ω ↦ S (i - 1) ω - T i ω)) μ := by
  let Z : ℤ → Ω → ℝ := fun i ω ↦ S (i - 1) ω - T i ω
  have hZ1_eq : Z 1 = fun ω ↦ S 0 ω - T 1 ω := by ext ω; simp [Z]
  have hNeg : ∫ ω, Z 1 ω ∂μ < 0 := by rw [hZ1_eq, integral_sub hS0 hT1]; linarith
  rcases lindley_ergodic_and_isForwardCoupled hZ (hZ1_eq ▸ hS0.sub hT1) hNeg with ⟨hErg, hCpl⟩
  refine ⟨hErg, fun v hv ↦ ?_⟩
  have hpath : ∀ n : ℕ,
      forwardIter gg1Step (fun i ω ↦ (S (i - 1) ω, T i ω)) v n = forwardIter lindleyStep Z v n :=
    fun n ↦ funext fun ω ↦ forwardIter_gg1Step_eq_lindleyStep S T v n ω
  exact ⟨hpath, funext hpath ▸ hCpl v hv⟩

/-- Concrete non-vacuity witness on the two-sided Bernoulli coin-flip space
`(ℤ → Bool, Measure.infinitePi fun _ ↦ uniformBoolMeasure)` with random service times
$S_n(\omega) = \mathbf{1}_{\{\omega_n = \mathrm{true}\}}$ ($\mathbb{E}[S_0] = 1/2$) and unit
inter-arrival times $T_n(\omega) = 1$ ($\mathbb{E}[T_1] = 1$), jointly satisfying all hypotheses
of `gg1Queue_ergodic_and_isForwardCoupled`. -/
theorem coinFlip_gg1Queue_ergodic_and_isForwardCoupled :
    let μ : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure
    let S : ℤ → (ℤ → Bool) → ℝ := fun i ω ↦ if ω i then 1 else 0
    let T : ℤ → (ℤ → Bool) → ℝ := fun _ _ ↦ 1
    let Z : ℤ → (ℤ → Bool) → ℝ := fun i ω ↦ S (i - 1) ω - T i ω
    IsTwoSidedErgodicProcess Z μ ∧ Integrable (S 0) μ ∧ Integrable (T 1) μ ∧
      ∫ ω, S 0 ω ∂μ = (1 : ℝ) / 2 ∧ ∫ ω, T 1 ω ∂μ = 1 ∧
      IsErgodicProcess (forwardIterRand lindleyStep Z (loynesSup Z)) μ ∧
      ∀ v : ℝ, 0 ≤ v →
        IsForwardCoupled (forwardIter gg1Step (fun i ω ↦ (S (i - 1) ω, T i ω)) v)
          (forwardIterRand lindleyStep Z (loynesSup Z)) μ := by
  intro μ S T Z
  have hZ_erg : IsTwoSidedErgodicProcess Z μ := by
    have hcomp := (isTwoSidedErgodicProcess_coinFlip.shift_int (-1)).comp_measurable
      (measurable_of_countable (fun b : Bool ↦ (if b then (1 : ℝ) else 0) - 1))
    simpa only [Z, S, T, sub_eq_add_neg] using hcomp
  let fBool : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hfBool_meas : Measurable fBool := measurable_of_countable fBool
  have hS0_int : Integrable (S 0) μ := by
    refine Integrable.of_bound (hfBool_meas.comp (measurable_pi_apply 0)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)
    by_cases h : ω 0 <;> simp [S, h]
  have hT1_int : Integrable (T 1) μ := integrable_const (1 : ℝ)
  have hS0_mean : ∫ ω, S 0 ω ∂μ = (1 : ℝ) / 2 := by
    have hmap := Measure.infinitePi_map_eval (fun _ : ℤ ↦ uniformBoolMeasure) 0
    have hint_eq : ∫ ω, S 0 ω ∂μ = ∫ b : Bool, fBool b ∂uniformBoolMeasure := by
      rw [← hmap,
        integral_map (measurable_pi_apply 0).aemeasurable hfBool_meas.aestronglyMeasurable]
    rw [hint_eq, integral_fintype Integrable.of_finite]
    simp [fBool, Fintype.univ_bool, measureReal_uniformBoolMeasure_singleton]
  have hT1_mean : ∫ ω, T 1 ω ∂μ = 1 := by simp [T]
  have hMean_lt : ∫ ω, S 0 ω ∂μ < ∫ ω, T 1 ω ∂μ := by rw [hS0_mean, hT1_mean]; norm_num
  rcases gg1Queue_ergodic_and_isForwardCoupled hZ_erg hS0_int hT1_int hMean_lt with ⟨hErg, hCpl⟩
  exact ⟨hZ_erg, hS0_int, hT1_int, hS0_mean, hT1_mean, hErg, fun v hv ↦ (hCpl v hv).2⟩

end GeneralizedGG1Queue

end Papers.arxiv_2304_04657
